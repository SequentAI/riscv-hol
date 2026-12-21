structure riscvCvLib :> riscvCvLib =
struct

open HolKernel boolLib

(* L3 definitions may return a state transformer as a lambda. *)
fun normalize th =
  let
    val equation = SPEC_ALL th
    val body = rhs (concl equation)
  in
    if is_abs body then
      normalize (BETA_RULE (AP_THM equation (fst (dest_abs body))))
    else
      BETA_RULE (REWRITE_RULE [boolTheory.literal_case_THM] equation)
  end

fun definition thy name =
  case DB.lookup {Thy = thy, Name = name ^ "_def"} of
    SOME (th, {class = DB.Def, ...}) => SOME th
  | _ => NONE

fun l3_definition name =
  if String.isPrefix "recordtype." name then NONE
  else definition "riscv" name

fun ieee_definition name =
  if List.exists (fn prefix => String.isPrefix prefix name)
       ["fp32_", "fp64_", "float_to_fp32_", "float_to_fp64_"]
  then Option.map (REWRITE_RULE [combinTheory.o_DEF])
         (definition "machine_ieee" name)
  else NONE

fun missing_definition error =
  let
    val prefix = "Cannot find definition of "
    val message = Feedback.message_of error
    fun key name =
      case String.fields (fn ch => ch = #"$") name of
        ["riscv", c] => l3_definition c
      | ["machine_ieee", c] => ieee_definition c
      | [c] =>
          (case (l3_definition c, ieee_definition c) of
             (SOME th, NONE) => SOME th
           | (NONE, SOME th) => SOME th
           | _ => NONE)
      | _ => NONE
  in
    if String.isPrefix prefix message then
      case String.tokens (fn ch => Char.isSpace ch orelse ch = #"(" orelse ch = #")")
             (String.extract (message, String.size prefix, NONE)) of
        [name] => Option.map (fn th => (name, th)) (key name)
      | _ => NONE
    else NONE
  end

(* Translate missing upstream dependencies using their normalized equations.
   These equations are inputs to the translator, not exported results. *)
fun retry resolve visiting translate =
  let
    fun loop attempted =
      translate ()
      handle HOL_ERR error =>
        case missing_definition error of
          NONE => raise HOL_ERR error
        | SOME (name, th) =>
            if mem name visiting orelse mem name attempted then raise HOL_ERR error
            else
              (resolve (name :: visiting) th;
               loop (name :: attempted))
  in
    loop []
  end

fun translate_dependency visiting th =
  retry translate_dependency visiting
    (fn () => cv_transLib.cv_auto_trans (normalize th))

fun with_upstream_defs operation = retry translate_dependency [] operation

fun cv_auto_trans th = with_upstream_defs (fn () => cv_transLib.cv_auto_trans th)

fun cv_auto_trans_pre name th =
  with_upstream_defs (fn () => cv_transLib.cv_auto_trans_pre name th)

end
