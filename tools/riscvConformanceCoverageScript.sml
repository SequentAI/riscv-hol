Theory riscvConformanceCoverage
Ancestors riscvStep riscvConformanceCases1 riscvConformanceCases2 riscvConformanceCases3 riscvConformanceCases4

val () = HOLFlags.set_trace "TheoryPP.include_html_docs" 0;

val shards = ["riscvConformanceCases1", "riscvConformanceCases2",
              "riscvConformanceCases3", "riscvConformanceCases4"];

fun step_patterns family =
  let
    val name = fst (dest_const family) ^ "_user_run"
    val rules = CONJUNCTS (DB.fetch "riscvStep" name)
  in
    map (rand o rator o lhs o snd o dest_imp o concl) rules
  end;

fun checked_decodes theory =
  let
    val entries = DB.theorems theory
    fun decode (name, th) =
      if String.isSuffix "_decoded" name then
        let val (source, result) = dest_eq (concl th)
            val checked = DB.fetch theory (String.substring (name,0,size name - 8))
            val observation = lhs (concl checked)
            val next = rand observation
        in
          if List.exists (can (find_term boolSyntax.is_let) o concl) [checked,th] then
            raise Fail ("Unexpanded LET in conformance theorem: " ^ name)
          else if rator source ~~ “riscv_next$step_inst” andalso
                  fst (strip_comb observation) ~~ “riscvConformance$conformance_observed” andalso
                  rator next ~~ “riscv$Next” andalso rand source ~~ rand next
          then SOME (optionSyntax.dest_some result)
          else raise Fail ("Conformance result uses a different state: " ^ name)
        end
      else NONE
  in
    List.mapPartial decode entries
  end;

val patterns = List.concat (map step_patterns (TypeBase.constructors_of “:riscv$instruction”));
val decoded = List.concat (map checked_decodes shards);
val missing = List.filter (fn pattern =>
  not (List.exists (can (match_term pattern)) decoded)) patterns;

val () =
  if null missing then
    print ("Conformance covers " ^ Int.toString (length patterns) ^ " instruction shapes in " ^
           Int.toString (length decoded) ^ " cases.\n")
  else raise Fail ("Missing conformance cases for:\n" ^
    String.concatWith "\n" (map term_to_string missing));
