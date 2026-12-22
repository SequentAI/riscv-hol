Theory riscvThroughput
Ancestors riscvConformance
Libs riscvConformanceLib riscvReplayLib

val () = HOLFlags.set_trace "TheoryPP.include_html_docs" 0;

fun seed gprs fprs opcodes =
  let
    val bytes = List.concat (map (fn opcode =>
      List.tabulate (4, fn i => Word.andb (Word.>> (opcode, Word.fromInt (8*i)), 0wxff)))
      opcodes)
    val program = listSyntax.mk_list
      (Lib.mapi (fn i => fn byte =>
        pairSyntax.mk_pair (wordsSyntax.mk_wordii (0x1000+i,64),
                           wordsSyntax.mk_wordii (Word.toInt byte,8))) bytes,
       “:word64 # word8”)
  in
    riscvConformanceLib.seed
      “conformance_state User
         [0x1000w;0x800000000014112dw;0x6000w;0x3000w;0w;0w;0w;0w;0x1b1dw;0x41fw;0x81fw;0w;0w;0w]
         ^gprs ^fprs NONE ^program”
  end;

val jump = 0wxff5ff06f;
val workloads =
  [("integer",
    seed “[]: (word5 # word64) list” “[]: (word5 # word64) list”
         [0wx00128293,0wx02528333,0wx00330313,jump],
    “(32w,1027w,0w,[0x1000w;3w;0w;0w;0w;0w;128w;128w],[0w;0w;0w;0w;0w;0w;0w;0w]) :
       word64 # word64 # word64 # word64 list # word8 list”),
   ("memory",
    seed “[(10w,0x2000w)]: (word5 # word64) list” “[]: (word5 # word64) list”
         [0wx00553023,0wx00053303,0wx00130293,jump],
    “(32w,31w,0w,[0x1000w;3w;0w;0w;0w;0w;128w;128w],[31w;0w;0w;0w;0w;0w;0w;0w]) :
       word64 # word64 # word64 # word64 list # word8 list”),
   ("fp",
    seed “[(10w,0x2000w)]: (word5 # word64) list”
         “[(10w,0x3ff0000000000000w);(11w,0x3ca0000000000000w);(12w,0x3ff0000000000000w)] :
            (word5 # word64) list”
         [0wx02b547d3,0wx1ac787d3,0wx00f53027,jump],
    “(0w,0w,0x3ff0000000000001w,[0x1000w;3w;1w;0w;0w;0w;128w;128w],
        [1w;0w;0w;0w;0w;0w;240w;63w]) :
       word64 # word64 # word64 # word64 list # word8 list”)];

fun advance 0 state = state
  | advance n state = advance (n-1) (riscvReplayLib.advance state);

val memory = “[0x2000w;0x2001w;0x2002w;0x2003w;0x2004w;0x2005w;0x2006w;0x2007w] : word64 list”;

fun selected_observation state =
  case pairSyntax.strip_pair (rhs (concl (riscvConformanceLib.observe memory state))) of
    [gprs, fprs, csrs, _, bytes] =>
      let val gp = fst (listSyntax.dest_list gprs)
          val fp = fst (listSyntax.dest_list fprs)
      in pairSyntax.list_mk_pair [List.nth (gp,5),List.nth (gp,6),List.nth (fp,15),csrs,bytes] end
  | _ => raise Fail "Malformed throughput observation";

fun time_run trial (name, initial, expected) =
  let
    val steps = 128
    val timer = Timer.startRealTimer ()
    val final = advance steps initial
    val elapsed = Time.toReal (Timer.checkRealTimer timer)
    val actual = selected_observation final
  in
    if actual ~~ expected then
      print ("Next throughput " ^ name ^ " trial " ^ Int.toString trial ^ ": " ^
             Real.fmt (StringCvt.FIX (SOME 2)) (Real.fromInt steps / elapsed) ^ " steps/s\n")
    else raise Fail (name ^ " throughput observation: " ^ term_to_string actual)
  end;

val () = List.app (fn (_,state,_) => ignore (advance 8 state)) workloads;
val () = List.app (fn trial => List.app (time_run trial) workloads) [1,2,3];
