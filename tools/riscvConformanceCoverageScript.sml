Theory riscvConformanceCoverage
Ancestors riscvStep riscvConformanceCases1 riscvConformanceCases2 riscvConformanceCases3 riscvConformanceCases4
Libs riscvStepLib

val () = HOLFlags.set_trace "TheoryPP.include_html_docs" 0;

val shards = ["riscvConformanceCases1", "riscvConformanceCases2",
              "riscvConformanceCases3", "riscvConformanceCases4"];

fun checked_decodes theory =
  let
    fun decode (name, th) =
      if String.isSuffix "_decoded" name then
        let val (source, result) = dest_eq (concl th)
            val checked = DB.fetch theory (String.substring (name,0,size name - 8))
            val observation = lhs (concl checked)
            val next = rand observation
            val (fetched, decoded) = pairSyntax.dest_pair result
        in
          if List.exists (can (find_term boolSyntax.is_let) o concl) [checked,th] then
            raise Fail ("Unexpanded LET in conformance theorem: " ^ name)
          else if rator source ~~ “riscvConformance$conformance_decoded” andalso
                  fst (strip_comb observation) ~~ “riscvConformance$conformance_observed” andalso
                  rator next ~~ “riscv$Next” andalso rand source ~~ rand next
          then SOME (fetched, optionSyntax.dest_some decoded)
          else raise Fail ("Conformance result uses a different state: " ^ name)
        end
      else NONE
  in
    List.mapPartial decode (DB.theorems theory)
  end;

val decoded = List.concat (map checked_decodes shards);
val patterns = riscvStepLib.instruction_patterns;
val missing = List.filter (fn pattern =>
  not (List.exists (can (match_term pattern) o snd) decoded)) patterns;

fun fetched_halfword (fetched, instruction) =
  if instruction ~~ “riscv$UnknownInstruction” then NONE
  else case strip_comb fetched of
    (head, [parcel]) =>
      if head ~~ “riscv$F_Result” andalso is_comb parcel andalso rator parcel ~~ “riscv$Half”
      then SOME (Word.fromInt (Arbnum.toInt (wordsSyntax.dest_word_literal (rand parcel))))
      else NONE
  | _ => NONE;

(* RV64GC entries in the unprivileged ISA manual's RVC instruction listings.
   Operands distinguish the instructions sharing the CI and CR encodings. *)
val compressed =
  [("c.addi4spn",0wxe003,0wx0000), ("c.fld",0wxe003,0wx2000),
   ("c.lw",0wxe003,0wx4000), ("c.ld",0wxe003,0wx6000), ("c.fsd",0wxe003,0wxa000),
   ("c.sw",0wxe003,0wxc000), ("c.sd",0wxe003,0wxe000),
   ("c.nop",0wxffff,0wx0001), ("c.addi",0wxe003,0wx0001),
   ("c.addiw",0wxe003,0wx2001), ("c.li",0wxe003,0wx4001),
   ("c.addi16sp",0wxef83,0wx6101), ("c.lui",0wxe003,0wx6001),
   ("c.srli",0wxec03,0wx8001), ("c.srai",0wxec03,0wx8401), ("c.andi",0wxec03,0wx8801),
   ("c.sub",0wxfc63,0wx8c01), ("c.xor",0wxfc63,0wx8c21),
   ("c.or",0wxfc63,0wx8c41), ("c.and",0wxfc63,0wx8c61),
   ("c.subw",0wxfc63,0wx9c01), ("c.addw",0wxfc63,0wx9c21),
   ("c.j",0wxe003,0wxa001), ("c.beqz",0wxe003,0wxc001), ("c.bnez",0wxe003,0wxe001),
   ("c.slli",0wxe003,0wx0002), ("c.fldsp",0wxe003,0wx2002),
   ("c.lwsp",0wxe003,0wx4002), ("c.ldsp",0wxe003,0wx6002),
   ("c.jr",0wxf07f,0wx8002), ("c.mv",0wxf003,0wx8002), ("c.ebreak",0wxffff,0wx9002),
   ("c.jalr",0wxf07f,0wx9002), ("c.add",0wxf003,0wx9002),
   ("c.fsdsp",0wxe003,0wxa002), ("c.swsp",0wxe003,0wxc002), ("c.sdsp",0wxe003,0wxe002)];

fun is_compressed_form (name, mask, opcode) bits =
  let
    val rd = Word.andb (bits,0wxf80)
    val rs2 = Word.andb (bits,0wx7c)
    val imm = Word.andb (bits,0wx107c)
  in
    Word.andb (bits,mask) = opcode andalso
    (case name of
       "c.addi" => rd <> 0w0 andalso imm <> 0w0
     | "c.lui" => rd <> 0w0 andalso rd <> 0wx100 andalso imm <> 0w0
     | "c.jr" => rd <> 0w0
     | "c.jalr" => rd <> 0w0
     | "c.mv" => rd <> 0w0 andalso rs2 <> 0w0
     | "c.add" => rd <> 0w0 andalso rs2 <> 0w0
     | _ => true)
  end;

val halfwords = List.mapPartial fetched_halfword decoded;
val missing_c = List.filter (fn form => not (List.exists (is_compressed_form form) halfwords)) compressed;

val counter_reads =
  [("rdcycle",“System (CSRRS (rd,0w,0xc00w))”),
   ("rdtime",“System (CSRRS (rd,0w,0xc01w))”),
   ("rdinstret",“System (CSRRS (rd,0w,0xc02w))”)];

val missing_counters = List.filter (fn (_,pattern) =>
  not (List.exists (can (match_term pattern) o snd) decoded)) counter_reads;

val missing_names = map term_to_string missing @ map #1 missing_c @ map #1 missing_counters;
val () =
  if null missing_names then
    print ("Conformance covers " ^ Int.toString (length patterns) ^ " instruction shapes, " ^
           Int.toString (length compressed) ^ " compressed forms and " ^
           Int.toString (length counter_reads) ^ " counter reads in " ^
           Int.toString (length decoded) ^ " cases.\n")
  else raise Fail ("Missing conformance cases for:\n" ^ String.concatWith "\n" missing_names);
