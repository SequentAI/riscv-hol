Theory riscvReplayTest
Ancestors riscvReplayBase riscvNextCv riscvRunCv riscvDecodeCv riscvFpInst riscvCsrCommon riscvFetchCv sptree cv_std riscvStateCv riscv riscv_next cv_type cv
Libs riscvReplayLib riscvCvLib cv_transLib cv_computeLib wordsLib

Definition initial_state_def:
  initial_state pc addr ra a b c mode program =
    let m = (MCSR zero_state) with
              <| misa := rec'misa 0x800000000014112dw; mstatus := rec'mstatus 0x2000w;
                 pmpcfg0 := 0x1b1dw; pmpaddr0 := 0x41fw; pmpaddr1 := 0x81fw;
                 mtvec := 0x3000w; mcounteren := 4w |> in
    let s = write'MCSR m zero_state in
    let s = write'SCSR ((SCSR s) with scounteren := 4w) s in
    let s = write'UCSR ((UCSR s) with fpcsr := rec'FPCSR (w2w (mode:word3) << 5)) s in
    let s = write'GPR (addr,10w) (write'GPR (ra,1w) (write'PC pc s)) in
    let s = write'fpr (a,10w) (write'fpr (b,11w) (write'fpr (c,12w) s)) in
    s with MEM8 := FOLDL (λmem (k,v). (k =+ v) mem) (K 0w) program
End

open riscvReplayLib


val marshalling = REWRITE_CONV [state_encoding]
  THENC SIMP_CONV (srw_ss()) [
    initial_state_def, LET_THM, zero_state_def, MCSR_def, SCSR_def, UCSR_def,
    write'MCSR_def, write'SCSR_def,
    write'UCSR_def, write'fpr_def, write'GPR_def, write'gpr_def, write'PC_def,
    updateTheory.APPLY_UPDATE_THM, listTheory.FOLDL,
    rec'misa_def, rec'mstatus_def, rec'FPCSR_def];
fun new_seed term = encode marshalling term;

(* Compiled Rust instruction sequence: fmadd.d, c.fsd, c.jr. *)
Definition sample_program_def:
  sample_program =
    [(0x1000w,0xc3w); (0x1001w,0x77w); (0x1002w,0xb5w); (0x1003w,0x62w);
     (0x1004w,0x1cw); (0x1005w,0xa1w); (0x1006w,0x82w); (0x1007w,0x80w)] :
    (word64 # word8) list
End

Definition observed_def:
  observed s =
    (PC s, FPRD 15w s, ((4 >< 0) (reg'FPCSR (fcsr s)) : word5),
     (MCSR s).mcause.EC, (MCSR s).mtval,
     s.MEM8 0x1000w, rawReadData 0x2000w s, GPR 5w s, GPR 6w s)
End

val _ = riscvCvLib.cv_auto_trans observed_def;
val eval_observed = eval_cv “cv_observed”;
fun observe state =
  let
    val source = rand (lhs (concl state))
    val equation = Q.INST [`s` |-> ‘^source’] (fetch "-" "cv_observed_thm")
  in
    unmarshal (TRANS equation (compute_with_state “cv_observed” eval_observed state))
  end;

fun verify name state expected =
  let val result = observe state
  in
    if rhs (concl result) ~~ expected then ignore (save_thm (name, result))
    else raise Fail (name ^ " observed unexpected architectural state")
  end;

fun repeat 0 step s = s
  | repeat n step s = repeat (n-1) step (step s);

fun seed program =
  new_seed (rhs (concl (QCONV (REWRITE_CONV [sample_program_def]) program)));

val _ = verify "replay_sample_rne" (repeat 3 advance (seed
  “initial_state 0x1000w 0x2000w 0x1080w 0x3ff0000000000000w
    0x3ff0000000000000w 0x3ca0000000000000w 0w sample_program”))
  “((0x1080w,0x3ff0000000000000w,1w,0w,0w,0xc3w,0x3ff0000000000000w,0w,0w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_sample_rmm" (repeat 3 advance (seed
  “initial_state 0x1000w 0x2000w 0x1080w 0x3ff0000000000000w
    0x3ff0000000000000w 0x3ca0000000000000w 4w sample_program”))
  “((0x1080w,0x3ff0000000000001w,1w,0w,0w,0xc3w,0x3ff0000000000001w,0w,0w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_invalid_fma" (repeat 3 advance (seed
  “initial_state 0x1000w 0x2000w 0x1080w 0w 0x7ff0000000000000w
    0x7ff8000000000001w 0w sample_program”))
  “((0x1080w,0x7ff8000000000000w,16w,0w,0w,0xc3w,0x7ff8000000000000w,0w,0w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_positive_overflow" (repeat 3 advance (seed
  “initial_state 0x1000w 0x2000w 0x1080w 0x7fefffffffffffffw
    0x4000000000000000w 0w 0w sample_program”))
  “((0x1080w,0x7ff0000000000000w,5w,0w,0w,0xc3w,0x7ff0000000000000w,0w,0w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_negative_overflow" (repeat 3 advance (seed
  “initial_state 0x1000w 0x2000w 0x1080w 0xffefffffffffffffw
    0x4000000000000000w 0w 4w sample_program”))
  “((0x1080w,0xfff0000000000000w,5w,0w,0w,0xc3w,0xfff0000000000000w,0w,0w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_fcvt_rmm" (advance (seed
  “initial_state 0x1000w 0x2000w 0x1080w 0x3ff0000010000000w 0w 0w 0w
    [(0x1000w,0xd3w); (0x1001w,0x47w); (0x1002w,0x15w); (0x1003w,0x40w)]”))
  “((0x1004w,0xffffffff3f800001w,1w,0w,0w,0xd3w,0w,0w,0w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_denied_store" (repeat 2 advance (seed
  “initial_state 0x1000w 0x1000w 0x1080w 0x3ff0000000000000w
    0x3ff0000000000000w 0x3ca0000000000000w 0w sample_program”))
  “((0x3000w,0x3ff0000000000000w,1w,7w,0x1000w,0xc3w,0w,0w,0w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_second_parcel_fault" (advance (seed
  “initial_state 0x10few 0x2000w 0x1080w 0w 0w 0w 0w
    [(0x10few,0xc3w); (0x10ffw,0x77w); (0x1100w,0xb5w); (0x1101w,0x62w)]”))
  “((0x3000w,0w,0w,1w,0x1100w,0w,0w,0w,0w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_illegal_csr" (advance (seed
  “initial_state 0x1000w 0x2000w 0x1080w 0w 0w 0w 0w
    [(0x1000w,0xf3w); (0x1001w,0x22w); (0x1002w,0x00w); (0x1003w,0x30w)]”))
  “((0x3000w,0w,0w,2w,0x300022f3w,0xf3w,0w,0w,0w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_two_rdinstret" (repeat 2 advance (seed
  “initial_state 0x1000w 0x2000w 0x1080w 0w 0w 0w 0w
    [(0x1000w,0xf3w); (0x1001w,0x22w); (0x1002w,0x20w); (0x1003w,0xc0w);
     (0x1004w,0x73w); (0x1005w,0x23w); (0x1006w,0x20w); (0x1007w,0xc0w)]”))
  “((0x1008w,0w,0w,0w,0w,0xf3w,0w,0w,1w) : word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_unboxed_single" (repeat 3 advance (seed
  “initial_state 0x1000w 0x2000w 0x1080w 0x0123456787654321w 0xffffffff3f800000w 0w 0w
    [(0x1000w,0x27w); (0x1001w,0x20w); (0x1002w,0xa5w); (0x1003w,0x00w);
     (0x1004w,0xd3w); (0x1005w,0x02w); (0x1006w,0x05w); (0x1007w,0xe0w);
     (0x1008w,0xd3w); (0x1009w,0x07w); (0x100aw,0xb5w); (0x100bw,0x00w)]”))
  “((0x100cw,0xffffffff7fc00000w,0w,0w,0w,0x27w,0x0000000087654321w,0xffffffff87654321w,0w) :
      word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;

val _ = verify "replay_fadd_d_midpoint_rmm" (advance (seed
  “initial_state 0x1000w 0x2000w 0x1080w 0x3ff0000000000000w
    0x3ca0000000000000w 0w 0w
    [(0x1000w,0xd3w); (0x1001w,0x47w); (0x1002w,0xb5w); (0x1003w,0x02w)]”))
  “((0x1004w,0x3ff0000000000001w,1w,0w,0w,0xd3w,0w,0w,0w) :
      word64 # word64 # word5 # 63 word # word64 # word8 # word64 # word64 # word64)”;
