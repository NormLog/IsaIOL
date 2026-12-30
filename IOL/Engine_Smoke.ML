(* From IOL: poly --script Engine_Smoke.ML *)
use "generated/io_engine.ML";

local
  open IO_Engine
  fun check name expected actual =
    if actual = expected then ()
    else raise Fail ("I/O engine regression failed: " ^ name)
  val p = Atom false
  val q = Atom true
  val chain = [(p, q), (q, Bottom)]
  val cases = [(p, q), (Neg p, q)]
  val modes = [Simple, Basic, Reusable, Basic_Reusable]
  fun decide through mode norms input query =
    exec_decide_bool through mode norms input query
in
  val _ = check "simple detachment" true (decide false Simple chain [p] q)
  val _ = check "simple does not reuse" false (decide false Simple chain [p] Bottom)
  val _ = check "reusable detachment" true (decide false Reusable chain [p] Bottom)
  val _ = check "simple does not reason by cases" false (decide false Simple cases [] q)
  val _ = check "basic reasoning by cases" true (decide false Basic cases [] q)
  val _ = check "basic reusable detachment" true (decide false Basic_Reusable chain [p] Bottom)
  val _ = check "reusable requires a seed" false (decide false Reusable [(p, p)] [] p)
  val _ = check "equivalent and duplicate norms" true
    (decide false Reusable
      [(Neg Bottom, p), (Conj (Neg Bottom, Neg Bottom), Conj (p, p)),
       (Neg Bottom, p), (p, q)] [] q)
  val _ = List.app (fn mode => (
    check "empty norms give no atom" false (decide false mode [] [] p);
    check "empty norms give tautology" true (decide false mode [] [] (Neg Bottom));
    check "input is not automatically output" false (decide false mode [] [p] p);
    check "throughput preserves input" true (decide true mode [] [p] p);
    check "inconsistent input without norms" false (decide false mode [] [Bottom] Bottom);
    check "inconsistent throughput" true (decide true mode [] [Bottom] Bottom))) modes
  val constrained_norms =
    [(Neg Bottom, Conj (Neg p, Neg q)),
     (Neg Bottom, Neg p),
     (Neg Bottom, Conj (p, Neg q))]
  val _ = check "corrected skeptical counterexample" true
    (exec_skeptical_bool false Simple constrained_norms [] [] (Neg q))
  val _ = check "corrected credulous branch" true
    (exec_credulous_bool false Simple constrained_norms [] [] (Conj (Neg p, Neg q)))
  val _ = check "branch is not skeptical" false
    (exec_skeptical_bool false Simple constrained_norms [] [] (Conj (Neg p, Neg q)))
  val _ = List.app (fn mode => (
    check "skeptical query in each mode" true
      (exec_skeptical_bool false mode constrained_norms [] [] (Neg q));
    check "skeptical query with throughput" true
      (exec_skeptical_bool true mode constrained_norms [] [] (Neg q));
    check "empty family is not credulous" false
      (exec_credulous_bool false mode constrained_norms [] [Bottom] p);
    check "empty family is vacuously skeptical" true
      (exec_skeptical_bool false mode constrained_norms [] [Bottom] p))) modes
  val _ = check "constrained equivalent norm representatives" true
    (exec_skeptical_bool false Simple
      ((Neg Bottom, Conj (Neg p, Neg p)) :: constrained_norms) [] [] (Neg q))
  val _ = TextIO.print "Passed 52 generated-engine checks.\n"
end;
