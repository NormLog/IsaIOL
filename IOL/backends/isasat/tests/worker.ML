use "generated/io_backend_engine.ML";
use "backends/isasat/IO_IsaSAT_Worker.ML";
local
  open IO_Backend_Engine
  structure W = IO_IsaSAT_Worker
  val binary = valOf (OS.Process.getEnv "IO_ISASAT_WORKER")
  val fixture = valOf (OS.Process.getEnv "IO_WORKER_FIXTURE")
  val count = ref 0
  fun check name condition = if condition then count := !count + 1 else raise Fail name
  fun rejects action = (action (); false) handle Fail _ => true | OS.SysErr _ => true
  fun reaped pid = ((ignore (Posix.Process.waitpid_nh (Posix.Process.W_CHILD pid, [])); false)
    handle OS.SysErr (_, SOME e) => e = Posix.Error.child | _ => false)
  val p = Atom "p" and q = Atom "q" and r = Atom "r"
  val forms = [Bottom,Neg Bottom,p,Neg p,q,Neg q,Conj(p,q),Disj(p,r)]
  val last = ref NONE
  val old = ref NONE
  val _ = W.with_worker {binary=binary,timeout=Time.fromSeconds 5} (fn s => let
    val _ = last := SOME (W.pid s)
    val _ = old := SOME s
    val _ = List.app (fn a => List.app (fn b => check "independent SAT queries"
      (runtime_sat [a,b] = W.query s [a,b])) forms) forms
    val _ = check "empty CNF" (W.solve_cnf s [] = SOME true)
    val _ = check "empty clause" (W.solve_cnf s [[],[1]] = SOME false)
    val _ = check "range gives UNKNOWN" (W.solve_cnf s [[2147483646]] = NONE)
    val _ = check "still works after UNKNOWN" (W.query s [p])
    val _ = W.with_worker {binary=binary,timeout=Time.fromSeconds 5} (fn t => (
      check "distinct simultaneous instances" (W.pid s <> W.pid t);
      check "nested UNSAT" (not (W.query t [p,Neg p]));
      check "outer state unchanged" (W.query s [Neg p])))
    val modes = [Simple,Basic,Reusable,Basic_Reusable]
    val top = Neg Bottom
    fun payload id = (top,if id="negative" then Neg p else p)
    val ids = ["positive-a","positive-b","negative"]
    val _ = List.app (fn mode => List.app (fn through => (
      check "membership refinement" (runtime_decide through mode [(p,q),(q,r)] [p] r =
        backend_decide (W.query s) through mode [(p,q),(q,r)] [p] r);
      check "identified family" (runtime_id_family payload through mode ids [] [] =
        backend_id_family (W.query s) payload through mode ids [] []);
      check "preferred skeptical" (
        runtime_id_preferred_skeptical (runtime_id_favor "positive-a") payload through mode ids [] [] p =
        backend_id_skeptical (W.query s) (runtime_id_favor "positive-a") payload through mode ids [] [] p);
      check "preferred credulous" (
        backend_id_credulous runtime_sat (runtime_id_favor "positive-a") payload through mode ids [] [] p =
        backend_id_credulous (W.query s) (runtime_id_favor "positive-a") payload through mode ids [] [] p)
    )) [false,true]) modes
  in () end)
  val _ = check "normal return reaps worker" (reaped (valOf (!last)))
  val _ = check "session cannot escape its scope" (rejects (fn () => ignore (W.query (valOf (!old)) [p])))
  val _ = check "callback exception preserved" (
    (W.with_worker {binary=binary,timeout=Time.fromSeconds 5} (fn s =>
      (last := SOME (W.pid s); raise Domain)); false) handle Domain => true)
  val _ = check "exception reaps worker" (reaped (valOf (!last)))
  val _ = W.with_worker {binary=binary,timeout=Time.fromSeconds 5} (fn s => (
    Posix.Process.kill (Posix.Process.K_PROC (W.pid s),Posix.Signal.kill);
    OS.Process.sleep (Time.fromMilliseconds 30);
    check "dead worker fails closed" (rejects (fn () => ignore (W.query s [p])))))
  val _ = W.with_worker {binary=binary,timeout=Time.fromSeconds 5} (fn s =>
    check "zero literal rejected" (rejects (fn () => ignore (W.solve_cnf s [[0]]))))
  val _ = W.with_worker {binary=fixture ^ "/unknown",timeout=Time.fromSeconds 1} (fn s => (
    check "UNKNOWN result" (W.solve_cnf s [[1]] = NONE);
    check "UNKNOWN falls back to reference" (W.query s [p])))
  val _ = List.app (fn name => check ("reject faulty worker " ^ name)
    (rejects (fn () => W.with_worker {binary=fixture ^ "/" ^ name,timeout=Time.fromMilliseconds 100}
      (fn s => (last := SOME (W.pid s); ignore (W.query s [p]))))))
    ["handshake","response","wrong-id","eof","timeout","startup-timeout","exit-after-result"]
  val _ = check "blocked writer times out" (rejects (fn () =>
    W.with_worker {binary=fixture ^ "/write-timeout",timeout=Time.fromMilliseconds 100}
      (fn s => ignore (W.solve_cnf s (List.tabulate(20000,fn _ => [1]))))))
in
  val _ = print ("Passed " ^ Int.toString (!count) ^ " persistent worker SML checks.\n")
end;
