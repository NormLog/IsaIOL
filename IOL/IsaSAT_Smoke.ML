use "generated/io_backend_engine.ML";
use "backends/isasat/IO_IsaSAT_Runtime.ML";
use "backends/isasat/IO_IsaSAT_Standalone.ML";

local
  open IO_Backend_Engine
  val binary = case OS.Process.getEnv "IO_ISASAT" of SOME p => p
    | NONE => raise Fail "Set IO_ISASAT to the prepared IsaSAT executable"
  val count = ref 0
  fun check name expected actual = if expected = actual then count := !count + 1
    else raise Fail ("IsaSAT integration: " ^ name)
  fun fast ps = IO_IsaSAT_Runtime.query binary ps
    handle Fail msg => raise Fail ("check " ^ Int.toString (!count) ^ ": " ^ msg)
  val p = Atom "p"
  val q = Atom "q"
  val r = Atom "r"
  val top = Neg Bottom
  val forms = [Bottom,top,p,Neg p,q,Neg q,Conj(p,q),Disj(p,r)]
  val _ = List.app (fn a => List.app (fn b =>
    check "SAT agrees with verified reference" (runtime_sat [a,b]) (fast [a,b])) forms) forms
  val _ = check "empty CNF" true (fast [])
  val _ = check "empty clause" false (fast [Bottom])
  val _ = check "direct empty clause" (SOME false)
    (IO_IsaSAT_Runtime.solve_cnf binary [[],[1]])
  val _ = check "shared subformula" true (fast [Conj(Disj(p,q),Disj(p,q)),Neg p])
  val _ = check "prefix names" true (fast [Atom "a",Neg(Atom "aa")])
  val _ = check "empty name" true (fast [Atom "",Neg p])
  val _ = check "bounded solver input returns UNKNOWN" NONE
    (IO_IsaSAT_Runtime.solve_cnf binary [[2147483648]])
  val _ = check "fresh query" false
    (IO_IsaSAT_Runtime.decide binary false Simple [] [] (Atom "fresh"))
  val _ = check "UNKNOWN uses verified reference fallback" true
    (IO_IsaSAT_Runtime.query "./backends/isasat/tests/unknown.sh" [p])
  fun rejects thunk = ((thunk (); false) handle Fail _ => true)
  val _ = check "malformed output fails closed" true
    (rejects (fn () => ignore (IO_IsaSAT_Runtime.query "./backends/isasat/tests/malformed.sh" [p])))
  val _ = check "mismatched exit/result fails closed" true
    (rejects (fn () => ignore (IO_IsaSAT_Runtime.query "./backends/isasat/tests/mismatch.sh" [p])))
  val _ = check "zero literals are rejected" true
    (rejects (fn () => ignore (IO_IsaSAT_Runtime.solve_cnf binary [[0]])))
  val modes = [Simple,Basic,Reusable,Basic_Reusable]
  fun payload id = (top,if id="negative" then Neg p else p)
  val ids = ["positive-a","positive-b","negative"]
  val _ = List.app (fn mode => List.app (fn through => (
    check "membership backend refinement"
      (runtime_decide through mode [(p,q),(q,r)] [p] r)
      (IO_IsaSAT_Runtime.decide binary through mode [(p,q),(q,r)] [p] r);
    check "identity-family backend refinement"
      (runtime_id_family payload through mode ids [] [])
      (IO_IsaSAT_Runtime.family binary payload through mode ids [] []);
    check "preferred skeptical backend refinement"
      (runtime_id_preferred_skeptical (runtime_id_favor "positive-a") payload through mode ids [] [] p)
      (IO_IsaSAT_Runtime.skeptical binary (runtime_id_favor "positive-a") payload through mode ids [] [] p);
    check "preferred credulous backend refinement"
      (backend_id_credulous runtime_sat (runtime_id_favor "positive-a") payload through mode ids [] [] p)
      (IO_IsaSAT_Runtime.credulous binary (runtime_id_favor "positive-a") payload through mode ids [] [] p);
    check "constraint-only atoms"
      (runtime_id_preferred_skeptical (runtime_id_favor "positive-a") payload through mode ids [] [Atom "fresh"] p)
      (IO_IsaSAT_Runtime.skeptical binary (runtime_id_favor "positive-a") payload through mode ids [] [Atom "fresh"] p)
  )) [false,true]) modes
  fun benchmark n = let
    val fs = List.tabulate (n,fn i => Atom ("runtime-" ^ Int.toString i))
    val a = Timer.startRealTimer ()
    val expected = runtime_sat fs
    val reference_time = Timer.checkRealTimer a
    val b = Timer.startRealTimer ()
    val actual = fast fs
    val solver_time = Timer.checkRealTimer b
  in check "timed SAT refinement" expected actual;
     TextIO.print ("SAT benchmark atoms=" ^ Int.toString n ^
       " reference=" ^ Time.toString reference_time ^ "s isasat=" ^ Time.toString solver_time ^ "s\n")
  end
  val _ = List.app benchmark [8,12,16]
  val _ = check "500 runtime atoms" true
    (fast (List.tabulate (500,fn i => Atom ("large-" ^ Int.toString i))))
in
  val _ = TextIO.print ("Passed " ^ Int.toString (!count) ^ " IsaSAT integration checks.\n")
end;
