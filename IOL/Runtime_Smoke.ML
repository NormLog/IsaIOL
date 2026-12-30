(* From IOL: isabelle ML_process -l Pure -f Runtime_Smoke.ML *)
use "generated/io_runtime_engine.ML";

local
  open IO_Runtime_Engine
  val count = Unsynchronized.ref 0
  fun check name expected actual =
    if actual = expected then count := !count + 1
    else raise Fail ("Runtime-vocabulary regression failed: " ^ name)
  val p = Atom "rain"
  val q = Atom "wet"
  val r = Atom "cold"
  val fresh = Atom "query-only"
  val top = Neg Bottom
  val pos = (top, p)
  val neg = (top, Neg p)
  val modes = [Simple, Basic, Reusable, Basic_Reusable]
  val flags = [false, true]
  val ties = fn _ => fn _ => true
  val names = ["rain", "wet", "cold"]
  fun assignments [] = [[]]
    | assignments (n :: ns) = List.concat (List.map
        (fn xs => [(n, false) :: xs, (n, true) :: xs]) (assignments ns))
  fun value env n = case List.find (fn (m, _) => m = n) env of
      SOME (_, b) => b | NONE => false
  fun evaluate env (Atom n) = value env n
    | evaluate _ Bottom = false
    | evaluate env (Neg a) = not (evaluate env a)
    | evaluate env (Conj (a, b)) = evaluate env a andalso evaluate env b
    | evaluate env (Disj (a, b)) = evaluate env a orelse evaluate env b
  fun reference fs = List.exists (fn env => List.all (evaluate env) fs) (assignments names)
  val forms = [Bottom, top, p, Neg p, q, Neg q, r, Neg r,
    Conj (p, q), Disj (p, q), Disj (Neg p, r), Conj (q, Neg r)]
  val _ = List.app (fn a => List.app (fn b => List.app (fn c =>
    check "independent three-atom SAT comparison" (reference [a,b,c])
      (runtime_sat [a,b,c])) forms) forms) forms

  val _ = check "empty string is an atom name" true
    (runtime_sat [Atom "", Neg (Atom "r")])
  val _ = check "prefix names are distinct" true
    (runtime_sat [Atom "rain", Neg (Atom "rainfall")])
  val _ = check "same string name denotes the same variable" false
    (runtime_sat [Atom "rain", Neg (Atom "rain")])

  (* The vocabulary is constructed by the caller, rather than fixed in Isabelle. *)
  val _ = List.app (fn k => let
      val fs = List.tabulate (k, fn i => Atom ("fresh-" ^ Int.toString i))
    in
      check "runtime-sized satisfiable vocabulary" true (runtime_sat fs);
      check "runtime-sized contradictory vocabulary" false (runtime_sat (Bottom :: fs));
      check "duplicate atom occurrences" true (runtime_sat (fs @ fs))
    end) (List.tabulate (9, fn k => k))
  val _ = check "unseen query is not entailed" false
    (runtime_decide false Simple [] [] fresh)
  val _ = check "three-name reusable chain" true
    (runtime_decide false Reusable [(p,q), (q,r)] [p] r)
  val _ = check "simple does not reuse the chain" false
    (runtime_decide false Simple [(p,q), (q,r)] [p] r)
  val _ = check "three-name basic reasoning by cases" true
    (runtime_decide false Basic [(p,r), (Neg p,r)] [] r)
  val _ = check "three-name basic reusable chain" true
    (runtime_decide false Basic_Reusable [(p,q), (q,r)] [p] r)

  fun payload id = if id = "negative" then neg else pos
  val ids = ["positive-a", "positive-b", "negative"]
  fun verify mode through = (
    check "fresh constraint remains satisfiable" 1
      (length (runtime_family through mode [pos] [] [fresh]));
    check "new-name constraint removes the negative branch" true
      (runtime_skeptical through mode [pos,neg] [] [p] p);
    check "credulous positive alternative" true
      (runtime_credulous through mode [pos,neg] [] [] p);
    check "ordinary skeptical alternatives" false
      (runtime_skeptical through mode [pos,neg] [] [] p);
    check "constraint-only contradiction empties the family" []
      (runtime_family through mode [pos,neg] [] [fresh, Neg fresh]);
    check "empty family existential query" false
      (runtime_credulous through mode [pos,neg] [] [Bottom] fresh);
    check "empty family universal query" true
      (runtime_skeptical through mode [pos,neg] [] [Bottom] fresh);
    check "native string preference" true
      (runtime_preferred_skeptical (runtime_favor pos) through mode [pos,neg] [] [] p);
    check "tied preference agrees with ordinary output"
      (runtime_skeptical through mode [pos,neg] [] [] fresh)
      (runtime_preferred_skeptical ties through mode [pos,neg] [] [] fresh);
    check "identity family retains duplicate payload IDs" true
      (List.exists (fn xs =>
        List.exists (fn id => id = "positive-a") xs andalso
        List.exists (fn id => id = "positive-b") xs andalso
        not (List.exists (fn id => id = "negative") xs))
        (runtime_id_family payload through mode ids [] []));
    check "native string source priority" true
      (runtime_id_preferred_skeptical (runtime_id_favor "positive-a")
        payload through mode ids [] [] p);
    check "reversed source priority" true
      (runtime_id_preferred_skeptical (runtime_id_favor "negative")
        payload through mode ids [] [] (Neg p));
    check "identity query accounts for fresh names" false
      (runtime_id_preferred_credulous (runtime_id_favor "positive-a")
        payload through mode ids [] [] fresh))
  val _ = List.app (fn mode => List.app (verify mode) flags) modes
in
  val _ = TextIO.print ("Passed " ^ Int.toString (!count) ^ " runtime-vocabulary checks.\n")
end;
