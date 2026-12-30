(* From IOL: poly --script MUS_Smoke.ML *)
use "generated/io_mus_engine.ML";

local
  open IO_MUS_Engine
  fun check name expected actual =
    if actual = expected then 1
    else raise Fail ("MUS refinement regression failed: " ^ name)
  fun sum xs = List.foldl (op +) 0 xs
  val p = Atom false
  val q = Atom true
  val top = Neg Bottom
  val modes = [Simple, Basic, Reusable, Basic_Reusable]
  val flags = [false, true]
  val queries = [p, q, Neg p, Neg q, Bottom, top, Disj (p, q), Conj (p, q)]
  val systems =
    [([], []), ([], [Bottom]),
     ([(p, q), (Neg p, q)], []),
     ([(p, q), (p, Neg q)], [p]),
     ([(top, p), (top, q)], []),
     ([(p, q), (Neg p, Neg q)], [Neg p]),
     ([(p, q), (q, Bottom)], [p]),
     ([(p, q), (p, q), (Conj (p, p), Neg q)], [p]),
     ([(p, q), (q, Neg q)], [p, Disj (p, q)]),
     ([(p, q), (Neg p, Neg q)], [p, Neg p])]
  fun differential (norms, input) = sum (List.map (fn mode =>
    sum (List.map (fn through => sum (List.map (fn query =>
      check "membership agrees with exhaustive engine"
        (exec_decide_bool through mode norms input query)
        (mus_decide_bool through mode norms input query)) queries)) flags)) modes)
  val constrained =
    [(top, Conj (Neg p, Neg q)), (top, Neg p), (top, Conj (p, Neg q))]
  fun constrained_diff constraints = sum (List.map (fn mode =>
    sum (List.map (fn through => sum (List.map (fn query =>
      check "credulous backend replacement"
        (exec_credulous_bool through mode constrained [] constraints query)
        (mus_credulous_bool through mode constrained [] constraints query)
      + check "skeptical backend replacement"
        (exec_skeptical_bool through mode constrained [] constraints query)
        (mus_skeptical_bool through mode constrained [] constraints query)) queries)) flags)) modes)
  val count = sum (List.map differential systems)
    + sum (List.map constrained_diff [[], [p], [Bottom]])
    + check "shared bodies preserve both norm labels" 2
        (List.length (muses_bool [InputClause p, NormClause (p, q), NormClause (p, Neg q)]))
    + check "overlapping input and body clauses preserve provenance" 2
        (List.length (muses_bool [InputClause (Neg p), NormClause (p, q), NormClause (Neg p, Neg q)]))
    + check "input-only MUS is enumerated" 1
        (List.length (muses_bool [InputClause p, InputClause (Neg p)]))
    + check "inconsistent input with no norms does not yield false" false
        (mus_decide_bool false Basic [] [Bottom] Bottom)
    + check "MUS basis omits redundant weak supersets" 2
        (List.length (mus_B2_bool [(top, p), (top, q)] []))
in
  val _ = TextIO.print ("Passed " ^ Int.toString count ^ " MUS refinement checks.\n")
end;
