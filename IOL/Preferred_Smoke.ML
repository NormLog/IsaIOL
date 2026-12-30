(* From IOL: poly --script Preferred_Smoke.ML *)
use "generated/io_preferred_engine.ML";

local
  open IO_Preferred_Engine
  fun check name expected actual =
    if actual = expected then 1
    else raise Fail ("Preferred-output regression failed: " ^ name)
  fun sum xs = List.foldl (op +) 0 xs
  val p = Atom false
  val top = Neg Bottom
  val pos = (top, p)
  val neg = (top, Neg p)
  val norms = [pos, neg]
  val modes = [Simple, Basic, Reusable, Basic_Reusable]
  val flags = [false, true]
  val ties = fn _ => fn _ => true
  fun verify mode through = sum [
    check "favor positive norm, skeptical" true
      (preferred_skeptical_bool (favor_bool pos) through mode norms [] [] p),
    check "favor positive norm excludes negative" false
      (preferred_credulous_bool (favor_bool pos) through mode norms [] [] (Neg p)),
    check "favor negative norm, skeptical" true
      (preferred_skeptical_bool (favor_bool neg) through mode norms [] [] (Neg p)),
    check "tied skeptical query agrees with ordinary output"
      (mus_skeptical_bool through mode norms [] [] p)
      (preferred_skeptical_bool ties through mode norms [] [] p),
    check "tied credulous query agrees with ordinary output"
      (mus_credulous_bool through mode norms [] [] p)
      (preferred_credulous_bool ties through mode norms [] [] p),
    check "incomparable candidates retain both" false
      (preferred_skeptical_bool (fn _ => fn _ => false) through mode norms [] [] p),
    check "empty preferred family is not credulous" false
      (preferred_credulous_bool (favor_bool pos) through mode norms [] [Bottom] p),
    check "empty preferred family is vacuously skeptical" true
      (preferred_skeptical_bool (favor_bool pos) through mode norms [] [Bottom] p),
    check "constraint removes the favored branch" true
      (preferred_skeptical_bool (favor_bool pos) through mode norms [] [Neg p] (Neg p)),
    check "equivalent norm representation respects preference" true
      (preferred_skeptical_bool (favor_bool pos) through mode
        [(top, Conj (p, p)), neg, pos] [] [] p)]
  val count = sum (List.map (fn mode => sum (List.map (verify mode) flags)) modes)
in
  val _ = TextIO.print ("Passed " ^ Int.toString count ^ " preferred-output checks.\n")
end;
