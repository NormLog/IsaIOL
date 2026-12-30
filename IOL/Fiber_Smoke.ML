(* From IOL: poly --script Fiber_Smoke.ML *)
use "generated/io_backend_engine.ML";
local
  open IO_Backend_Engine
  val positive = (Neg Bottom, Atom "p")
  val negative = (Neg Bottom, Neg (Atom "p"))
  fun payload "contrary" = negative | payload _ = positive
  val names = ["copy","contrary","source"]
  val tiers = [["source"],["contrary"],["copy"]]
  val preference = backend_tier_preference tiers
  fun require b = if b then () else raise Fail "source fiber regression"
  fun namesEqual (a,b) = List.all (fn x => List.exists (fn y => x = y) b) a
                      andalso List.all (fn y => List.exists (fn x => x = y) a) b
  fun check mode through constraints = let
    val selected = backend_selected_ids runtime_sat preference payload through mode names [] constraints
    val full = backend_id_family runtime_sat payload through mode names [] constraints
    fun beaten m = List.exists (fn k => preference k m andalso not (preference m k)) full
    val original = List.filter (not o beaten) full
    val prepared = backend_prepare_alternatives runtime_sat payload through mode [] selected
    fun member xs ys = List.exists (fn zs => namesEqual (xs,zs)) ys
    fun compare p = require (backend_answer runtime_sat true prepared p =
          backend_id_credulous runtime_sat preference payload through mode names [] constraints p
        andalso backend_answer runtime_sat false prepared p =
          backend_id_skeptical runtime_sat preference payload through mode names [] constraints p)
    val _ = require (List.all (fn xs => member xs original) selected
                 andalso List.all (fn ys => member ys selected) original)
    val _ = if null constraints then require (length selected = 1 andalso member ["source","copy"] selected)
            else require (null selected)
  in List.app compare [Atom "p",Neg (Atom "p"),Bottom,Neg Bottom] end
  fun modes m = List.app (fn t => List.app (check m t) [[],[Bottom]]) [false,true]
  val many = ["s1","s2","s3","s4","s5","s6","contrary"]
  fun counted f = let val calls = ref 0
        fun query ps = (calls := !calls + 1; runtime_sat ps)
        val result = f query
    in (result,!calls) end
  val (baseline,oldCalls) = counted (fn q => backend_id_family q payload false Simple many [] [])
  val (grouped,newCalls) = counted (fn q => backend_selected_ids q (backend_tier_preference [])
      payload false Simple many [] [])
  fun equivalent "double" = (Neg Bottom, Neg (Neg (Atom "p")))
    | equivalent "contrary" = negative
    | equivalent _ = positive
  val repeated = ["plain","double","contrary","double"]
  val equivalentGroups = backend_selected_ids runtime_sat (backend_tier_preference [["double"],["contrary"]])
    equivalent false Simple repeated [] []
  fun sameFamily xs ys = List.all (fn x => List.exists (fn y => namesEqual (x,y)) ys) xs
  fun checkAdaptive (ids,expectedDirect) = let
    val (direct, selected) = backend_adaptive_selected_ids runtime_sat preference equivalent false Simple ids [] []
    val forced = if direct then backend_direct_selected_ids else backend_selected_ids
  in require (direct = expectedDirect andalso selected = forced runtime_sat preference equivalent false Simple ids [] []) end
in
  val _ = List.app checkAdaptive [([],true),(["plain"],true),(["plain","double","contrary"],true),
    (["plain","contrary","copy"],false),(repeated,false)]
  val _ = require (length equivalentGroups = 1 andalso namesEqual (hd equivalentGroups,["plain","double"]))
  val _ = List.app modes [Simple,Basic,Reusable,Basic_Reusable]
  val _ = require (sameFamily baseline grouped andalso sameFamily grouped baseline andalso newCalls < oldCalls)
  val _ = print ("Seven IDs, two payloads: " ^ Int.toString oldCalls ^ " vs " ^
                 Int.toString newCalls ^ " SAT calls to select the same families.\n")
  val _ = print "Full fibers, preferred IDs and prepared membership agree across 16 configurations.\n"
end;
