(* Load generated/io_backend_engine.ML first. This transport is ordinary SML,
   outside the HOL proof boundary; it never turns an error/UNKNOWN into UNSAT. *)
functor IO_IsaSAT_Transport (Process: sig
  val run: string -> string * int
  val protect: (unit -> 'a) -> (unit -> unit) -> 'a
end) =
struct
  open IO_Backend_Engine
  fun quote s = "'" ^ String.translate (fn #"'" => "'\\''" | c => String.str c) s ^ "'"
  fun remove path = (OS.FileSys.remove path handle OS.SysErr _ => ())
  fun write path s = let val out = TextIO.openOut path
    in Process.protect (fn () => TextIO.output (out,s)) (fn () => TextIO.closeOut out) end
  fun solve_cnf binary clauses = let
      val largest = List.foldl (fn (cl,m) => List.foldl
        (fn (n,k) => IntInf.max (IntInf.abs n,k)) m cl) 0 clauses
      val _ = if List.exists (List.exists (fn n => n = 0)) clauses
        then raise Fail "zero literal in CNF" else ()
    in if null clauses then SOME true
       else if List.exists null clauses then SOME false
       else if largest > 2147483647 then NONE else let
      val input = OS.FileSys.tmpName ()
      fun cleanup () = remove input
      fun integer n = if n < 0 then "-" ^ IntInf.toString (~n) else IntInf.toString n
      val body = "p cnf " ^ IntInf.toString largest ^ " " ^ Int.toString (length clauses) ^ "\n" ^
        String.concat (List.map (fn cl => String.concatWith " " (List.map integer cl) ^ " 0\n") clauses)
      fun run () = let
        val _ = write input body
        val (text,status) = Process.run (quote binary ^ " " ^ quote input ^ " 2>&1")
        val answer = List.mapPartial (fn line => case String.tokens Char.isSpace line of
              ["s","SATISFIABLE"] => SOME (SOME true)
            | ["s","UNSATISFIABLE"] => SOME (SOME false)
            | ["s","UNKNOWN"] => SOME NONE
            | _ => NONE) (String.fields (fn c => c = #"\n") text)
      in case (status,answer) of
          (10,[SOME true]) => SOME true
        | (20,[SOME false]) => SOME false
        | (0,[NONE]) => NONE
        | _ => raise Fail ("IsaSAT failed or returned an inconsistent status/result; exit=" ^
            Int.toString status ^ "; output=" ^ String.substring(text,0,Int.min(size text,1200)))
      end
    in Process.protect run cleanup end end
  fun query binary ps = case solve_cnf binary (dimacs_cnf ps) of
      SOME answer => answer | NONE => runtime_sat ps
  fun decide binary = backend_decide (query binary)
  fun family binary = backend_id_family (query binary)
  fun credulous binary = backend_id_credulous (query binary)
  fun skeptical binary = backend_id_skeptical (query binary)
end;
