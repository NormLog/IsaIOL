(* POSIX/PolyML invocation-local worker. No change to extracted reasoning code.
   Pipe transport, framing, lifecycle and native driver are not HOL-verified.
   Each session is sequential; use separate sessions for concurrent calls. *)
structure IO_IsaSAT_Worker :>
sig
  type session
  type formula = string IO_Backend_Engine.pformula
  val with_worker : {binary: string, timeout: Time.time} -> (session -> 'a) -> 'a
  val with_query : string -> ((string IO_Backend_Engine.pformula list -> bool) -> 'a) -> 'a
  val pid : session -> Posix.Process.pid
  val solve_cnf : session -> IntInf.int list list -> bool option
  val query : session -> string IO_Backend_Engine.pformula list -> bool
  val decide : string -> bool -> IO_Backend_Engine.io_mode ->
    (string IO_Backend_Engine.pformula * string IO_Backend_Engine.pformula) list ->
    string IO_Backend_Engine.pformula list -> string IO_Backend_Engine.pformula -> bool
  val family : string -> (string -> formula * formula) -> bool -> IO_Backend_Engine.io_mode ->
    string list -> formula list -> formula list -> string list list
  val credulous : string -> (string list -> string list -> bool) -> (string -> formula * formula) ->
    bool -> IO_Backend_Engine.io_mode -> string list -> formula list -> formula list -> formula -> bool
  val skeptical : string -> (string list -> string list -> bool) -> (string -> formula * formula) ->
    bool -> IO_Backend_Engine.io_mode -> string list -> formula list -> formula list -> formula -> bool
end =
struct
  open IO_Backend_Engine
  type formula = string pformula
  datatype session = Session of {pid: Posix.Process.pid, input: Posix.IO.file_desc,
    output: Posix.IO.file_desc, timeout: Time.time, next: IntInf.int ref, closed: bool ref}
  val active = ref ([] : session list)
  fun pid (Session s) = #pid s
  fun closeFD fd = (Posix.IO.close fd handle OS.SysErr _ => ())
  fun forget s = active := List.filter (fn x => pid x <> pid s) (!active)
  fun abort (s as Session {pid, input, output, closed, ...}) =
    if !closed then () else (
      closed := true; forget s; closeFD input; closeFD output;
      ((case Posix.Process.waitpid_nh (Posix.Process.W_CHILD pid, []) of
          SOME _ => ()
        | NONE => (Posix.Process.kill (Posix.Process.K_PROC pid, Posix.Signal.kill);
            ignore (Posix.Process.waitpid (Posix.Process.W_CHILD pid, [])))) handle OS.SysErr _ => ()))
  val _ = OS.Process.atExit (fn () => List.app abort (!active))
  fun fail s message = (abort s; raise Fail ("IsaSAT worker: " ^ message))
  fun deadline t = Time.+ (Time.now (), t)
  fun retryable code = code = SOME Posix.Error.again orelse code = SOME Posix.Error.intr
  fun ready s fd writing limit = let
    val remaining = Time.- (limit, Time.now ())
    val _ = if Time.<= (remaining, Time.zeroTime) then fail s "request timed out" else ()
    val desc = valOf (OS.IO.pollDesc (Posix.FileSys.fdToIOD fd))
    val interest = if writing then OS.IO.pollOut desc else OS.IO.pollIn desc
    val available = OS.IO.poll ([interest], SOME remaining)
      handle OS.SysErr (msg, code) => if retryable code then [] else fail s msg
  in if null available then ready s fd writing limit else () end
  fun send (s as Session {input,closed,...}) limit text = let
    val _ = if !closed then raise Fail "IsaSAT worker: closed session" else ()
    val bytes = Byte.stringToBytes text
    fun loop offset = if offset = Word8Vector.length bytes then () else let
      val _ = ready s input true limit
      val slice = Word8VectorSlice.slice (bytes, offset,
        SOME (Int.min (4096, Word8Vector.length bytes - offset)))
      val n = Posix.IO.writeVec (input, slice)
        handle OS.SysErr (msg,code) => if retryable code then 0 else fail s msg
    in loop (offset + n) end
  in loop 0 end
  fun line (s as Session {output,closed,...}) limit = let
    fun loop acc n = let
      val _ = if !closed then raise Fail "IsaSAT worker: closed session" else ()
      val _ = if n >= 128 then fail s "oversized response" else ()
      val _ = ready s output false limit
      val bytes = SOME (Posix.IO.readVec (output, 1))
        handle OS.SysErr (msg,code) => if retryable code then NONE else fail s msg
    in case bytes of NONE => loop acc n | SOME bytes =>
       if Word8Vector.length bytes = 0 then fail s "unexpected EOF"
       else let val c = Byte.byteToChar (Word8Vector.sub (bytes,0))
       in if c = #"\n" then String.implode (List.rev acc) else loop (c::acc) (n+1) end end
  in loop [] 0 end
  fun finish (s as Session {pid,input,output,closed,...}) = if !closed then () else let
    val limit = deadline (Time.fromSeconds 1)
    val _ = send s limit "QUIT\n"
    val _ = if line s limit = "BYE" then () else fail s "invalid shutdown response"
    fun reap () = case Posix.Process.waitpid_nh (Posix.Process.W_CHILD pid, []) of
        SOME (_, Posix.Process.W_EXITED) => ()
      | SOME _ => fail s "abnormal worker exit"
      | NONE => if Time.>= (Time.now (),limit) then fail s "shutdown timed out"
        else (OS.Process.sleep (Time.fromMilliseconds 5); reap ())
    val _ = reap ()
  in closed := true; forget s; closeFD input; closeFD output end
    handle e => (abort s; raise e)
  fun start {binary,timeout} = let
    val _ = if Time.> (timeout,Time.zeroTime) then () else raise Fail "IsaSAT worker: nonpositive timeout"
    val executable = OS.FileSys.fullPath binary
    (* The worker expects a decimal PID, not SysWord's hexadecimal notation. *)
    val owner = LargeInt.toString (SysWord.toLargeInt (Posix.Process.pidToWord (Posix.ProcEnv.getpid ())))
    val a = Posix.IO.pipe ()
    val b = Posix.IO.pipe () handle e => (closeFD (#infd a); closeFD (#outfd a); raise e)
    val fds = [#infd a,#outfd a,#infd b,#outfd b]
    fun cleanup () = List.app closeFD fds
    val child = (List.app (fn fd => Posix.IO.setfd (fd,Posix.IO.FD.cloexec)) fds;
      Posix.Process.fork ()) handle e => (cleanup (); raise e)
  in case child of
      NONE => ((Posix.IO.dup2 {old = #infd a,new = Posix.FileSys.stdin};
        Posix.IO.dup2 {old = #outfd b,new = Posix.FileSys.stdout}; cleanup ();
        Posix.Process.exec (executable,[executable,"--parent-pid",owner]))
        handle _ => Posix.Process.exit 0w127)
    | SOME childPid => let
        val _ = closeFD (#infd a)
        val _ = closeFD (#outfd b)
        val s = Session {pid=childPid,input = #outfd a,output = #infd b,
          timeout=timeout,next=ref 0,closed=ref false}
        val _ = active := s :: !active
        fun initialize () = (
          Posix.IO.setfl (#outfd a,Posix.IO.O.nonblock);
          Posix.IO.setfl (#infd b,Posix.IO.O.nonblock);
          if line s (deadline timeout) = "IOL-ISASAT 1" then s else fail s "invalid handshake")
      in initialize () handle e => (abort s; raise e) end
  end
  fun with_worker options action = let val s = start options
    val result = action s handle e => (abort s; raise e)
    val _ = finish s
  in result end
  fun solve_cnf (s as Session {next,closed,timeout,...}) clauses = let
    val _ = if !closed then raise Fail "IsaSAT worker: closed session" else ()
    val largest = List.foldl (fn (cl,m) => List.foldl
      (fn (n,k) => IntInf.max (IntInf.abs n,k)) m cl) 0 clauses
    val _ = if List.exists (List.exists (fn n => n = 0)) clauses
      then raise Fail "IsaSAT worker: zero literal in CNF" else ()
  in if null clauses then SOME true else if List.exists null clauses then SOME false
    else if largest > 2147483645 then NONE else let
      val _ = next := !next + 1
      val id = IntInf.toString (!next)
      fun integer n = if n < 0 then "-" ^ IntInf.toString (~n) else IntInf.toString n
      val request = "SOLVE " ^ id ^ " " ^ IntInf.toString largest ^ " " ^ Int.toString (length clauses) ^ "\n" ^
        String.concat (List.map (fn cl => String.concatWith " " (List.map integer cl) ^ " 0\n") clauses)
      val limit = deadline timeout
      val _ = send s limit request
      val response = line s limit
    in if response = "RESULT " ^ id ^ " 10" then SOME true
       else if response = "RESULT " ^ id ^ " 20" then SOME false
       else if response = "RESULT " ^ id ^ " 0" then NONE
       else fail s ("invalid response: " ^ response) end
  end handle e => (abort s; raise e)
  fun query s ps = case solve_cnf s (dimacs_cnf ps) of SOME answer => answer | NONE => runtime_sat ps
  fun with_query binary action = with_worker {binary=binary,timeout=Time.fromSeconds 30}
    (fn s => action (query s))
  fun decide binary through mode norms input formula = with_query binary
    (fn sat => backend_decide sat through mode norms input formula)
  fun family binary payload through mode ids input constraints = with_query binary
    (fn sat => backend_id_family sat payload through mode ids input constraints)
  fun credulous binary preference payload through mode ids input constraints formula = with_query binary
    (fn sat => backend_id_credulous sat preference payload through mode ids input constraints formula)
  fun skeptical binary preference payload through mode ids input constraints formula = with_query binary
    (fn sat => backend_id_skeptical sat preference payload through mode ids input constraints formula)
end;
