(* Host binding for ordinary Poly/ML, outside the HOL proof boundary. *)
structure IO_IsaSAT_Host =
struct
  fun protect run cleanup =
    let val result = run () handle e => (cleanup (); raise e)
    in cleanup (); result end
  fun quote s = "'" ^ String.translate (fn #"'" => "'\\''" | c => String.str c) s ^ "'"
  fun run command = let
    val output = OS.FileSys.tmpName ()
    fun cleanup () = (OS.FileSys.remove output handle OS.SysErr _ => ())
    fun execute () = let
      val status = OS.Process.system (command ^ " > " ^ quote output ^ " 2>&1")
      val stream = TextIO.openIn output
      val text = protect (fn () => TextIO.inputAll stream) (fn () => TextIO.closeIn stream)
      val rc = case Posix.Process.fromStatus status of
          Posix.Process.W_EXITED => 0
        | Posix.Process.W_EXITSTATUS w => Word8.toInt w
        | _ => 127
    in (text,rc) end
  in protect execute cleanup end
end;
structure IO_IsaSAT_Runtime = IO_IsaSAT_Transport (IO_IsaSAT_Host);
