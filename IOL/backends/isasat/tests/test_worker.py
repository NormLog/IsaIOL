#!/usr/bin/env python3
"""Independent CNF, protocol, lifecycle and extracted-engine worker checks."""
import argparse
import itertools
import os
from pathlib import Path
import random
import subprocess
import tempfile
import time

IOL = Path(__file__).resolve().parents[3]


def cnf_checks(binary, count):
    rng = random.Random(20261126)
    problems = [(1,[[1],[-1]]),(1,[[1]]),(1,[[-1]]),(0,[]),(0,[[]])]
    for _ in range(count):
        n = rng.randint(1,6)
        problems.append((n,[[rng.choice((-1,1))*rng.randint(1,n) for _ in range(rng.randint(0,7))]
                            for _ in range(rng.randint(0,12))]))
    expected = []
    frames = []
    for i,(n,clauses) in enumerate(problems,1):
        truth = any(all(any(v[abs(l)-1] == (l>0) for l in cl) for cl in clauses)
                    for v in itertools.product((False,True),repeat=n))
        expected.append(f'RESULT {i} {10 if truth else 20}')
        frames.append(f'SOLVE {i} {n} {len(clauses)}\n'+''.join(' '.join(map(str,cl))+' 0\n' for cl in clauses))
    result = subprocess.run([str(binary)],input=''.join(frames)+'QUIT\n',text=True,capture_output=True,timeout=60)
    assert result.returncode==0, result.stderr
    assert result.stdout.splitlines()==['IOL-ISASAT 1',*expected,'BYE']
    assert not result.stderr, result.stderr
    for malformed in ('NOPE\n','SOLVE 1 1 1\n2 0\n','SOLVE 1 1 1\n',
                      'SOLVE 1 -1 0\n','SOLVE 999999999999999999999999999999999 1 0\n',
                      'SOLVE 1 1 1\n1 0\nSOLVE 1 1 1\n-1 0\n'):
        r = subprocess.run([str(binary)],input=malformed,text=True,capture_output=True,timeout=5)
        assert r.returncode!=0, malformed
    print(f'Passed {len(problems)} independent finite-valuation CNF comparisons and 6 invalid-protocol checks.')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--worker',type=Path,default=IOL/'.deps/isasat-worker')
    ap.add_argument('--poly',type=Path,required=True)
    ap.add_argument('--count',type=int,default=2000)
    args = ap.parse_args()
    binary = args.worker.resolve()
    cnf_checks(binary,args.count)
    with tempfile.TemporaryDirectory(prefix='iol-worker-tests-') as temp:
        root = Path(temp)
        for kind in ('unknown','handshake','response','wrong-id','eof','timeout','startup-timeout',
                     'exit-after-result','write-timeout'):
            source = '''#!/usr/bin/env python3
import os,sys,time
kind=KIND
if kind=='startup-timeout': time.sleep(60)
print('bad handshake' if kind=='handshake' else 'IOL-ISASAT 1',flush=True)
if kind=='handshake': sys.exit(0)
for line in sys.stdin:
 if line.strip()=='QUIT': print('BYE',flush=True); sys.exit(0)
 if not line.startswith('SOLVE'): continue
 ident=line.split()[1]
 if kind in ('timeout','write-timeout'): time.sleep(60)
 if kind=='eof': sys.exit(2)
 if kind=='response': print('garbage',flush=True)
 elif kind=='wrong-id': print('RESULT 9999 10',flush=True)
 elif kind=='exit-after-result': print('RESULT '+ident+' 10',flush=True); sys.exit(3)
 else: print('RESULT '+ident+' 0',flush=True)
'''.replace('KIND',repr(kind))
            p = root/kind; p.write_text(source); p.chmod(0o755)
        env = dict(os.environ,IO_ISASAT_WORKER=str(binary),IO_WORKER_FIXTURE=temp)
        subprocess.run([str(args.poly),'--script','backends/isasat/tests/worker.ML'],cwd=IOL,env=env,check=True,timeout=60)
        # Kill an owner without giving SML's cleanup handlers a chance to run.
        pidfile = root/'pid'
        script = root/'owner.ML'
        script.write_text('use "generated/io_backend_engine.ML";\nuse "backends/isasat/IO_IsaSAT_Worker.ML";\n'
            'val _ = IO_IsaSAT_Worker.with_worker {binary=valOf(OS.Process.getEnv "IO_ISASAT_WORKER"),timeout=Time.fromSeconds 5} '
            '(fn s => let val f=TextIO.openOut (valOf(OS.Process.getEnv "IO_WORKER_PIDFILE")) '
            'in TextIO.output(f,LargeInt.toString(SysWord.toLargeInt(Posix.Process.pidToWord(IO_IsaSAT_Worker.pid s)))); '
            'TextIO.closeOut f; OS.Process.sleep(Time.fromSeconds 60) end);\n')
        owner = subprocess.Popen([str(args.poly),'--script',str(script)],cwd=IOL,
            env=dict(env,IO_WORKER_PIDFILE=str(pidfile)),stdout=subprocess.DEVNULL,stderr=subprocess.PIPE)
        try:
            limit=time.monotonic()+5
            while not pidfile.exists() and time.monotonic()<limit: time.sleep(.01)
            assert pidfile.exists(), 'Owner did not start worker'
            pid=int(pidfile.read_text())
            owner.kill(); owner.wait(timeout=3)
            limit=time.monotonic()+3
            while time.monotonic()<limit:
                stat=Path(f'/proc/{pid}/stat')
                if not stat.exists() or stat.read_text().rsplit(')',1)[1].split()[0]=='Z': break
                time.sleep(.01)
            else: raise AssertionError('Worker survived abrupt owner death')
            print('Passed abrupt owner-death cleanup check.')
        finally:
            if owner.poll() is None: owner.kill();owner.wait()


if __name__=='__main__': main()
