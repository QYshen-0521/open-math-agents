"""Compare canonical graph sets from the degree generator and nauty, byte for byte."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
NAUTY = HERE / "nauty2_9_3"


def canonical_stream(command, file, directory):
    env = {**os.environ, "LC_ALL": "C"}
    p = subprocess.Popen(command, stdout=subprocess.PIPE,stderr=subprocess.DEVNULL)
    c = subprocess.Popen([NAUTY/"labelg","-q"], stdin=p.stdout, stdout=subprocess.PIPE)
    p.stdout.close()
    with file.open("wb") as out:
        s = subprocess.run(["sort","-u","-T",str(directory)], stdin=c.stdout, stdout=out, env=env)
    c.stdout.close()
    if p.wait() or c.wait() or s.returncode:
        raise RuntimeError(f"Failed to canonicalize graph stream {command}")


def check(job):
    n,m = job
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        canonical_stream([HERE/"degree_graphs",str(n),str(m)],d/"ours",d)
        canonical_stream([NAUTY/"geng","-q","-c","-d3",str(n),str(m)],d/"theirs",d)
        count, digest = 0, sha256()
        with (d/"ours").open("rb") as a,(d/"theirs").open("rb") as b:
            while True:
                x,y = a.read(1<<20),b.read(1<<20)
                if x != y:
                    raise ValueError(f"Different graph sets at n={n}, m={m}")
                if not x: break
                count += x.count(b"\n")
                digest.update(x)
        return n,m,count,digest.hexdigest()


if __name__ == "__main__":
    jobs = [(n,m) for m in range(6,21) for n in range(4,2*m//3+1) if m<=n*(n-1)//2]
    print("vertices,edges,count,sha256",flush=True)
    with ThreadPoolExecutor(4) as pool:
        for result in pool.map(check,jobs):
            print(*result,sep=",",flush=True)
