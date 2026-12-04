"""Enumerate all applicable simple graphs with nauty geng; run under Linux or WSL."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent


def process(job):
    n, lower, upper, directory = job
    dest = directory / f"n{n}.tsv"
    log = directory / f"n{n}.geng.log"
    with log.open("w") as trace, dest.with_suffix(".pending").open("w") as output:
        with subprocess.Popen([HERE / "nauty2_9_3/geng", "-c", "-d3", str(n), f"{lower}:{upper}"],
                              stdout=subprocess.PIPE, stderr=trace) as source:
            try:
                subprocess.run([HERE / "enumerate"], stdin=source.stdout, stdout=output, check=True)
            finally:
                source.stdout.close()
            if source.wait() != 0:
                raise RuntimeError(f"geng failed at {n}")
    rows = dest.with_suffix(".pending").read_text().splitlines()
    seen = sum(int(row.split()[1]) for row in rows)
    count = re.search(r">Z\s+(\d+) graphs generated", log.read_text())
    if not count or int(count[1]) != seen:
        raise RuntimeError(f"Enumeration count mismatch at {n}: {log.read_text()[-160:]} vs {seen}")
    dest.with_suffix(".pending").replace(dest)
    return n, seen


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lower", type=int)
    parser.add_argument("upper", type=int)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    directory = HERE / f"exact-{args.lower}-{args.upper}"
    directory.mkdir(exist_ok=True)
    jobs = []
    for n in range(4, 2 * args.upper // 3 + 1):
        lower = max(args.lower, (3*n+1)//2)
        upper = min(args.upper, n*(n-1)//2)
        if lower <= upper:
            jobs.append((n,lower,upper,directory))
    with ThreadPoolExecutor(args.jobs) as executor:
        for n, seen in executor.map(process,jobs):
            print(f"{n} vertices: {seen} graphs", flush=True)
