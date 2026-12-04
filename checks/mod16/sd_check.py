"""All binary self-dual codes of length n (Harada-Munemasa database, one gzipped JSON-lines file per length): N mod 64."""
import gzip, json, subprocess, sys, time
from collections import Counter
DB = sys.argv[1]  # folder with the files classes-bin-n<length>.jsonl.gz
for n in map(int, sys.argv[2:]):
    rows = [json.loads(l) for l in gzip.open(f'{DB}/classes-bin-n{n}.jsonl.gz', 'rt')]
    inp = ''
    for r in rows:
        G = [sum(b << j for j, b in enumerate(row)) for row in r['rows']]
        inp += f"{n} {len(G)} " + ' '.join(format(g, 'x') for g in G) + '\n'
    t = time.time()
    out = [int(x) for x in subprocess.run(['./ncount'], input=inp, capture_output=True, text=True).stdout.split()]
    v2 = Counter((x & -x).bit_length() - 1 for x in out)
    print(f"n={n}: {len(out)} classes, N mod 16: {dict(Counter(x % 16 for x in out))}, v2(N): {dict(sorted(v2.items()))}, {time.time()-t:.1f}s", flush=True)
