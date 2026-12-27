"""Generate representatives, run the exact searches and check every root."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import os
import sys

from smooth import initial, sides


def representatives():
    seen = set()
    for tail in product((0, 1), repeat=9):
        parity = dict(zip(initial, (0,) + tail, strict=True))
        if any(parity[m] < parity[2 * m] for m in (6, 18, 30)):
            continue
        even, odd = [sides(tuple(m for m in initial if parity[m] == i)) for i in (0, 1)]
        for x, left in even:
            for y, right in odd:
                if (x, y) in seen:
                    continue
                seen.add((x, y))
                seq = [iter(left), iter(right)]
                residues = [2 * next(seq[i]) + i for i in parity.values()]
                yield '0 ' + ''.join(str(i + 1) for i in parity.values()) + ' ' + ' '.join(map(str, residues))


def search(work, depth, limit, ids, bound=97000, cap=80000):
    exe = work / f'search{depth}'
    flags = ['-O3', '-std=c++17', f'-DGM={limit}']
    if os.environ.get('SAN') == '1':
        flags += ['-fsanitize=undefined', '-fno-sanitize-recover=all']
    source = Path(__file__).resolve().with_name(f'Grid{depth}.cpp')
    run(['g++', *flags, str(source), '-o', str(exe)], check=True)
    r = run([str(exe), str(cap), str(depth), str(bound)], cwd=work, text=True,
            input=''.join(f'{i}\n' for i in ids), stdout=-1, check=True)
    todo = []
    count = 0
    for expected, line in zip(ids, r.stdout.splitlines(), strict=True):
        i, ok, nodes, edges = map(int, line.split())
        assert i == expected and ok in (0, 1) and nodes == edges + 1 > 0
        if ok:
            assert nodes <= cap
            count += nodes
        else:
            todo.append(i)
    print(f'Depth {depth}, bound {bound}/1000000, {len(ids)-len(todo)} roots certified, {count} vertices', flush=True)
    return todo


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if sys.argv[1:] not in ([], ['--quick']):
        raise SystemExit("usage: python3 density.py [--quick]")
    quick = bool(sys.argv[1:])
    bound = 96000 if quick else 97000
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        rows = list(representatives())
        assert len(rows) == 13700
        (work / 'K').mkdir()
        (work / 'K' / 'inst').write_text('\n'.join(rows) + '\n')
        todo = search(work, 26, 1260, list(range(len(rows))), bound)
        if todo:
            todo = search(work, 44, 2520, todo, bound)
        if quick:
            assert not todo, todo
            print('Verified U7 >= 12/125.')
            return
        assert todo == [5512]
        print('Retesting one normalized root at the weaker threshold', rows[5512], flush=True)
        todo = search(work, 44, 2520, todo, 96200, 1800000)
        assert not todo, todo
        print('Verified U7 >= 481/5000.')


if __name__ == '__main__':
    main()
