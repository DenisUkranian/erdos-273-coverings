"""Generate representatives, run both exact searches and check every root."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import os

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


def search(work, depth, limit, ids):
    exe = work / f'search{depth}'
    flags = ['-O3', '-std=c++17', f'-DGM={limit}']
    if os.environ.get('SAN') == '1':
        flags += ['-fsanitize=undefined', '-fno-sanitize-recover=all']
    source = Path(__file__).resolve().with_name(f'Grid{depth}.cpp')
    run(['g++', *flags, str(source), '-o', str(exe)], check=True)
    r = run([str(exe), '80000', str(depth), '96000'], cwd=work, text=True,
            input=''.join(f'{i}\n' for i in ids), stdout=-1, check=True)
    todo = []
    count = 0
    for expected, line in zip(ids, r.stdout.splitlines(), strict=True):
        i, ok, nodes, edges = map(int, line.split())
        assert i == expected and ok in (0, 1) and nodes == edges + 1 > 0
        if ok:
            assert nodes <= 80000
            count += nodes
        else:
            todo.append(i)
    print(f'Depth {depth}: {len(ids) - len(todo)} roots certified, {count} vertices')
    return todo


def main():
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        rows = list(representatives())
        assert len(rows) == 13700
        (work / 'K').mkdir()
        (work / 'K' / 'inst').write_text('\n'.join(rows) + '\n')
        todo = search(work, 26, 1260, list(range(len(rows))))
        if todo:
            todo = search(work, 44, 2520, todo)
        assert not todo, todo
        print('Verified U7 >= 12/125.')


if __name__ == '__main__':
    main()
