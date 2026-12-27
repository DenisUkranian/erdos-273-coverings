"""Reconcile reported statuses and match masks to the independent density enumeration.
This is an identity and consistency check. It does not prove profile exclusions.
"""
import csv
from collections import Counter
from pathlib import Path
from density import representatives
from smooth import initial

base = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Enable assertions")


def mask(residues):
    live = (1 << 720) - 1
    for m, r in zip(initial, residues, strict=True):
        assert 0 <= r < m
        bits = ((1 << 720) - 1) // ((1 << m) - 1) << r
        assert live & bits
        live &= ~bits
    return live


def read(name):
    with (base / name).open() as f:
        return list(csv.DictReader(f, delimiter='\t'))


def main():
    all_masks = {mask(map(int, t.split()[2:])) for t in representatives()}
    assert len(all_masks) == 13700
    data = read('ledger.tsv')
    ids = [int(d['id']) for d in data]
    assert ids == sorted(set(ids)) and len(ids) == 4299
    assert min(ids) >= 0 and max(ids) < len(all_masks)
    old, first, second, latest, private, pending = (Counter() for _ in range(6))
    vertices = current = 0
    for row in data:
        r = [int(row[str(m)]) for m in initial]
        sides = ''.join(str(1 + x % 2) for x in r)
        assert sides == row['sides'] and row['profile'] == sides[:6]
        assert sides[0] == '1'
        assert not any(sides[i]+sides[j] == '12' for i,j in [(1,3),(5,7),(6,9)])
        all_masks.remove(mask(r))
        profile = row['profile']
        source = row['ledger'].removeprefix('parent/')
        if source == 'private/whole':
            assert row['id'] == '4499' and row['status'] == 'excluded'
            assert row['bound_1e6'] == '160762' and row['vertices'] == '589220'
            private[profile] += 1
            vertices += int(row['vertices'])
            continue
        if source in ('pending', 'parent/inherited through 160993'):
            assert row['vertices'] == row['bound_1e6'] == 'NA'
            if source == 'pending':
                assert row['status'] == 'open'
                pending[profile] += 1
                continue
            old[profile] += 1
        else:
            assert int(row['vertices']) > 0
            vertices += int(row['vertices'])
            if source.startswith('parent/160775/'):
                first[profile] += 1
            elif source in ('parent/trees','parent/conditional/second'):
                second[profile] += 1
            else:
                expected = {'first/trees':160774, 'second':160762, 'pairs/whole':160762,
                            'phase/wins':160775, 'phase/new':160775}
                assert int(row['bound_1e6']) == expected[source]
                current += int(row['vertices'])
                latest[profile] += 1
        assert row['status'] == 'excluded'
    totals = read('profiles.tsv')
    assert totals[-1]['profile'] == 'all'
    assert len(totals) == 20 and len(pending) == 17
    assert {t['profile'] for t in totals[:-1]} == set(old+first+second+latest+private+pending)
    for row in totals:
        p = row['profile']
        a, b, c, d, e, f = [sum(t.values()) if p=='all' else t[p] for t in (old,first,second,latest,private,pending)]
        assert list(map(int,list(row.values())[1:])) == [a+b+c+d+e+f, e+f, e, a+b+c+d+e, f]
    assert [sum(t.values()) for t in (old, first, second, latest, private, pending)] == [760, 33, 72, 93, 1, 3340]
    assert vertices == 1243307+924656+589220 and current == 924656
    print('All 4299 masks matched. 959 reported exclusions, 3340 open rows in 17 profiles.')


if __name__ == '__main__':
    main()
