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
    old, first, second, latest, private, fresh, pending = (Counter() for _ in range(7))
    vertices = current = 0
    costs = {'tree762':160762, 'tree693':160693, 'tree418':160418, 'tree332':160332,
             'additional.results':160332, 'required/wins':160747,
             'ordinary332':160332, 'roots.results':160332, 'proof240.results':160240,
             'three/wins':160740, 'million/wins':160740,
             'records/trees':159968, 'records/extra835':159835, 'records/bonus':159755,
             'records/nine835.r':159835,'records/strong922.r':159922}
    costs.update({'records/plain':159755, 'records/nine.r':159755,
             'records/nine698.r':159698, 'records/plus668.r':159668})
    batch = {'records/joint27even.r':159656, 'records/joint27odd.r':159656}
    batch.update({'records/joint28even.r':159573, 'records/joint28odd.r':159573,
                  'records/trialeven0.r':159573, 'Arc107/win':160726})
    costs.update(batch)
    batch = {'records/J29_02.r': 159410, 'records/J30_00.r': 159363, 'records/W31_04.r': 159324, 'records/J31_00.r': 159324, 'records/Q29.r': 159370, 'records/J29_01.r': 159526, 'records/J29_00.r': 159526, 'records/add30.r': 159324, 'records/J30_01.r': 159363, 'records/J32_00.r': 159210, 'records/J31_01.r': 159235, 'Turn107/win': 160706, 'Cells107/win': 160694, 'records/J34_gain4031.r': 159127, 'records/J34_joint34late.r': 159139, 'records/J34_plus34late.r': 159139, 'records/J34_joint34odd.r': 159185, 'Pairs107/end': 160688, 'Pairs107/win': 160694, 'records/J35_second35odd.r': 159050, 'records/J35_joint35odd.r': 159094, 'records/J35_plus35odd.r': 159080, 'records/J36_joint36odd.r': 159045, 'records/J36_plus36odd.r': 159040}
    costs.update(batch)
    parts = read('branches.tsv')
    assert len(parts) == len({(r['id'], r['residues']) for r in parts}) == 2696
    assert Counter(r['id'] for r in parts) == {'6778':2, '7314':9, '7316':9,
                                                   '4133':31, '4705':7, '4708':10, '4936':5, '4131':31, '4134':2592}
    for r in parts:
        mods = (28,42,70,72,96,100,108,112,126,150,162,180,192,210,240,270,280)
        values = list(map(int, r['residues'].split(',')))
        assert len(values) == int(r['depth']) <= len(mods)
        assert values and len(values) >= 2
        assert all(0 <= x < m for x,m in zip(values,mods))
        assert int(r['vertices']) > 0
    new_counts, new_vertices = Counter(), Counter()
    prefixes = {(r['id'],r['residues']) for r in parts}
    for r in parts:
        rs = r['residues'].split(',')
        assert not any((r['id'],','.join(rs[:j])) in prefixes for j in range(1,len(rs)))
    recent = Counter()
    for row in data:
        r = [int(row[str(m)]) for m in initial]
        sides = ''.join(str(1 + x % 2) for x in r)
        assert sides == row['sides'] and row['profile'] == sides[:6]
        assert sides[0] == '1'
        assert not any(sides[i]+sides[j] == '12' for i,j in [(1,3),(5,7),(6,9)])
        all_masks.remove(mask(r))
        profile = row['profile']
        source = row['ledger'].removeprefix('parent/')
        if source == 'branches.tsv':
            pieces = [p for p in parts if p['id']==row['id']]
            assert pieces and row['status'] == 'excluded' and profile=='121221'
            assert min(int(p['threshold_1e6']) for p in pieces)==int(row['bound_1e6'])
            assert sum(int(p['vertices']) for p in pieces)==int(row['vertices'])
            if row['id'] in ('4131','4134'):
                recent[profile] += 1
            fresh[profile] += 1
            vertices += int(row['vertices'])
            continue
        if source in costs:
            assert row['status'] == 'excluded' and int(row['bound_1e6']) == costs[source]
            assert int(row['vertices']) > 0
            fresh[profile] += 1
            if source in batch:
                recent[profile] += 1
            new_counts[source] += 1
            new_vertices[source] += int(row['vertices'])
            vertices += int(row['vertices'])
            continue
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
    assert {t['profile'] for t in totals[:-1]} == set(old+first+second+latest+private+fresh+pending)
    for row in totals:
        p = row['profile']
        a, b, c, d, e, f, g = [sum(t.values()) if p=='all' else t[p] for t in (old,first,second,latest,private,fresh,pending)]
        h = sum(recent.values()) if p=='all' else recent[p]
        assert list(map(int,list(row.values())[1:])) == [a+b+c+d+e+f+g, h+g, h, a+b+c+d+e+f, g]
    assert [sum(t.values()) for t in (old, first, second, latest, private, fresh, pending)] == [760, 33, 72, 93, 1, 402, 2938]
    assert [new_counts[k] for k in costs] == [20, 10, 31, 28, 21, 1, 42, 16, 8, 2, 1, 28, 7, 7, 6, 2, 5, 2, 12, 13, 5, 11, 5, 3, 5, 1, 5, 2, 1, 6, 18, 7, 3, 2, 3, 3, 1, 1, 1, 1, 3, 3, 7, 1, 1, 4, 8, 13, 3, 4]
    assert [new_vertices[k] for k in costs] == [189483, 90882, 466559, 390092, 78588, 45869, 506658, 132189, 67894, 46762, 31644,
                                                457525, 93949, 121500, 27388, 5548,
                                                118369, 11899, 70539, 80707, 42869, 66426, 49866, 14244, 63925, 117420, 21923, 13451, 19914, 25472, 76673, 38420, 32237, 28603, 12203, 13517, 4232, 191812, 146453, 10974, 13972, 7155, 44640, 104936, 181071, 17348, 24952, 46430, 22928, 12859]
    assert vertices == 8378814 and current == 924656
    exact = read('exact13.tsv')
    live = {r['id']: r['profile'] for r in data if r['status'] == 'open'}
    assert len(exact) == len({r['id'] for r in exact}) == 44
    union = []
    pairs = set()
    for r in exact:
        assert live[r['id']] == r['profile']
        opts = list(map(int, r['unresolved_masks'].split(',')))
        assert len(opts) == len(set(opts)) == int(r['patterns'])
        assert all(0 <= k < 64 and (k & 1) and (k & 14) and bin(k).count('1') >= 4 for k in opts)
        forced = [m for j,m in enumerate([96,100,108,150,162,192]) if all(k & (1 << j) for k in opts)]
        assert forced == list(map(int, r['forced_small'].split(',')))
        union.extend(opts)
        pairs.update((int(r['id']), k) for k in opts)
    assert len(union) == 244
    assert max(int(r['conditional_largest_E']) for r in exact) == 2916
    print('Size 13 ledger matched. 244 candidate pairs across 44 open rows.')
    initial13 = pairs.copy()
    records = (base/'trees13.tsv').read_text().splitlines()
    vertices13 = 0
    for line in records:
        a = list(map(int, line.split()))
        assert len(a) == 25 and a[1] == 1 and a[2] == 1+a[3] > 0 and a[-3:-1] == [13,6]
        vertices13 += a[2]
        pairs.remove((a[0], a[-1]))
    assert len(records) == 123 and vertices13 == 227980
    survivors = read('survivors13.tsv')
    ids = [int(r['id']) for r in survivors]
    assert ids == sorted(set(i for i,m in pairs))
    for r in survivors:
        assert live[r['id']] == r['profile']
        masks = sorted(m for i,m in pairs if i == int(r['id']))
        assert masks == list(map(int, r['unresolved_masks'].split(',')))
        assert len(masks) == int(r['patterns'])
        small = [96,100,108,150,162,192]
        forced = [m for j,m in enumerate(small) if all(k & (1 << j) for k in masks)]
        assert forced == list(map(int,r['forced_small'].split(',')))
        assert 96 in forced and all(k & 6 for k in masks)
    assert Counter(live[str(i)] for i in ids) == {'121212':12}
    assert Counter(live[str(i)] for i,m in pairs) == {'121212':121}
    print('Size 13 update matched. 123 trees, 227980 vertices, 121 pairs across 12 rows.')
    other = read('supplement13.tsv')
    assert len(other) == len({r['id'] for r in other}) == 17
    latest13 = set()
    for r in other:
        assert live[r['id']] == r['profile']
        masks = list(map(int,r['unresolved_masks'].split(',')))
        assert masks == sorted(set(masks)) and len(masks) == int(r['patterns'])
        assert int(r['conditional_largest_E']) <= 2016
        latest13.update((int(r['id']), k) for k in masks)
    assert len(latest13) == 94 and latest13 <= initial13
    pairs &= latest13
    assert len(pairs) == 89 and len({i for i,k in pairs}) == 12
    assert all(live[str(i)] == '121212' for i,k in pairs)
    print('Supplement intersection verified. 89 pairs across 12 rows of 121212.')
    debit = (base/'debits13.tsv').read_text().splitlines()
    total = 0
    for line in debit:
        a = list(map(int,line.split()))
        assert len(a) == 25 and a[1] == 1 and a[2] == a[3]+1 > 0
        assert a[-3:-1] == [13,6]
        total += a[2]
        pairs.remove((a[0],a[-1]))
    assert (len(debit),total) == (34,57510)
    assert len(pairs) == 55 and len({i for i,k in pairs}) == 12
    print('Exclusive test verified. 55 remaining pairs in 12 rows of 121212.')
    for i in sorted({i for i,k in pairs}):
        print(i,*sorted(k for j,k in pairs if i == j))
    print('All 4299 masks matched. 1361 reported exclusions, 2938 open rows in 17 profiles.')


if __name__ == '__main__':
    main()
