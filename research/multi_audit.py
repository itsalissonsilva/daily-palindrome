"""Reconcile all completed windows and verify the reported deep trajectories."""
from pathlib import Path
import json
import hashlib
import sys

from .mixed_seam import cap, digits, center
from .return_csp import ROOT
from .seam_linear import TILE

TMP = ROOT / '.tmp'


def packed(xs):
    i = 0
    for x in xs:
        i = i*19+x
    return i


def check_prefix(rec, layers):
    a = rec['example']
    assert len(a) == rec['n']
    s = int(digits(a+center(0)+a[::-1]))
    for t in range(24):
        try:
            y = cap(a, t)
        except ValueError as e:
            assert t == rec['max']
            return dict(reason=str(e), frame_index=t)
        for _ in range(4):
            s += int(str(s)[::-1])
        d = list(map(int, str(s)))
        sums = [i+j for i,j in zip(d, d[::-1])]
        assert sums == y+center(t+1)+y[::-1]
        if packed(y[-10:]) not in layers[t+1]:
            assert t == rec['max']
            return dict(reason="suffix outside the necessary layer", frame_index=t)
        a = y
    raise ValueError("Investigate full survivor")


def records(name):
    return [json.loads(l) for l in (TMP/f'multi_{name}.jsonl').read_text(
            encoding='utf-8-sig').splitlines() if l.strip()]


def merge(rows, n, total):
    part = sorted((v for v in rows if v['n']==n), key=lambda v:v['start'])
    end = 0
    for v in part:
        assert not v['single'] and not v.get('wave',False)
        assert v['start'] == end and v['stop'] > end
        assert len(v['hist']) == 25 and v['hist'][-1] == 0
        assert all(x>=y for x,y in zip(v['hist'],v['hist'][1:]))
        end = v['stop']
    assert end == total
    hist = [sum(s) for s in zip(*(v['hist'] for v in part))]
    return dict(n=n, suffixes=end, batches=len(part), hist=hist,
                max=max(i for i,x in enumerate(hist) if x),
                seconds=round(sum(v['seconds'] for v in part),3))


def pending_windows(n, size):
    """Read only the published coverage and emit disjoint Rust arguments."""
    if not 23<=n<=27 or size<1:
        raise ValueError('Expected a length in 23..27 and a positive batch size')
    data=json.loads(Path(__file__).with_name('multi_results.json').read_text())
    rec=next(v for v in data['sweep'] if v['n']==n)
    counts=[row[n-21] if row[1]>=6 else 0
            for row in data['by_suffix_rle'] for _ in range(row[0])]
    assert len(counts)==8193
    if any(v['n']==n for v in data['wave']):
        counts[data['tile_index']]=0
    for v in data['extra']:
        if v['n']==n:
            for i in range(v['start'],v['stop']):
                counts[i]=0
    assert counts.count(rec['quota'])==rec['remaining']
    i=0
    while i<len(counts):
        if counts[i]!=rec['quota']:
            i+=1
            continue
        j=i+1
        while j<min(i+size,len(counts)) and counts[j]==rec['quota']:
            j+=1
        yield f'f{n}:{i}:{j}'
        i=j


def main():
    buf=(TMP/'our_lattice.json').read_bytes()
    layers=list(map(set,json.loads(buf)['layers']))
    total=len(layers[0])
    assert total==8193
    runs=[v for nm in ('a','b','c','d') for v in records(nm)]
    controls=[v for v in runs if v['single'] or (v['n']==21 and v.get('fast'))]
    wave=[v for v in runs if v.get('wave')]
    primary=[v for v in runs if v not in controls+wave]
    extras=records('extra')+records('follow')
    wave.extend(v for v in extras if v.get('wave'))
    exact=[v for v in extras if not v.get('wave')]
    indices=sorted(layers[0])
    tile_index=indices.index(packed(TILE[-10:]))
    assert tile_index==6568
    for row in extras+wave:
        assert row['fast'] and not row['single']
        assert 0<=row['start']<row['stop']<=total
        assert row['hist'][-1]==0 and len(row['hist'])==25
        assert all(x>=y for x,y in zip(row['hist'],row['hist'][1:]))
        if row['wave']:
            assert row['start']<=tile_index<row['stop']
    assert all(v['hist'][-1]==0 for v in runs)
    fast=next(v for v in controls if v['n']==21)
    slow=next(v for v in primary if v['n']==21 and v['start']==0)
    assert fast['stop']==slow['stop'] and fast['hist'][2:]==slow['hist'][2:]
    merged=[merge(primary,n,total) for n in range(18,23)]
    clock=json.loads((TMP/'multi_clocks.json').read_text())
    clock['initial_differences']={k:len(v) for k,v in clock.pop('needed').items()}
    assert clock['phases']==[8193,13586,36766,18733]*2
    assert packed(TILE[-10:]) in layers[0]
    periodic=layers[:4]+[{19**10-1-x for x in s} for s in layers[:4]]
    assert layers[:7]==periodic[:7]
    long_rows=records('long')+records('long22')
    clock['complete']=[merge(long_rows,n,total) for n in range(18,23)]
    clock['windows']=long_rows
    assert [r['hist'][0] for r in clock['complete']]==[
        53574,672578,8815555,15876180,68688766]
    for orig,repeated in zip(merged,clock['complete']):
        first=2 if orig['n']==21 else 0
        assert orig['hist'][first:7]==repeated['hist'][first:7]
        assert all(x<=y for x,y in zip(orig['hist'][first:],repeated['hist'][first:]))
    census=json.loads((TMP/'multi_census.json').read_text(encoding='utf-8-sig'))
    depth=census.pop('depth')
    assert len(depth)==total
    assert census['surviving']==[sum(d>=j for d in depth) for j in range(7)]
    sweep=records('sweep')
    assert [v['n'] for v in sweep]==list(range(23,28))
    ranges=json.loads((TMP/'multi_ranges.json').read_text())
    assert len(ranges)==total
    for rec in sweep:
        j=rec['n']-21
        counts=[row[j] for row in ranges]
        assert all(0<=c<=rec['quota'] for c in counts)
        assert all(d>=j or c==0 for d,c in zip(depth,counts))
        assert sum(counts)==rec['hist'][0] and sum(c>0 for c in counts)==rec['reached']
        assert sum(c<rec['quota'] for c in counts)==rec['exhausted_suffixes']
        assert rec['hist'][-1]==0
        rec['replay']=check_prefix(rec,layers)
        rec['example_index']=indices.index(packed(rec['example'][-10:]))
        assert any(v['n']==rec['n'] and v['start']<=rec['example_index']<v['stop']
                   for v in exact)
        closed={i for i,c in enumerate(counts) if c<rec['quota'] or depth[i]<6}
        if any(v['n']==rec['n'] for v in wave):
            closed.add(tile_index)
        for v in exact:
            if v['n']==rec['n']:
                closed.update(range(v['start'],v['stop']))
        pending=[i for i in range(total) if i not in closed]
        rec['remaining']=len(pending)
        rec['next_index']=pending[0] if pending else None
    # Run-length encode the outcome per sorted suffix index for resumption.
    from itertools import groupby
    counts_by_index=[[d]+r[2:] for d,r in zip(depth,ranges)]
    compressed=[[len(list(g)),*vals] for vals,g in groupby(counts_by_index)]
    result=dict(lattice_sha256=hashlib.sha256(buf).hexdigest(),complete=merged,
                controls=controls, wave=wave, windows=primary, extra=exact,
                tile_index=tile_index, all_clocks=clock,
                census=census, sweep=sweep, by_suffix_rle=compressed)
    path=Path(__file__).with_name("multi_results.json")
    path.write_text(json.dumps(result, separators=(',',':'))+'\n', encoding='utf-8')
    for r in merged+sweep+clock['complete']:
        print(r['n'],r['hist'][0],r['max'],r.get('replay','complete'),
              r.get('remaining',0),r.get('next_index'))


if __name__=='__main__':
    if len(sys.argv)==1:
        main()
    elif len(sys.argv)==4 and sys.argv[1]=='pending':
        print(*pending_windows(int(sys.argv[2]),int(sys.argv[3])),sep='\n')
    else:
        raise SystemExit('Usage: python -m research.multi_audit [pending N SIZE]')
