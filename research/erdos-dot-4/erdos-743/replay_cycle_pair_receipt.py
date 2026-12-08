"""Verify the saved certificates without rerunning the heuristic search."""
import ast
import re
from collections import deque
from pathlib import Path
from test_cycle_pair_anneal import fixture
from test_cycle_pair_repair import data,verify

def replay(record):
    line=re.fullmatch(r'r (\d+) best score 0 steps \d+ recourse (\d+) certificate (.+)',record)
    assert line,record
    r,expected=map(int,line.group(1,2))
    pairs=ast.literal_eval(line.group(3))
    mp=dict(pairs)
    n=4*(2*r+1)
    assert len(pairs)==n and sorted(mp)==list(range(n)) and sorted(mp.values())==list(range(n))
    assert mp[1]==n-1
    g=fixture(4,r)
    adj=[[] for _ in range(n)]
    for a,b in g: adj[a].append(b);adj[b].append(a)
    cs,rgb=data(n-1)
    used=[[] for _ in cs]
    queue=deque([(1,-1)])
    while queue:
        a,p=queue.popleft()
        for b in adj[a]:
            if b==p: continue
            queue.append((b,a))
            if a==1: continue
            u,v=mp[a],mp[b]
            i,sgn=rgb[u,v]
            used[i].append((u,v,sgn))
    for bag in used:
        assert len(bag)<=2
        if len(bag)==2:
            assert len(set(bag[0][:2]+bag[1][:2]))<4 or bag[0][2]==bag[1][2]
    assert verify(n,g,cs,mp,used)==expected
    return r,n,expected

if __name__=='__main__':
    rows=Path(__file__).with_name('cycle-pair-anneal-results.txt').read_text().splitlines()
    assert len(rows)==4
    for row in rows:
        r,n,l=replay(row)
        print(f'PASS: r={r}, n={n}, recourse={l}')
