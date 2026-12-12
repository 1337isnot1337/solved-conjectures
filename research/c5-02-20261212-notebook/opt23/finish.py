from pathlib import Path
from collections import Counter
import json
d=json.load(open('trip32.json'))
a=Counter()
for root, plus, zeros, w in d['cuts']:
    a[root,tuple(plus),tuple(zeros)]+=w
d['cuts']=[[*x,w] for x,w in sorted(a.items())]
print(len(a),sum(bool(v) for k,u,v in a),len(d['squares']),sum(len(s[-1]) for s in d['squares']))
with open('three_colours.json','w') as f:
    print('{',file=f)
    for k in ['second','fourth']:
        print('  "'+k+'": '+json.dumps(d[k])+',',file=f)
    print('  "cuts": [',file=f)
    print(',\n'.join('    '+json.dumps(l) for l in d['cuts']),file=f)
    print('  ],\n  "squares": [',file=f)
    rows=[]
    for t,r,key,u,vecs in d['squares']:
        rows.append('    ['+json.dumps([t,r,key])[1:-1]+',\n      '+json.dumps(u)+', [\n'+',\n'.join('        '+json.dumps(row) for row in vecs)+'\n      ]]')
    print(',\n'.join(rows),file=f)
    print('  ]\n}',file=f)
assert json.loads(Path('three_colours.json').read_text())['squares']==d['squares']
p=Path('check32.py').read_text().replace('from functools import cache\n','').replace('trip32.json','three_colours.json')
p=p.replace('    assert __debug__','    if not __debug__:\n        raise RuntimeError("Run without -O. Assertions are required.")')
p=p.replace('    with DATA.open() as f:\n        data = json.load(f)','''    def integer_data(x):
        if type(x) is list:
            return all(map(integer_data, x))
        return type(x) in (int, str)

    with DATA.open(encoding="utf-8") as f:
        data = json.load(f)
    assert set(data) == {"second", "fourth", "cuts", "squares"}
    assert all(map(integer_data, data.values()))''')
p=p.replace('value,float(value),count','value,count')
p=p.replace("assert w >= 0\n        def sign",'''assert w >= 0 and 0 <= key < 64*81
        assert set(plus).isdisjoint(zeros)
        assert all(0 <= t < 48 for t in plus + zeros)

        def sign''')
p=p.replace("        k = (6-r)//2 if tag == '1' else (4-r)//2 if tag.startswith(('density','pair')) else 2\n",'')
p=p.replace("assert r in (0,2,4)","assert r in (0,2,4)\n            k = (6-r)//2").replace("assert r in (0,2)\n","assert r in (0,2) and (tag == 'density' or r == 0)\n            k = (4-r)//2\n").replace("assert r == 1 and tag in ('max','min','class')","assert r == 1 and key == 0 and tag in ('max','min','class')\n            k = 2")
p=p.replace('columns = dict','assert rows and types\n        # Each column lists the values of all functions at a single flag.\n        columns = dict')
p=p.replace('    def score(g, c):','    def score(g, c):\n        # W01, W45, ordered-colour match, repeated link, and moments of D.')
p=p.replace("    cuts = defaultdict(list)","    # The signs are fixed functions of each one-vertex extension of four roots.\n    cuts = defaultdict(list)")
p=p.replace('def root(g, c, r):','def root(g, c, r):\n    """Induced graph on the first r positions and their ordered colours."""')
p=p.replace('def flag(g, c, r, free):','def flag(g, c, r, free):\n    """Minimize the extension code over orders of the free positions."""')
p=p.replace("        for r in (0,1,2,4):","        # Products on disjoint extensions, restricted to the specified roots.\n        for r in (0,1,2,4):")
p=p.replace('            if r==4 and cuts.get(key):','            # Ignore pairs entirely in the residual set (two zero signs).\n            if r==4 and cuts.get(key):')
Path('check_three_colours.py').write_text(p)

