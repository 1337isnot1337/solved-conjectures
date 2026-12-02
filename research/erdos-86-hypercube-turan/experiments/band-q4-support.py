import json
import runpy
from pathlib import Path

mod=runpy.run_path(str(Path(__file__).resolve().parents[1] / 'verify_three_rank_bound.py'))
data=json.loads(Path('band-q3-feasible-exact.json').read_text())
supported={}
tables=[]
for shift in range(-2,3):
    masks=[m for r,m,w in data['cube'] if r==shift]
    supported[shift]=masks
    number={m:i for i,m in enumerate(masks)}
    table=[-1]*4096
    for m,orb in mod['cube_orbits'](shift):
        if m in number:
            for x in orb:table[x]=number[m]
    tables.append(table)
Path('band-q4-support.h').write_text('int classes[5][4096]={\n'+',\n'.join('{'+','.join(map(str,v))+'}' for v in tables)+'\n};\n')
Path('band-q4-state-index.json').write_text(json.dumps(supported))
