import os, subprocess,time,json, re
from pathlib import Path
d=Path('ehs')
def query(label,path):
 fn=d/label
 if fn.exists():return
 out=subprocess.run(['gh','api',path],capture_output=True)
 if out.returncode: print(label, out.stderr.decode()[:120],flush=True);return
 fn.write_bytes(out.stdout)
 print(label,len(out.stdout),flush=True)
from urllib.parse import quote
for i,t in enumerate(['"uncountably chromatic" OR "Hall ratio" OR "Erdos 75" OR "Erdős 75" repo:the-omega-institute/trureturing','"Erdos 75" OR "Erdős 75" OR "independence ratio" repo:google-deepmind/formal-conjectures','"Erdos 75" OR "Erdős 75" OR "uncountably chromatic" repo:lefttosolve2/open-math-agents','"Erdos 75" OR "Erdős 75" OR "uncountably chromatic" repo:TheJustinSunPrize/awards','"Erdos 75" OR "Erdős 75" OR "Specker graph" OR "independence-ratio" repo:1337isnot1337/solved-conjectures','"erdos-75" in:name,description,readme math','"uncountably chromatic" in:name,description,readme']):
 query(f'gh{i}',f'search/{"repositories" if i>=5 else "issues"}?per_page=60&q='+quote(t))
 time.sleep(2)
for r in ['google-deepmind/formal-conjectures','graph-theory-AI/Graph-Theory-LLM-Proofs','graph-theory-AI/graph-conjectures','10m-u/open-problems-catalog','suvrit/count-ex-machina','leanprover-community/mathlib4','lefttosolve2/open-math-agents','TheJustinSunPrize/awards','mnn31/erdos-lean','rjwalters/lean-genius']:
 query(r.split('/')[-1]+'.tree','repos/'+r+'/git/trees/HEAD?recursive=1')
