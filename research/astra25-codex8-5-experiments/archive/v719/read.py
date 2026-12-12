import re,json
from pathlib import Path
def j(name):
 try:return json.load(open(name))
 except:return {}
check=re.compile(r'Tuza|Aharoni|Zerbib|Erd.s.{0,4}Sauer|\b719\b|clique.{0,32}decompos|packing.{0,15}covering|simplex.{0,33}uniform|triangle.{0,20}packing', re.I)
seen=set()
for file in [*Path().glob('dc*'),*Path().glob('pal*'),*Path().glob('hex*'),Path('val'),*Path().glob('z*')]:
 t=j(file)
 if type(t)==list: records=t
 else:records=t.get('data',t.get('works',t.get('results',[])))
 if type(records)==dict:records=[records]
 for ent in records:
  if not isinstance(ent,dict):continue
  a=ent.get('attributes',ent);ti=a.get('title') or a.get('titles',[{}])[0].get('title','')
  if ti in seen or not check.search(ti):continue
  seen.add(ti)
  print(file,ent.get('id'),a.get('created','')[:10],ti[:130])
ss=j('sscit')['data']
print('Citing:',len(ss))
with open('citing','w') as out:
 for y in ss:
  c=y['citingPaper'];s=(c.get('abstract') or '')
  print(c['title'],'-',s[:700],file=out)
  if re.search('decompo|clique|hypergraph|packing|tur.n|Erd.s.{0,3}Sauer',c['title']+s,re.I):print('candidate',c['title'][:110],s[:100])
for file in ['wiki','openai','omega-solutions','mathdis','graph-conjectures','Graph-Theory-LLM-Proofs','count-ex-machina','open-math-agents','open-problems-catalog','erdos-lean','Erdos','lean-genius','awards']:
 if Path(file).exists():
  s=Path(file).read_text(errors='replace');notes=[s[max(0,m.start()-30):m.end()+60] for m in check.finditer(s)]
  if notes: print(file,len(notes),notes[:3])
