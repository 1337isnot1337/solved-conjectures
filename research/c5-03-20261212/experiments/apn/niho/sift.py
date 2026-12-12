from pathlib import Path
import json,re
rx=re.compile(r'\bniho\b|dobbertin.{0,10}felke|four.valued.{0,15}correlation|2407\.16072|2611\.30443|2610\.34010|felke.{0,24}helleseth',re.I)
seen=set()
for f in Path('.').glob('datacite*'):
 try:data=json.loads(f.read_text())
 except Exception:continue
 print(f,data['meta'].get('total'))
 for a in data['data']:
  k=a['id']
  b=a['attributes'];t=' '.join(t['title'] for t in b['titles']);z=' '.join(s.get('description','') for s in b['descriptions'])
  if k in seen or not rx.search(t+' '+z):continue
  seen.add(k);print(k,b['created'][:10],t[:113])
for f in [*Path('.').glob('pal*'),*Path('.').glob('hex*')]:
 try:a=json.loads(f.read_text())
 except Exception:continue
 if rx.search(str(a.get('data',a.get('results',a.get('items',[]))))):print("side",f,str(a)[:220])
for f in [Path('ssdf'),Path('sshl')]:
 try:a=json.loads(f.read_text())
 except Exception:continue
 with open(f.name+'.papers','w') as out:
  for w in a.get("data",[]):
   m=w['citingPaper']
   print(m.get('year'),(m.get('externalIds') or {}).get('ArXiv'),m.get('title'),(m.get('abstract') or 'no abstract').replace('\n',' '),file=out)
   print(f,m.get('year'),m.get('title','')[:94])
