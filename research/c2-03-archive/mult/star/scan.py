from pathlib import Path
import json, re, xml.etree.ElementTree as ET
d=Path('audit')
def read(p):return json.loads((d/p).read_text())
for g in sorted(d.glob("gh*")):
 s=read(g.name)
 print(g.name,s["total_count"],[(x.get('number'),x.get('title',x.get('name'))[:81]) for x in s["items"]][:14])
for g in sorted(d.glob('dc*'))+[d/'val']:
 print(g.name,[(x["id"],x["attributes"]["created"],x["attributes"]["titles"][0]['title']) for x in read(g.name)['data']][:8])
for g in sorted(d.glob("hex*"))+sorted(d.glob("pal*")):
 s=read(g.name)
 print(g.name, list(s) if g.name.endswith("0") else '', [str(x.get("title",'?'))[:85] for x in s.get("works",s.get("data",s.get("results",[])))][:18])
for x in read('ss')['data']:
 x=x['citingPaper'];print(x['title'],x['abstract'][:1200] if x.get('abstract') else None)
data=ET.parse(d/'arxiv')
for v in data.findall('{*}entry'):
 s=' '.join(v.find('{*}title').text.split());a=v.find('{*}summary').text
 if re.search(r'(hypergraph|unavoidable|erd.s|tur.n|sunflower|frankl|fang|jiang|extremal (set|graph))',s+a,re.I):print(s)
