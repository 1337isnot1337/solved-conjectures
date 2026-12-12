from pathlib import Path
import json,re,html
p=Path('p1186')
pattern=r'Erd[oő]s[. #/_-]*(?:Problem ?)?[# /-]*1186\b|monochrom.{0,40}progres|[vV]an [dD]er [wW]aerden (?:number|lower)|superexpon.{0,30}Waerden|Ramsey multiplicity.*progres|multiplicity of (?:arithmetic )?progression'
d={}
for f in sorted(p.glob('dc[0-9]*')):
 for x in json.loads(f.read_text())['data']:
  t=x['attributes'];y=t['titles'][0]['title']
  if re.search(pattern,y,re.I):d[x['id']]=(t['created'][:10],y[:132])
for k,t in sorted(d.items(),key=lambda x:x[1],reverse=True):print(k,*t)
for f in list(p.glob('hx[0-9]*'))+list(p.glob('pm[0-9]*')):
 z=json.load(open(f));b=z.get('entries',z.get('works',[]));print(f.name,len(b),[((a.get('title','')or a.get('abstract',''))[:100])for a in b if re.search(pattern,str(a),re.I)][:4])
for name in ['omega-t','lee-t','lee-r']:
 f=Path('s176',name)
 if f.exists():
  b=json.load(open(f));print(name,[x['path'] for x in b['tree'] if re.search(pattern,x['path'],re.I)][:12],b['truncated']) if 'tree'in b else print(name,'releases',len(b), [x['tag_name']for x in b if re.search(pattern,str(x),re.I)][:5])
for x in json.load(open('p1186/gh3'))['items'][:1]:print(x['body'][:780],x['state'])
