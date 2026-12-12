import json,pathlib as p,re,html
b=p.Path('audit')
f=lambda s:re.sub(r'\s+',' ',html.unescape(str(s))).strip()
def grab(t,role):
 t=f(t)
 if re.search(r'jump(ing|s)?.{0,24}(hypergraph|[3r]-graph|2/9|constant|Turan|Turán)|hypergraph.{0,26}jump|Erd[oő]s.{0,10}(1075|837)|non.?jump(ing)?|[12]605\.13567|1004\.3733|2506\.09620|2612\.05804|2610\.07049|2605\.25914|Baber.{0,10}Talbot|Liu.{0,10}Mubayi',t,re.I): print(role,t[:170])
for z in sorted(b.iterdir()):
 try:d=json.load(open(z))
 except:continue
 label=z.name
 if re.match(r'^(gh|rep)\d',label):
  for row in d.get('items',[]):
   title=row.get('title',row.get('full_name',''));url=row.get('html_url','');n=row.get('number','')
   print('ISS',label,url.split('github.com/')[-1],title[:110])
   grab(str(row.get('body')or '')[:650],str(n))
 elif label.startswith('ss') or label=='r3':
  for row in d.get('data',[]):grab(row.get('citingPaper',row).get('title',''),label)
 elif label.startswith('dc') or label=='val':
  for row in d.get('data',[]):grab(row['attributes']['titles'][0]['title'],row['id'])
 elif label.startswith('cr'):
  for row in d['message']['items']:grab(row.get('title',''),row.get('DOI',''))
 elif label.startswith(('hex','pal','oa')):
  for row in d if isinstance(d,list) else d.get('items') or d.get('results') or d.get('works') or d.get('data') or []:
   if isinstance(row,dict):grab(row.get('title',''),label)
for f1 in ['../audit/oma','../audit/fc','../audit/omega','../audit/mathlib','../e934/audit/Agents','../e934/audit/gt','../e934/audit/gt2','../e934/audit/ct','../e934/audit/cat']:
 if not p.Path(f1).exists():continue
 d=json.load(open(f1));print('TREE',f1,d.get('truncated'),len(d.get("tree",[])))
 for row in d.get('tree',[]):
  if re.search(r'jump(ing|s)?.{0,24}(hypergraph|[3r]-graph|2/9|constant|Turan|Turán)|hypergraph.{0,26}jump|Erd[oő]s.{0,10}(1075|837)|non.?jump(ing)?|[12]605\.13567|1004\.3733|2506\.09620|2612\.05804|2610\.07049|2605\.25914|Baber.{0,10}Talbot|Liu.{0,10}Mubayi|(?i:Erdos|erdos).{0,16}(?:837|1075)\D',row['path'],re.I): print(f1,row['path'][:145])
