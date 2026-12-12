import json,pathlib as p,re,html
b=p.Path('audit')
f=lambda s:re.sub(r'\s+',' ',html.unescape(str(s))).strip()
def grab(t,role):
 t=f(t)
 if re.search(r'genus (of )?(a |an |linear |invariant |symmetric )*(equation|linear)|equations?.{0,22}genus|weight(ed|s).{0,22}(Sidon|three.sum|B_h)|Sidon.{0,25}(coefficien|linear|weight|form)|symmetric linear equation|non.primitive.{0,24}equation|Ruzsa.{0,32}(linear|genus|Sidon)|combinatorial degeneration|moment configuration|linear equation.{0,30}(solution.free|nontrivial)|Ben.Green.{0,25}(16|#16)|Zhao.{0,32}(three.sum|Green|weight|equation)|x\s*\+\s*2y\s*\+\s*3z|Kościuszko|Kosciuszko',t,re.I): print(role,t[:170])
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
for f1 in ['../audit/fc','../audit/omega','../audit/mathlib','../e934/audit/Agents','../e934/audit/gt','../e934/audit/gt2','../e934/audit/ct','../e934/audit/cat']:
 if not p.Path(f1).exists():continue
 d=json.load(open(f1));print('TREE',f1,d.get('truncated'),len(d.get("tree",[])))
 for row in d.get('tree',[]):
  if re.search('Sidon|Green.*16\\b|zhao.*sum|Green.*/16\\.|Ruzsa.*genus',row['path'],re.I): print(f1,row['path'][:145])
