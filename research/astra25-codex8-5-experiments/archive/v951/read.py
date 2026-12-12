from pathlib import Path
import json,re
from bs4 import BeautifulSoup as B
def j(p):
 try:return json.load(open(p))
 except:return {}
check=re.compile(r'Erd.s.{0,11}951\b|\b951\D.{0,25}Erd.s|Beurling.{0,20}(prime|general|integer)|Shapiro.{0,65}(generator|Beurling|semigroup|spacing|separat)|separated.{0,24}(system|prime|semigroup|multiplic)|((product|generator).{0,13}(distance|separat|spacing))',re.I)
seen=set()
for p in [*Path().glob("dc*"),*Path().glob("pal*"),*Path().glob("hex*"),Path("val")]:
 d=j(p)
 for e in d.get('data',d.get('entries',d.get('works',[]))):
  a=e.get('attributes',e);ti=a.get('title') or a.get('titles',[{}])[0].get('title','')
  s=ti+' '+(a.get('abstract') or ' '.join(o['description'] for o in a.get('descriptions',[])))
  if ti in seen or not check.search(s):continue
  seen.add(ti);print(p,e.get('identifier') or e.get('id') or e.get('slug'),ti[:135])
ss=j('sscit').get('data',[])
print('Citing:',len(ss))
with open('citing','w') as out:
 for y in ss:
  c=y['citingPaper'];s=(c.get('abstract') or '')
  print(c['title'],'-',s,file=out)
  if re.search('beurling|genera[ls].{0,15}prime|shapiro.{0,8}conjecture|semigroup|separated|multiplicative.{0,14}prime|gaps.{0,13}prime',c['title']+s,re.I):print('candidate',c['title'][:110],s[:80])
for file in ['erdos','wiki951','epd','ff','forum','aixiv']:
 try:Path(file+'.txt').write_text(' '.join(B(Path(file).read_text(),'html.parser').stripped_strings))
 except:continue
