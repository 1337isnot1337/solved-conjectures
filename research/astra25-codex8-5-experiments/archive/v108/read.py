from pathlib import Path
import re,json,requests,concurrent.futures as c
seen=set()
for p in [*Path().glob("dc*"),*Path().glob("pal*"),*Path().glob("hex*"),Path("val")]:
 try:d=json.load(open(p))
 except:continue
 for e in d.get('data',d.get('entries',d.get('works',[]))):
  a=e.get('attributes',e);ti=a.get('title') or a.get('titles',[{}])[0].get('title','')
  s=ti+' '+(a.get('abstract') or ' '.join(o['description'] for o in a.get('descriptions',[])))
  if ti in seen or not re.search(r'(?:real.?root|zeros of|interlac|Sturm|[Ll]arge blocks|big blocks).{0,160}(?:set partition|ordered|Alexandersson|Fubini|blocks)|(?:set partition|ordered|Alexandersson|Fubini).{0,195}(?:real.?root|interlac|large block|roots)',s,re.I):continue
  seen.add(ti);print(p,e.get('identifier') or e.get('id') or e.get('slug'),ti[:135])
def work(item):
 k,url=item
 try:
  r=requests.get(url,timeout=40)
  Path(k).write_bytes(r.content);print(k,r.status_code,len(r.content))
 except Exception as e:print(k,str(e)[:50])
urls={'source':'https://www.symmetricfunctions.com/realRootedSetPartitions.htm','fang':'https://hexagonmath.org/pdf/2612.00306','fangtex':'https://hexagonmath.org/api/v1/works/2612.00306/source','ab':'https://www.symmetricfunctions.com/references.htm'}
with c.ThreadPoolExecutor(3) as p:list(p.map(work,urls.items()))
