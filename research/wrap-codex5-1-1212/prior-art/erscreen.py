import json,os,re,pathlib,html
d=pathlib.Path(os.environ['d']);r=d/'gateER'
rx=r'bounded[- ]cost prime|prime[- ]cover(s|ing systems?)|small sieve|small[- ]sieve|(erd.s|EP|Problem)[ #_-]*(?:problem[ #_-]*)?1200([^0-9]|$)|1200.{0,26}prime|90032-3|1980-29.pdf|erd.s.{0,8}ruzsa.{0,56}(sieve|cover|prime)|reciprocal sum.{0,36}prime moduli|ErdosProblems/(?:1200|688)\.lean'
pat=re.compile(rx,re.I)
for f in list((d/'gate1').glob('*'))+list((d/'rev1045').glob('*.json')):
 if f.name not in ['aixiv','ep','epday','graph','mathdisc','openai','omega','releases','wiki','open.json','com.json','closed.json','prs.json'] and not f.name.startswith('tree'):continue
 s=f.read_text()
 if f.name.startswith('tree'):
  items=[i['path'] for i in json.loads(s)['tree'] if pat.search(i['path'])]; print(f.name,len(items),items[:9])
 else:
  hits=list(pat.finditer(s));print(f.name,len(hits),[s[m.start()-28:m.end()+24] for m in hits[:4]])
for f in sorted(r.glob('*')):
 if f.name.startswith('forum'):
  t=html.unescape(re.sub(r'(?s)<script.*?</script>|<style.*?</style>|<[^>]*>', ' ', f.read_text())); t=re.sub(r'\s+',' ',t);print(f.name,len(t),t[130:420], t[1970:2570] if '1200' in f.name else '')
 if not f.name.startswith(('gh','dc','hex','pal')):continue
 try: j=json.loads(f.read_text())
 except: print(f.name,'invalid response');continue
 if f.name.startswith('gh'):
  print(f.name,j.get('total_count'),[(i.get('html_url',''),(i.get('title') or '')[:70]) for i in j.get('items',[]) if pat.search(str(i.get('body',''))+i.get('title','')) or 'erdos' in str(i.get('title','')).lower() or i.get('number') in (1200,688)][:12]);continue
 a=j if type(j)==list else j.get("data",j.get("results",j.get("items",j.get("works",[]))))
 if isinstance(a,dict):a=a.get('items',[])
 if not a:print(f.name,'empty');continue
 for i in a:
  if f.name.startswith('dc'):
   z=i['attributes'];s=z['titles'][0]['title']+' '+str(z.get('descriptions',[]));title=(i['id'],z['titles'][0]['title'],z['created'][:10])
  else:
   s=str(i);title=i.get('title') or i.get('name') or i.get('statement') or str(i)[:85]
  if pat.search(s) or ('1200' in s and 'prime' in s.lower()) or 'ruzsa' in s.lower() and 'siev' in s.lower():print(f.name,str(title)[:190])
