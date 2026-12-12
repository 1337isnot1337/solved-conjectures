import concurrent.futures as cf, datetime, requests, pathlib, re, os, json, urllib.parse
f=pathlib.Path(os.environ['WK'])/'recheck-full'
D={'page[size]':200,'fields[dois]':'doi,titles,created,creators'}
url="https://api.datacite.org/dois"
searches=['"Lagrangian density" "linear"','"Lagrangian density" "hypergraph"','"Lagrangian" "linear hypergraph"','"perfect hypergraphs"','creators.name:Yan Lagrangian hypergraph','creators.name:Peng Lagrangian perfect','"Steiner systems" "Turán density"']
def fetch(pair):
 i,t=pair
 try:
  for page in range(1,4):
   r=requests.get(url,params={**D,'query':t,'page[number]':page},timeout=100)
   if r.status_code!=200:print(i,page,'error',r.status_code,flush=True);break
   d=r.json()
   n=d['meta']['total']
   names=[]
   for o in d['data']:
    a=o['attributes']
    names.append((a.get('created'),o['id'],a['titles'][0]['title']))
   (f/f'filtered{i}-{page}').write_text(json.dumps(names,ensure_ascii=False))
   matches=[z[1]+' '+z[2][:125] for z in names if re.search(r'hypergraph|Tur.n|Steiner system|linear [34]-graph',z[2],re.I)]
   print(i,page,len(names),n,len(r.content),len(matches),flush=True)
   if page*200>=n or len(r.content)>40000000:break
 except Exception as e:print(type(e).__name__,str(e)[:92],flush=True)
with cf.ThreadPoolExecutor(2) as ex:list(ex.map(fetch,enumerate(searches)))
z={v[1]:v[2] for p in f.glob('filtered*') for v in json.loads(p.read_text()) if re.search(r'hypergraph|Tur.n densit|linear [34]-graph',v[2],re.I)}
for a,b in sorted(z.items()):
 if re.search('lagrang|perfect|steiner',b,re.I):print(a,b[:152])
