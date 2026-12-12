import urllib.parse as u, requests, json, subprocess as sp, pathlib, concurrent.futures,os,re,sys
root=pathlib.Path(os.environ['d'])
out=root/('gate'+(sys.argv[1] if len(sys.argv)>1 else '1'));out.mkdir(exist_ok=True)
rx=r'Holroyd.{0,18}Talbot|Talbot.{0,15}Holroyd|0307073|2501.16144|intersecting (?:families of )?independent|Ko.Rado property|Ko.Rado.{0,38}graph'
enc=u.quote_plus
urls={}
for j,q in enumerate(['"Borg" AND "hereditary"','"hereditary" AND "intersecting"','"star" AND "minimum facet"','"Holroyd" AND "conjecture"','"uniform levels" AND "hereditary"','"Erdős-Ko-Rado" AND "conjecture"','"EKR" AND "Holroyd"']):
 urls["dcB"+str(j)]="https://api.datacite.org/dois?page%5Bsize%5D=100&query="+enc(q)
urls["hexB"]="https://hexagonmath.org/api/v1/works?per_page=100&q=Holroyd"
urls["hexH"]="https://hexagonmath.org/api/v1/works?per_page=100&q=hereditary"
urls["palH"]="https://data.palomar-registry.org/api/v1/results?q=hereditary"
urls["palB"]="https://data.palomar-registry.org/api/v1/results?q=Borg"
urls["hexD"]="https://hexagonmath.org/api/v1/works?per_page=100&q=Talbot"
def save(k,url):
 p=out/k
 if p.exists():return
 try:
  if url.startswith('gh '):
   r=sp.run(['gh','api',url[3:]],text=True,capture_output=True,timeout=60)
   if r.returncode:print(k,'error',r.stderr[:110],flush=True);return
   c=r.stdout; status=200
  else:
   r=requests.get(url,timeout=22); c=r.text; status=r.status_code
  p.write_text(c); n='';t=[]
  try:
   obj=json.loads(c)
   if type(obj)==dict:
    n=obj.get('total_count',obj.get('meta',{}).get('total',obj.get('meta',{}).get('count',''))); t=obj.get('items',obj.get('data',obj.get('citations',obj.get('results',[]))))
   else: t=obj
   if isinstance(t,list):t=[j.get('title') or j.get('citingPaper',{}).get('title') or j.get('attributes',{}).get('titles') for j in t]
   else:t=[]
   if k in ('oa','oaa','oa2') and 'id' in obj:
    save(k+'c','https://api.openalex.org/works?filter=cites:'+obj['id'].split('/')[-1]+'&per_page=200')
  except: pass
  print(k,status,len(c),'hits',len(re.findall(rx,c,re.I)),n,str(t)[:280],flush=True)
 except Exception as e:print(k,str(e)[:90])
with concurrent.futures.ThreadPoolExecutor(3) as pool:list(pool.map(lambda item:save(*item),urls.items()))
for j,q in enumerate(['"hereditary" "Borg" "intersecting"','"Holroyd" "Talbot" "Ko-Rado"','"Holroyd" "Talbot" repo:1337isnot1337/solved-conjectures','"Holroyd" "Talbot" repo:CGandGameEngineLearner/goldbach-proofs','"Holroyd" "Borg" repo:the-omega-institute/trureturing repo:TheJustinSunPrize/awards repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents','"Holroyd" "Talbot" repo:OpenAI/math']):
 save("ghb"+str(j),"gh search/issues?per_page=100&q="+enc(q))
