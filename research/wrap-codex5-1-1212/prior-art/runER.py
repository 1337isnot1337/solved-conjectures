import urllib.parse as u, requests, json, subprocess as sp, pathlib, concurrent.futures,os,re,sys
root=pathlib.Path(os.environ['d'])
out=root/('gate'+(sys.argv[1] if len(sys.argv)>1 else '1'));out.mkdir(exist_ok=True)
rx=r'bounded[- ]cost prime|prime[- ]cover|small sieve|small[- ]sieve|erd.s.?(?:problem)?.?1200|1200.{0,26}prime|90032-3|erd.s.{0,8}ruzsa'
enc=u.quote_plus
urls={}
doi='10.1016/0022-314X(80)90032-3'
urls["oa"]='https://api.openalex.org/works/https://doi.org/'+doi
urls["sem"]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'?fields=title,citations.title,citations.abstract,citations.externalIds,citations.year'
urls["cross"]='https://api.crossref.org/works/'+doi
urls["arb"]='https://export.arxiv.org/api/query?search_query=all:'+enc('"small sieve" OR "prime covering"')+'&max_results=100'
urls["cro"]='https://api.crossref.org/works?query.title='+enc('On the small sieve Ruzsa Erdős primes')+'&rows=40'
urls["publ"]="https://www.renyi.hu/~ruzsa/"
urls["list"]="https://www.renyi.hu/en/belso-oldalak/matematikus-eletmuvek/erdos-pal"
for n in ['1200','688','783']:
 for a,b in [('ep','https://www.erdosproblems.com/'),('forum','https://www.erdosproblems.com/forum/thread/'),('history','https://www.erdosproblems.com/history/'),('paper','https://erdosproblemaday.com/report/'),('wiki','https://erdosproblems.ai/wiki/problems/'),('fc','https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/')]:
  urls[a+n]=b+n+('.lean' if a=='fc' else '')
for j,x in enumerate(['"prime covers"','"bounded-cost" AND "prime"','"covering" AND "reciprocal" AND "residue classes"','"prime covering systems"','"Erdős" AND "1200" AND "problem"','"Erdos" AND "1200" AND "problem"','"small sieve" AND "Ruzsa"','"Erdős" AND "Ruzsa" AND "sieve"','prefix:10.83295 AND "prime cover"','"Erdős" AND "688" AND "prime"','"Jacobsthal" AND "Ruzsa"','"residue classes" AND "Erdős" AND "prime moduli"','"90032-3" AND "Ruzsa"','"interval" AND "cover" AND "distinct primes"']):
 urls["dc"+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+enc(x)
for j,x in enumerate(["1200","Erdős Ruzsa","prime cover","small sieve","688","bounded cost","prime moduli","Jacobsthal","Erdos 1200"]):
 urls["hex"+str(j)]='https://hexagonmath.org/api/v1/works?per_page=100&q='+enc(x)
 urls["pal"+str(j)]='https://data.palomar-registry.org/api/v1/results?q='+enc(x)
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
for k,s in [(str(i),q) for i,q in enumerate(['"1200" "Erdos" repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards','"Erdos" "Ruzsa" "prime" repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards','"small sieve" "Ruzsa"','"Erdos" "1200" prime','"Erdős" "1200" problem','"1200" repo:CGandGameEngineLearner/goldbach-proofs','"90032-3" "Ruzsa"','"prime covering systems" "Erdős"','"Erdos" "1200" repo:1337isnot1337/solved-conjectures','"Erdős" "prime covers"','"prime moduli" "reciprocal sum"','"Erdos" "688" "residue"'])]+[('personal','"erdos 1200"'),('personal2','"erdos1200"'),('personal3','"Ruzsa" "prime" "cover"'),('personal4','"Erdos" "prime covering"')]:
 save('gh'+k,'gh search/'+('repositories' if k.startswith("personal") else 'issues')+'?per_page=100&q='+enc(s))
