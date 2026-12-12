import json,subprocess,urllib.parse as u,re,pathlib,concurrent.futures as cf
def query(s):
 r=subprocess.run(["gh","api","graphql","-f","query="+s],stdout=subprocess.PIPE,timeout=120)
 return json.loads(r.stdout)
def search():
 pat='repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards repo:leanprover-community/mathlib4 '
 qs=['"sylver coinage"','"sylver-coinage"','"11994197" "Conway"','"Boyers" "coinage"','"Guy" "coinage" "ratio"']
 frag=' issueCount nodes{...on Issue{title number}...on PullRequest{title number}}'
 querytext="query { "+" ".join("hit"+str(i)+":search(query:"+json.dumps(pat+term)+",type:ISSUE,first:100){"+frag+"}"for i,term in enumerate(qs))+"}"
 s=query(querytext);open("ghq14b","w").write(json.dumps(s))
 print("specialized issues",[(k,j['issueCount'],[n for n in j['nodes']if re.search('coinage|sylver|boyers',n['title'],re.I)][:5]) for k,j in s['data'].items()],flush=True)
def citing(t):
 k,url=t
 r=subprocess.run(['curl','--retry','1','--max-time','55','-o',k,'-sSL','-w','%{http_code}',url],capture_output=True)
 if r.stdout!=b'200':print(k,r.stdout.decode(),flush=True);return
 try:d=json.loads(pathlib.Path(k).read_bytes())
 except:print(k,len(pathlib.Path(k).read_bytes()),flush=True);return
 if 'id'in d:
  print(k,d['id'],d.get('cited_by_count'),d.get('open_access'),flush=True)
  if d.get('cited_by_count'):citing((k+'c','https://api.openalex.org/works?filter=cites:'+d['id'].split('/')[-1]+'&per_page=100'))
 if 'results'in d:
  print(k,len(d['results']),flush=True)
  for entry in d['results']:
   if re.search('coinage|sylver|semigroup|impartial|positions|game',entry['title'] or '',re.I):
    ab=entry['abstract_inverted_index']or{}
    print(entry['id'],entry['title'],' '.join(w for _,w in sorted((i,w)for w,ix in ab.items()for i in ix))[:265],flush=True)
 print(k,"done",flush=True)
fetch=[('oa14bc','https://api.openalex.org/works?filter=cites:'+json.load(open('oa14b'))['id'].split('/')[-1]+'&per_page=100'),('oa14x','https://api.openalex.org/works?filter=title.search:sylver%20coinage&per_page=100'),('sichpos','https://sicherman.net/sylver/ppos.html'),('sich4','https://sicherman.net/sylver/4pairs.html')]
for i,t in enumerate(['10.1080/00029890.2020.1785254','10.5281/zenodo.13909213','10.5281/zenodo.7859047']):fetch.append(('oa14z'+str(i),'https://api.openalex.org/works/https://doi.org/'+t))
search()
with cf.ThreadPoolExecutor(2)as ex:list(ex.map(citing,fetch))
