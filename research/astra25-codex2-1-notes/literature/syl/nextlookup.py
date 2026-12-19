import pathlib,os,subprocess,urllib.parse as u,concurrent.futures as cf,json,re
d=pathlib.Path.cwd()
req={'oeishist':'https://oeis.org/A248380/history','openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','wikisolved':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','cites':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.5281/zenodo.13909213/citations?fields=title,abstract&limit=1000','openalex2':'https://api.openalex.org/works?filter=title.search:sylver%20coinage&per_page=100','atlas':'https://api.github.com/search/repositories?q=atlas-lean','uq19':'https://uq.stanford.edu/question/19','erdosday':'https://www.erdosproblemaday.com/','aixiv':'https://aixiv.online/','gsearch':'https://www.math.colgate.edu/~integers/cg2/cg2.pdf'}
for repo in ['graph-theory-AI/graph-conjectures','graph-theory-AI/Graph-Theory-LLM-Proofs','10m-u/open-problems-catalog','suvrit/count-ex-machina','lefttosolve2/open-math-agents','leanprover-community/mathlib4','google-deepmind/formal-conjectures','TheJustinSunPrize/awards','iimizu/ai-math-results','the-omega-institute/trureturing','PrincipiaMathOrg/math-solutions','rudi-cilibrasi/sylver-coinage','Winston6399/sylver-coinage-16-42-70']:
 req[repo.split('/')[-1]+'.tree']='https://api.github.com/repos/'+repo+'/git/trees/HEAD?recursive=1'
def get(p):
 k,url=p
 r=subprocess.run(['curl','--retry','1','-sSL','--max-time','70','-o',k,'-w','%{http_code}',url],capture_output=True)
 if r.stdout!=b'200':print(k,r.stdout.decode(),flush=True);return
 text=pathlib.Path(k).read_text(errors='ignore')
 if k.endswith('.tree'):
  js=json.loads(text); names=[x['path'] for x in js['tree'] if re.search('sylver|A248380|coinage|conway.{0,5}16',x['path'],re.I)]
  print(k,js.get('truncated'),len(names),names[:2],flush=True)
 elif k=='openalex2':print(k,[x['title'] for x in json.loads(text)['results']][:17],flush=True)
 else:print(k,'hits',len(re.findall(r'(?i)(sylver.{0,5}coinage|A248380|coinage.{0,6}16)',text)),flush=True)
with cf.ThreadPoolExecutor(3)as pool:list(pool.map(get,req.items()))
