import requests,json,pathlib,concurrent.futures as cf
d='10.1016/S0304-0208(08)73497-2'
a={'cross':'https://api.crossref.org/works/'+d,'oa':'https://api.openalex.org/works/https://doi.org/'+d,'ss':'https://api.semanticscholar.org/graph/v1/paper/DOI:'+d+'/citations?fields=title,abstract,year&limit=1000','gen':'https://raw.githubusercontent.com/rjwalters/lean-genius/HEAD/proofs/Proofs/Erdos75Problem.lean','hl':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/Paper/HallRatioConjecture.lean','wikipedia':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','ailees':'https://api.github.com/repos/lee-marshall/ai-math-results/releases?per_page=100','opencit':'https://api.opencitations.net/index/v2/citations/doi:'+d,'s2':'https://api.semanticscholar.org/graph/v1/paper/DOI:'+d+'?fields=title,citations.title,citations.abstract'}
for j in json.load(open('open-math-agents.tree'))['tree']:
 if j['path'].startswith('proofs/Erdos75.'):a[j['path'].split('/')[-1]]='https://raw.githubusercontent.com/lefttosolve2/open-math-agents/HEAD/'+j['path']
def get(k):
 if pathlib.Path(k).exists():return
 try:
  r=requests.get(a[k],timeout=20);print(k,r.status_code,len(r.content),flush=True)
  if r.ok:
   pathlib.Path(k).write_bytes(r.content)
   if k=='oa':
    a['oacites']='https://api.openalex.org/works?filter=cites:'+r.json()['id'].split('/')[-1]+'&per_page=200'
    get('oacites')
 except Exception as e: print(str(e)[:100])
with cf.ThreadPoolExecutor(5) as e:list(e.map(get,list(a)))
