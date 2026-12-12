import requests,os,pathlib,concurrent.futures as cf,urllib.parse as u,subprocess,time,re,sys,json
p=pathlib.Path(os.environ["WK"])/os.environ['OUT']
p.mkdir(exist_ok=True);id=json.loads(os.environ['OBJECTS'])
tasks={}
q=lambda a:u.quote(a,safe="")
for i,f in enumerate(id["titles"]):
 tasks['dc'+str(i)]=f'https://api.datacite.org/dois?page%5Bsize%5D=100&query='+q(f)
 if i<id.get("alt",2):
  for k,v in [('pm','https://data.palomar-registry.org/api/v1/results?q='),('hx','https://hexagonmath.org/api/v1/works?per_page=100&q='),('ax','https://export.arxiv.org/api/query?max_results=50&search_query=all:'),('cr','https://api.crossref.org/works?rows=60&query.title='),('oa','https://api.openalex.org/works?per_page=100&search=')]:
   tasks[k+str(i)]=v+q(f)
tasks['val']='https://api.datacite.org/dois?prefix=10.83295&query='+q(id['titles'][0])
for i,k in enumerate(id.get('ids',[])):
 tasks['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/'+k+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 if k.startswith('DOI:'):tasks['work'+str(i)]='https://api.openalex.org/works/https://doi.org/'+k[4:]
for k,v in id.get("other",{}).items():tasks[k]=v
(p/'query.json').write_text(json.dumps(tasks))
def work(k):
 key,url=k
 fout=p/key;opts=['curl','-Ls','-w','%{http_code}','--max-time','110','-o',str(fout),url]
 if not fout.exists():
  r=subprocess.run(opts,capture_output=True)
  status=r.stdout.decode()
 else:status="cache"
 if fout.exists():
  txt=fout.read_bytes().decode(errors='ignore')
  print(key,status,len(txt),flush=True)
  if key.startswith('work') and re.search('openalex.org/W[0-9]+',txt): work(('cite'+key[4:],'https://api.openalex.org/works?per_page=200&filter=cites:'+re.findall('openalex.org/(W[0-9]+)',txt)[0]))
 else:print(key,status,"error",flush=True)
with cf.ThreadPoolExecutor(4) as pool:list(pool.map(work,tasks.items()))
