import requests as req, re, json, pathlib,sys,os,html,urllib.parse as u,subprocess,concurrent.futures as fut
dest=pathlib.Path(sys.argv[1]);dest.mkdir(exist_ok=True);os.chdir(dest)
cfg=json.load(open('inputs.json'))
q0=str(cfg['problem'])
targets={'ed':'https://www.erdosproblems.com/'+q0,'fm':'https://www.erdosproblems.com/forum/thread/'+q0,'pf':'https://www.erdosproblems.com/forum/thread/'+q0+'/proof-claims','day':'https://erdosproblemaday.com/report/'+q0,'ai':'https://aixiv.online/problems/erdos-'+q0,'ulam.pdf':'https://www.ulam.ai/research/erdos'+q0+'.pdf','fc':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/'+q0+'.lean','ax':'https://export.arxiv.org/api/query?search_query=all:%22Erdos%20'+q0+'%22&max_results=30'}
targets.update(cfg.get('urls',{}))
queries=cfg['terms']
for j,term in enumerate(queries):
 e=u.quote(term)
 targets['dc'+str(j)]='https://api.datacite.org/dois?query='+e+'&page%5Bsize%5D=50'
 if j<=4:
  targets['cr'+str(j)]='https://api.crossref.org/works?query.bibliographic='+e+'&rows=15&select=title,DOI'
  targets['pl'+str(j)]='https://data.palomar-registry.org/api/v1/results?q='+u.quote(term.replace('"',''))
  targets['hx'+str(j)]='https://hexagonmath.org/api/v1/works?q='+u.quote(term.replace('"',''))+'&per_page=100'
for j,doi in enumerate(cfg.get('ids',[])):
 targets['oa'+str(j)]='https://api.openalex.org/works/https://doi.org/'+doi
 targets['sem'+str(j)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,externalIds,publicationDate,abstract&limit=500'
def run(k):
 try:
  fn=pathlib.Path(k)
  if fn.exists() and fn.stat().st_size>145: return
  a=req.get(targets[k],timeout=35);fn.write_bytes(a.content);print(k,a.status_code,len(a.content),flush=True)
  if k.startswith('oa') and a.ok:
   targets['cites'+k]='https://api.openalex.org/works?filter=cites:'+a.json()['id'].split('/')[-1]+'&per_page=200'
   run('cites'+k)
  if not a.ok:return
  if a.content.startswith(b'%PDF'):subprocess.run([sys.executable,"-c","import pymupdf,sys;open(sys.argv[1]+'.txt','w').write(''.join(p.get_text() for p in pymupdf.open(sys.argv[1])))",k])
  elif a.content.lstrip().startswith(b'<'):
   pathlib.Path(k+'.txt').write_text(html.unescape(re.sub(r'\s+',' ',re.sub(r'<[^>]*>',' ',re.sub(r'<(script|style)[^>]*>.*?</\1>',' ',a.text,flags=re.S|re.I)))))
 except Exception as e:print(k,str(e)[:118],flush=True)
with fut.ThreadPoolExecutor(max_workers=4) as pool:list(pool.map(run,list(targets)))
SUM=open("records",'w')
for k in targets:
 try:
  x=json.load(open(k))
  if k.startswith("dc"):lines=[t['id']+' '+t['attributes']['titles'][0]['title'][:155] for t in x['data']]
  elif k.startswith("pl"):lines=[z['title'] for z in x['entries']]
  elif k.startswith("hx"):lines=[z['identifier']+' '+z['title'] for z in x['works']]
  elif k.startswith("cr"):lines=[z['DOI']+' '+' '.join(z['title']) for z in x['message']['items']]
  elif k.startswith("cites"):lines=[z['title'] for z in x['results']]
  elif k.startswith("sem"):lines=[z['citingPaper']['title'] for z in x['data']]
  else:continue
  for entry in lines:print(k,entry[:170],file=SUM)
 except Exception:pass
