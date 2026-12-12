import sys
import urllib.parse as u, requests as r, concurrent.futures as f, pathlib as p, subprocess, json, re
urls={
'ed':'https://www.erdosproblems.com/567','forum':'https://www.erdosproblems.com/forum/thread/567','claims':'https://www.erdosproblems.com/forum/thread/567/proof-claims','ulam.pdf':'https://www.ulam.ai/research/erdos567.pdf','original.pdf':'https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0','hj.pdf':'https://arxiv.org/pdf/2603.25453','yu':'https://aixiv.online/abs/2612.00130','ai':'https://aixiv.online/problems/erdos-567','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','day':'https://erdosproblemaday.com/reports/567','mathdiscoveries':'https://mathdiscoveries.org/','fc':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/567.lean','ax':'https://export.arxiv.org/api/query?search_query=all:%22size-linear%22%20AND%20all:Ramsey&max_results=30','fx':'https://erdosproblems.ai/wiki/problems/ramsey_theory/E0567','news':'https://trureturing.org/research','lm':'https://api.github.com/repos/leemmarshall/ai-math-results/releases?per_page=100'}
for name,q in enumerate(['"Erdos 567"','"Ramsey size-linear"','"size linear" Ramsey','"Ramsey" "K3,3"','"Erdős Problem 567"','"Ramsey" "K_{3,3}"','2603.25453','creators.name:Lamaison Ramsey','"K3,3-free" graph Ramsey','"Hng" "Lamaison" Ramsey','"Ramsey" "Schelp" "size"']):
 e=u.quote(q)
 urls['dc'+str(name)]='https://api.datacite.org/dois?query='+e+'&page%5Bsize%5D=50'
 if name in [1,3,6,9,10]:
  urls['cr'+str(name)]='https://api.crossref.org/works?query.bibliographic='+e+'&rows=25&select=title,DOI'
 if name<7:
  for nm,pat in [('hex','https://hexagonmath.org/api/v1/works?q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:urls[nm+str(name)]=pat+u.quote(q.strip('"').replace('"',''))+'&per_page=100'
for i,doi in enumerate(['10.1017/S096354830000078X','10.48550/arXiv.2603.25453']):
 urls['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/'+doi
 s='DOI:'+doi if i==0 else 'arXiv:2603.25453'
 urls['sem'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/'+s+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
def process(n):
 try:
  a=r.get(urls[n],timeout=45);p.Path(n).write_bytes(a.content)
  print(n,a.status_code,len(a.content),flush=True)
  if n.startswith('oa') and a.ok:
   urls['cites'+n]='https://api.openalex.org/works?filter=cites:'+a.json()['id'].split('/')[-1]+'&per_page=200';process('cites'+n)
  if a.content.startswith(b'%PDF'):
   subprocess.run([sys.executable,'-c',"import pymupdf,sys;open(sys.argv[1]+'.txt','w').write(''.join(p.get_text() for p in pymupdf.open(sys.argv[1])))",n])
  elif n in ('ed','forum','claims','yu','ai','wiki','news','fx','day','mathdiscoveries'):
   import html
   p.Path(n+'.txt').write_text(html.unescape(re.sub(r'\s+',' ',re.sub(r'<[^>]*>',' ',re.sub(r'<(script|style)[^>]*>.*?</\1>',' ',a.text,flags=re.S|re.I)))))
 except Exception as e:print(n,str(e)[:127],flush=True)
with f.ThreadPoolExecutor(max_workers=5) as pool:list(pool.map(process,list(urls)))
