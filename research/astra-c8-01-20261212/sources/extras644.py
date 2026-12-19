from pathlib import Path
import requests,concurrent.futures as c, re, subprocess
def one(kw):
 name,url=kw
 try:
  r=requests.get(url,timeout=18); print(name,r.status_code,len(r.content),flush=True)
  if r.ok:
   Path('p644/'+name).write_bytes(r.content)
   if r.content.startswith(b'%PDF'):subprocess.run(['pdftotext','-layout','p644/'+name,'p644/'+name+'.txt'])
 except Exception as e: print(name,str(e)[:120],flush=True)
L={'efkt1992':'https://eprints.sztaki.hu/110/','fkw1999':'https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf','ai644':'https://aixiv.online/pdf/2612.03865','status644':'https://erdosproblemaday.com/report/644','candidate':'https://raw.githubusercontent.com/neelsomani/gpt-erdos/main/data/solutions/644/candidate_solution.md','kpub':'https://kostochk.web.illinois.edu/publications.html','bks':'https://arxiv.org/pdf/1902.05055','releases':'https://api.github.com/repos/LeeMarshall1113/ai-math-results/releases?per_page=100','valency':'https://api.datacite.org/dois?prefix=10.83295&query=transversals','mathrep':'https://api.github.com/search/repositories?q=Erdos644+OR+erdos-644+OR+%22Erdos+644%22','er644':'https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0644','ocK':'https://api.opencitations.net/index/v2/citations/doi:10.1007/s004930200013','s2K':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/s004930200013/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','oaK':'https://api.openalex.org/works/https://doi.org/10.1007/s004930200013','unif':'https://api.crossref.org/works?query.title=transversals%20in%20uniform%20hypergraphs%20with%20property&rows=8'}
with c.ThreadPoolExecutor(4) as p:list(p.map(one,L.items()))
