import pathlib as P, urllib.parse as U, subprocess as sp,concurrent.futures as cf,sys,json,os
d=P.Path(__file__).parent
Q=lambda x:U.quote(x,safe='')
def get(name,terms,urls,ghqueries,repos,ois,dois):
 out=d/name;out.mkdir(exist_ok=True)
 def load(item):
  file,url=item
  if (out/file).exists():return
  cmd=['gh','api',url[3:]] if url.startswith('gh ') else ['curl','-fsSL','--connect-timeout','40','--max-time','90','--retry','1',url]
  try:
   p=sp.run(cmd,capture_output=True,timeout=190)
   print(file,p.returncode,len(p.stdout),p.stderr.decode()[:100],flush=True)
   if p.returncode==0:
    (out/file).write_bytes(p.stdout)
    if p.stdout[:4]==b'%PDF':sp.run(['pdftotext','-layout',str(out/file),str(out/(file+'.txt'))],capture_output=True,timeout=25)
  except Exception as ex:print(file,ex,flush=True)
 for i,t in enumerate(terms):
  for pref,url in [('dc','https://api.datacite.org/dois?query={}&page%5Bsize%5D=50'),('hex','https://hexagonmath.org/api/v1/works?q={}&per_page=100'),('pal','https://data.palomar-registry.org/api/v1/results?q={}'),('oa','https://api.openalex.org/works?search={}&sort=publication_date:desc&per_page=80&select=title,id,doi,publication_date,abstract_inverted_index')]:
   urls[pref+str(i)]=url.format(Q(' AND '.join(t.split()) if pref=='dc' and '"' not in t else t))
 for i,oi in enumerate(ois):
  urls[f'cit{i}']='https://api.openalex.org/works?filter=cites:'+oi+'&per_page=200&select=title,id,doi,abstract_inverted_index'
 for i,doi in enumerate(dois):
  urls[f'ss{i}']='https://api.semanticscholar.org/graph/v1/paper/'+doi+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 sr=' '.join('repo:'+r for r in ['the-omega-institute/trureturing','lefttosolve2/open-math-agents','TheJustinSunPrize/awards','1337isnot1337/solved-conjectures','google-deepmind/formal-conjectures','PrincipiaMathOrg/math-solutions','openai/math'])
 gh={**{'issues'+str(j):'gh search/issues?q='+Q(sr+' '+t)+'&per_page=100' for j,t in enumerate(ghqueries)},**{'repos'+str(j):'gh search/repositories?q='+Q(t)+'&per_page=100' for j,t in enumerate(repos)}}
 (out/'sources.json').write_text(json.dumps(urls|gh,indent=1))
 with cf.ThreadPoolExecutor(4) as pool:list(pool.map(load,urls.items()))
 for item in gh.items():load(item)
if __name__=='__main__':
 get('sail',['"Steiner triple" "sail"','"Ramsey theory on Steiner triples"','Granath Gyarfas Ramsey','"linear triple systems" "Ramsey"'],{'granath.pdf':'https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf','gs.pdf':'https://arxiv.org/pdf/2011.13678','sarkozy.pdf':'https://real.mtak.hu/162638/1/98.pdf','survey.pdf':'https://real.mtak.hu/162708/1/ejc40.pdf','arxiv':'https://export.arxiv.org/api/query?search_query=all:%22Steiner%20triple%22+AND+all:%22Ramsey%22&sortBy=submittedDate&sortOrder=descending&max_results=60','authorsG':'https://users.renyi.hu/~gyarfas/','authorsS':'https://web.cs.wpi.edu/~gsarkozy/','openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','mathdis':'https://mathdiscoveries.org','tt':'https://trureturing.org','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics'},['"sail" "Steiner"','"Granath" "Ramsey"','"2011.13678"','"linear triple systems"'],['"Steiner" sail Ramsey','"sail" "Steiner triple" in:readme'],['W2755279689','W3107619927','W4296905093','W4318016882'],['DOI:10.1002/jcd.21585','arXiv:2011.13678','DOI:10.1016/j.disc.2022.113110'])
