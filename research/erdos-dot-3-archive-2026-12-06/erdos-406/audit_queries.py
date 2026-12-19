import concurrent.futures,json,subprocess,urllib.parse,pathlib,re
enc=urllib.parse.quote
raw='https://raw.githubusercontent.com/'
gh='https://api.github.com/'
queries={}
for name,q in [('ternary','"Erdős ternary"'),('powers','"ternary expansions" "powers of two"'),('roy','titles.title:"Effective Finiteness of the Erdős Ternary Conjecture"')]:
 queries['datacite_'+name]='https://api.datacite.org/dois?query='+enc(q)+'&page%5Bsize%5D=50'
for name,url in {
 'hexagon':'https://hexagonmath.org/api/v1/works?q=ternary&per_page=100',
 'palomar':'https://data.palomar-registry.org/api/v1/results?q=erdos%20406',
 'ulam':'https://www.ulam.ai/research/erdos406.pdf',
 'primary79':'https://combinatorica.hu/~p_erdos/1979-22.pdf',
 'primary80':'https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf',
 'formal':raw+'google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/406.lean',
 'openai':raw+'openai/math/main/CONTENTS.md',
 'oa':'https://api.openalex.org/works/https://doi.org/10.1112/jlms/jdn080',
 'oa79':'https://api.openalex.org/works/https://doi.org/10.1080/0025570X.1979.11976756',
 'imo':'https://www.erdosproblemaday.com/report/406',
 'mathdiscoveries':'https://mathdiscoveries.org/results/erdos-ternary-reduction',
 'omega_tree':gh+'repos/the-omega-institute/trureturing/git/trees/dev?recursive=1',
 'principia_tree':gh+'repos/PrincipiaMathOrg/math-solutions/git/trees/main?recursive=1',
 'marshall_repo':gh+'search/repositories?q=ai-math-results',
 'roy_openalex':'https://api.openalex.org/works?search='+enc('Effective Finiteness of the Erdős Ternary Conjecture'),
 'roy_crossref':'https://api.crossref.org/works?rows=5&query.title='+enc('Effective Finiteness of the Erdős Ternary Conjecture'),
}.items(): queries[name]=url
for name,repo in {
 'omega':'the-omega-institute/trureturing','agent':'lefttosolve2/open-math-agents','prize':'TheJustinSunPrize/awards','formalpr':'google-deepmind/formal-conjectures','local':'1337isnot1337/solved-conjectures'}.items():
 for i,q in enumerate(['"Erdos 406"','"ternary expansion" "powers of two"']): queries[f'{name}_{i}']=gh+'search/issues?per_page=40&q='+enc(f'repo:{repo} {q}')
queries['personal']=gh+'search/repositories?q='+enc('erdos 406 ternary')
queries['local_live_prs']=gh+'repos/1337isnot1337/solved-conjectures/pulls?state=open&per_page=100'
pathlib.Path('sources').mkdir(exist_ok=True)
pathlib.Path('queries.json').write_text(json.dumps(queries,indent=2)+'\n')
def f(item):
 name,url=item
 p=pathlib.Path('sources')/name
 res=subprocess.run(['curl','-LsS','--max-time','18','-o',str(p),'-w','%{http_code}',url],capture_output=True,text=True)
 if not p.exists():return name,res.stdout,res.stderr[:150]
 try:
  d=json.loads(p.read_bytes()); out=''
  if name.startswith('datacite'): out=str([(i['id'], i['attributes']['titles'][0]['title'],i['attributes']['created']) for i in d.get('data',[])][:25])
  elif isinstance(d,list): out=str([(x.get('number'),x.get('title')) for x in d][:25])
  elif name.endswith('_tree'):out=str((d.get('truncated'),len(d.get('tree',[])),[x['path'] for x in d.get('tree',[]) if re.search(r'erdos.?0?406|ternary|lagarias',x['path'],re.I)][:50]))
  elif name.startswith('oa') and not name.startswith('openai'):out=str((d.get('id'),d.get('cited_by_count'),d.get('display_name')))
  elif name.startswith('roy_'): out=str([(x.get('display_name',x.get('title')),x.get('doi',x.get('DOI'))) for x in d.get('results',d.get('message',{}).get('items',[]))][:8])
  else:out=str((d.get('total_count'),d.get('message'),[(x.get('number'),x.get('full_name',x.get('title'))) for x in d.get('items',[])][:25]))
 except Exception:out=''
 return name,res.stdout,p.stat().st_size,out[:4000]
with concurrent.futures.ThreadPoolExecutor(max_workers=8) as e:
 for row in e.map(f,queries.items()): print(*row,flush=True)
