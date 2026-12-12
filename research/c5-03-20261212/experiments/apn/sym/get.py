exec(open('../dob/get.py').read().split('u={')[0])
title='Weil sums of binomials: properties, applications, and open problems'
u={'mathdb':'https://mathdb.com/p/339350/symmetry-conjecture-for-three-valued-weil-sums','c':'https://api.crossref.org/works?query.title='+p.quote(title)+'&rows=40','oa':'https://api.openalex.org/works?search='+p.quote(title)+'&per_page=20','ax':'https://export.arxiv.org/api/query?search_query=all:%22Weil%20sums%20of%20binomials%22&max_results=100','ai':'https://aixiv.online/api/v1/search?q=Weil%20sums','z':'https://zenodo.org/api/records?q=%22Weil%20sums%22&size=75','oai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','wp':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','ls':'https://mathdiscoveries.org/','iis':'https://isitsolved.com/open/IIS-O-0289','erd':'https://www.erdosproblems.com/search?q=Helleseth','catalog':'https://www.erdosproblemaday.com/'}
for k,n in [('katz','1805.10452'),('akl','1312.3889'),('val','1608.04047'),('div','1407.7923'),('kl','1412.8530')]:
 u[k+'.pdf']='https://arxiv.org/pdf/'+n
 u[k+'.abs']='https://arxiv.org/abs/'+n
 u['ss'+k]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+n+'/citations?fields=title,year,abstract,externalIds&limit=1000'
for i,q in enumerate(['"Weil sums" "binomials"','"Helleseth" "three-valued"','"Weil spectrum"','"three-valued" "Weil"','"1805.10452"','"339350" "conjecture"','"Katz" "Langevin"','"Helleseth" "vanishing"','"weighted collision"']):
 for k,url in [('datacite','https://api.datacite.org/dois?page%5Bsize%5D=100&query='),('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  u[k+str(i)]=url+p.quote(q)
exec('def go'+open('../dob/get.py').read().split('def go',1)[1].replace('timeout=18','timeout=40'))
if pathlib.Path("oa").exists():
 try:
  k=next(i for i in json.load(open('oa'))['results'] if i['title'].lower()==title.lower())
  go(('refs','https://api.openalex.org/works?filter=cites:'+k['id'].split('/')[-1]+'&per_page=200'))
 except Exception as e: print(e)
from pypdf import PdfReader
for f in pathlib.Path().glob('*.pdf'):
 try:f.with_suffix('.txt').write_text('\n'.join(t.extract_text() for t in PdfReader(f).pages))
 except Exception as ex:print(f,ex)
