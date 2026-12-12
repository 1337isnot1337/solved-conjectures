exec(open('../dob/get.py').read().split('u={')[0])
title='Niho type crosscorrelation functions via Dickson polynomials and Kloosterman sums'
u={'c':'https://api.crossref.org/works?query.title='+p.quote(title)+'&rows=30','oa':'https://api.openalex.org/works?search='+p.quote(title)+'&per_page=30','ax':'https://export.arxiv.org/api/query?search_query=all:Niho&sortBy=submittedDate&sortOrder=descending&max_results=100','ai':'https://aixiv.online/api/v1/search?q=Niho','z':'https://zenodo.org/api/records?q=%22Niho%22&size=100','oai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','wp':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','ls':'https://mathdiscoveries.org/','iis':'https://isitsolved.com/open/IIS-O-0293','erd':'https://www.erdosproblems.com/search?q=Niho','catalog':'https://www.erdosproblemaday.com/','db':'https://mathdb.com/p/346968/niho-s-five-value-conjecture-for-crosscorrelation-spectra','t':'https://dblp.org/pid/93/1033.html'}
for k,n in [('hl','2407.16072'),('yao','2610.34010'),('codes','2611.30443'),('le','2006.15726')]:
 u[k+'.pdf']='https://arxiv.org/pdf/'+n
 u[k+'.abs']='https://arxiv.org/abs/'+n
 u['ss'+k]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+n+'/citations?fields=title,year,abstract,externalIds&limit=1000'
for i,q in enumerate(['"Niho" "decimation"','"Niho type"','"Niho" "Helleseth"','"four-valued" "cross-correlation"','"Dobbertin" "Felke"','"Niho" "four"','"4-valued" "Niho"','"Niho" "crosscorrelation"','"2407.16072"','"unit circle" "Niho"','"Niho" "exponent"']):
 for k,url in [('datacite','https://api.datacite.org/dois?page%5Bsize%5D=100&query='),('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q=')]:
  u[k+str(i)]=url+p.quote(q)
u={k:v for k,v in u.items() if not k.endswith((".pdf",".abs"))}
exec('def go'+open('../dob/get.py').read().split('def go',1)[1].replace('timeout=18','timeout=35'))
if pathlib.Path('c').exists():
 try:
  for k in json.load(open('c'))['message']['items'][:3]:
   print(k['DOI'],k.get('title'))
   if 'ickson' in k.get('title',[''])[0]:
    go(('ssdf','https://api.semanticscholar.org/graph/v1/paper/DOI:'+k['DOI']+'/citations?fields=title,year,abstract,externalIds&limit=1000'))
    go(('df','https://api.openalex.org/works/https://doi.org/'+k['DOI']))
    if pathlib.Path('df').exists():go(('refs','https://api.openalex.org/works?filter=cites:'+json.load(open('df'))['id'].split('/')[-1]+'&per_page=200'))
    break
 except Exception as e:print(type(e),e)
from pypdf import PdfReader
for f in pathlib.Path().glob('*.pdf'):
 try:f.with_suffix('.txt').write_text('\n'.join(t.extract_text() for t in PdfReader(f).pages))
 except Exception as ex:print(f,ex)
