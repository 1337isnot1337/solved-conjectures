import venues as v
from urllib.parse import urlencode as u
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import json,glob,re
v.f=Path('plim')
a=json.load(open('plim/oa0'));dd=a['doi'].split('doi.org/')[-1]
v.urls={k:x for k,x in json.load(open('plim/sources.json')).items() if k in ('ss0','ee','cross4','arx1','cross1','oa0cited')}
v.urls.update({'oa0cited':'https://api.openalex.org/works?filter=cites:W3135342428&per_page=40&select=id,title,abstract_inverted_index,publication_year','oa1cited':'https://api.openalex.org/works?filter=cites:W4403580073&select=id,title,abstract_inverted_index,publication_year','ss3':'https://api.semanticscholar.org/graph/v1/paper/DOI:'+dd+'/citations?fields=title,year,abstract,externalIds&limit=70','ss4':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2103.03350/citations?fields=title,year,abstract,externalIds&limit=60','cr':'https://api.crossref.org/works/'+dd,'mathdb':'https://mathdb.com/p/365375/odd-length-linear-equations-are-uncommon-over-the-integers','c1':'https://raw.githubusercontent.com/RO-BURa/mono-2x2y-z-lean4/HEAD/README.md','c2':'https://raw.githubusercontent.com/RO-BURa/mono-axay-z-family/HEAD/README.md','auth1':'https://math.ucsd.edu/people/profiles/kevin-costello','ev2':'https://escholarship.org/uc/item/6v3257b1','gh2a':'https://www.google.com/search?q=Costello+Elvin+monochromatic+limit'})
v.urls.pop('gh2a',None)
for i,t in enumerate(['0709.3562','1009.3998','2501.17136','2610.02177','2410.21651','1212.1026','1203.639 0'.replace(' ',''),'2301.10116']):
 if i<5:v.urls['paper'+str(i)+'.pdf']='https://arxiv.org/pdf/'+t
(v.f/'newurls').write_text(json.dumps(v.urls,indent=1))
with ThreadPoolExecutor(4) as ex:list(ex.map(v.get,list(v.urls)))
