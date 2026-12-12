from prior import *
refs=['10.1109/TIT.2017.2757938','10.1007/978-3-031-20624-5_15','10.48550/arXiv.2509.02280']
z={'paper':'https://opencryptology.org/2016/143/versions/20190225T172456Z.pdf','core':'https://arxiv.org/pdf/2509.02280','current':'https://isitsolved.com/open/IIS-O-0243','later':'https://eprint.iacr.org/2018/1217.pdf','val':'https://api.datacite.org/dois?query='+q('prefix:10.83295 AND "APN"'),'ax':'https://arxiv.org/search/?query=%22APN+functions%22&searchtype=all&order=-announced_date_first&size=50','pr':'https://eprint-classic.github.io/2026.html'}
for i,t in enumerate(refs):
 z['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+t+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 z['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/'+t
 z['record'+str(i)]='https://api.crossref.org/works/'+t
for i,t in enumerate(['"APN functions" "degree"','"maximal Sidon sets"','"APN" "Budaghyan"','"one-point" "APN"','"almost perfect nonlinear" "degree"']):
 for lab,form in [('dc','https://api.datacite.org/dois?query={}&page%5Bsize%5D=50'),('hex','https://hexagonmath.org/api/v1/works?q={}&per_page=100'),('pal','https://data.palomar-registry.org/api/v1/results?q={}'),('oas','https://api.openalex.org/works?search={}&per_page=20&select=title,doi,id'),('cr','https://api.crossref.org/works?query.bibliographic={}&rows=25&select=title,DOI,created')]:
  z[lab+str(i)]=form.format(q(t if lab!='dc' else t.replace('" "', '" AND "')))
run(z)
for i,t in enumerate(refs):
 p0=b/('oa'+str(i))
 if p0.exists():
  v=json.load(open(p0));k=v['id'].split('/')[-1];print(k,v['title'],v['cited_by_count'])
  run({'cite'+str(i):'https://api.openalex.org/works?filter=cites:'+k+'&per_page=200&select=title,id,publication_date,doi,abstract_inverted_index'})
