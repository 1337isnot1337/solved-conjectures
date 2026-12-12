from prior import *
urls={'paper':'https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i2p18/pdf/','pre':'https://arxiv.org/pdf/1705.06068','abs':'https://arxiv.org/abs/1705.06068','diam':'https://arxiv.org/abs/1707.04247','auth':'https://homepages.warwick.ac.uk/staff/Joao.Girao/','val':'https://api.datacite.org/dois?query='+q('prefix:10.83295 AND "path-pairable"'),'cr':'https://api.crossref.org/works/10.37236/7291'}
for i,t in enumerate(['"path-pairable"','"path pairability"','"terminal pairability" planar','"1705.06068"','"Girão" "Mészáros" "Popielarz"','"path-pairable" planar']):
 for lab,form in [('dc','https://api.datacite.org/dois?query={}&page%5Bsize%5D=50'),('hex','https://hexagonmath.org/api/v1/works?q={}&per_page=100'),('pal','https://data.palomar-registry.org/api/v1/results?q={}'),('oas','https://api.openalex.org/works?search={}&per_page=20&select=title,doi,id'),('cr','https://api.crossref.org/works?query.bibliographic={}&rows=15&select=title,DOI,created')]:
  urls[lab+str(i)]=form.format(q(t if lab!='dc' else t.replace('" "', '" AND "').replace(' planar',' AND planar')))
for i,t in enumerate(['DOI:10.37236/7291','arXiv:1705.06068']):
 urls['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/'+t+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 urls['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/'+t.replace('DOI:','').replace('arXiv:','10.48550/arXiv.')
run(urls)
for i in range(2):
 p0=b/('oa'+str(i))
 if p0.exists():
  v=json.load(open(p0));k=v['id'].split('/')[-1];print(k,v['title'],v['cited_by_count'])
  run({'cite'+str(i):'https://api.openalex.org/works?filter=cites:'+k+'&per_page=200&select=title,id,publication_date,doi,abstract_inverted_index'})
