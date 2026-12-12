from prior import *
urls={'paper':'https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf','paper2':'https://real.mtak.hu/162638/1/98.pdf','paper3':'https://arxiv.org/pdf/2011.13678','abs':'https://arxiv.org/abs/2011.13678','author':'https://users.renyi.hu/~gyarfas/','author2':'https://users.wpi.edu/~gsarkozy/','val':'https://api.datacite.org/dois?query='+q('prefix:10.83295 AND "Steiner triple"')}
for i,t in enumerate(['"Steiner triple systems" sail','"monochromatic sail"','"Ramsey" "Steiner triple systems"','"sail" wicket','"Granath" "Gyárfás"','"sail" "Steiner"','"sail" Ramsey triple systems','"sail" "Sárközy"','"2011.13678"']):
 for lab,form in [('dc','https://api.datacite.org/dois?query={}&page%5Bsize%5D=50'),('hex','https://hexagonmath.org/api/v1/works?q={}&per_page=100'),('pal','https://data.palomar-registry.org/api/v1/results?q={}'),('oas','https://api.openalex.org/works?search={}&per_page=20&select=title,doi,id'),('cr','https://api.crossref.org/works?query.bibliographic={}&rows=15&select=title,DOI,created')]:
  if i>=5 and lab in ('cr','oas'):continue
  urls[lab+str(i)]=form.format(q(t if lab!='dc' else t.replace('" "', '" AND "').replace(' sail',' AND sail').replace(' wicket',' AND wicket').replace(' Ramsey triple systems',' AND Ramsey AND triple AND systems')))
run(urls)
