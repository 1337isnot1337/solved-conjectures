from prior import *
z={}
for i,t in enumerate(['"exclude multiplicities"','"plateaued APN"','"2509.02280"','"Mihaila" "Thornburgh"', '"non-bent components" "APN"']):
 for lab,form in [('dc','https://api.datacite.org/dois?query={}&page%5Bsize%5D=60'),('hex','https://hexagonmath.org/api/v1/works?q={}&per_page=100'),('pal','https://data.palomar-registry.org/api/v1/results?q={}'),('cr','https://api.crossref.org/works?query.bibliographic={}&rows=20&select=title,DOI,created')]:
  z['mt'+lab+str(i)]=form.format(q(t if lab!='dc' else t.replace('" "', '" AND "')))
z.update({'mtval':'https://api.datacite.org/dois?query='+q('prefix:10.83295 AND "APN"'),'mtss':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/s12095-026-00908-9/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','mtssv':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2509.02280/citations?fields=title,externalIds,abstract&limit=1000','mtpage':'https://darrion.net/','mtabs':'https://arxiv.org/abs/2509.02280','mtjournal':'https://link.springer.com/article/10.1007/s12095-026-00908-9','mtcrdoi':'https://api.crossref.org/works/10.1007/s12095-026-00908-9','mthe':'https://api.datacite.org/dois/10.5281/zenodo.24776338','mtbent':'https://arxiv.org/pdf/2301.02843'})
run(z)
grp='repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards repo:1337isnot1337/solved-conjectures '
for i,t in enumerate(['"exclude multiplicities"','"plateaued APN"','"2509.02280"','"Mihaila" "Thornburgh"']):
 get(('mtgh'+str(i),'gh search/issues?q='+q(grp+t)+'&per_page=100'))
 time.sleep(3)
