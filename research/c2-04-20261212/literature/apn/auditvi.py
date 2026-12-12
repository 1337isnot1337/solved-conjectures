from prior import *
z={}
ts=['"2510.12008"', '"APN" "Deryck"', '"APN" "Reed-Muller"','"APN" "bent components"', '"APN" "non-bent"', '"quadratic APN" "spectra"','"quadratic APN" "partition"','"APN" "Kasami-Tokura"']
for i,t in enumerate(ts):
 for lab,form in [('dc','https://api.datacite.org/dois?query={}&page%5Bsize%5D=100'),('hex','https://hexagonmath.org/api/v1/works?q={}&per_page=100'),('pal','https://data.palomar-registry.org/api/v1/results?q={}'),('oa','https://api.openalex.org/works?search={}&per_page=50&select=title,doi,id'),('cr','https://api.crossref.org/works?query.bibliographic={}&rows=30&select=title,DOI,created')]:
  z['v'+lab+str(i)]=form.format(q(t if lab!='dc' else t.replace('" "', '" AND "')))
z.update({'vss':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2510.12008/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','vax':'https://arxiv.org/abs/2510.12008','vau':'https://lukaskoelsch.de/','vhex':'https://aixiv.online/search?q=quadratic+APN','vval':'https://api.datacite.org/dois?query='+q('prefix:10.83295 AND "quadratic APN"')})
run(z)
grp='repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards repo:1337isnot1337/solved-conjectures '
for i,t in enumerate(['"2510.12008"','"Walsh spectra" "APN"','"bent components"','"Deryck" "APN"','"APN" "partition"','"2510.12008" in:readme','"bent components" "APN" in:readme']):
 get(('vgh'+str(i),'gh search/'+('issues?q='+q(grp+t) if i<5 else 'repositories?q='+q(t))+'&per_page=100'))
 time.sleep(3)
