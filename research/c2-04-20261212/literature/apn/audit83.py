from prior import *
z={}
ts=['"ortho-derivative"', '"quadratic APN" "nonlinearity"', '"quadratic APN" "components"', '"APN" "exclude parity"','"ortho derivative" "APN"', '"APN" "Thornburgh"']
for i,t in enumerate(ts):
 for lab,form in [('dc','https://api.datacite.org/dois?query={}&page%5Bsize%5D=100'),('hex','https://hexagonmath.org/api/v1/works?q={}&per_page=100'),('pal','https://data.palomar-registry.org/api/v1/results?q={}'),('oa','https://api.openalex.org/works?search={}&per_page=50&select=title,doi,id'),('cr','https://api.crossref.org/works?query.bibliographic={}&rows=30&select=title,DOI,created')]:
  z['nl'+lab+str(i)]=form.format(q(t if lab!='dc' else t.replace('" "', '" AND "')))
z['nlax']='https://arxiv.org/search/?query=ortho-derivative&searchtype=all&order=-announced_date_first&size=50'
z['nlhe']='https://zenodo.org/api/records/24776338'
z['nlhex']='https://aixiv.online/search?q=ortho-derivative'
z['nlval']='https://api.datacite.org/dois?query='+q('prefix:10.83295 AND "ortho-derivative"')
run(z)
grp='repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards repo:1337isnot1337/solved-conjectures '
for i,t in enumerate(['"ortho-derivative"','"nonlinearity" "APN"','"quadratic APN"','"ortho derivative" "APN"','"ortho-derivative" in:readme','"quadratic APN" in:readme language:Lean']):
 get(('nlgh'+str(i),'gh search/'+('issues?q='+q(grp+t) if i<4 else 'repositories?q='+q(t))+'&per_page=100'))
 time.sleep(3)
