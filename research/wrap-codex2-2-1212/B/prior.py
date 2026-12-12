s=open('../VC/check.py').read()
a=s[:s.index('z={')]+"""z={'e1':'https://www.erdosproblems.com/734','e2':'https://www.erdosproblems.com/forum/thread/734','e3':'https://www.ulam.ai/research/erdos734.pdf','e4':'https://erdosproblemaday.com/report/734','e5':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/734.lean','p1':'https://arxiv.org/pdf/2610.29846v1','p2':'https://arxiv.org/abs/2610.29846','p3':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2610.29846/citations?fields=title,externalIds,publicationDate,abstract&limit=500'}
for i,q in enumerate(['Erdos 734','Erdős Purdy','line sizes multiplicity','2610.29846','Blitvić Kammoun','packing equivalence']):
 for v,url in [('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q='),('dc','https://api.datacite.org/dois?page%5Bsize%5D=100&query=')]:
  z[v+str(i)]=url+(q if v!='dc' else ('"'+q.replace(' ','" "')+'"'))
"""+s[s.index('def run'):]
exec(a.replace('zakynthinou|conditional mutual information',r'Erd.s.{0,12}Purdy|erdos.?734|packing equivalence|2610\.29846|Block.size multiplicity'))
