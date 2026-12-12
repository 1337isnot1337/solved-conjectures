from prior import *
ax='2406.12118'
doi='10.1016/j.disc.2025.114810'
z={'ss':'https://api.semanticscholar.org/graph/v1/paper/arXiv:'+ax+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','ssj':'https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','oa':'https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+ax,'oaj':'https://api.openalex.org/works/https://doi.org/'+doi,'abs':'https://arxiv.org/abs/'+ax,'pdf':'https://arxiv.org/pdf/'+ax,'blaz':'https://www.math.u-szeged.hu/~blazsik/publ_eng.html','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','mathdis':'https://mathdiscoveries.org/','openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','lee':'gh repos/LeeMarshall1113/ai-math-results/releases?per_page=100','aix':'https://aixiv.online/','epday':'https://erdosproblemaday.com/','tt':'https://trureturing.org/','cross':'https://api.crossref.org/works/'+doi,'val':'https://api.datacite.org/dois?query='+q('prefix:10.83295 AND "1-intersection"')}
for i,t in enumerate(['"1-intersection graph"','Blázsik Lemons','"one-intersection" hypergraph','"2406.12118"','"1-intersection" hypergraph']):
 for lab,form in [('dc','https://api.datacite.org/dois?query={}&page%5Bsize%5D=50'),('hex','https://hexagonmath.org/api/v1/works?q={}&per_page=100'),('pal','https://data.palomar-registry.org/api/v1/results?q={}'),('oas','https://api.openalex.org/works?search={}&per_page=20&select=title,doi,id'),('cr','https://api.crossref.org/works?query.bibliographic={}&rows=15&select=title,DOI,created')]:
  z[lab+str(i)]=form.format(q(t if lab!='dc' else t.replace('Blázsik Lemons','Blázsik AND Lemons').replace(' hypergraph',' AND hypergraph')))
run(z)
for i in ['oa','oaj']:
 if (b/i).exists():
  k=json.load(open(b/i))['id'].split('/')[-1]
  run({'cite'+i:'https://api.openalex.org/works?filter=cites:'+k+'&per_page=200&select=title,id,publication_date,doi,abstract_inverted_index'})
trees={'omega':'the-omega-institute/trureturing','palomar':'10m-u/open-problems-catalog','sv':'suvrit/count-ex-machina','gc':'graph-theory-AI/graph-conjectures','gp':'graph-theory-AI/Graph-Theory-LLM-Proofs','fc':'google-deepmind/formal-conjectures','leef':'LeeMarshall1113/ai-math-results','mathlib':'leanprover-community/mathlib4','oma':'lefttosolve2/open-math-agents'}
run({l:'gh repos/'+r+'/git/trees/'+('dev' if l=='omega' else 'HEAD')+'?recursive=1' for l,r in trees.items()})
