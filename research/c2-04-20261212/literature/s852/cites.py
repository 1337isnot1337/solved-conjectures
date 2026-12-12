from prior import *
ids=['DOI:10.1002/jcd.21585','DOI:10.1016/j.disc.2022.113182','arXiv:2011.13678']
z={'related':'https://raw.githubusercontent.com/graph-theory-AI/graph-conjectures/main/data/agent_prompts/universal_steiner_triple_systems.md','sarkozy':'https://web.cs.wpi.edu/~gsarkozy/','high':'https://api.crossref.org/works?query.title=Turan%20and%20Ramsey%20numbers%20in%20linear%20triple%20systems&rows=4'}
for i,t in enumerate(ids):
 z['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/'+t+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 z['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/'+t.replace('DOI:','').replace('arXiv:','10.48550/arXiv.')
run(z)
for i in range(3):
 p0=b/('oa'+str(i))
 if p0.exists():
  v=json.load(open(p0));k=v['id'].split('/')[-1];print(k,v['title'],v['cited_by_count'])
  run({'cite'+str(i):'https://api.openalex.org/works?filter=cites:'+k+'&per_page=200&select=title,id,publication_date,doi,abstract_inverted_index'})
