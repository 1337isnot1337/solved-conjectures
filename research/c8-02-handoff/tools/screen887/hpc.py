import os
os.chdir('..')
exec(open('prior1508.py').read().split('with F.ThreadPoolExecutor')[0].replace('screen1508','screen887'))
url.clear()
for j,q in enumerate(['"h-conflict-free"','"2505.04543"','"Chuet" "Pirot"','"proper" "conflict-free" "Dai"','"proper" "conflict free" "Ouyang"','"Dai" "h-odd"','"odd coloring" "maximum degree"']):
 url['dw'+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+u.quote(q)
for j,q in enumerate(['"h-conflict-free" in:title,body', '"2505.04543"', '"Chuet" "Pirot" in:body', '"conflict-free" "colouring" repo:1337isnot1337/solved-conjectures','"conflict-free" "coloring" repo:1337isnot1337/solved-conjectures','"Chuet" "Pirot" repo:1337isnot1337/solved-conjectures','"conflict-free" "Ouyang" in:body']):
 url['hgh'+str(j)]='gh:search/issues?per_page=100&q='+u.quote(q)
for j,q in enumerate(['h-conflict-free', 'Chuet Pirot', 'proper h conflict free']):
 for a,b in [('hhex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('hpal','https://data.palomar-registry.org/api/v1/results?q=')]:
  url[a+str(j)]=b+u.quote(q)
url['ss3']='https://api.semanticscholar.org/graph/v1/paper/DOI:10.1002/rsa.70054/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
url['oc3']='https://api.opencitations.net/index/v2/citations/doi:10.1002/rsa.70054'
url['hpcF']='gh:repos/google-deepmind/formal-conjectures/pulls/9985/files'
url.update({'Cdoi':'https://api.crossref.org/works/10.1002/rsa.70054','journal':'https://onlinelibrary.wiley.com/doi/pdf/10.1002/rsa.70054','habs':'https://arxiv.org/abs/2505.04543','aixh':'https://aixiv.online/search?q=h-conflict-free','ph':'https://www.fpirot.com/','hformal':'gh:repos/google-deepmind/formal-conjectures/issues/9984/comments','hpcG':'gh:repos/google-deepmind/formal-conjectures/pulls/9985','hrepo':'gh:search/repositories?q='+u.quote('"h-conflict-free"'),'hx':'https://export.arxiv.org/api/query?max_results=100&sortBy=submittedDate&search_query='+u.quote('all:"h-conflict-free" OR all:"h-odd colouring"')})
with F.ThreadPoolExecutor(max_workers=3) as ex:list(ex.map(save,url))
