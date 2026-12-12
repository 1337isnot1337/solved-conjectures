import urllib.parse as u,json,concurrent.futures as cf,subprocess
q=u.quote
queries=['"word-representable"','"word-representability"','"Kitaev" AND "representation number"', '"semi-transitive" AND graphs','"apex crown"', 'creators.name:Kitaev AND "representable"', 'creators.name:Zantema AND "crown"', 'creators.name:Pyatkin AND "representation number"','"representation number" AND "uniform"','"word-representable graphs" AND prefix:10.83295', '"word-representable graphs" AND "multiplicity"']
urls={f'dc{i}':'https://api.datacite.org/dois?query='+q(query)+'&page%5Bsize%5D=100&sort=-created' for i,query in enumerate(queries)}
urls.update({f's{i}':'https://api.semanticscholar.org/graph/v1/paper/arXiv:'+p+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000' for i,p in enumerate(['1501.07108','1705.05924','2609.35842','1808.01215'])})
urls.update(oa='https://api.openalex.org/works?search=word-representable%20graphs&sort=publication_date:desc&per_page=100',ax='https://export.arxiv.org/api/query?search_query=all:%22word-representable%22&sortBy=submittedDate&sortOrder=descending&max_results=50',agkp='https://arxiv.org/pdf/1808.01215', mathdb='https://mathdb.com/p/340004/the-apex-crown-graph-extremal-representation-number-conjectu', kr='https://api.github.com/repos/AlecKriebel/Math/pulls/957', fc='https://api.github.com/repos/google-deepmind/formal-conjectures/pulls/10174', oma='https://lefttosolve.com/p/wp-representation')
def get(item):
 n,url=item
 status=subprocess.run(['curl','-LsS','--max-time','28','-o',n,'-w','%{http_code} %{size_download}',url],capture_output=True,text=True)
 print(n,status.stdout,status.stderr[:100],flush=True)
with cf.ThreadPoolExecutor(2) as p:list(p.map(get,urls.items()))
