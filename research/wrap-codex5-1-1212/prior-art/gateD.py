from pathlib import Path
g=Path("gate.py").read_text()
g=g[:g.index('query=')]+'''rx=r'double[ -]partition|Holroyd.{0,18}Talbot|Talbot.{0,15}Holroyd|Borg.{0,9}Holroyd|complete multipartite|2008.05.052|unanchored'
enc=u.quote_plus
urls={}
doi='10.1016/j.disc.2008.05.052'
urls["oa"]='https://api.openalex.org/works/https://doi.org/'+doi
urls["sem"]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'?fields=title,citations.title,citations.abstract,citations.externalIds,citations.year'
urls["cross"]='https://api.crossref.org/works/'+doi
urls["arb"]='https://export.arxiv.org/api/query?search_query=all:'+enc('"double partition" AND "Borg"')+'&max_results=100'
urls["cro"]='https://api.crossref.org/works?query.title='+enc('Borg Erdős Ko Rado unanchored double partitions')+'&rows=80'
urls["publ"]="https://staff.um.edu.mt/peter.borg/publications/publications.htm"
urls["dblp"]="https://dblp.org/pid/39/6958.html"
for j,x in enumerate(['"double partition" AND "Borg"','"double partitions"','"complete multipartite" AND "Ko-Rado"','"Borg" AND "Holroyd"','"unanchored" AND "partition"','"intersecting" AND "double partition"','"Holroyd" AND "Talbot"','"2008.05.052" AND "Borg"','"disjoint union" AND "multipartite graphs"','prefix:10.83295 AND "Holroyd"','"Borg" AND "Talbot"','"co-chordal" AND "EKR"']):
 urls["dc"+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+enc(x)
for j,x in enumerate(["double partition","complete multipartite","Borg Holroyd","Holroyd","Ko-Rado","2008.05.052"]):
 urls["hex"+str(j)]='https://hexagonmath.org/api/v1/works?per_page=100&q='+enc(x)
 urls["pal"+str(j)]='https://data.palomar-registry.org/api/v1/results?q='+enc(x)
''' + g[g.index('def save'):g.index('for k,s in [(')]+'''for k,s in [(str(i),q) for i,q in enumerate(['"double partition" "Borg" repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards','"Borg" "Holroyd"','"Ko-Rado" "complete multipartite"','"Holroyd" "Talbot" repo:1337isnot1337/solved-conjectures','"Borg" "Holroyd" repo:CGandGameEngineLearner/goldbach-proofs','"2008.05.052" "Borg"','"unanchored double partition"','"2008.05.052" repo:1337isnot1337/solved-conjectures','"Borg" "double partitions"','"disjoint union" "multipartite" "Talbot"'])]+[('personal','"double partitions" "Borg"'),('personal2','"multipartite" "Ko-Rado"'),('personal3','"Holroyd" "EKR"')]:
 save('gh'+k,'gh search/'+('repositories' if k.startswith("personal") else 'issues')+'?per_page=100&q='+enc(s))
'''
Path('runD.py').write_text(g)
