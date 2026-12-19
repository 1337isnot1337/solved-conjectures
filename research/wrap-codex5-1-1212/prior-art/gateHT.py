from pathlib import Path
g=Path("gate.py").read_text()
g=g[:g.index('query=')]+'''rx=r'Holroyd.{0,18}Talbot|Talbot.{0,15}Holroyd|0307073|2501.16144|intersecting (?:families of )?independent|Ko.Rado property|Ko.Rado.{0,38}graph'
enc=u.quote_plus
urls={}
for j,arx in enumerate(["math/0307073","2501.16144"]):
 urls["abs"+str(j)]="https://arxiv.org/abs/"+arx
 urls["sem"+str(j)]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+arx+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 urls["oa"+str(j)]="https://api.openalex.org/works/https://doi.org/10.48550/arXiv."+arx.replace("/","")
doi="10.1016/j.disc.2004.08.028"
urls["oa"]='https://api.openalex.org/works/https://doi.org/'+doi
urls["cross"]='https://api.crossref.org/works/'+doi
urls["sem"]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
urls["arb"]='https://export.arxiv.org/api/query?search_query=all:'+enc('"Holroyd" AND "Talbot"')+'&max_results=100'
urls["cro"]='https://api.crossref.org/works?query.title='+enc('Holroyd Talbot Erdős Ko Rado graph conjecture')+'&rows=40'
urls["hurlbert"]="https://glennhurlbert.github.io/research.html"
for j,x in enumerate(['"Holroyd-Talbot"','"Holroyd Talbot"','"EKR" AND "graph"','"intersecting independent"','"Ko-Rado" AND "graphs"','"2501.16144"','"0307073" AND Holroyd','"Holroyd" AND "Talbot"','"Talbot conjecture"','prefix:10.83295 AND "Ko-Rado"','creators.name:Holroyd AND "Ko-Rado"','"Turan ratios" AND "Macdonald"','creators.name:Sra AND Turan','prefix:10.83295 AND "Macdonald"','"Turán-ratios" AND principal']):
 urls["dc"+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+enc(x)
for j,x in enumerate(["Holroyd","Talbot","Ko-Rado","intersecting independent","EKR"]):
 urls["hex"+str(j)]='https://hexagonmath.org/api/v1/works?per_page=100&q='+enc(x)
 urls["pal"+str(j)]='https://data.palomar-registry.org/api/v1/results?q='+enc(x)
''' + g[g.index('def save'):g.index('for k,s in [(')]+'''for k,s in [(str(i),q) for i,q in enumerate(['"Holroyd" "Talbot" repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards','"Holroyd-Talbot"','"Holroyd" "Talbot" "EKR"','"Holroyd" "Talbot" repo:1337isnot1337/solved-conjectures','"Holroyd" "Talbot" repo:CGandGameEngineLearner/goldbach-proofs','"0307073" "Ko-Rado"','"2501.16144"','"principal-specialization comparison" "Sra"','"Sra" "Turán" repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards'])]+[('personal','"Holroyd-Talbot"'),('personal2','"Ko-Rado" "graph"')]:
 save('gh'+k,'gh search/'+('repositories' if k.startswith("personal") else 'issues')+'?per_page=100&q='+enc(s))
save("su","gh repos/suvrit/preprints/git/trees/HEAD?recursive=1")
save("srauser","gh users/suvrit/repos?per_page=100")
'''
Path('runH.py').write_text(g)
