import concurrent.futures as cf, urllib.parse as u, subprocess,json
q=u.quote
urls=dict(agk='https://cs.uwaterloo.ca/journals/JIS/VOL22/Kitaev/kitaev11.pdf',hefty='https://par.nsf.gov/servlets/purl/10601294',kit='https://personal.strath.ac.uk/sergey.kitaev/word-representable-graphs.html',kit2='https://personal.strath.ac.uk/sergey.kitaev/',kit3='https://pureportal.strath.ac.uk/en/persons/sergey-kitaev/publications/',fc='https://api.github.com/repos/google-deepmind/formal-conjectures/pulls/10174',ll='https://lefttosolve.com/p/wp-representation',kr='https://api.github.com/repos/AlecKriebel/Math/pulls/957',omega='https://www.trureturing.org/conjectures')
queries=['"word-representable"','"representation number" AND "graph"','"semi-transitive"','"word-representability"','"Kitaev" AND "representation number"','"representable" AND "graphs" AND prefix:10.83295','"representation number" AND "crown"','"Kitaev" AND "semi-transitive"','"representable graphs" AND "uniform"']
ps=['1501.07108','1705.05924','2609.35842','0810.0310']
for i,doi in enumerate(['10.48550/arXiv.'+pid for pid in ps]+['10.1016/j.dam.2015.07.033','10.37236/12806','10.1016/j.jcta.2026.106215']):
 urls['c'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 urls['a'+str(i)]='https://api.openalex.org/works/https://doi.org/'+doi
for i,t in enumerate(queries):
 urls['dc'+str(i)]='https://api.datacite.org/dois?query='+q(t)+'&page%5Bsize%5D=100'
 if i>=3:continue
 urls['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q(t)+'&per_page=100'
 urls['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q(t)
 urls['aix'+str(i)]='https://aixiv.online/search?q='+q(t)
 if i==0:urls['arx']='https://export.arxiv.org/api/query?search_query=all:'+q(t)+'&sortBy=submittedDate&sortOrder=descending&max_results=120'
for i,p in enumerate(ps):
 urls['px'+str(i)]='https://arxiv.org/pdf/'+p
 urls['pc'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+p+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
def get(item):
 n,url=item
 status=subprocess.run(['curl','-LsS','--max-time','28','-o',n,'-w','%{http_code} %{size_download}',url],capture_output=True,text=True)
 print(n,status.stdout,status.stderr[:100],flush=True)
with cf.ThreadPoolExecutor(4) as p:list(p.map(get,urls.items()))
for i in range(15):
 try: oid=json.load(open('a'+str(i)))['id'].split('/')[-1]
 except: continue
 get(('ac'+str(i),'https://api.openalex.org/works?filter=cites:'+oid+'&per_page=200'))
