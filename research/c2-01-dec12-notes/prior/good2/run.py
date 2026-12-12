import concurrent.futures as cf, urllib.parse as u, subprocess
q=u.quote
urls=dict(opn='https://openproofnetwork.org/problems/goodman-conjecture/',aut='https://www.mathnet.ru/eng/aa788',wikiG='https://en.wikipedia.org/wiki/Goodman%27s_conjecture',aix='https://aixiv.online/search?q=Goodman',arx='https://export.arxiv.org/api/query?search_query=all:%22Goodman%27s%20conjecture%22+OR+all:%22Lyzzaik%22&sortBy=submittedDate&sortOrder=descending&max_results=65')
for i,doi in enumerate(['10.1090/S0002-9947-1948-0023910-X','10.1090/S0002-9939-1978-0460619-7','10.1090/S0002-9939-1995-1242085-7','10.1112/jlms/s2-36.3.436']):
 urls['c'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 urls['a'+str(i)]='https://api.openalex.org/works/https://doi.org/'+doi
for i,t in enumerate(['"Goodman" AND "multivalent"','"Goodman" AND "p-valent"','Lyzzaik AND Styer','"Goodman conjecture"','"Goodman" AND "univalent"']):
 urls['dc'+str(i)]='https://api.datacite.org/dois?query='+q(t)+'&page%5Bsize%5D=65'
for i,t in enumerate(['Goodman','Lyzzaik','multivalent']):
 urls['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q(t)+'&per_page=100'
 urls['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q(t)
urls.update(paper='https://www.ams.org/journals/tran/1948-063-01/S0002-9947-1948-0023910-X/S0002-9947-1948-0023910-X.pdf',det='https://www.ams.org/journals/proc/1978-070-02/S0002-9939-1978-0460619-7/S0002-9939-1978-0460619-7.pdf')
def get(item):
 n,url=item
 status=subprocess.run(['curl','-LsS','--max-time','28','-o',n,'-w','%{http_code} %{size_download}',url],capture_output=True,text=True)
 print(n,status.stdout,status.stderr[:100],flush=True)
with cf.ThreadPoolExecutor(4) as p:list(p.map(get,urls.items()))
import json
for i in range(4):
 try: oid=json.load(open('a'+str(i)))['id'].split('/')[-1]
 except: continue
 get(('ac'+str(i),'https://api.openalex.org/works?filter=cites:'+oid+'&per_page=100'))
