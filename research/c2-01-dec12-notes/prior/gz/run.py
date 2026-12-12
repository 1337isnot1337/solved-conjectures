import concurrent.futures as cf, urllib.parse as u, subprocess,json
q=u.quote
urls=json.loads(r'''{"ma":"https://www.sciencedirect.com/science/article/pii/S0022247X99963783"}''')
queries=["generalized Zalcman","Zalcman","univalent coefficient","Zalcman AND Ma","Zalcman AND univalent","Zalcman AND titles.title:Zalcman AND creators.name:Ma"]
for i,doi in enumerate(["10.1006/jmaa.1999.6378"]):
 urls['c'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 urls['a'+str(i)]='https://api.openalex.org/works/https://doi.org/'+doi
for i,t in enumerate(queries):
 urls['dc'+str(i)]='https://api.datacite.org/dois?query='+q(t)+'&page%5Bsize%5D=100'
 if i>=3:continue
 urls['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q(t)+'&per_page=100'
 urls['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q(t)
 urls['aix'+str(i)]='https://aixiv.online/search?q='+q(t)
 if i==0:urls['arx']='https://export.arxiv.org/api/query?search_query=all:'+q('"'+t+'"')+'&sortBy=submittedDate&sortOrder=descending&max_results=120'
for i,p in enumerate(["2209.10595","2209.11231","2612.08910"]):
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
