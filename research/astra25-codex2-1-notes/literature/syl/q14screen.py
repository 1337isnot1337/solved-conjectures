import concurrent.futures as cf,subprocess,pathlib,urllib.parse as u,json,re
p=pathlib.Path.cwd()
q=u.quote
src={"guydoi":"https://api.crossref.org/works/10.1080/00029890.1976.11994197","guyprimary":"https://www.tandfonline.com/doi/pdf/10.1080/00029890.1976.11994197","sgh":"https://api.github.com/repos/mathdiscoveries/sylver-coinage-openings/git/trees/HEAD?recursive=1","shread":"https://raw.githubusercontent.com/mathdiscoveries/sylver-coinage-openings/HEAD/README.md","shpaper":"https://raw.githubusercontent.com/mathdiscoveries/sylver-coinage-openings/HEAD/paper/main.tex","four2023":"https://math.colgate.edu/~integers/xg2/xg2.pdf","u4":"https://sicherman.net/sylver/4.html","guy20":"https://sicherman.net/sylver/20q.html","boyers":"https://math.colgate.edu/~integers/yg2/yg2.pdf","siche":"https://sicherman.net/sylver/news.html","arx14":"https://export.arxiv.org/api/query?search_query=all:%22sylver%20coinage%22&sortBy=submittedDate&sortOrder=descending&max_results=100","sq14":"https://api.semanticscholar.org/graph/v1/paper/search/bulk?query=%22Sylver%20Coinage%22&fields=title,year,abstract,externalIds","oa14":"https://api.openalex.org/works?filter=title.search:sylver%20coinage&per_page=100","oa14b":"https://api.openalex.org/works/https://doi.org/10.1080/00029890.1976.11994197","dc14a":"https://api.datacite.org/dois?query=%22Sylver%20Coinage%22&page%5Bsize%5D=100","pal14":"https://data.palomar-registry.org/api/v1/results?q=Sylver%20Coinage","hex14":"https://hexagonmath.org/api/v1/works?q=Sylver%20Coinage&per_page=100","hug14":"https://mathdiscoveries.org/results/sylver-coinage-openings","openmath14":"https://raw.githubusercontent.com/openai/math/main/CONTENTS.md","alm14":"https://api.github.com/repos/iimizu/ai-math-results/releases?per_page=100"}
for i,t in enumerate(['"4-pairs" AND "coinage"','"Sylver" AND "limit" AND "Conway"','"Sylver Coinage" AND ("Boyers" OR "Guy" OR "4")','"Conway" AND "coinage"','"11994197" AND "Guy"','"coinage" AND "Warner"','"Sylver Coinage" AND "strategy"']): src['dq14'+str(i)]='https://api.datacite.org/dois?query='+q(t)+'&page%5Bsize%5D=100'
for i,t in enumerate(['10.1080/00029890.1976.11994197','10.1080/00029890.2020.1785254','10.5281/zenodo.13909213','10.5281/zenodo.7859047']):
 src['ss14c'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+t+'/citations?fields=title,abstract,externalIds,publicationDate&limit=1000'
def one(item):
 k,url=item
 a=subprocess.run(['curl','--retry','1','-sSL','--max-time','40','-o',k,'-w','%{http_code}',url],capture_output=True)
 if a.stdout!=b'200':print(k,a.stdout.decode(),flush=True);return
 raw=(p/k).read_bytes()
 if raw.startswith(b'%PDF'):
  import pymupdf
  with pymupdf.open(k,filetype='pdf')as d:(p/(k+'.txt')).write_text(''.join(z.get_text()for z in d))
  print(k,'pdf',len(raw),flush=True);return
 data=raw.decode('utf-8','ignore')
 try:d=json.loads(data)
 except:d={}
 if k=='sgh':print(k,'paper',[z['path'] for z in d['tree'] if z['path'].endswith(('.tex','.pdf'))][:10],flush=True)
 elif k.startswith(('dq14','dc14')):print(k,len(d['data']),[t['id']for t in d['data']if 'sylver' in str(t['attributes']['titles']).lower()],flush=True)
 elif k.startswith(('sq14','ss14c')):print(k,[t.get('citingPaper',t).get('title') for t in d['data']][:28],flush=True)
 elif k=='oa14':print(k,[v['title'] for v in d['results']],flush=True)
 else:print(k,len(raw),len(re.findall('(?i)sylver|coinage|4.pair|11994197|mod.4',data)),flush=True)
with cf.ThreadPoolExecutor(3)as ex:list(ex.map(one,src.items()))
