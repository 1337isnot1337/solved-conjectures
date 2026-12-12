from pathlib import Path
import concurrent.futures as cf,subprocess,urllib.parse as u,json,re
src={"twenty":"https://sicherman.net/sylver/20q.html","dict":"https://sicherman.net/sylver/glossary.html","puzz":"https://sicherman.net/sylver/","query4":"https://oeis.org/search?fmt=json&q=grundy%20sylver","seq":"https://oeis.org/A046671/internal","seqhist":"https://oeis.org/A046671/history","oeisgh":"https://api.github.com/repos/queelius/oeis/git/trees/HEAD?recursive=1","arx":"https://export.arxiv.org/api/query?search_query=all:%22sylver%20coinage%22&sortBy=submittedDate&sortOrder=descending&max_results=100","oa":"https://api.openalex.org/works?filter=cites:W3088307503&per_page=100","oa2":"https://api.openalex.org/works/https://doi.org/10.1080/00029890.1976.11994197","pal":"https://data.palomar-registry.org/api/v1/results?q=Sylver","hex":"https://hexagonmath.org/api/v1/works?q=Sylver&per_page=100","sich":"https://sicherman.net/sylver/grundy.html","cross":"https://api.crossref.org/works?query.bibliographic=Grundy%20sylver%20coinage&rows=25","mathdisc":"https://mathdiscoveries.org/","epstein":"https://ics.uci.edu/~eppstein/cgt/sylver.html"}
for i,t in enumerate(['"Sylver Coinage" AND "Grundy"','"Sylver" AND "Grundy" AND "Guy"','"11994197"','"Conway" AND "nimber"','"Sylver Coinage"','"Sylver Coinage" AND "omega"','creators.name:Guy AND "coinage"','"G-values" AND "coinage"','"sylver" AND "nim"']): src['dq'+str(i)]='https://api.datacite.org/dois?query='+u.quote(t)+'&page%5Bsize%5D=100'
def one(item):
 k,url=item
 a=subprocess.run(['curl','-sSL','--max-time','32','-o',k,'-w','%{http_code}',url],capture_output=True)
 if a.stdout!=b'200':print(k,a.stdout.decode(),flush=True);return
 data=Path(k).read_text(errors='ignore')
 try:d=json.loads(data)
 except:d={}
 if k=='oeisgh':print(k,'match',[z['path'] for z in d['tree'] if re.search('sylver|A046671|coinage',z['path'],re.I)][:10],flush=True)
 elif k.startswith('dq'):print(k,len(d['data']),[t['id']for t in d['data']if 'sylver' in str(t['attributes']['titles']).lower()],flush=True)
 elif k=='oa':print(k,[v['title'] for v in d['results']],flush=True)
 elif k=='cross':print(k,[v.get('title') for v in d['message']['items']if 'sylver' in str(v.get('title')).lower()],flush=True)
 else:print(k,len(data),len(re.findall('(?i)sylver|coinage|11994197|grundy',data)),flush=True)
with cf.ThreadPoolExecutor(3)as ex:list(ex.map(one,src.items()))
