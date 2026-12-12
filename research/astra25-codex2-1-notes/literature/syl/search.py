import pathlib,os,subprocess,urllib.parse as u,concurrent.futures as cf,json,re,logging
from html import unescape
d=pathlib.Path(os.environ['D'])/'syl'
q=u.quote
pairs=dict(conway='https://oeis.org/A248380/a248380.pdf',oeis='https://oeis.org/A248380/internal',news='https://sicherman.net/sylver/news.html',questions='https://sicherman.net/sylver/20q.html',tables='https://sicherman.net/sylver/6-16Tables.pdf',library='https://sicherman.net/sylver/',quiet='https://math.colgate.edu/~integers/cg2/cg2.pdf',four='https://math.colgate.edu/~integers/yg2/yg2.pdf',hughes='https://mathdiscoveries.org/results/sylver-coinage-openings',uq='https://uq.stanford.edu/question/19',gaudin='https://api.datacite.org/dois/10.5281/zenodo.24244923',zhang='https://raw.githubusercontent.com/Winston6399/sylver-coinage-16-42-70/HEAD/paper/main.tex',cilibrasi='https://raw.githubusercontent.com/rudi-cilibrasi/sylver-coinage/HEAD/README.md',arxiv='https://export.arxiv.org/api/query?search_query=all:%22sylver%20coinage%22&max_results=100',crossref='https://api.crossref.org/works?query.title=Sylver%20Coinage&rows=50',openalex='https://api.openalex.org/works?search=%22Sylver%20Coinage%22&per_page=100',semantic='https://api.semanticscholar.org/graph/v1/paper/search/bulk?query=Sylver%20Coinage&fields=title,year,abstract,externalIds',wikipedia='https://en.wikipedia.org/wiki/Sylver_coinage',ai='https://www.ulam.ai/research/sylver-coinage.pdf',formal='https://www.theoremdb.org/search?q=sylver')
for i,t in enumerate(['"sylver coinage"','"Sylver" "16"','"A248380"','creators.name:Conway AND "coinage"','"Sylver Coinage" "16"','"coinage" "opening"','"Conway" "coinage"']):pairs['dc'+str(i)]='https://api.datacite.org/dois?query='+q(t)+'&page%5Bsize%5D=100'
for i,t in enumerate(['Sylver Coinage','A248380','Sylver']):
 pairs['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q(t)
 pairs['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q(t)+'&per_page=100'
def fetch(pair):
 name,url=pair; a=d/name
 r=subprocess.run(['curl','--retry','1','--retry-delay','1','--max-time','55','-sSL','-o',str(a),'-w','%{http_code}',url],capture_output=True)
 print(name,r.stdout.decode(),a.stat().st_size if a.exists() else -1,flush=True)
 if r.stdout!=b'200':return
 raw=a.read_bytes()
 if raw.startswith(b'%PDF'):return
 text=raw.decode('utf-8','ignore')
 if '<html' in text.lower():
  text=re.sub('<(script|style)\\b.*?</\\1>',' ',text,flags=re.S|re.I)
  (d/(name+'.txt')).write_text(unescape(re.sub('[ \\t]+',' ',re.sub('<[^>]+>',' ',text))))
 try:j=json.loads(text)
 except:return
 if name.startswith('dc'):ls=[x['attributes']['titles'][0]['title']+' '+x['id']+' '+x['attributes']['created'][:10] for x in j.get('data',[])]
 elif name=='openalex':ls=[(x['title']or'')+' '+x['id']for x in j['results']]
 elif name=='crossref':ls=[','.join(x.get('title',[]))+' '+x['DOI']for x in j['message']['items']]
 elif name=='semantic':ls=[str(x['title'])+' '+x['paperId']for x in j['data']]
 else:return
 (d/(name+'.titles')).write_text('\n'.join(ls))
with cf.ThreadPoolExecutor(4) as pool:list(pool.map(fetch,pairs.items()))
logging.disable(logging.CRITICAL)
import pypdf
for name in ('conway','tables','quiet','four'):
 a=d/name
 if a.exists() and a.read_bytes()[:4]==b'%PDF':(d/(name+'.txt')).write_text('\n'.join(p.extract_text() for p in pypdf.PdfReader(a).pages))
