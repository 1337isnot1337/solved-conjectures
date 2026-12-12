import requests,pathlib,urllib.parse as u,json,concurrent.futures as cf
P=pathlib.Path('files');P.mkdir(exist_ok=True)
q=u.quote
queries=['"triangle-free" AND "bipartization"','"triangle-free" AND "max cut"','"triangle-free" AND "MaxCut"','"Erdős problem 23"','"triangle-free" AND "bipartite" AND "deleting"','creators.name:Ferudun AND cut','prefix:10.83295 AND triangle-free','"Erdos 23" AND triangle-free']
urls={
 'original.pdf':'https://www.renyi.hu/~p_erdos/1988-12.pdf','original2.pdf':'https://combinatorica.hu/~p_erdos/1988-12.pdf',
 'fer2':'https://arxiv.org/abs/2606.28041v2','fer':'https://arxiv.org/abs/2606.28041','fer.pdf':'https://arxiv.org/pdf/2606.28041v2',
 'bcl.pdf':'https://arxiv.org/pdf/2103.14179','ar10':'https://arxiv.org/abs/2609.00210',
 'ep':'https://www.erdosproblems.com/23','epforum':'https://www.erdosproblems.com/forum/thread/23','aiwiki':'https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0023','ulam.pdf':'https://www.ulam.ai/research/erdos23.pdf','hexnew.pdf':'https://hexagonmath.org/pdf/2612.00911v1',
 'epday':'https://erdosproblemaday.com/','zen':'https://zenodo.org/api/records?q='+q('"Erdos problem 23"'),
 'oa':'https://api.openalex.org/works?search=triangle-free%20bipartization&per_page=100','oa2':'https://api.openalex.org/works?filter=doi:10.48550/arxiv.2103.14179',
 'arxiv':'https://export.arxiv.org/api/query?search_query='+q('all:"triangle-free" AND (all:"bipartization" OR all:"max cut" OR all:"bipartite")')+'&max_results=45&sortBy=submittedDate&sortOrder=descending',
 'cr':'https://api.crossref.org/works?query.bibliographic='+q('Erdos Faudree Pach Spencer 1988 how to make a graph bipartite')+'&rows=4',
 's2b':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2103.14179/citations?fields=title,externalIds,abstract,publicationDate&limit=1000',
 's2f':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2606.28041/citations?fields=title,externalIds,abstract,publicationDate&limit=1000',
 'ferhome':'https://github.com/atakanferudun',
 'oindex':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md',
 'hexpaper':'https://hexagonmath.org/api/v1/works/2612.00911/source',
 'pach':'https://cims.nyu.edu/~pach/publications.html',
 'authors':'https://www.renyi.hu/~p_erdos/',
}
for i,x in enumerate(queries):
 urls['dc'+str(i)]='https://api.datacite.org/dois?query='+q(x)+'&page%5Bsize%5D=60'
for i,x in enumerate(['Erdos 23','triangle-free bipartization','triangle-free max cut','Erdős Problem 23','triangle-free']):
 urls['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q(x)+'&per_page=100'
 urls['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q(x)
def get(t):
 k,url=t
 try:
  r=requests.get(url,timeout=35)
  (P/k).write_bytes(r.content)
  print(k,r.status_code,len(r.content),flush=True)
  if k.endswith('.pdf') and r.content.startswith(b'%PDF'):
   import sys,os;sys.path.append(os.environ["W"]+"/.venv/lib/python3.14/site-packages")
   from pypdf import PdfReader
   rd=PdfReader(P/k)
   (P/(k[:-4]+'.txt')).write_text('\n\n'.join(page.extract_text() for page in rd.pages))
 except Exception as e:print(k,str(e)[:125],flush=True)
if __name__=='__main__':
 with cf.ThreadPoolExecutor(4) as ex:list(ex.map(get,urls.items()))
