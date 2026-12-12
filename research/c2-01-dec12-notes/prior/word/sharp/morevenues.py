import urllib.parse as u,subprocess,concurrent.futures as cf
q=u.quote
urls=dict(openai='https://raw.githubusercontent.com/openai/math/main/CONTENTS.md', wiki='https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics', wprepr='https://en.wikipedia.org/wiki/Word-representable_graph', kit3='https://pureportal.strath.ac.uk/en/persons/sergey-kitaev/publications/', omega='https://www.trureturing.org/conjectures', mdis='https://mathdiscoveries.org/',eDay='https://erdosproblemaday.com/')
for i,t in enumerate(['word-representable','representation number','semi-transitive','Kitaev']):
 urls['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q(t)+'&per_page=100'
 urls['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q(t)
 urls['aix'+str(i)]='https://aixiv.online/search?q='+q(t)
urls['dc0p2']='https://api.datacite.org/dois?query='+q('"word-representable"')+'&page%5Bsize%5D=100&page%5Bnumber%5D=2&sort=-created'
for i,url in enumerate(['graph-theory-AI/graph-conjectures','graph-theory-AI/Graph-Theory-LLM-Proofs','10m-u/open-problems-catalog','suvrit/count-ex-machina','LeeMarshall1113/ai-math-results','the-omega-institute/trureturing']):
 urls[f'git{i}']='https://api.github.com/repos/'+url+'/git/trees/'+('dev' if i==5 else 'HEAD')+'?recursive=1'
urls['releases']='https://api.github.com/repos/LeeMarshall1113/ai-math-results/releases?per_page=100'
def get(item):
 n,url=item
 status=subprocess.run(['curl','-LsS','--max-time','28','-o',n,'-w','%{http_code} %{size_download}',url],capture_output=True,text=True)
 print(n,status.stdout,status.stderr[:100],flush=True)
with cf.ThreadPoolExecutor(2) as p:list(p.map(get,urls.items()))
