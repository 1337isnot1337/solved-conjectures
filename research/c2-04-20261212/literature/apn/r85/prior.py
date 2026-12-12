import pathlib as p, subprocess as sp, sys, urllib.parse as u, json, concurrent.futures as co, time
b=p.Path('audit');b.mkdir(exist_ok=True)
q=u.quote
def get(it):
 label,url=it; out=b/label
 if out.exists() and out.stat().st_size>50:return
 cmd=['gh','api',url[3:]] if url.startswith('gh ') else ['timeout','18','curl','-sSfL','--connect-timeout','8','--max-time','38',url]
 r=sp.run(cmd,capture_output=True)
 if not r.returncode:out.write_bytes(r.stdout)
 else:(b/(label+'.err')).write_bytes(r.stderr[:400]+r.stdout[:100])
 print(label,len(r.stdout),r.stderr[:92].decode(errors='replace'),flush=True)
def run(z):
 with co.ThreadPoolExecutor(3) as ex:list(ex.map(get,z.items()))
def search(n,terms,arxiv):
 z={'ep'+n:'https://www.erdosproblems.com/'+n,'ulam'+n:'https://www.ulam.ai/research/erdos'+n+'.pdf','epa'+n:'https://www.erdosproblemaday.com/report/'+n,'aix'+n:'https://aixiv.online/problems/erdos-'+n,'epai'+n:'https://erdosproblems.ai/problems/'+n,'wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','mathdis':'https://mathdiscoveries.org/','openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','prp'+n:'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/'+n+'.lean','ss'+n:'https://api.semanticscholar.org/graph/v1/paper/arXiv:'+arxiv+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','oaid'+n:'https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+arxiv,'abs'+n:'https://arxiv.org/abs/'+arxiv,'lee':'gh repos/LeeMarshall1113/ai-math-results/releases?per_page=100'}
 for i,t in enumerate(terms):
  for lab,form in [('dc','https://api.datacite.org/dois?query={}&page%5Bsize%5D=50'),('hex','https://hexagonmath.org/api/v1/works?q={}&per_page=100'),('pal','https://data.palomar-registry.org/api/v1/results?q={}'),('oa','https://api.openalex.org/works?search={}&per_page=15&select=title,doi,id'),('cr','https://api.crossref.org/works?query.bibliographic={}&rows=12&select=title,DOI,created')]:
   z[lab+n+'-'+str(i)]=form.format(q(t if lab!='dc' else ' AND '.join(t.split())))
 z['dcval'+n]='https://api.datacite.org/dois?query='+q('prefix:10.83295 AND '+terms[1])
 run(z)
 if (b/('oaid'+n)).exists():
  k=json.load(open(b/('oaid'+n)))['id'].split('/')[-1]
  run({'cites'+n:'https://api.openalex.org/works?filter=cites:'+k+'&per_page=200&select=title,id,publication_date,doi,abstract_inverted_index'})
def ghsearch(n,qs):
 run({'gs'+n+'-'+str(i):'gh search/'+('repositories' if t.startswith('repo?') else 'issues')+'?q='+q(t.removeprefix('repo?'))+'&per_page=60' for i,t in enumerate(qs)})
if __name__=='__main__':
 search('866',['Erdos 866','pairwise sums','Choi Erdős Szemerédi','2605.00040','2609.39314','sums of seven integers'],'2605.00040')
 run({'epclaims':'https://www.erdosproblems.com/forum/thread/866/proof-claims','epwiki':'https://erdosproblems.ai/wiki/problems/additive_combinatorics/E0866/','ss2':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2609.39314/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','oa2':'https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2609.39314','aixiv':'https://aixiv.online/abs/2611.02994','ar2':'https://arxiv.org/abs/2609.39314','oaces':'https://api.openalex.org/works?search=Some%20additive%20and%20multiplicative%20problems%20in%20number%20theory&per_page=5','oalater':'https://api.openalex.org/works?search=pairwise%20sums%20erdos%20choi&filter=from_publication_date:2026-01-01&per_page=100','auth':'gh repos/Woett/Mathematical-shorts/contents','lsearch':'gh repos/LeeMarshall1113/ai-math-results/contents/results','oap':'https://api.openalex.org/works/https://doi.org/10.5281/zenodo.24543678'})
 ghsearch('866',['repo?Erdos866','repo?Erdos 866 sums','repo:the-omega-institute/trureturing "pairwise sums"','repo:the-omega-institute/trureturing "2605.00040"','repo:google-deepmind/formal-conjectures "Erdos 866"','repo:lefttosolve2/open-math-agents "erdos_866"','repo:TheJustinSunPrize/awards "pairwise sums"','repo:1337isnot1337/solved-conjectures "Erdős 866"','repo:1337isnot1337/solved-conjectures "2605.00040"'])
