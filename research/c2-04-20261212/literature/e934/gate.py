from prior import *
z={'epclaims':'https://www.erdosproblems.com/forum/thread/934','epp':'https://www.erdosproblems.com/forum/thread/934/proof-claims','epwiki':'https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0934','arxiv':'https://export.arxiv.org/api/query?search_query=all:%22line%20graph%20diameter%22&max_results=50','aixiv':'https://aixiv.online/abs/2607.02698','cairn':'https://cairn-commons.com/problems/erdos-934','x':'https://x.com/search?q=%22260.7.02698%22%20OR%20%22Erdos%20934%22','brouwer':'https://aeb.win.tue.nl/drg/graphs/M24.html','ref':'https://raw.githubusercontent.com/leanprover-community/mathlib4/master/Mathlib/Combinatorics/SimpleGraph/LineGraph.lean','lee2':'gh repos/LeeMarshall1113/ai-math-results/contents/results','cat':'gh repos/10m-u/open-problems-catalog/git/trees/main?recursive=1','ct':'gh repos/suvrit/count-ex-machina/git/trees/main?recursive=1','Agents':'gh repos/lefttosolve2/open-math-agents/git/trees/main?recursive=1','openaiindex':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','tt':'https://trureturing.org/','gt':'gh repos/graph-theory-AI/graph-conjectures/git/trees/HEAD?recursive=1','gt2':'gh repos/graph-theory-AI/Graph-Theory-LLM-Proofs/git/trees/HEAD?recursive=1','val':'https://api.datacite.org/dois?query=prefix:10.83295%20AND%20934&page%5Bsize%5D=50'}
for t in ('2607.02698','2608.03965','2103.11898','2608.27253'):
 z['pdf'+t]='https://arxiv.org/pdf/'+t
 z['abs'+t]='https://arxiv.org/abs/'+t
 z['ss'+t]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+t+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
run(z)
search('934',['Erdos 934','2607.02698','Kumar Mohar Pragada','truncated Witt graph','line graph diameter','maximizing line subgraphs','strong clique index','253/225','Korsky Moore bound'],'2607.02698')
group='repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards repo:1337isnot1337/solved-conjectures '
for i,t in enumerate(['"Erdős 934"','"erdos-934"','"truncated Witt"','"2607.02698"','"line graph diameter"','"Kumar" "Pragada"','"strong clique index"']):
 get(('gh'+str(i),'gh search/issues?q='+q(group+t)+'&per_page=100'))
 time.sleep(2.3)
for i,t in enumerate(['"Erdos 934"','"erdos934"','"truncated Witt graph"','"strong clique index"','"line graph diameter"']):
 get(('rep'+str(i),'gh search/repositories?q='+q(t)+'&per_page=100'))
 time.sleep(2.3)
z={}
for t in b.glob('rep[0-9]'):
 for d in json.load(open(t))['items']:
  if d['size']<1:continue
  z['repo-'+d['full_name'].replace('/','-')]='https://raw.githubusercontent.com/'+d['full_name']+'/'+d['default_branch']+'/README.md'
run(z)
