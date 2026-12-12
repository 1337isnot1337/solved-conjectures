from prior import *
grp='repo:graph-theory-AI/graph-conjectures repo:graph-theory-AI/Graph-Theory-LLM-Proofs repo:10m-u/open-problems-catalog repo:suvrit/count-ex-machina repo:lefttosolve2/open-math-agents repo:LeeMarshall1113/ai-math-results repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:TheJustinSunPrize/awards '
for i,t in enumerate(['"2509.02280"', '"Thornburgh"','"APN functions"','"APN-distance"']):
 get(('catalog'+str(i),'gh search/code?q='+q(grp+t)+'&per_page=100'))
 time.sleep(2)
for i,t in enumerate(['"APN inverse"','"inverse function" "Thornburgh"', '"APN-distance"','"APN" "distance"']):
 get(('issue'+str(i),'gh search/issues?q='+q(grp+t)+'&per_page=100'))
 time.sleep(2)
