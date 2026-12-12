from prior import *
group='repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards repo:graph-theory-AI/graph-conjectures repo:graph-theory-AI/Graph-Theory-LLM-Proofs repo:1337isnot1337/solved-conjectures '
queries=[group+s for s in ['"APN"','"Budaghyan"','"Sidon sets" "maximal"']]+['repo?"APN functions" "degree"','repo?"maximal Sidon"','repo:1337isnot1337/solved-conjectures "TIT.2017.2757938"']
for i,t in enumerate(queries):
 get(('gh'+str(i),'gh search/'+('repositories' if t.startswith('repo?') else 'issues')+'?q='+q(t.removeprefix('repo?'))+'&per_page=100'))
 time.sleep(4)
