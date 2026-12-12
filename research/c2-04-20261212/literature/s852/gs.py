from prior import *
group='repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards repo:graph-theory-AI/graph-conjectures repo:graph-theory-AI/Graph-Theory-LLM-Proofs repo:1337isnot1337/solved-conjectures '
queries=[group+s for s in ['"Steiner triple" sail','"monochromatic sail"','"2011.13678"']]+['repo?"Steiner triple" "sail"','repo?"sail" Ramsey','"monochromatic sail" Steiner']
for i,t in enumerate(queries):
 get(('gh'+str(i),'gh search/'+('repositories' if t.startswith('repo?') else 'issues')+'?q='+q(t.removeprefix('repo?'))+'&per_page=100'))
 time.sleep(5)
