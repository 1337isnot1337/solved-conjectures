from prior import *
groups=['repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards repo:graph-theory-AI/graph-conjectures repo:graph-theory-AI/Graph-Theory-LLM-Proofs repo:1337isnot1337/solved-conjectures']
queries=[prefix+' '+s for prefix in groups for s in ['"2406.12118"','"1-intersection graph"','"Blázsik"']]+['repo?"1-intersection graph" hypergraph','repo?"Blazsik" "Lemons"','"Blázsik" "Lemons" hypergraph']
for i,t in enumerate(queries):
 get(('gh842'+str(i),'gh search/'+('repositories' if t.startswith('repo?') else 'issues')+'?q='+q(t.removeprefix('repo?'))+'&per_page=100'))
 time.sleep(4)
