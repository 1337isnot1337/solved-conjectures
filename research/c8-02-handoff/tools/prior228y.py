exec(open("prior1508.py").read().split('with F.ThreadPoolExecutor')[0].replace('screen1508','screen228'))
url.clear()
url.update({
'index':'https://users.renyi.hu/~p_erdos/index.pdf',
'primary88':'https://users.renyi.hu/~p_erdos/1988-27.pdf',
'fin59':'https://zenodo.org/api/records/24753679/files/erdos151_n_le_59.pdf/content',
'daf':'https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0151/claims',
'wiki2':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics',
'oa3':'https://api.openalex.org/works?filter=cites%3AW2086357278&per_page=100',
'lee2':'gh:repos/LeeMarshall1113/ai-math-results/git/trees/HEAD?recursive=1',
'gcai':'gh:repos/graph-theory-AI/graph-conjectures/git/trees/HEAD?recursive=1',
'gcllm':'gh:repos/graph-theory-AI/Graph-Theory-LLM-Proofs/git/trees/HEAD?recursive=1',
'10mu':'gh:repos/10m-u/open-problems-catalog/git/trees/HEAD?recursive=1',
'suvrit':'gh:repos/suvrit/count-ex-machina/git/trees/HEAD?recursive=1',
'mathlib':'gh:repos/leanprover-community/mathlib4/git/trees/HEAD?recursive=1'})
with F.ThreadPoolExecutor(max_workers=3) as ex: list(ex.map(save,url))
