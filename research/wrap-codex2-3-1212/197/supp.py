exec(open("screen.py").read().split("D={")[0])
D={'omega':'https://raw.githubusercontent.com/the-omega-institute/trureturing/dev/Problems/erdos-197-order-gadget-all-residues.md','lg':'https://raw.githubusercontent.com/rjwalters/lean-genius/main/research/problems/erdos-197/knowledge.md','om3':'https://api.github.com/repos/lefttosolve2/open-math-agents/contents/reductions/Erdos197.erdos_197.R1.H2.R1.H2.R1.lean','wikip':'https://en.wikipedia.org/api/rest_v1/page/html/List_of_unsolved_problems_in_mathematics'}
with concurrent.futures.ThreadPoolExecutor(3) as e:list(e.map(get,D.items()))
