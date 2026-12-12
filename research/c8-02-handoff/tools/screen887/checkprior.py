import os
os.chdir('..')
exec(open('prior1508.py').read().split('with F.ThreadPoolExecutor')[0].replace('screen1508','screen887'))
url.clear()
names=['PrincipiaMathOrg/math-solutions','graph-theory-AI/graph-conjectures','graph-theory-AI/Graph-Theory-LLM-Proofs','10m-u/open-problems-catalog','suvrit/count-ex-machina','LeeMarshall1113/ai-math-results','leanprover-community/mathlib4','sandro-roch/proper-conflict-free-coloring','nuki019/pcf-kappa-choosability-lean4','nuki019/pcf-choosability-girth6']
for j,name in enumerate(names):
 url['reg'+str(j)]='gh:repos/'+name+'/git/trees/HEAD?recursive=1'
 if j not in [5,6]:url['read'+str(j)]='gh:repos/'+name+'/readme'
for id in ['2505.04543','2508.20521']:url[id]='https://arxiv.org/pdf/'+id
url.update({'formal':'gh:repos/google-deepmind/formal-conjectures/issues/9984','aiday':'https://erdosproblemaday.com/','author1':'https://www.finki.ukim.mk/en/staff/mirko-petrushevski','aut2':'https://www.fmf.uni-lj.si/en/directory/16179/','aut3':'https://www.math.bgu.ac.il/~caro/','graphorg':'gh:orgs/graph-theory-AI/repos?per_page=100','fork':'gh:repos/aadrianvv/solved-conjectures/contents/research/2026-11-25-target-shortlist/README.md?ref=e273a13686582651524a9e19ad5a0ecebce8cd8e'})
with F.ThreadPoolExecutor(max_workers=3) as ex:list(ex.map(save,url))
