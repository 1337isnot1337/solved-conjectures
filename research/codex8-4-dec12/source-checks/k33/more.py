exec(open('sweep.py').read().split('with f.ThreadPoolExecutor')[0])
urls={'lm':'https://api.github.com/repos/LeeMarshall1113/ai-math-results/releases?per_page=100','day':'https://erdosproblemaday.com/report/567','oc':'https://api.openalex.org/works?filter=cites:W7141131993','yp.pdf':'https://aixiv.online/pdf/2612.00130','ext.pdf':'https://people.math.ethz.ch/~sudakovb/ramsey-size-linear-graphs.pdf','candidate':'https://raw.githubusercontent.com/neelsomani/gpt-erdos/main/data/solutions/567/candidate_solution.md','fcraw':'https://api.github.com/repos/google-deepmind/formal-conjectures/issues/796'}
for i,key in enumerate(['Erdos 567','Ramsey size-linear','K3,3','Ramsey','2603.25453']):
 urls['pl'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+u.quote(key)
 urls['hx'+str(i)]='https://hexagonmath.org/api/v1/works?q='+u.quote(key)+'&per_page=100'
with f.ThreadPoolExecutor(max_workers=4) as pool:list(pool.map(process,list(urls)))
