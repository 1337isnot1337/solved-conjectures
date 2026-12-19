exec(open('sweep.py').read().split('with f.ThreadPoolExecutor')[0])
urls={'mix.pdf':'https://aixiv.online/pdf/2612.00276','dem':'https://api.datacite.org/dois/10.5281/zenodo.25081176','wigd.pdf':'https://arxiv.org/pdf/2409.05931','h566.pdf':'https://hexagonmath.org/pdf/2611.00786v1','bgs.pdf':'https://arxiv.org/pdf/2202.10388','mix':'https://aixiv.online/abs/2612.00276','left':'https://lefttosolve.com/p/Erdos567.erdos_567.parts.ii','erdos':'https://www.erdosproblems.com/forum/thread/567/proof-claims'}
for s in ['.R1','.R2','.R2.H1','.R1.H1','.R1.H2.R1','.R1.H2.R1.H1']:
 urls['aux'+s]='https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos567.erdos_567.parts.ii'+s+'.lean'
with f.ThreadPoolExecutor(max_workers=4) as pool:list(pool.map(process,list(urls)))
