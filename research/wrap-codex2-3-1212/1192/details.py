exec(open('screen.py').read().split('D={')[0])
D={'lean-'+s:'https://raw.githubusercontent.com/rjwalters/lean-genius/main/research/problems/erdos-1192/'+s+'.md' for s in ['knowledge','state','problem']}
for s in ['R2.H1','R1.H1','R1.H2.R1.H1','R1.H2.R1.H2','R1','R2']:
 D['oma-'+s]='https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos1192.erdos_1192.'+s+'.lean'
for s in ['2607.11351','2207.12800']:
 D[s+'.pdf']='https://arxiv.org/pdf/'+s
D['cio-pr']='https://raw.githubusercontent.com/conjectures-io/conjectures-contribution/f09936831f1b892a09e0c2ce3325bcbcf7100545/contributions/erdos-1192/da0f753c24cd3050928a0f61f595be5afc0a841ddcdcc5b2c66a3f57c95da24e/sources.md'
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(get,D.items()))
