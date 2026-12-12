from pathlib import Path
import subprocess,sys,re
sha=sys.argv[1]
slug='gyarfas-nearly-bipartite'
result=Path('results')/slug
for f in ('PROOF.md','AUDIT.md'):
    s=subprocess.check_output(['git','show',f'{sha}:research/{slug}/{f}'],text=True)
    s=s.replace(f'python3 research/{slug}/',f'python3 results/{slug}/')
    (result/f).write_text(s)
def change(name,old,new):
    p=Path(name);s=p.read_text()
    assert s.count(old)==1,old
    p.write_text(s.replace(old,new))
change(result/'grids.md','This is the family appearing in Gyárfás’s example for sharpness.', 'This is the family underlying [the sharpness example and its correction](PROOF.md#sharpness).')
change(result/'README.md','His [five-by-five example](https://users.renyi.hu/~gyarfas/Cikkek/ar2erdos.pdf#page=7) requires all five deletions.', 'A [modification of his five-by-five grid](PROOF.md#sharpness) requires all five deletions. It subdivides every ordinary grid edge once. The [source note](PROOF.md#why-the-subdivision-convention-matters) explains why subdividing just the horizontal edges fails.')
old,=re.findall('tree/([a-f0-9]{40})/research/gyarfas-nearly-bipartite',(result/'README.md').read_text())
change(result/'README.md',old,sha)
change('HISTORY.md','A change of the contracted trees rules out the last boundary pattern.', 'A change of the contracted trees rules out the last boundary pattern. A [corrected grid example](results/gyarfas-nearly-bipartite/PROOF.md#sharpness) shows that five deletions are necessary.')

