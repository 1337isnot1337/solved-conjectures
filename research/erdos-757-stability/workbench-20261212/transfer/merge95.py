from pathlib import Path
from scripts.check_lean_docs import check_document
from scripts.check_readme_verification import parse_results
from subprocess import check_output
import json
def git(*args):
    return check_output(['git',*args],text=True)
d=Path("results/erdos-757-sidon-subsets")
s=Path("../research/research/erdos-757-stability")
for p in map(Path, ("HISTORY.md","docs/verification.md","scripts/build_site.py")):
    a,b=p.read_text().split('<<<<<<< HEAD\n')
    left,b=b.split('=======\n')
    right,c=b.split('>>>>>>> origin/main\n')
    p.write_text(a+right+('\n' if p.suffix=='.md' else '')+left+c)
def edit(p,old,new):
    p=Path(p)
    txt=p.read_text()
    assert txt.count(old)==1,(p,old)
    p.write_text(txt.replace(old,new))
def line(p,key,new):
    p=Path(p)
    old,=[l for l in p.read_text().splitlines() if key in l]
    edit(p,old,new)
def sidon(p,key,fn):
    p=Path(p)
    old,=[l for l in p.read_text().splitlines() if key in l]
    edit(p,old,fn(old))
(d/'CENTRES.md').write_text((s/'CENTRES.md').read_text().replace('THIRTY-THREE.md','PROOF.md'))
with (d/'SOURCES.md').open('a') as out:
    out.write('\n## Several savings at once'+(s/'SOURCES.md').read_text().split('## Several savings at once')[1])
p=d/'README.md'
edit(p,'$131N/240$','$95N/174$')
edit(p,'$7/720$','$5/522$')
edit(p,'The gain in the uniform coefficient over $6/11$ is $1/2640$.','The [simultaneous covering argument](CENTRES.md) raises this to $(95N+57c)/174$ by reserving points on discarded edges before choosing several centres to omit at once.')
edit(p,'[Main Sidon bound](TRANSFER.md)','[Main Sidon bound](CENTRES.md), [first transfer](TRANSFER.md)')
edit(p,'sidon-subsets/TRANSFER.md)','sidon-subsets/CENTRES.md)')
p=d/'REVIEW.md'
sidon(p,'The [transfer](TRANSFER.md)',lambda l:l+"""

The [simultaneous bound](CENTRES.md) uses the earlier transfer estimate at zero slack only. At a high point the new weight forces the two pieces to have weights eleven and eight. The replacement by one edge need not preserve linearity. Only criticality, connectivity and the incidences are used after that change. To avoid spending a slot twice, the proof fixes the witnesses for the redundant edges before assigning the three pairs of any centre. The sharper contact bound uses criticality in the other component after deleting that centre. The new argument requires no further computer classification.""")
sidon("README.md","results/erdos-757-sidon-subsets/",lambda l:l.replace('$131/240$','$95/174$').replace('subsets/TRANSFER.md','subsets/CENTRES.md'))
sidon("CONTENTS.md","results/erdos-757-sidon-subsets/",lambda l:l.replace('$131/240$','$95/174$').replace('[transfer proof]','[simultaneous argument]').replace('subsets/TRANSFER.md','subsets/CENTRES.md').replace('$1/2640$','$1/1914$'))
edit("HISTORY.md","A 131/240 Sidon","A 95/174 Sidon")
sidon("HISTORY.md",'The [Sidon subset bound]',lambda l:l.replace('$131/240$','$95/174$').replace('The [general result]', 'The [simultaneous argument](results/erdos-757-sidon-subsets/CENTRES.md) improves the transfer by $1/6960$. The [general result]'))
sidon("docs/verification.md",'For [the degree-three estimate]',lambda l:l.replace('See the [verification record]','The [simultaneous argument](../results/erdos-757-sidon-subsets/CENTRES.md) uses those same checks. See the [verification record]'))
line("docs/lean-status.md",'| Erdős’s Sidon subset problem |','| Erdős’s Sidon subset problem | Not formalized | Written bound of 95/174. |')
sidon("site/search-aliases.json",'"erdos-757-sidon-subsets":',lambda l:l.replace('"131/240"','"131/240", "95/174"'))
assert Path('docs/lean-status.md').stat().st_size<204800
print('status bytes',Path('docs/lean-status.md').stat().st_size)
assert parse_results(Path('README.md').read_text())==parse_results(git('show','MERGE_HEAD:README.md'))
print('ranked rows unchanged',len(parse_results(Path('README.md').read_text())))
for p in ('HISTORY.md','docs/verification.md','scripts/build_site.py'):
    orig=git('show','MERGE_HEAD:'+p).splitlines()
    edited=iter(Path(p).read_text().splitlines())
    assert all(l in edited for l in orig),p
json.loads(Path('site/search-aliases.json').read_text())
for p in [*d.glob('*.md'),*map(Path,['README.md','HISTORY.md','CONTENTS.md','docs/lean-status.md','docs/verification.md'])]:
    issues=list(check_document(Path.cwd(),p,p.read_text()))
    assert not issues,issues
print("Targeted Markdown passed")

