from pathlib import Path
import os,subprocess,shutil
d=Path(os.environ['D'])/'linear'
target=Path('results/gyarfas-tree-ramsey')
target.mkdir()
def research(name):
    return subprocess.check_output(['git','show','9de74b484ef3db938c0a482b574c603a4056390b:research/gyarfas-tree-ramsey/'+name])
def change(file,old,new):
    p=Path(file)
    s=p.read_text()
    assert s.count(old)==1,(file,old[:48])
    p.write_text(s.replace(old,new))
def before(file,line,addition):
    change(file,line,addition+line)
for doc in ('README.md','AUDIT.md'):
    shutil.copyfile(d/('public-'+doc),target/doc)
(target/'check_linear.py').write_bytes(research('check_linear.py'))
proof=target/'PROOF.md'
s=research('LINEAR.md').decode().split('## Sources, checks and limits')[0]
s=s.replace('[fixed-uniformity bound](POLYNOMIAL.md#small-uniformity)','[fixed-uniformity bound](#7-the-auxiliary-graph-bound)')
s=s.replace('[previous uniform polynomial bound](POLYNOMIAL.md)','[previous uniform polynomial bound](https://github.com/1337isnot1337/solved-conjectures/blob/0075babc110d4c0e6d1d72ec1d32eb2489b1ff8a/research/gyarfas-tree-ramsey/POLYNOMIAL.md)')
s+=r'''## 7. The auxiliary graph bound

This is the application of [Bohman, Frieze and Mubayi, proof of Theorem 7](https://homepages.math.uic.edu/~mubayi/papers/FinalHypchrom.pdf#page=12) used in Section 1. Take $T_k=T$ and for $`j=k,\ldots,2`$ form $T_{j-1}$ by removing a leaf edge from $T_j$ and its $r-1$ private vertices. Let $u_j$ be the remaining vertex of that edge. Such a leaf exists by taking an edge farthest from a root edge in the incidence tree.

Work separately in each label, starting with its $T_k$-free hypergraph. Suppose the current hypergraph contains no $T_j$. Mark every vertex $x$ that occurs as the image of $u_j$ in some copy of $T_{j-1}$. For each marked vertex choose such a copy and direct an arc from $x$ to each of its other vertices. Every current edge through $x$ must contain at least one other vertex of this copy. Otherwise it would restore the deleted leaf and produce $T_j$. Remove all marked vertices. The remaining hypergraph contains no $T_{j-1}$.

After the last step no edge remains, so every original edge contains an arc. Each vertex issues arcs at most once per label and at most $`(r-1)(k-1)`$ of them that time. The undirected union of the arcs over all labels has average degree at most $`2t(r-1)(k-1)`$ in every induced subgraph. Successively remove a vertex of at most this degree and color in reverse order. This proves the claimed weak coloring bound.

See [sources and author checks](AUDIT.md) for the comparison with earlier results, the finite checks and the scope of the open question.
'''
proof.write_text(s)
before('README.md','- [Blitvić–Kammoun–Steingrímsson packing cutoff question]',r'''- [Tree chromatic Ramsey numbers](results/gyarfas-tree-ramsey/). For every uniform tree with $k$ edges and $t$ edge colors, $`\chi(T,t)\le 2+32tk^5`$ independently of the edge size. The absolute $O(tk)$ bound remains open.
''')
before('CONTENTS.md','- **Blitvić–Kammoun–Steingrímsson packing cutoff question.',r'''- **Tree chromatic Ramsey numbers (partial).** For every uniform tree with $`k\ge2`$ edges, $t$ edge colors and at most $b$ shared vertices on each edge, $`\chi(T,t)\le2+32tb^2k^3`$ independently of the edge size. [Theorem](results/gyarfas-tree-ramsey/) · [Proof](results/gyarfas-tree-ramsey/PROOF.md) · [Source and checks](results/gyarfas-tree-ramsey/AUDIT.md)
''')
before('docs/lean-status.md','## Heinig’s Andrásfai bipartification conjecture\n',r'''## Tree chromatic Ramsey numbers (partial)

[Written proof](../results/gyarfas-tree-ramsey/PROOF.md) of a bound linear in the number of edge colors and polynomial in the tree size. [Finite checks and author audit](../results/gyarfas-tree-ramsey/AUDIT.md). No independent review or Lean formalization.

''')
before('docs/verification.md','## Heinig’s Andrásfai bipartification conjecture\n',r'''## Tree chromatic Ramsey numbers

Run `python3 results/gyarfas-tree-ramsey/check_linear.py` with assertions enabled. It checks schedules of directed pair requests on up to four vertices and the exact conditioning bounds through tree size 14. See the [audit](../results/gyarfas-tree-ramsey/AUDIT.md#reproduction) for the counts and the [proof](../results/gyarfas-tree-ramsey/PROOF.md) for the general argument.

''')
before('.github/workflows/verify.yml','      - name: Check the triangle-free occupancy score and conditional star laws\n','''      - name: Check tree chromatic Ramsey charge transfers and conditioning bounds
        run: python3 results/gyarfas-tree-ramsey/check_linear.py
''')
change('HISTORY.md','# History\n\n',r'''# History

## 12 December 2026 — Tree chromatic Ramsey numbers

The [uniform bound](results/gyarfas-tree-ramsey/) is linear in the number of edge colors and polynomial in the number of tree edges. The [question of Gyárfás, Riasanovsky and Sherman-Bennett](https://users.renyi.hu/~gyarfas/Cikkek/176_disc_10594.pdf#page=3) asks for linear dependence on both. This is an unranked partial result.

''')
