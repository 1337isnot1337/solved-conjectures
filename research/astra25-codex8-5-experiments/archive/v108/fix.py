from pathlib import Path
import sys
base=Path(sys.argv[1])
main=(base/'docs/research-results').is_dir() and sys.argv[2]=='main'
d=base/('docs/research-results' if main else 'research')/'alexandersson-ordered-set-partitions'
p=d/'PROGRESS.md'
s=p.read_text()
assert 'Status (20 November 2026)' in s
s=s[:s.index('**Status')]+r"""**Archived partial results, 12 December 2026.** An external preprint gives the full theorem. [Chengyi Fang, *Zeros of set partitions counted by large blocks*, Chapter 2, Theorem 1](https://zenodo.org/records/25117011/files/partition-zeros.pdf) treats every $`n\ge0`$ and $`j\ge2`$. At shape $`a=1`$, the weight of a partition with $`b`$ blocks is $`b!`$, exactly the number of ways to order all its blocks. The mark counts the blocks of size at least $`j`$. The theorem gives simple negative roots and strict interlacing for every shift from one to $`j`$, including consecutive rows. Constant rows have empty root lists.

The [12 December release](https://github.com/F1Justin/MathLab/releases/tag/partition-zeros-v1.0.0) credits Fang's direction and AI-developed proofs with internal review. We checked the statement, parameter ranges and specialization for [issue #108](https://github.com/1337isnot1337/solved-conjectures/issues/108). We did not independently referee the manuscript or replay its finite checks. The following November work on the two ends of the zero array is earlier and partial. This repository claims no full solution.

"""+s[s.index('On 26 November'):]
s=s.replace(' The full real-rootedness and interlacing conjecture remains open.','')
s=s.replace('## Literature screen and continuation','## November literature screen')
s=s.replace('The [author-maintained current catalogue]', 'The [author-maintained catalogue]').replace('still records this exact all-j conjecture.', 'then recorded this exact all-j conjecture.').replace('Searches by the complete polynomial notation', 'The November searches by the complete polynomial notation')
s=s[:s.index('**Next step:')].rstrip()+'\n'
s=s.replace('Alexandersson conjectures that','Alexandersson conjectured that').replace('Source: [Alexandersson','See [Alexandersson')
s=s.replace('realRootedOpenProblems.htm#set-partitions-and-trees','realRootedOpenProblems.htm#openProblemsSetPartitions')
p.write_text(s)
for name,old,new in [
 ('edge.md','The location of the remaining zeros, including possible nonreal zeros, stays open.','This argument locates only part of the zero set. See the [later external theorem](PROGRESS.md) for all rows.'),
 ('left-edge.md','The zeros in the intervening region remain part of the open conjecture.','The [later external theorem](PROGRESS.md) also covers the intervening zeros.')]:
 p=d/name
 s=p.read_text()
 assert old in s, (name,s[:520])
 p.write_text(s.replace(old,new).replace('realRootedOpenProblems.htm#set-partitions-and-trees','realRootedOpenProblems.htm#openProblemsSetPartitions'))
if main:
 p=base/'HISTORY.md';s=p.read_text()
 i=s.index('## 12 December 2026 — Matched clusters')
 s=s[:i]+"""## 12 December 2026 — Ordered set partitions

The [November estimates for the extreme zeros](docs/research-results/alexandersson-ordered-set-partitions/PROGRESS.md) remain archived as partial results. [Fang's 12 December preprint](https://doi.org/10.5281/zenodo.25117011) gives a full interlacing theorem that includes Alexandersson's ordered case. The ranked catalogue is unchanged.

"""+s[i:]
 p.write_text(s)
