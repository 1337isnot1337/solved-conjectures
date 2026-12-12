from pathlib import Path
root=Path("research/random-cluster-regular")
p=root/"README.md"
s=p.read_text()
s=s.replace("# The Bencs–Borbényi–Csikvári random-cluster limit for $1\\lt q\\lt2$",r"""# Tutte limits and random-cluster weights below one

**Partial answer to the [Tutte growth question of Bencs and Csikvári](https://arxiv.org/pdf/2105.06798#page=2).** On essentially large-girth regular graphs, the [component interpolation](pressure.md) gives the growth rate for $`0\lt q\lt1`$. A [separate endpoint argument](tutte.md) also gives the exponential rate of the probability that independent edge retention preserves all connected components. Together with the other parameter ranges below and earlier theorems this establishes the Tutte limit for $`x\ge1`$ and $`y\ge0`$. The full Tutte question extends beyond this region.

**Earlier announcement.** In the [Durham Probability Seminar on 2 April 2026](https://www.maths.dur.ac.uk/seminars/pastseminars.html#107968), Márton Borbényi announced work with Ferenc Bencs, Péter Csikvári and Endre Csóka on free energy for $`q>1`$ on locally tree-like regular graphs. We make no priority claim in the overlapping range. The same argument used below one yields the fixed-point formula there up to $`q\lt2`$ and distinguishes it from the angular expression in the original paper. See the [source comparison](AUDIT.md#earlier-announcement-and-scope).""")
s=s.replace("**Written proof and counterexample for [issue 1786]", "## Relation to the random-cluster question\n\n**Written proof and angular counterexample for [issue 1786]")
s=s.replace("Author checks only. No independent review or Lean verification.",r"""Author checks only. No independent review, external refereeing or Lean verification.

## Credit and citation

The proof and checker were written by Worker 12 in the OpenAI Codex research project directed by Cinna Davis. The publication handoff added the comparison with the earlier seminar announcement. Credit Bencs and Csikvári for the Tutte question, and Bencs, Borbényi and Csikvári for the random-cluster question.

If you use this work, please cite [Cinna Davis](https://itsdavis.com/) and the specific [interpolation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/random-cluster-regular/pressure.md), [limit and angular correction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/random-cluster-regular/limit.md), [Tutte result](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/random-cluster-regular/tutte.md) or [checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/random-cluster-regular/check.py) you used. Cite the original papers and announcement for their contributions. When author context helps, link to Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).""")
p.write_text(s)
p=root/"AUDIT.md"
s=p.read_text()
k="## Bounded prior-resolution search"
s=s.replace(k,r"""## Earlier announcement and scope

A further check during the publication handoff changed the priority assessment.

- The [RS&A 2025 abstract in Vienna](https://dmg.tuwien.ac.at/rsa2025/) for Márton Borbényi's talk states an almost-sure result for **random** regular graphs and $`1\le q\le 2`$, with Ferenc Bencs and Péter Csikvári.
- The [Durham seminar archive, 2 April 2026, entry 107968](https://www.maths.dur.ac.uk/seminars/pastseminars.html#107968), lists **Random cluster model on locally tree-like regular graphs** by Borbényi. It describes the free energy on a locally tree-like sequence for $`q>1`$, in ongoing work with Bencs, Csikvári and Endre Csóka. See also [Borbényi's research page](https://www.renyi.hu/~borbenyi/research.html). The abstract gives neither a formula nor a proof to compare with the two printed maxima. This is a prior announcement of the overlapping free-energy result. We make no priority claim in that range.
- The parameter $`0\lt q\lt1`$ and the connectivity endpoint fall outside both announcements. Via $`q=(x-1)(y-1)`$ this supplies the region $`x>1`$, $`y>1`$, $`(x-1)(y-1)\lt1`$, as well as $`x=1`$ and $`y>1`$ by a different argument. The formula for $`1\lt q\lt2`$ follows from the same component interpolation. The distinction between the fixed-point and angular formulas is an additional source correction. The general Tutte conjecture is not claimed here.

The journal article [Bencs and Csikvári, *Evaluations of Tutte polynomials of regular graphs*](https://doi.org/10.1016/j.jctb.2022.08.003) and its [preprint](https://arxiv.org/pdf/2105.06798#page=2) ask about a range of parameters considerably larger than the known rectangle. The [Tutte proof](tutte.md) uses Theorem 1.3 in its stated range and [the random-cluster paper, Theorem 1.1](https://real.mtak.hu/191052/1/s00220-022-04552-1.pdf#page=3) for $`q\ge2`$.

"""+k)
a=s.index('I found no prior resolution')
b=s.index('## Author checks',a)
s=s[:a]+r"""The renewed check included the two authors' questions and the case $`0\lt q\lt1`$, component preservation, connected spanning subgraphs, network reliability, the corrected angle, the authors' seminar records and the current project. The 11 Semantic Scholar citation records for the random-cluster article concerned mixing, the Potts model, Ising models, conductance and random graphs. Additional checks included the Tutte references, the Omega tracker, Principia, Lee Marshall, Mathlib and formal libraries, OMA, Justin Sun Prize submissions, graph and manuscript indexes, Hexagon, Palomar and aiXiv. No matching proof for the range $`0\lt q\lt1`$ or the general connectivity endpoint was located in this bounded search. OpenAlex citing requests were throttled, some repository trees were truncated and intermittent connection failures limited coverage. The search cannot establish priority.

"""+s[b:]

p.write_text(s)
