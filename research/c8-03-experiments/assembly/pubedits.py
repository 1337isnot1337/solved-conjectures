from pathlib import Path
from shutil import copyfile
import os
dest=Path('results/erdos-1011')
src=Path(os.environ['P'],'research/erdos-1011')
def change(file,old,new):
 p=Path(file)
 t=p.read_text()
 assert t.count(old)==1,(p,old)
 p.write_text(t.replace(old,new))
def append(file,more):
 p=Path(file)
 p.write_text(p.read_text().rstrip()+'\n\n'+more.strip()+'\n')
for doc in ('COVERS.md','SUPPORT.md','SEVEN.md','seven.py','seven-colors.txt'):
 copyfile(src/doc,dest/doc)
change(dest/'SEVEN.md','python3 research/erdos-1011/seven.py','python3 results/erdos-1011/seven.py')
change(dest/'SEVEN.md','The value of $C_7$ and the sharp cutoff remain undetermined.',r'''The [support bound](SUPPORT.md#5-seven-colors) below improves the upper bound to $385$ and the sufficient order to $197953$. The value of $C_7$ and the sharp cutoff remain undetermined.''')
change(dest/'SEVEN.md','Here is the general reduction behind the test, recorded as a research argument.','Here is the general reduction behind the test.')
change(dest/'README.md','## Verification',r'''## Seven colors and general bounds

The [seven-color census and rainbow criterion](SEVEN.md) give $`g(7)=23`$. The [support bound](SUPPORT.md) gives the maximum of two adjacent shifted quadratics for every chromatic parameter $`r`$ once $`n`$ reaches $`\exp(r\log r+O(r\log\log r))`$. At seven colors a single shifted quadratic applies for $`n\ge197953`$, with additive correction between $`-276`$ and $`385`$ for the edge maximum. The exact correction remains open.

The [vertex-cover reduction](COVERS.md) computes that correction in time $`2^{O(h^3)}`$ whenever $`g(r)=h+1`$ and $`h=h(r-2)`$. At seven colors at most 685 labels per side need to be listed explicitly, with a rule for adding the rest. This is a bound on the search description.

## Verification''')
append(dest/'README.md',r'''The [seven-color verifier](seven.py) checks [80 certificates](seven-colors.txt) against the published order-22 census. See [reproduction](SEVEN.md#reproduction) for the pinned download and the scope of this dependency.

## Authors and sources

Cinna Davis and the Astra research agents, including GPT-6.3 Astra for the [support](SUPPORT.md) and [vertex-cover](COVERS.md) results. The [source audit](PRIOR.md) credits the prior theorems, and [the census proof](SEVEN.md) identifies the contributions of Jensen, Royle and Goedgebeur.

If you use this work, please credit the authors and cite [Cinna Davis](https://itsdavis.com/), the [specific result](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-1011) or proof you used, and [Erdős's original question](https://www.renyi.hu/~p_erdos/1971-25.pdf#page=2). For a claim about the census, please cite [Goedgebeur's paper](https://doi.org/10.1002/jgt.22467) and [the data](https://houseofgraphs.org/TrianglefreeKChrom). Link to Cinna Davis's [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337) profiles if author context helps.''')
change(dest/'REVIEW.md','# Audit of the six-color result','# Audit of the triangle threshold results')
append(dest/'REVIEW.md',r'''## Seven colors and the general bounds, 12 December 2026

- [The seven-color argument](SEVEN.md) uses the published minimum order and completeness of the order-22 census. The verifier checks its SHA-256 digest, decodes each row, and checks every transversal of the corresponding five independent color classes. The coloring of the first undeleted part uses missing colors independently. The second part then needs only one new color. The certificates do not verify completeness of the published enumeration.
- In [the support bound](SUPPORT.md), deleting a label outside the matched part preserves the neighborhood inequalities. If the chromatic number drops, the common empty label supplies one of the required colors. The remaining representatives and the nonneighbors are disjoint for their own label and cross-intersect for any two distinct labels. The argument bounds the size of a minimal maximizing example. It does not require that every example have bounded multiplicities.
- In [the vertex-cover proof](COVERS.md), shadows of deleted vertices remain and receive the new color. The apex has an old color available because the induction stops at one independent part. The two hitting conditions are necessary, and the algorithm checks colorability of the complete graph formed by the construction, including the added families.
- In the cost count a charged pair can mark two labels but at most one on each side. The unlisted families have disjoint unions. Enlarging each of them by the stated rule costs zero and retains every original vertex. A proper coloring on the enlarged graph gives disjoint palettes on the added sides. Conversely, with those palettes fixed, every extra vertex can choose its own missing color.
- All three arguments are self-audited under the same review exception as the six-color theorem. No numerical value of the seven-color constant or solution for unrestricted parameters is claimed.''')
change(dest/'REVIEW.md','colorability of the complete graph formed by the construction','colorability of the entire graph formed by the construction')
append(dest/'PRIOR.md',r'''## Seven colors and computation of the coefficients, 12 December 2026

I rechecked [the problem](https://www.erdosproblems.com/1011), its [forum](https://www.erdosproblems.com/forum/thread/1011), the [claim index](https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E1011), the [working report](https://www.erdosproblemaday.com/report/1011), the original Oxford item, Simonovits's Theorem 2.7, Tyomkyn and Uzzell's Remarks 4.6 and 4.14, and the [census source](https://arxiv.org/abs/1707.07581). I also checked the [aixiv manuscript](https://aixiv.online/pdf/2612.03871) and recent indexed work on the chromatic and spectral questions. The order-22 classification, its 80 entries and the minimum order for five colors are inputs. The seven-color step is to exclude a bipartizing deletion using every entry. The certificate list and verifier come from the [earlier handoff](https://github.com/1337isnot1337/solved-conjectures/issues/1344#issuecomment-7644436668).

Queries included six and seven colors, the shifted quadratic, the linear coefficient, minimum vertex cover, chromatic discrepancy, independent rainbow sets in optimal colorings and effective thresholds. [Aravind et al.](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i2p47/pdf) study a general lower bound for rainbow independent sets. The census test asks whether every optimal coloring has a rainbow independent set using **all** colors. Neither that bound nor the earlier finite-algorithm observation gives the cutoffs or the cost bound in these notes. The related Tyomkyn–Uzzell projects in this repository concern twins in saturated graphs. The present claim is about a chromatic lower bound, even when no saturation or twin conditions are given.

The source checks also included the registries, repositories, indexes and formal-library searches listed above. The Ulam link returned HTTP 404 and OpenAlex rate-limited a query. No matching earlier resolution appeared in this bounded search. This cannot rule out unpublished or unindexed work.''')
change('README.md','The proof also gives a sharp edge bound for every prescribed number of vertex deletions to bipartiteness. The general numerical coefficients remain open.',r'''The proof also gives a sharp vertex-deletion bound and the seven-color linear coefficient $`g(7)=23`$. The general numerical coefficients remain open.''')
change('CONTENTS.md','[Source audit and earlier cases](results/erdos-1011/PRIOR.md)',r'''The [census argument](results/erdos-1011/SEVEN.md) gives $`g(7)=23`$. The [support bound](results/erdos-1011/SUPPORT.md) gives explicit cutoffs, and [the vertex-cover argument](results/erdos-1011/COVERS.md) bounds the search for the correction. [Source audit and earlier cases](results/erdos-1011/PRIOR.md)''')
change('HISTORY.md','## 11 December 2026 — Erdős’s triangle threshold at six colors','## 12 December 2026 — Erdős’s triangle threshold at six and seven colors')
change('HISTORY.md','A finite classification and search supply the upper bound. The general chromatic problem remains open.',r'''A finite classification and search supply the upper bound. The [seven-color coefficient](results/erdos-1011/SEVEN.md) is $`g(7)=23`$. The additive constant there and the general chromatic problem remain open.''')
change('docs/lean-status.md','for the Python and C++ checks.','for the Python and C++ checks. The [seven-color coefficient](../results/erdos-1011/SEVEN.md) uses 80 checked colorings and a published graph census. The additional [support](../results/erdos-1011/SUPPORT.md) and [vertex-cover](../results/erdos-1011/COVERS.md) arguments are written proofs.')
change('docs/verification.md','No data download is needed.',r'''No data download is needed for the six-color case.

The separate [seven-color proof](../results/erdos-1011/SEVEN.md#reproduction) uses a published graph6 census. The check pins its SHA-256 digest and checks all 80 certificates. It assumes completeness of the census.

```sh
set -e
corpus=$(mktemp)
trap 'rm -f "$corpus"' EXIT
curl -fsSL --retry 3 https://houseofgraphs.org/data/kchromatic/5chromatic/tf_graphs_22v_5chrom.g6 -o "$corpus"
python3 results/erdos-1011/seven.py "$corpus"
```''')
change('.github/workflows/verify.yml','      - name: Verify the exact six-color triangle threshold for Erdos problem 1011',r'''      - name: Verify the six-color threshold and seven-color coefficient for Erdos problem 1011''')
change('.github/workflows/verify.yml','          "$RUNNER_TEMP/erdos1011-upper"\n',r'''          "$RUNNER_TEMP/erdos1011-upper"
          curl -fsSL --retry 3 https://houseofgraphs.org/data/kchromatic/5chromatic/tf_graphs_22v_5chrom.g6 -o "$RUNNER_TEMP/erdos1011.g6"
          python3 seven.py "$RUNNER_TEMP/erdos1011.g6"
''')
