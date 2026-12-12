from pathlib import Path
from sys import path
path.insert(0,"scripts")
from check_readme_verification import parse_results

base = "results/wild-number-complete-graphs"
def rewrite(file, old, new):
    p = Path(file)
    s = p.read_text()
    if s.count(old) != 1:
        raise ValueError((file,old[:55],s.count(old)))
    p.write_text(s.replace(old,new))
def line(file, marker):
    (s,) = (l for l in Path(file).read_text().splitlines() if l.startswith(marker))
    return s

old = Path("README.md").read_text()
pin = "94729409d8ef452d4998e4e6e83ae3c95839bf37"
ext = "https://github.com/NOELOO6/wild-number/tree/"+pin+"#results-by-graph-size"
rewrite("README.md", "The earlier written proof covers every $n\\ge155$.", "The [nine-point argument]("+base+"/order-51/) gives 34 at orders 51 and 52. Together with [Boruszewski's results]("+ext+"), the formula now holds at every order from 47 onward. The earlier written proof here covers every $n\\ge155$.")
assert parse_results(old)==parse_results(Path("README.md").read_text())
f="CONTENTS.md"
rewrite(f,"At orders 43 and 44 and for every $n\\ge155$, under every minimum proper edge colouring","At orders 43 and 44 and for every $n\\ge47$, under every minimum proper edge colouring")
rewrite(f,"[Order-43 proof]("+base+"/order-43/) ·", "[Order-43 proof]("+base+"/order-43/) · [Order-51 proof]("+base+"/order-51/) · [Other orders from 47]("+ext+") ·")
rewrite(f,"cover Conjecture 6.1 at orders 43 and 44 and for `n >= 155`.", "establish Conjecture 6.1 at orders 43, 44, 51 and 52 and for `n >= 155`. The [order-51 argument]("+base+"/order-51/) completes the range from order 47 when combined with [Boruszewski's results]("+ext+").")
rewrite(f,"The smaller orders use a separate argument.", "The smaller orders use separate arguments.")
f=base+"/README.md"
rewrite(f,"# Wild number of complete graphs at orders 43, 44 and n ≥ 155","# Wild number of complete graphs at orders 43, 44 and n ≥ 47")
rewrite(f,"[Order-43 audit](order-43/audit.md) · ", "[Order-43 audit](order-43/audit.md) · [Orders 51 and 52](order-51/) · [Order-51 audit](order-51/audit.md) · ")
rewrite(f, "holds at orders 43 and 44 and for every `n >= 155`.", "holds at orders 43 and 44 and, combining the results below with [earlier work]("+ext+"), for every `n >= 47`.")
rewrite(f,"## The earlier large-order result", """**Orders 51 and 52.** Every minimum proper colouring has wild number 34. The [proof](order-51/) covers the previously missing range for order 51 with a [certificate](order-51/boxes.txt) and [checker](order-51/verify_51.py). The [subdivision bound](surviving-subdivisions.md) also gives a positive density of solutions in the new range. This computer-assisted argument has no independent review. Its [audit](order-51/audit.md) records the sources and limits.

**Combined range.** Krystian Boruszewski's [wild-number project]("""+ext+""") gives orders 47 through 50 and every order from 53 on. The new argument fills the gap at 51 and 52. It uses the same project's frame and cycle estimates, including work credited there to `joint_wild`.

## The earlier large-order result""")
f="docs/lean-status.md"
start="Dawkins–Nappo–Tong–Zimbizi wild-number conjecture at orders 43, 44 and n ≥ "
for file in (f,"scripts/build_site.py"):
    rewrite(file,start+"155",start+"47")
rewrite(f, "The written proof for every `n >= 155` received", "[Orders 51 and 52](../"+base+"/order-51/) have a computer-assisted proof with a separate [checker](../"+base+"/order-51/verify_51.py) and no independent review. [Prior results]("+ext+") cover the other orders from 47 on. The written proof for every `n >= 155` received")
g="docs/verification.md"
title="## Wild number of complete graphs for n ≥ 155"
rewrite(g,title,"""## Wild number of complete graphs at orders 51 and 52

Use the same dependency and build requirements as at order 43. With the clone above, run

```sh
python3 results/wild-number-complete-graphs/order-51/verify_51.py wild-number
```

The [checker](../results/wild-number-complete-graphs/order-51/verify_51.py) checks the integer cover from 1,051 to 1,275 and rebuilds all 187 bounds on twelve intervals. It uses the same pinned commit and no optimizer. The [proof](../results/wild-number-complete-graphs/order-51/) cites the earlier bounds through 1,050 and the finite blocking census as inputs. See the [verification record](../results/wild-number-complete-graphs/order-51/audit.md) for the scope and the [quantitative lemma](../results/wild-number-complete-graphs/surviving-subdivisions.md) for the lower bound on the fraction of successful partitions.

"""+title)
f=".github/workflows/verify.yml"
needle='          python3 '+base+'/order-43/verify_43.py "$RUNNER_TEMP/wild-number"'
rewrite(f,needle,needle+"""
      - name: Check wild numbers at orders 51 and 52
        run: python3 results/wild-number-complete-graphs/order-51/verify_51.py "$RUNNER_TEMP/wild-number" """.rstrip())
f="HISTORY.md"
rewrite(f,"## 12 December 2026 — Wild numbers at orders 43 and 44","## 12 December 2026 — Wild numbers at orders 43, 44, 51 and 52")
rewrite(f,"for every minimum proper colouring at both orders. The [exact count]","for every minimum proper colouring at orders 43 and 44. The [exact count]")
rewrite(f,"This extends the existing partial result. [Issue 155]", """The [order-51 certificate](results/wild-number-complete-graphs/order-51/) gives the sharp value 34 at orders 51 and 52. Together with [earlier results]("""+ext+"""), this gives the conjectured value for every order from 47. Both contributions extend the existing partial result. [Issue 155]""")

