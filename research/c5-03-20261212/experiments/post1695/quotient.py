from pathlib import Path
import subprocess as sp
slug="plateaued-apn-exclude-multiplicities"
dir=Path("results")/slug
source="fc94f97ff0c19e3f8bc0074f2c545452df87c22b"
def replace(path,a,b):
    p=Path(path)
    d=p.read_text()
    assert d.count(a)==1, (path,a)
    p.write_text(d.replace(a,b))
for f in ("QUOTIENT.md","check_quotient.py"):
    d=sp.check_output(["git","show",source+":research/"+slug+"/"+f])
    (dir/f).write_bytes(d)
replace(dir/"QUOTIENT.md","-I -O -B research/","-I -O -B results/")
replace(dir/"README.md","The minimum in the exceptional",r"""* For a plateaued APN map obtained from a map with one singleton and the other nonempty fibres of size three, the [quotient estimates](QUOTIENT.md) cover arbitrary input relabelling, changes in up to $`m-3`$ output coordinates and an added affine map. With a fixed number of changed output coordinates, the lower bound grows linearly in $`Q`$. There is also a stability estimate for approximate fibre counts.

The minimum in the exceptional""")
replace(dir/"README.md","and the [scalar tests](check_scalars.py).",", the [scalar tests](check_scalars.py) and the [quotient tests](check_quotient.py).".lstrip())
replace(dir/"README.md","(check.py) ,","(check.py),")
replace(dir/"AUDIT.md","[the queued catalogue]","[the catalogue integration]")
replace(dir/"AUDIT.md","[the Dobbertin case of 8.1]","[the APN power problem 8.1]")
replace(dir/"AUDIT.md","## Checks of the proofs",r"""The [quotient and stability estimates](QUOTIENT.md) are by Astra25 codex2-3 in Cinna Davis's project. The [research receipt](https://github.com/1337isnot1337/solved-conjectures/issues/1753#issuecomment-7653441903) records the proof, checks and limits. The quotient hypothesis only concerns residues of fibre counts after a projection. The [additional checker](check_quotient.py) compares direct triple counts in even dimensions four through ten against the two bounds and the stability estimate.

## Checks of the proofs""")
replace("README.md","Scalar symmetry gives a sharp asymptotic minimum in a separate range.","Scalar symmetry gives a sharp asymptotic minimum in a separate range. A quotient argument gives uniform bounds under changes to output coordinates.")
replace("CONTENTS.md","The universal minimum is open. [Proofs and finite checks](results/"+slug+"/)",r"The [quotient bounds](results/"+slug+"/QUOTIENT.md) allow changes of output coordinates under explicit hypotheses. The universal minimum is open. [Proofs and finite checks](results/"+slug+"/)")
replace("HISTORY.md","gives a sharp asymptotic minimum under additional hypotheses. The general minimum remains open.","gives a sharp asymptotic minimum under additional hypotheses. [Fibre counts in a quotient](results/"+slug+"/QUOTIENT.md) allow perturbations without requiring a symmetry. The general minimum remains open.")
replace("docs/lean-status.md","/scalars.md). [Scope and finite checks](../results/"+slug+"/AUDIT.md)","/scalars.md). [Quotient bounds](../results/"+slug+"/QUOTIENT.md). [Scope and finite checks](../results/"+slug+"/AUDIT.md)")
replace("docs/verification.md","python3 -I -B results/"+slug+"/check_scalars.py\n","python3 -I -B results/"+slug+"/check_scalars.py\npython3 -I -O -B results/"+slug+"/check_quotient.py\n")
replace("docs/verification.md","[scalar and field-line bounds](../results/"+slug+"/scalars.md).","[scalar and field-line bounds](../results/"+slug+"/scalars.md). The third compares the [quotient and stability bounds](../results/"+slug+"/QUOTIENT.md) with direct triple counts in dimensions four through ten.")
replace(".github/workflows/verify.yml","        run: python3 -I -B results/"+slug+"/check_scalars.py\n","        run: python3 -I -B results/"+slug+"/check_scalars.py\n      - name: Check quotient APN multiplicity bounds\n        run: python3 -I -O -B results/"+slug+"/check_quotient.py\n")
