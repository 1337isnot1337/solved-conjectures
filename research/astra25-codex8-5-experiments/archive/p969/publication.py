from pathlib import Path
import subprocess
D="results/erdos-general-position-pinned-distances"
def change(path,old,new):
    file=Path(path)
    s=file.read_text()
    assert s.count(old)==1,(path,old[:90],s.count(old))
    file.write_text(s.replace(old,new))
def after(path,needle,new):
    row,=[x for x in Path(path).read_text().splitlines() if needle in x]
    change(path,row,row+new)
def tab(tree):
    return tree.split(b'\n## Results\n')[1].split(b'\n\n')[0]
change("README.md","A positive gap holds under the stated bounds on isosceles trapezoids and under a weaker bound on reflected-pair multiplicities that permits sparse exceptions.",f"A [concentration theorem]({D}/CONE-EXPANSION.md) gives a positive gap under a slowly growing hereditary trapezoid bound or under a global quadratic bound with a weak three-halves tail on residual pair counts.")
change("README.md","In any growing independent sample from such a sequence, the expected fraction of convex-hull vertices tends to zero.","In growing independent samples the expected hull fraction tends to zero, with a logarithmic bound when the site count tends to infinity first.")
assert tab(Path("README.md").read_bytes())==tab(subprocess.check_output(["git","show","origin/main:README.md"]))
print('ranked results unchanged')
change("CONTENTS.md", f"[Sparse exceptional base pairs]({D}/THIN-EXCEPTIONAL-PAIRS.md)", f"[Sparse exceptional base pairs]({D}/THIN-EXCEPTIONAL-PAIRS.md) · [Active bisector concentration and hull rate, written partial]({D}/CONE-EXPANSION.md)")
change("docs/lean-status.md", f"[full-mass radial decomposition and sampled hull theorem](../{D}/RADIAL-PROFILES-REVIEW.md).", f"[full-mass radial decomposition and sampled hull theorem](../{D}/RADIAL-PROFILES-REVIEW.md). The [active bisector concentration and hull rate](../{D}/CONE-EXPANSION.md) are written partial results with finite checks and no Lean verification.")
after("docs/verification.md", f"Run `python3 {D}/check_radial_profiles.py`", f"\n\nRun `python3 {D}/check_cone_expansion.py` for the [active bisector theorem](../{D}/CONE-EXPANSION.md). The [author audit](../{D}/CONE-EXPANSION-AUDIT.md) identifies which steps are tested by the 6,600 carrier comparisons, 5,040 permutations, nested squares, ball covers and rational exponent checks. The mean gaps are conditional. The logarithmic hull estimate takes the site limit before growing the sample.")
after(".github/workflows/verify.yml",f"python3 {D}/check_radial_profiles.py",f"\n          python3 {D}/check_cone_expansion.py")
after("HISTORY.md", "extend the initial extremal matched-triangle proof",f"\n\n## 12 December 2026 — Active bisectors in Erdős’s site-centered question\n\nThe [concentration theorem]({D}/CONE-EXPANSION.md) weakens both the hereditary trapezoid bound and the residual-pair hypothesis for the one-third mean gap. Under just a fixed global quadratic trapezoid bound it quantifies the sampled hull obstruction. The [author audit]({D}/CONE-EXPANSION-AUDIT.md) records the sources and finite checks. The local question remains open. The supplement has no independent review or Lean verification.")
after(f"{D}/README.md","Generic polygon and polar-array unions", "\n- For every sufficiently large fixed sample parameter, a sequence approaching one third would force high active bisector counts between two sets of positive relative size. The mean gap follows under a slowly growing hereditary trapezoid bound or a global quadratic bound with a weak three-halves tail. The global bound by itself gives a logarithmic rate for vanishing hull fractions when the site count tends to infinity first. [Concentration theorem](CONE-EXPANSION.md) · [Author audit](CONE-EXPANSION-AUDIT.md) · [Finite checks](check_cone_expansion.py)")
change(f"{D}/README.md","Codex derived these partial results in the WadeDavis research session. Independent internal reviews and exact finite checks support the written arguments.","Codex developed the concentration theorem in Cinna Davis’s research session. It has an author audit and finite checks. Codex derived the earlier partial results in the WadeDavis research session, with independent internal reviews and exact checks.")
