"""Check each credited proof against the mission declaration on the pinned toolchain."""

from pathlib import Path
import re
import subprocess
import sys
import tempfile

PROOFS = Path(__file__).resolve().parent
sys.path.insert(0, str(PROOFS.parent / "prove2me"))

from check_pilot_proof import check_axioms, compile_lean
from sync import ROOT, lean_env


MISSIONS = [
    "soukup-complementary-graph-product/leaf-obstruction",
    "soukup-complementary-graph-product/goal",
    "erdos-arbitrary-cardinal-bipartization/goal",
    "erdos-block-size-multiplicity/goal",
    "ferroni-pagaria-vecchi-type-b/goal",
    "erdos-bounded-blocking-set/goal",
    "multicolor-steiner-sail/linear-threshold",
    "de-berg-sadhukhan-spieksma-stable-domination-threshold/goal",
    "darcais-distinct-right-half-plane-zeros/goal",
    "chern-fu-lin-joint-eulerian/goal",
    "erz-big-descent-schur/goal",
    "fractional-general-position-square-grids/goal",
    "weighted-complement-connectivity/goal",
    "roos-seiringer-kernel/goal",
    "chen-parity-free-exact-one-marker/goal",
    "braun-bruegge-fixed-matching-facets/goal",
    "de-verclos-projective-rigidity/goal",
    "langi-wang-convex-tiling/unbounded-upper-mean",
    "erdos-hajnal-ordinal-square-chromatic/goal",
    "erdos-hammer-838/extremal-density",
    "lambie-hanson-uhrik-disjoint-type-guessing/goal",
    "pula-song-wanless-permanent-threshold/cohesive-below-threshold",
    "steinerberger-flat-torus-length/unstable-length",
    "blitvic-kammoun-steingrimsson-packing-cutoff/goal",
    "erdos-23-vega/sparse-improvement",
    "erdos-85-four-cycle-threshold/goal",
    "fan-interval-riesz-capacity/goal",
    "steinerberger-small-average-eigenfunction-norms/two-sphere-bound",
    "pantone-bona-asymptotic/all-pattern-lengths",
    "han-spherical-harmonic-saturation/goal",
    "langi-wang-convex-tiling/goal",
    "pantone-bona-asymptotic/goal",
    "steinerberger-flat-torus-length/goal",
    "steinerberger-one-sided-delay-rigidity/goal",
    "pula-song-wanless-permanent-threshold/goal",
    "darcais-distinct-right-half-plane-zeros/positive-density-scale",
    "de-berg-sadhukhan-spieksma-stable-domination-threshold/subcubic-barrier",
    "erdos-hajnal-ordinal-square-chromatic/pure-powers",
    "erdos-hajnal-szemeredi-independence/hall-separation",
    "currie-conjecture-19/goal",
    "claesson-dukes-steingrimsson-stack-sorting/goal",
    "malek-subpermanent/proper-degree-equality",
    "erdos-granville-pomerance-spiro/dominant-family-density",
    "builder-blocker-general-position-complexity/goal",
    "akbari-ghandehari-hadian-mohammadian-commuting-graphs/goal",
    "simplex-sphere-cover/goal",
    "tyomkyn-uzzell-twins/goal",
    "random-sumset-progressions/goal",
    "erdos-unit-dyadic/goal",
    "erdos-1033-triangle-degree-sums/goal",
    "soukup-induced-matching-short-orders/goal",
    "bogo-li-pi17-partial-hasse/goal",
    "djellout-yang-hayashi-yoshida-ldp/goal",
    "parashar-gln-regular-principal-series/goal",
    "malek-subpermanent/goal",
    "steinerberger-small-average-eigenfunction-norms/goal",
    "steinerberger-hyperbolic-geodesic-nonattainment/goal",
    "barrett-evans-hall-kempton-dandelion/goal",
    "mobile-general-position-complexity/goal",
    "merlini-sala-sala/goal",
    "wang-yang/goal",
    "multicolor-steiner-sail/goal",
    "bks-tableau-log-concavity/goal",
    "bks-tableau-local-limit/goal",
    "fmp-cylindric/relaxed-seam-counterexample",
    "ferroni-higashitani-early-interior-ehrhart/unbounded-ratio",
    "erdos-611-clique-transversals/induced-biclique-upper-bound",
    "chen-khare-sahi-macdonald/all-rectangular-translates",
    "hegyvari-floor-doubling/rational-ratio",
    "lopez-pouso-segura-bessel/e-negative-decreasing",
    "lopez-pouso-segura-bessel/k-positive-increasing",
    "lopez-pouso-segura-quadrature/eventual-even-failure",
    "meylender-thalmaier-truncated-square/strict-universal-bound",
    "soukup-induced-matching-short-orders/no-short-open-decoder",
    "steinerberger-greedy-fourier/exact-frequency",
    "separable-derangement-limit/slower-than-every-power",
    "pantone-bona-third-largest-terminal/goal",
    "pantone-bona-second-smallest-terminal/goal",
    "pantone-bona-second-largest-terminal/all-pattern-lengths",
    "pantone-bona-second-largest-terminal/goal",
    "dvoretzky-erdos-random-power-series/random-fourier-series-full-dimensional-fibers",
    "dvoretzky-erdos-random-power-series/goal",
    "erdos-503-isosceles/parity",
    "erdos-balanced-dichromatic/goal",
    "erdos-contracted-zeros/goal",
    "erdos-contracted-zeros/erdos-contracted-zeros-monotone",
    "erdos-girth-six-induced/goal",
    "erdos-girth-six-literal/goal",
    "erdos-hajnal-ordinal-pentagon/goal",
    "erdos-hajnal-countable-cliques/goal",
    "erdos-lebesgue-all-orders/goal",
    "erdos-lebesgue-all-orders/erdos-lebesgue-sharp-length",
    "erdos-lebesgue-all-orders/erdos-lebesgue-eventual-bound",
    "erdos-lebesgue-all-orders/erdos-lebesgue-chebyshev",
    "erdos-hajnal-finite-coloring-number/goal",
    "erdos-herzog-piranian-univalent-series/goal",
    "erdos-lemniscate-component-deficit/goal",
    "erdos-limsup-power-sums/goal",
    "erdos-lovasz-simmons-straus-line-crossings/goal",
    "erdos-ney-random-intervals/goal",
    "erdos-revesz-cube-centres-records/erdos-revesz-cube-centres-uniform-law",
    "erdos-revesz-local-time-histogram/goal",
    "erdos-revesz-favourite-sites-polylog/goal",
    "erdos-revesz-longest-head-runs/goal",
    "erdos-three-color-clique-cover-maximum/goal",
    "erdos-three-color-clique-cover-maximum/erdos-three-color-clique-cover-equality",
    "erdos-uniform-dichromatic/goal",
    "chen-khare-sahi-jack/goal",
    "ekhad-zeilberger-unfair-bet/goal",
    "botsford-cycle-spectra/goal",
    "dospolova-germanskov-zaporozhets/goal",
    "gyarfas-sumner-set-defined/goal",
    "fmp-cylindric/goal",
    "johnson-nearly-sidon-blocks/goal",
    "circular-index-complete-minus-edges/goal",
    "pereira-plosker-trumping/goal",
    "novelli-thibon/goal",
    "jandhyala-bounded/goal",
    "rosa-skolem-pivots/goal",
    "poisson-correlations-bounded-gaps/goal",
]


def proof_module(theorem, modules):
    """Prefer a qualified filename when different missions share a theorem suffix."""
    qualified = theorem.replace(".", "_")
    module = qualified if (PROOFS / f"{qualified}.lean").is_file() else theorem.rsplit(".", 1)[-1]
    if module in modules:
        raise ValueError(f"Proof module {module} already used. Give {theorem} its own {qualified}.lean")
    return module


def main():
    with tempfile.TemporaryDirectory(prefix="mission-proofs-") as tmp:
        build = Path(tmp)
        (build / "Definitions").mkdir()
        env = lean_env(build)
        modules = []
        for mission in MISSIONS:
            goal = (ROOT / "missions" / f"{mission}.lean").read_text(encoding="utf-8")
            theorem = re.search(r"^theorem (\S+)\s", goal, re.MULTILINE)[1]
            module = proof_module(theorem, modules)
            source = (PROOFS / f"{module}.lean").read_text(encoding="utf-8")
            print(f"Checking {theorem}", flush=True)
            for name in re.findall(r"^import Definitions\.(\w+)$", goal, re.MULTILINE):
                path = build / "Definitions" / f"{name}.lean"
                if not path.exists():
                    modules.append(f"Definitions.{name}")
                    path.write_bytes((ROOT / "Definitions" / path.name).read_bytes())
                    compile_lean(build, env, path, "-o", str(path.with_suffix(".olean")))
            modules.append(module)
            path = build / f"{module}.lean"
            path.write_text(source, encoding="utf-8")
            compile_lean(build, env, path, "-o", str(path.with_suffix(".olean")))
            # Re-elaborate the original goal outside the proof file. Check the
            # exported constant directly, including every implicit parameter.
            header, statement = re.split(rf"theorem {re.escape(theorem)}\s", goal, maxsplit=1)
            # The statement's colon ends a line, or stands on a one-line statement.
            binders, conclusion = re.split(r":\n|^: |(?<=\)) : ", statement, maxsplit=1)
            body = conclusion.rstrip().removesuffix(":= by sorry")
            target = f"∀ {binders.strip()},\n{body}" if binders.strip() else body
            # A dotted declaration elaborates inside its namespace (e.g. Vector).
            namespace = theorem.rsplit(".", 1)[0]
            audit = build / "Audit.lean"
            audit.write_text(
                f"import {module}\n{header}namespace {namespace}\n"
                f"example : {target} := @_root_.{theorem}\nend {namespace}\n"
                f"#print axioms {theorem}\n", encoding="utf-8")
            try:
                result = compile_lean(build, env, audit, capture_output=True)
            except subprocess.CalledProcessError as error:
                print(error.stdout)
                raise
            check_axioms(result.stdout, theorem)
        # Check that all declarations can coexist, then bound peak replay memory.
        joint = build / "AllMissions.lean"
        joint.write_text("".join(f"import {name}\n" for name in modules), encoding="utf-8")
        compile_lean(build, env, joint)
        for name in modules:
            print(f"Replaying {name}", flush=True)
            subprocess.run(["leanchecker", name], cwd=ROOT, env=env, check=True)


if __name__ == "__main__":
    main()
