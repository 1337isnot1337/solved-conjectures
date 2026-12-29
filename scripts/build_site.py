#!/usr/bin/env python3
"""Build the public reading site from the repository's current Markdown.

Requires Python 3.12+ and Pandoc 3.x. Uses no network and no Python packages.
Mathematics is emitted as native MathML, including the original TeX annotation.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, contextmanager, suppress
from dataclasses import dataclass, field
import html
import functools
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import posixpath
from queue import LifoQueue
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unicodedata
from urllib.parse import quote, unquote, urlsplit
import xml.etree.ElementTree as ET
import zlib


ROOT = Path(__file__).resolve().parents[1]
REPOSITORY = "https://github.com/1337isnot1337/solved-conjectures"
DEFAULT_URL = "https://itsdavis.com/solved-conjectures/"
SITE_NAME = "Solved conjectures"
READER = "markdown+gfm_auto_identifiers+autolink_bare_uris+tex_math_single_backslash+tex_math_dollars+task_lists-smart"
STATUS_LABELS = {
    "full": "Lean: formalized stated result",
    "partial": "Lean: partial formalization",
    "none": "Lean: not formalized",
}


@dataclass(frozen=True)
class ExternalCredit:
    name: str
    url: str
    preparation: str = ""


EXTERNAL_CREDIT = {
    "searles-counterexample": ExternalCredit(
        "@farilyaz",
        f"{REPOSITORY}/pull/1312",
        "The contributor supplied the counterexample, proof and integer certificate.",
    ),
    "babson-steingrimsson-integrality": ExternalCredit(
        "@NSXSHINOBI",
        f"{REPOSITORY}/pull/1268",
        "NSXSHINOBI developed the construction, proof and finite verifier with Codex.",
    ),
    "jin-nebel-unimodality": ExternalCredit(
        "@Krabs-dev",
        "https://github.com/Krabs-dev",
        "Per the paper's AI-use declaration, the proof was found by research agents based on OpenAI Codex (GPT-6.2); "
        "Claude Opus 5.5 and Claude Fable 5.2 assisted with the Lean formalization, review, numerical recomputation and drafting.",
    ),
    "bressoud-goulden-unimodality": ExternalCredit(
        "@Krabs-dev",
        "https://github.com/Krabs-dev",
        "Per the paper's AI-use declaration, the counterexample was found by research agents based on OpenAI Codex (GPT-6.2); "
        "Claude Opus 5.5 and Claude Fable 5.2 assisted with review, computer checks, the Lean formalization and drafting.",
    ),
    "lsy-figure-17-arithmetic-additive": ExternalCredit(
        "@NHLOCAL",
        f"{REPOSITORY}/issues/997",
        "NHLOCAL developed the proof and its Lean formalization with OpenAI ChatGPT (GPT-6.2).",
    ),
    "planar-subtraction-games": ExternalCredit(
        "@NHLOCAL",
        f"{REPOSITORY}/issues/997",
        "NHLOCAL developed the construction and proof with OpenAI ChatGPT (GPT-6.2).",
    ),
    "imark-grundy-three-gap": ExternalCredit(
        "@NHLOCAL",
        f"{REPOSITORY}/issues/997",
        "NHLOCAL developed the theorem and its certificates with OpenAI ChatGPT (GPT-6.2).",
    ),
    "cyclic-additive-steiner-511": ExternalCredit(
        "@NHLOCAL",
        f"{REPOSITORY}/issues/997",
        "NHLOCAL developed the construction with OpenAI ChatGPT (GPT-6.2).",
    ),
    "signed-three-stamp-exceptional-class": ExternalCredit(
        "@NHLOCAL",
        f"{REPOSITORY}/issues/997",
        "NHLOCAL developed the theorem and proof with OpenAI ChatGPT (GPT-6.2).",
    ),
    "bevan-two-coin-asymptotic": ExternalCredit(
        "@NHLOCAL",
        f"{REPOSITORY}/issues/992",
        "NHLOCAL developed the proof and its Lean formalization with OpenAI ChatGPT (GPT-6.2).",
    ),
    "chen-khare-sahi-jack": ExternalCredit(
        "@WadeDavis",
        f"{REPOSITORY}/issues/201",
        "WadeDavis developed the written counterexample with Codex. Leepokai formalized the target and separator, "
        "and WadeDavis with Codex completed the source-generator verification.",
    ),
    "de-verclos-projective-rigidity": ExternalCredit(
        "@adamben04",
        f"{REPOSITORY}/pull/960",
        "Adam Benazouz contributed the full proof. Cinna Davis developed the earlier secant and incidence arguments.",
    ),
    "brown-cameron-stability": ExternalCredit("@adamben04", "https://github.com/adamben04"),
    "fu-tang-han-zeng-gamma": ExternalCredit(
        "@Krabs-dev",
        "https://github.com/Krabs-dev",
        "Per the paper's AI-use declaration, the proof was found by research agents based on OpenAI Codex (GPT-6.2); "
        "Claude Opus 5.5 and Claude Fable 5.2 assisted with review, computer checks, the Lean formalization and drafting.",
    ),
    "frankl-geher-sagdeev-toth-strict-convexity": ExternalCredit("@adamben04", f"{REPOSITORY}/pull/961"),
    "currie-conjecture-19": ExternalCredit(
        "@aadrianvv",
        f"{REPOSITORY}/pull/154",
        "The contributor prepared the proof and checks with Claude Opus 5.5, credited as co-author of the original commit.",
    ),
    "graffiti-pc-318": ExternalCredit(
        "@JesterInABarrel",
        "https://x.com/JesterInABarrel/status/2123233964827812334",
    ),
}
UNRANKED_SUPPLEMENTS = {
    "borg-signed-set-strictness",
    "chow-conjecture",
    "erdos-primitive-sequence",
    "quadratic-apn-mask-bound",
    "chen-diameter-conjecture",
    # Kept as later derivations after a confirmed earlier public resolution.
    "alexandersson-fuss-catalan",
    "benfield-lippard-waring-gap-parity",
    "beringer-conjecture-b",
    "bourin-crossed-heinz",
    "byrne-tait-odd-sidon",
    "cut-family-b",
    "erdos-hajnal-ordinal-square-chromatic",
    "fishburn-polygon-rigidity",
    "fpp-limit-shapes",
    "han-sabag-kostina-hassibi",
    "heim-neuhauser-ordinary-darcais-root",
    "hkm-ehrhart",
    "interleaving-convex-curves",
    "juhnke-lattice-paths",
    "lambie-hanson-uhrik-disjoint-type-guessing",
    "ma-tang-random-subset-sums",
    "mixing-shift-perturbations",
    "nuttall-cumulants",
    "ransford-singular-set",
    "rubel-bounded-entire",
    "sokal-apery-moment-threshold",
    "steinerberger-one-sided-delay-rigidity",
    "tight-seven-speeds",
    "tight-six-speeds",
    "univalent-positive-area-boundary",
    "wang-yang",
    "welton-khudairi-tuite-lower-gp-product",
    "zhang-deletion-values",
}
SCOPE_LABELS = {
    "partial": "Partial result on an open problem",
    "supplement": "Unranked supplement",
    "priority": "Unranked pending priority review",
    "earlier": "Partial result with related outside work",
}
SCOPE_NOTES = {
    "partial": "This entry is a partial result on an open problem. It does not claim a solution of the general conjecture.",
    "supplement": "Unranked supplement to a theorem established in the literature.",
    "priority": "Unranked pending review of an earlier public proof claim.",
    "earlier": "This entry records a partial result. See the result page for outside work on the general question.",
}


def catalogue_scope(slug: str, *, partial_category: str | None = None) -> str:
    if partial_category is not None:
        return "earlier" if partial_category == "Earlier partial results" else "partial"
    if slug in {
        "circuit-systems-unique-union",
        "erdos-197-two-set-permutations",
        "erdos-611-clique-transversals",
        "grekos-order-growth",
        "grekos-typical-order",
    }:
        return "priority"
    return "supplement" if slug in UNRANKED_SUPPLEMENTS else "result"


PARTIAL_CATEGORIES = {
    "erdos-876-reciprocal-threshold": "Number theory, packing and partitions",
    "bukh-zero-sum-sphere": "Graph theory and discrete geometry",
    "quintic-squares": "Number theory, packing and partitions",
    "symmetric-powers-fixed-degree": "Number theory, packing and partitions",
    "alon-erdos-holzman-krivelevich": "Graph theory and discrete geometry",
    "erdos-hajnal-ordinal-pentagon": "Graph theory and discrete geometry",
    "guth-level-components": "Riemannian geometry",
    "quadrangle-lift-eight-cycles": "Graph theory and discrete geometry",
    "erdos-596-edge-ramsey": "Graph theory and discrete geometry",
    "erdos-628-antiprismatic": "Graph theory and discrete geometry",
    "gdn-powers": "Nonnegative matrices",
    "fox-trapezoidal": "Knot theory",
    "pythagorean-averages": "Number theory, packing and partitions",
    "erdos-lovasz-simmons-straus-line-crossings": "Graph theory and discrete geometry",
    "erdos-84-cycle-sets": "Graph theory and discrete geometry",
    "erdos-faudree-rousseau-schelp-tree-splits": "Graph theory and discrete geometry",
    "erdos-kleitman-maximal-unions": "Combinatorics",
    "sidon-four-basis": "Number theory, packing and partitions",
    "erdos-purdy-spherical-triangles": "Graph theory and discrete geometry",
    "erdos-167-fan-gain": "Graph theory and discrete geometry",
    "erdos-450-divisor-windows": "Number theory, packing and partitions",
    "fischler-rivoal-e-values": "Number theory, packing and partitions",
    "erdos-purdy-triangle-shapes": "Graph theory and discrete geometry",
    "ternary-weak-lefschetz": "Commutative algebra",
    "naor-extension-products": "Analysis and geometry",
    "erdos-faudree-subdivided-stars": "Graph theory and discrete geometry",
    "conforti-cornuejols-rank-three": "Combinatorics",
    "abdi-schwarcz-mfmc-test": "Combinatorics",
    "bermond-thomassen-digons": "Graph theory and discrete geometry",
    "erdos-nesetril": "Graph theory and discrete geometry",
    "intersecting-shadow-threshold": "Combinatorics",
    "full-star-matching": "Graph theory and discrete geometry",
    "ramani-port-cost": "Graph theory and discrete geometry",
    "ramani-crown-blocks": "Graph theory and discrete geometry",
    "edge-critical-tree-triples": "Graph theory and discrete geometry",
    "edge-reconstruction": "Graph theory and discrete geometry",
    "gnrs-edge-sums": "Graph theory and discrete geometry",
    "meyniel-cop-number": "Graph theory and discrete geometry",
    "erdos-177-discrepancy": "Combinatorics",
    "erdos-503-isosceles": "Graph theory and discrete geometry",
    "erdos-unit-distance-moments": "Graph theory and discrete geometry",
    "erdos-turan-additive-basis": "Number theory, packing and partitions",
    "arithmetic-kakeya": "Number theory, packing and partitions",
    "klotz-logarithmic-density": "Number theory, packing and partitions",
    "erdos-404-factorial-sums": "Number theory, packing and partitions",
    "tyomkyn-uzzell-tradeoff": "Graph theory and discrete geometry",
    "cameron-clow-path-perfect-cut": "Graph theory and discrete geometry",
    "humphreys-verma-char-two": "Representation theory",
    "koiran-real-tau": "Algebraic complexity",
    "holroyd-talbot": "Graph theory and discrete geometry",
    "erdos-ruzsa-prime-covers": "Number theory, packing and partitions",
    "erdos-1075-triples": "Combinatorics",
    "erdos-934-line-diameter": "Graph theory and discrete geometry",
    "plane-fixed-point": "Analysis and geometry",
    "transitive-expander-cutoff": "Graph theory and discrete geometry",
    "erdos-77-ramsey-limit": "Graph theory and discrete geometry",
    "shannon-capacity": "Information theory",
    "relay-initial-slope": "Information theory",
    "letac-unfair-dice": "Combinatorics",
    "bsc-reliability": "Information theory",
    "trifference": "Information theory",
    "efx-additive-goods": "Combinatorics",
    "ulam-multiple-decompositions": "Graph theory and discrete geometry",
    "generalized-stars": "Graph theory and discrete geometry",
    "erdos-616-local-transversals": "Combinatorics",
    "sylver-coinage-16": "Solitaire and combinatorial games",
    "triangle-free-independence-ratio": "Graph theory and discrete geometry",
    "strong-colorability": "Graph theory and discrete geometry",
    "erdos-288-harmonic-intervals": "Number theory, packing and partitions",
    "erdos-954-rosen-sequence": "Number theory, packing and partitions",
    "erdos-124-powers": "Number theory, packing and partitions",
    "blitvic-kammoun-steingrimsson-overlap-one": "Combinatorics",
    "erdos-1109-squarefree-sumsets": "Number theory, packing and partitions",
    "erdos-951-shapiro": "Number theory, packing and partitions",
    "erdos-312-unit-fractions": "Number theory, packing and partitions",
    "erdos-301-density": "Number theory, packing and partitions",
    "erdos-153-sidon-gaps": "Number theory, packing and partitions",
    "erdos-357-distinct-consecutive-sums": "Number theory, packing and partitions",
    "erdos-425-even-products": "Number theory, packing and partitions",
    "erdos-1146-expansion": "Number theory, packing and partitions",
    "erdos-866-pairwise-sums": "Number theory, packing and partitions",
    "erdos-349-geometric-completeness": "Number theory, packing and partitions",
    "bulinski-rectangular-density": "Number theory, packing and partitions",
    "komornik-upper-gaps": "Number theory, packing and partitions",
    "gilboa-hefetz-degree": "Graph theory and discrete geometry",
    "cho-rainbow-rectangles": "Graph theory and discrete geometry",
    "latin-square-symbol-coverage": "Combinatorics",
    "best-marbach-stones-wanless": "Combinatorics",
    "ryser-brualdi-stein": "Combinatorics",
    "erdos-810-typical-latin": "Graph theory and discrete geometry",
    "erdos-467-two-prime-covers": "Number theory, packing and partitions",
    "ma-zalcman": "Complex analysis",
    "apn-inverse-distance": "Combinatorics",
    "real-van-der-waerden-radius": "Permanent minima",
    "erdos-761-orientations": "Graph theory and discrete geometry",
    "audenaert-norm-compression": "Matrix norm inequalities",
    "szymanski-almost-all": "Graph theory and discrete geometry",
    "erdos-544-ramsey-gaps": "Graph theory and discrete geometry",
    "sudakov-degenerate-ramsey": "Graph theory and discrete geometry",
    "quadratic-triplicate-functions": "Combinatorics",
    "erdos-757-sidon-subsets": "Number theory, packing and partitions",
    "sylver-coinage-grundy-four": "Solitaire and combinatorial games",
    "erdos-509-disk-covering": "Analysis and geometry",
    "erdos-436-power-residue-triples": "Number theory, packing and partitions",
    "erdos-854-primorial-gaps": "Number theory, packing and partitions",
    "erdos-purdy-simplex-volumes": "Graph theory and discrete geometry",
    "turan-growing-facets": "Graph theory and discrete geometry",
    "mubayi-initial-interval": "Graph theory and discrete geometry",
    "hhp-restricted-sumset-gaps": "Number theory, packing and partitions",
    "erdos-263-dyadic": "Number theory, packing and partitions",
    "erdos-400-factorial-excess": "Number theory, packing and partitions",
    "erdos-barrier-heights": "Number theory, packing and partitions",
    "erdos-36-minimum-overlap": "Number theory, packing and partitions",
    "erdos-187-cohen": "Combinatorics",
    "erdos-158-two-representations": "Number theory, packing and partitions",
    "erdos-295-unit-fraction-length": "Number theory, packing and partitions",
    "erdos-963-dissociated-subsets": "Number theory, packing and partitions",
    "frankl-furedi-zero-two": "Graph theory and discrete geometry",
    "erdos-1192-quadratic-energy": "Number theory, packing and partitions",
    "circular-index-upper-half-remaining-deltas": "Graph theory and discrete geometry",
    "binomial-sidon": "Number theory, packing and partitions",
    "random-order-online-matching": "Graph theory and discrete geometry",
    "modular-linear-hashing": "Number theory, packing and partitions",
    "fishburn-polygon-rigidity": "Graph theory and discrete geometry",
    "erdos-554-odd-cycle-ratios": "Graph theory and discrete geometry",
    "erdos-1206-sidon-cubes": "Number theory, packing and partitions",
    "green-12-abelian-mobius-ladder": "Graph theory and discrete geometry",
    "erdos-423-hofstadter": "Number theory, packing and partitions",
    "intersecting-family-degree": "Combinatorics",
    "ordered-star-cliques": "Graph theory and discrete geometry",
    "hou-wang-even-linear-stars": "Graph theory and discrete geometry",
    "hou-wang-shared-neighbors": "Graph theory and discrete geometry",
    "hutchinson-richter-seymour": "Graph theory and discrete geometry",
    "ryser-latin-square": "Combinatorics",
    "fuglede-cyclic-density": "Analysis and geometry",
    "besicovitch-half": "Analysis and geometry",
    "erdos-120-similarity": "Analysis and geometry",
    "erdos-1194-perfect-differences": "Number theory, packing and partitions",
    "grunbaum-even-double-torus": "Graph theory and discrete geometry",
    "erdos-727-governor-pairs": "Number theory, packing and partitions",
    "planar-path-pairable-degree": "Graph theory and discrete geometry",
    "gtz-real-submatrices": "Matrix norm inequalities",
    "erdos-86-ternary": "Graph theory and discrete geometry",
    "plateaued-apn-exclude-multiplicities": "Combinatorics",
    "ruzsa-periodic-attainment": "Number theory, packing and partitions",
    "kusner-l1": "Graph theory and discrete geometry",
    "switching-main-eigenvalues": "Graph theory and discrete geometry",
    "niho-four-values": "Combinatorics",
    "conway-99-transport": "Graph theory and discrete geometry",
    "shallit-divisibility": "Number theory, packing and partitions",
    "cerny-two-positions": "Combinatorics",
    "terwilliger-graph-finiteness": "Graph theory and discrete geometry",
    "erdos-609-short-odd-cycles": "Graph theory and discrete geometry",
    "erdos-1158-affine-boxes": "Graph theory and discrete geometry",
    "green-27-no-unique-sums": "Number theory, packing and partitions",
    "wild-number-complete-graphs": "Graph theory and discrete geometry",
    "three-space-chromatic": "Graph theory and discrete geometry",
    "circular-index-upper-half-delta-2-mod-4": "Graph theory and discrete geometry",
    "erdos-hajnal-lifts": "Graph theory and discrete geometry",
    "erdos-813-local-triangle": "Graph theory and discrete geometry",
    "circular-index-upper-half-delta-3-mod-4": "Graph theory and discrete geometry",
    "erdos-132-rare-distances": "Graph theory and discrete geometry",
    "shifted-lonely-runner-counterexamples": "Lonely runners",
    "bollobas-erdos-tuza-maximum-sets": "Graph theory and discrete geometry",
    "off-diagonal-ramsey-order": "Graph theory and discrete geometry",
    "sample-compression-votes": "Information complexity of learning",
    "steinke-zakynthinou-agnostic-vc": "Information complexity of learning",
    "sokal-boros-moll": "Combinatorics",
    "xie-xu-matroid-quotients": "Combinatorics",
    "erdos-901-property-b": "Combinatorics",
    "sokal-domb": "Combinatorics",
    "random-cayley-independence": "Graph theory and discrete geometry",
    "erdos-local-transversals": "Combinatorics",
    "deep-intersecting-shadows": "Combinatorics",
    "frankl-generator-families": "Combinatorics",
    "erdos-1045-even": "Graph theory and discrete geometry",
    "lonely-runner-two-insertions": "Lonely runners",
    "erdos-711-distinct-multiples": "Number theory, packing and partitions",
    "rainbow-seven-cycle": "Graph theory and discrete geometry",
    "induced-cycles-short-factors": "Graph theory and discrete geometry",
    "erdos-gyarfas-abelian-covers": "Graph theory and discrete geometry",
    "markov-uniqueness": "Number theory, packing and partitions",
    "gdn-primitivity": "Nonnegative matrices",
    "gyires-rank-two": "Permanent minima",
    "balan-jiang-factorization": "Matrix analysis",
    "erdos-789-simultaneous-congruences": "Number theory, packing and partitions",
    "hadamard-2396": "Combinatorics",
}
SOURCE_TITLES = {
    "CONTENTS.md": "Mathematical conjectures: full catalogue",
    "HISTORY.md": "Research history",
    "docs/verification.md": "Verification and reproducible checks",
    "docs/lean-status.md": "Lean formalization status",
    "docs/lean-status-partial.md": "Partial Lean formalizations",
    "docs/lean-status-written.md": "Written results without Lean formalization",
    "docs/formalization.md": "Lean formalization guide",
}
# The pages that may hold a row of each status. The first one is preferred. A `Partial` row
# in the table of complete proofs stays valid, so branches from before the split still build.
# The public site also imports this path when testing the catalogue adapter.
LEAN_STATUS_WRITTEN = "docs/lean-status-written.md"
LEAN_STATUS_PAGES = ("docs/lean-status.md", "docs/lean-status-partial.md", LEAN_STATUS_WRITTEN)
LEAN_STATUS_HOMES = {
    "full": ("docs/lean-status.md",),
    "partial": ("docs/lean-status-partial.md", "docs/lean-status.md"),
    "none": (LEAN_STATUS_WRITTEN,),
}
STATUS_LABEL_SLUGS = {
    "Erdős Matching Conjecture for matroid bases and covers": "erdos-matching-matroid-bases",
    "Linial’s path-partition conjecture: joins and substitutions": "linial-path-partition-join-closure",
    "1/3–2/3 conjecture": "one-third-two-thirds",
    "Alon–Tarsi conjecture: fixed autotopism strata": "alon-tarsi-autotopism-signed-strata",
    "Bollobás–Eldridge–Catlin conjecture": "bec-matched-triangle-factors",
    "Behzad–Vizing Total Colouring Conjecture": "behzad-vizing-total-coloring",
    "Berge’s strong path-partition conjecture: directed cographs": "berge-strong-directed-cographs",
    "Cereceda’s conjecture: weighted recoloring fibers": "cereceda-weighted-recoloring-fibers",
    "Erdős and Szekeres on the least binomial gcd": "erdos-700-binomial-gcd",
    "Erdős–Gyárfás conjecture: mixed triangle blow-ups and fractional cycle double covers": "erdos-gyarfas-mixed-cycle-double-covers",
    "Five-cycle double cover conjectures: universal cubic replacements": "five-cycle-double-cover-universal-boundary",
    "Frankl’s conjecture: conditional occupancy along induced paths": "frankl-conditional-path-occupancy",
    "Gallai’s path decomposition conjecture: uniform independent blow-ups": "gallai-uniform-independent-blowups",
    "Turán numbers of generalized stars": "generalized-stars",
    "Gilbreath’s conjecture: interior prime windows": "gilbreath-prime-window-sieve",
    "Gyárfás–Lehel tree packing conjecture: nested labels": "gyarfas-lehel-nested-label-packing",
    "Tree chromatic Ramsey numbers": "gyarfas-tree-ramsey",
    "Hadamard conjecture: sparse cut certificates": "hadamard-sparse-cut-certificates",
    "Hajós’ cycle decomposition conjecture": "hajos-cycle-decomposition",
    "Illumination of products and bodies with nearly cubical projections": "illumination-smooth-planar-products",
    "Kelly–Ulam reconstruction conjecture: non-main spectral width": "kelly-ulam-nonmain-spectral-width",
    "Linear arboricity conjecture: anchored independent blow-ups": "linear-arboricity-anchored-blowups",
    "List Edge-Coloring Conjecture": "list-edge-coloring",
    "Loebl–Komlós–Sós conjecture: high-degree cores": "loebl-komlos-sos-high-degree-cores",
    "Lovász’s Hamiltonian path conjecture: alternating endpoint lifts": "lovasz-alternating-endpoint-lifts",
    "Mubayi’s non-jump interval question": "mubayi-initial-interval",
    "Reed’s ω, Δ, χ conjecture: substitution surplus": "reed-chromatic-substitution-surplus",
    "Rota’s basis conjecture: common-reference exchange distance": "rota-basis-common-reference-distance",
    "Stanley’s tree-isomorphism conjecture: joint core reconstruction": "stanley-joint-core-reconstruction",
    "Tutte’s 5-flow conjecture: prescribed short-factor half-flow pairs": "tutte-five-flow-short-cycle-factors",
    "Tutte’s 3-flow conjecture": "tutte-three-flow",
    "Tuza's conjecture": "tuza-conjecture",
    "Tuza’s conjecture: single-spine triangles": "tuza-single-spine-triangles",
    "Simultaneous Ulam decompositions in higher uniformity": "ulam-multiple-decompositions",
    "Vizing’s domination conjecture: representative-cross projections": "vizing-representative-projections",
    "Woodall’s conjecture: balanced single-sink interfaces": "woodall-balanced-sink-interfaces",
    "Erdős–Hammer convex-subset problem": "erdos-hammer-838",
    "Wood on the width of tree-partitions for given pathwidth": "tree-partitions-pathwidth",
    "Fremlin’s question on the range of a positive operator": "positive-operator-range-not-order-closed",
    "Fremlin’s question on Rothberger’s property and the Sorgenfrey line": "rothberger-property-sorgenfrey",
    "Fremlin’s question on liftings that respect coordinates": "liftings-respect-coordinates",
    "Fremlin’s question on invariant measures of homogeneous compact spaces": "homogeneous-compact-two-invariant-measures",
    "Fremlin’s question on permutation-invariant lower densities": "permutation-invariant-lower-density",
    "Fremlin’s question on Hausdorff measures of the plane and the line": "hausdorff-measures-plane-line",
    "Banakh–Protasov on cellular coarse structures": "cellular-coarse-structures",
    "Banakh–Protasov on thin partitions for permutation groups": "thin-partitions-on-omega",
    "Banakh–Protasov on thin subsets of groups of cardinality ℵ₁": "thin-subsets-aleph-one",
    "Nagel–Petrović on random monomial algebras": "random-monomial-lefschetz",
    "Cameron–Gewurz–Merola on the cycle index of generalised wreath products": "wreath-cycle-index",
    "Cameron’s question on Parker vectors of generalised wreath products": "parker-vectors-wreath",
    "Banakh–Protasov on closeness and metrizability": "closeness-coarse-structures",
    "Banakh on large coarse structures": "large-coarse-structures",
    "Unique unions in circuit systems of matroids": "circuit-systems-unique-union",
    "Favacchio–Migliore on grids and the weak Lefschetz property": "grid-weak-lefschetz",
    "Holleben’s questions on skeleta of simplicial complexes": "holleben-skeleton-questions",
    "Bukh–Nivasch on the depth of flats in the stretched grid": "stretched-grid-flats",
    "Hendrey–Wood on the size of H in planar product structure": "product-structure-size-of-h",
    "Bastide and coauthors on faithful universal graphs without a complete minor": "faithful-universal-graphs",
    "Yu’s question on generic initial ideals of submaximal minors": "submaximal-minors-gin",
    "Holleben’s question on unexpected systems of parameters": "unexpected-parameters-acyclic",
    "Farkas–Révész on sums of periodic functions on abelian groups": "periodic-decomposition-abelian-groups",
    "Farkas–Révész on periodic decomposition for one-parameter semigroups": "periodic-decomposition-semigroups",
    "Pommerenke’s questions on the discriminants of compact plane sets": "discriminants-and-capacity",
    "Shapiro’s question on the disc algebra and homeomorphisms of the circle": "disc-algebra-homeomorphisms",
    "An unbranched level curve of infinite length for a bounded analytic function": "unbranched-level-curve",
    "Absolutely convergent Taylor series and the choice of the centre": "taylor-series-centre",
    "Jünger–Reinelt–Pulleyblank conjecture on connected edge partitions": "connected-edge-partitions",
    "Okunev–Tkachenko on suitable sets in free groups of compact spaces": "free-groups-suitable-sets",
    "Dikranjan–Tkachenko–Tkachuk on suitable sets in extensions and countable unions": "suitable-set-extensions",
    "Dikranjan–Tkachenko–Tkachuk on suitable sets in Bohr topologies and in small groups": "bohr-suitable-sets",
    "Tkachenko’s question on suitable sets in linearly orderable groups": "ordered-group-suitable-sets",
    "Tkachenko’s questions on ω-bounded groups without suitable sets": "omega-bounded-suitable-sets",
    "Hendrey–Wood on optimal tree-decompositions for maximum degree four": "optimal-tree-decompositions-degree-four",
    "Duren’s Tauberian estimate for coefficients of univalent functions": "duren-tauberian-coefficients",
    "Paths of finite length to the boundary of a finely open set": "finely-open-finite-paths",
    "Øksendal’s question on curves that end at a non-peak point": "non-peak-points-finite-paths",
    "Liu–Norin–Wood on tree-decompositions of 3-dimensional grids": "tree-treewidth-3d-grids",
    "Cameron’s question on groups containing all abelian groups of order p^m": "abelian-minimum-covers",
    "Zanello on the first half of level Hilbert functions": "zanello-level-first-half",
    "Types forcing unimodality for pure O-sequences and level algebras": "pure-o-type-five",
    "A Lean proof and finite-information extension for Beringer’s Conjecture B": "beringer-conjecture-b",
    "Cameron’s question on inverses of cliques in Cayley graphs": "inverse-cliques",
    "Bukh–Matoušek–Nivasch on flats of codimension two that stab many triangles": "stabbing-triangles-flats",
    "Berndtsson’s conjecture on zeros close to the reals": "berndtsson-zeros-near-reals",
    "Dvořák and coauthors on nearest-neighbour graphs in products": "nearest-neighbour-product-structure",
    "Klee–Tricot’s conjecture on flats in convex tilings (“at most” version)": "klee-tricot-flats",
    "Huynh and coauthors on a least graph containing every planar graph": "least-planar-universal",
    "Huynh and coauthors on universal graphs for list colouring": "list-colour-universal",
    "Huynh and coauthors on acyclic colouring and universal graphs for surfaces": "acyclic-genus-universal",
    "Faustini–Ferroni–Piazza’s simplex conjecture for augmented Chow polynomials": "augmented-chow-simplex-minimum",
    "Dvořák–Wood on blowups for touching graphs of balls": "ball-touching-graph-blowups",
    "Kalai’s generalized upper bound conjecture for Eulerian lattices": "eulerian-lattice-upper-bound",
    "Murai’s question on deficient values of Hadamard gap series": "hadamard-gap-deficiency",
    "Ransford’s question on power series bounded on their singular set": "ransford-singular-set",
    "The Gnuschke–Pommerenke question on the lower radial growth of Hadamard gap series": "hadamard-gap-lower-growth",
    "The last case of the Ulam–Zahorski interpolation problem": "ulam-zahorski-d1-d2",
    "Ciesielski–Jasinski on differentiable maps of a compact set onto its square": "compact-perfect-set-square",
    "Kroó on the rate of homogeneous approximation on smooth convex bodies": "kroo-rate-smooth-bodies",
    "Kroó’s logarithmic lower bound for symmetric convex polytopes": "kroo-lower-bound-corners",
    "Kroó on homogeneous approximation without symmetry": "kroo-nonsymmetric-bodies",
    "Kroó’s irrational exponent problem for homogeneous approximation": "kroo-l-alpha-spheres",
    "Kroó’s question on polytopes that are not convex": "kroo-nonconvex-polytopes",
    "Kulesza’s question on metric completions and dimension": "metric-completions-ind",
    "The order of growth of Pach’s selection constant": "pach-selection-constant",
    "Reciprocal sums after a block of powers of two": "erdos-876-reciprocal-threshold",
    "Zero-sum triples on the sphere": "bukh-zero-sum-sphere",
    "Constantinescu’s question on the stability of hyperbolic sewings": "constantinescu-sewing-stability",
    "Becker’s question on Schwarzian and pre-Schwarzian convergence": "becker-schwarzian-convergence",
    "Campbell’s question on primitives of univalent functions": "campbell-primitive-univalent",
    "Squares of totally real quintics of even discriminant": "quintic-squares",
    "Migliore–Nagel–Zanello on unimodal pure O-sequences": "pure-o-unimodality",
    "Bukh’s matrix realization problem in every fixed degree": "symmetric-powers-fixed-degree",
    "Banerjee–Bringmann–Keith’s conjecture on nonnegative numerators": "bbk-nonnegative-numerators",
    "Hayman–Lingham 6.19 on univalent series with a boundary curve of positive area": "univalent-positive-area-boundary",
    "Rubel’s light open criterion for functions homeomorphic to harmonic functions": "rubel-light-open-criterion",
    "Rubel’s question on ranges and bounded univalent perturbations": "rubel-range-univalent-perturbation",
    "Rubel’s question on entire functions bounded on a set and bounded away from zero off it": "rubel-bounded-entire",
    "White’s question on Volterra values of holomorphic operator functions": "volterra-values",
    "Ortel–Schneider on radial limits of power series with bounded coefficients": "radial-limits-small-coefficients",
    "Myroshnychenko–Ryabogin–Saroglou on symmetric projections": "symmetric-projections",
    "Balka–Elekes on continuous rigid functions of several variables": "rigid-functions",
    "García-Ramos–Li on independent pairs in minimal systems": "independent-pairs-minimal",
    "García-Ramos–Li on minimal actions with uniformly positive mean dimension": "minimal-upmd",
    "Zhang–Zhou on uniformly positive entropy and threefold mixing": "upe-higher-mixing",
    "Kenkireth–Sajith–Sasidharan’s questions on multi-word-representability": "multi-word-representability",
    "Alon and coauthors on interleaving points on convex curves": "interleaving-convex-curves",
    "Lehner’s problem on universal graphs for classes with few balls": "small-class-universal",
    "Li–Liao–Ruan on weakly disjoint operators": "weakly-disjoint-operators",
    "Li–Liao on mixing perturbations of the identity by weighted shifts": "mixing-shift-perturbations",
    "Gutev’s question on weak selections": "weak-selections-metrizable",
    "Banerjee–Bringmann–Keith’s q-product positivity conjectures": "bbk-q-product-monotonicity",
    "Distel and coauthors on treewidth-two blowups of minor-closed classes": "apex-forest-blowups",
    "Aljohani–Bamberg–Cameron on forbidden single-point intersections": "one-intersection-cocliques",
    "Huang–Kitaev–Pyatkin’s de Bruijn graph question": "simplified-de-bruijn",
    "Pairs of Gorenstein Hilbert function entries over every field": "gorenstein-hilbert-minima",
    "Croft’s question on rotating a body inside a convex set": "croft-rotation",
    "Bezdek and Khan on the covering index of convex bodies": "covering-index-convex-bodies",
    "Distel and coauthors on the logarithmic factor for blowups of fans": "planar-fan-blowups",
    "Alon’s question on eliminating cycles in the torus": "alon-torus-spine",
    "Pilipczuk on weak diameter colorings of bounded treewidth graphs": "treewidth-weak-diameter",
    "Distel and coauthors on blowups of graphs of bounded pathwidth": "pathwidth-four-blowups",
    "Diot–Gavoille’s two-path separator question for planar graphs": "two-path-separators",
    "Sivaraman’s question on coloring square-complementary graphs": "squco-chromatic-number",
    "Dallard and coauthors on the independence degeneracy of fractionally tree-α-fragile classes": "tree-alpha-fragile-independence-degeneracy",
    "Nguyen–Scott–Seymour on cyclic triangles on both sides of a vertex": "tournament-triangles-both-sides",
    "Colinot–Newman on domination and the fractional dichromatic number of tournaments": "tournament-domination-fractional-dichromatic",
    "Barnea and coauthors on commensurators of free pro-p groups of different ranks": "free-pro-p-commensurator-rank",
    "Barnea, Ershov and Weigel on commensurators of just infinite groups": "just-infinite-commensurator-types",
    "Wesolek on amenable groups that are not elementary": "amenable-non-elementary-group",
    "Reid on well-founded locally compact groups": "group-not-sim-well-founded",
    "Wesolek and Caprace on simple sections of non-elementary groups": "non-elementary-group-without-simple-sections",
    "Caprace and Monod on closed groups of inner automorphisms": "inner-automorphisms-not-closed",
    "Barnea, Ershov and Weigel on infinite sticky subgroups": "sticky-subgroups-not-open",
    "Reid on primitive groups with finite suborbits": "primitive-group-not-well-founded",
    "Caprace and Monod on dense normal subgroups of just infinite groups": "just-infinite-dense-normal-subgroup",
    "Reid and Wesolek on sequences of chief factors": "elementary-self-chief-factor",
    "Caprace and Monod on uniformly recurrent subgroups": "non-elementary-group-without-urs",
    "Caprace and Monod on topologically simple elementary groups": "simple-elementary-groups-rank",
    "Barnea and coauthors on perfect automorphism groups of free pro-p groups": "free-pro-p-perfect-automorphisms",
    "Zanello’s question on unimodal level Hilbert functions": "zanello-level-unimodality",
    "Huang–Rao on the largest degrees in intersecting families": "intersecting-family-degree",
    "Chen–Liu–Qi–Yang’s star-colored clique conjecture": "ordered-star-cliques",
    "Gerbner–Tompkins–Zhou on expansions with bounded matching number": "gtz-expansion-matching",
    "Frankl–Katona on sharp size thresholds for intersecting shadows": "intersecting-shadow-threshold",
    "Chen–Liu–Qi–Yang on full stars with bounded matching number": "full-star-matching",
    "Achour’s saturation conjecture": "achour-saturation",
    "The Stanley–Iarrobino property in codimension four": "gorenstein-four-si",
    "Zero forcing in powers of grids": "grid-power-zero-forcing",
    "Metsch’s conjecture on lines blocking the planes of PG(5,q)": "metsch-plane-blockers",
    "Polyanskii’s Banach-space no-dimensional Tverberg problems": "polyanskii-banach-tverberg",
    "De Bernardi and coauthors on Banach spaces with packing and covering constant 2": "separable-packing-constant",
    "De Bernardi and coauthors on packing constants of renormed Hilbert space": "hilbert-renorming-packing-constant",
    "De Bernardi and coauthors on packing constants of sums with ℓ₁": "l1-sums-packing-constant",
    "Klee’s question on disjoint convex tilings of normed spaces": "disjoint-convex-tilings",
    "De Bernardi–Russo–Somaglia on point-finite ball coverings of Hilbert spaces": "point-finite-hilbert-balls",
    "De Bernardi–Russo–Somaglia on tiling by rotund and smooth balls": "rotund-smooth-ball-tilings",
    "Swanepoel’s conjecture on infinite midpoint sets": "infinite-midpoint-sets",
    "Mohar–Wu’s fractional Erdős–Hajnal conjecture": "fractional-erdos-hajnal",
    "Nguyen on fractional chromatic number and polynomial χ-boundedness": "fractional-chi-boundedness",
    "Frederickson–Yepremyan’s odd-length affine equation question": "frederickson-yepremyan-odd-affine",
    "Zanello’s Gorenstein Interval Conjecture": "zanello-gorenstein-interval",
    "Zanello’s Interval Conjecture for level algebras": "zanello-level-interval",
    "Klee–Nugent’s conjecture on PS ear decompositions": "ps-ear-purity",
    "Anil Kumar–Prajapati on noncommuting sets in unitriangular groups": "unitriangular-cliques",
    "Hà–Stokes–Zanello’s shifted-sum conjecture": "hsz-shifted-sums",
    "Anil Kumar–Prajapati on Tallini’s partial ovoid bound": "tallini-partial-ovoids",
    "Żak’s graph packing conjecture for large orders": "zak-graph-packing",
    "Żak’s self-embedding conjecture": "zak-self-embedding",
    "Kaul–Reiniger graph packing questions": "kaul-reiniger-graph-packing",
    "Füredi, Riet and Tyomkyn on packings of even paths": "even-path-packings",
    "Lane–Morrison on isolated edges in proper rainbow saturation": "lane-morrison-isolated",
    "Gilboa–Hefetz comparison for rainbow bicliques": "gilboa-hefetz-degree",
    "Cho–Cummings–Defant–Sonneborn on rainbow rectangles": "cho-rainbow-rectangles",
    "Best–Marbach–Stones–Wanless on submatrices containing every symbol": "latin-square-symbol-coverage",
    "Best–Marbach–Stones–Wanless on small covers of Latin squares": "best-marbach-stones-wanless",
    "Guo–Kang–Zwaneveld on vertex-transitive Seymour orientations": "transitive-spheres",
    "Lambie-Hanson and Soukup’s maximal triangle-free colourings": "maximal-triangle-free-colourings",
    "Lambie-Hanson–Uhrik’s regressive Hajnal–Máté problem": "regressive-hajnal-mate",
    "Erdős’s ordinal pentagon question": "erdos-hajnal-ordinal-pentagon",
    "Eight-cycles in generalized quadrangle lifts": "quadrangle-lift-eight-cycles",
    "Finite and countable edge colors in Erdős 596": "erdos-596-edge-ramsey",
    "Erdős–Lovász Tihany for claw-free graphs (Erdős 628)": "erdos-628-antiprismatic",
    "Conventional powers of generalized doubly nonnegative matrices": "gdn-powers",
    "Log-concavity of Alexander coefficients for alternating links": "fox-trapezoidal",
    "Pythagorean recurrence in multiplicative actions": "pythagorean-averages",
    "Erdős–Lovász–Simmons–Straus on line crossings": "erdos-lovasz-simmons-straus-line-crossings",
    "Erdős–Hajnal on finite coloring numbers": "erdos-hajnal-finite-coloring-number",
    "Erdős–Révész on ties among the longest head runs": "erdos-revesz-longest-head-runs",
    "Erdős–Reddy on rational approximation at a finite limit": "erdos-reddy-monotone-rational-approximation",
    "Erdős–Faudree on the number of cycle sets (Erdős 84)": "erdos-84-cycle-sets",
    "Erdős–Faudree–Rousseau–Schelp on tree complements": "erdos-faudree-rousseau-schelp-tree-splits",
    "Erdős–Kleitman on maximal unions of intersecting families": "erdos-kleitman-maximal-unions",
    "Simultaneous minimality at orders three and four": "sidon-four-basis",
    "Erdős on bounded loss of lemniscate components": "erdos-lemniscate-component-deficit",
    "Csáki–Erdős–Révész on ranked excursions": "csaki-erdos-revesz-excursion-coverage",
    "Bollobás–Erdős on a fixed irrational parameter": "bollobas-erdos-fixed-irrational",
    "Hajnal’s singular ordinal threshold": "hajnal-singular-cardinal-threshold",
    "Gyárfás–Sárközy on equal matchings under condition A": "gyarfas-sarkozy-equal-matchings",
    "Erdős–Purdy on similar triangles on a sphere": "erdos-purdy-spherical-triangles",
    "Pach–Raz–Solymosi’s rigidity conjecture": "pach-raz-solymosi-rigidity",
    "Baek’s interweaving conjecture for laced cups": "baek-laced-cups",
    "Nguyen’s splitting question for induced paths": "nguyen-splitting",
    "Fan gains in triangle packings": "erdos-167-fan-gain",
    "Quantitative bounds for Erdős 450": "erdos-450-divisor-windows",
    "Fischler and Rivoal on rational approximation to E-values": "fischler-rivoal-e-values",
    "Rosen’s greedy pair count (Erdős 954)": "erdos-954-rosen-sequence",
    "Erdős–Rogers on the star number of coverings": "erdos-rogers-star-number",
    "Erdős on lemniscate area and transfinite diameter": "erdos-continuum-lemniscate-area",
    "Chung–Erdős–Graham on common graph decompositions": "chung-erdos-graham-ulam-decompositions",
    "Erdős on cap discrepancy under a distance product bound": "erdos-spherical-cap-discrepancy",
    "Erdős–Nathanson on squarefree partitions": "erdos-nathanson-squarefree-partitions",
    "Erdős on sampling at the vertices of a regular polygon": "erdos-polynomial-sampling",
    "Erdős–Ney on one-sided random intervals": "erdos-ney-random-intervals",
    "Erdős–Hajnal Problem IV in Komjáth’s countable formulation": "erdos-hajnal-countable-cliques",
    "Erdős–Herzog–Piranian on exponents of univalent series": "erdos-herzog-piranian-univalent-series",
    "Erdős–Révész on exact visit counts": "erdos-revesz-occupation-counts",
    "Erdős on contracted orthogonal zeros": "erdos-contracted-zeros",
    "Erdős–Purdy triangle maxima in even dimensions": "erdos-purdy-triangle-shapes",
    "Matching size Ramsey numbers for stars with a subdivided edge": "erdos-faudree-subdivided-stars",
    "Erdős–Révész on partial coverage and escape in transient dimensions": "erdos-revesz-partial-cube-profiles",
    "Benjamini–Schramm on minimal spanning forests and uniqueness": "benjamini-schramm-minimal-spanning-forests",
    "Lyons–Peres on the uniqueness threshold and invariant spanning trees": "uniqueness-threshold-invariant-spanning-trees",
    "Lyons–Peres–Schramm on one-ended trees in the wired minimal spanning forest": "wired-minimal-spanning-forest-ends",
    "Erdős–Moser on bilevel subgraphs": "erdos-moser-bilevel-subgraphs",
    "Erdős–Purdy on isosceles triangles in space": "erdos-purdy-isosceles-triangles",
    "Erdős and Balog on distinct circumradii": "erdos-balog-distinct-circumradii",
    "Erdős–Turán on orders of conjugacy classes": "erdos-turan-conjugacy-class-orders",
    "Erdős–Linial–Moran on dihedral displacement": "erdos-linial-moran-dihedral-displacement",
    "Erdős–Harary–Klawe on connected residual graphs": "erdos-harary-klawe-residual-graphs",
    "Alladi–Erdős–Hoggatt on unique partitions": "alladi-erdos-hoggatt-additive-partitions",
    "Guth’s question on level lengths and pants decompositions": "guth-level-components",
    "Gromov’s question on smooth isosystolic surfaces": "smooth-isosystolic",
    "Pointwise normality in arbitrary real bases": "normality-beyond-pisot",
    "Erdős–Révész on the longest wait for a new site": "erdos-revesz-waiting-times",
    "Dvoretzky–Erdős on convergence of random power series": "erdos-random-series-convergence",
    "Algom’s problem on the rate of equidistribution for self-similar measures": "effective-self-similar-normality",
    "Bugeaud’s irrationality exponent problem for lacunary binary sums": "bugeaud-lacunary-irrationality",
    "Bugeaud’s self-normality question for Cantor parameters": "bugeaud-cantor-self-normal",
    "Queffélec’s question on normal continued fractions and low digit complexity": "queffelec-continued-fraction-normal",
    "Bugeaud’s unequal approximation exponents on the middle-third Cantor set": "cantor-mahler-koksma",
    "Bugeaud’s digit frequencies and the dimension of badly approximable sets": "bugeaud-digit-frequencies",
    "Cameron’s extremal problem related to biplanes": "cameron-biplane-extremal",
    "Recurrent continued fraction patterns in integer multiples": "continued-fraction-patterns-multiples",
    "Erdős on stretched exponential frequencies": "erdos-stretched-exponential-frequencies",
    "Algom’s question on Rajchman measures in Pisot bases": "pisot-rajchman-normality",
    "Mendès France on uniform distribution in Pisot Cantor sets": "mendes-france-pisot-cantor",
    "Erdős–Révész on the largest visit class": "erdos-revesz-local-time-histogram",
    "Aougab–Souto’s conjecture on the number of curve types": "curve-type-growth",
    "Bin–Fuladi–de Mesmay–Tinarrage on universal families for pants decompositions": "universal-pants-families",
    "Parlier on the entropy of curves with bounded self-intersection": "geodesic-intersection-entropy",
    "Balogh–Linz–Patkós on intersecting families with bounded chains": "deep-intersecting-shadows",
    "Balachandran and coauthors on intersecting families with distinct set sizes": "distinct-size-fractional-families",
    "Bukh’s conjecture on graph eigenvalue multiplicity": "bukh-graph-multiplicity",
    "Bukh’s conjecture on quadratic growth for matrices with few distinct entries": "bukh-primitive-relations",
    "King–Van Magnan–Palmer on 1-cross intersecting set pair systems": "one-cross-set-pairs",
    "Krivelevich–Lew–Michaeli on the rigidity of random graphs": "random-graph-rigidity",
    "Krivelevich–Lew–Michaeli on codegree and rigidity": "codegree-rigidity",
    "Haslegrave–Michaeli–Nixon on the rigidity of complements": "bounded-degree-complement-rigidity",
    "Kim–Lew on Leray numbers of complexes with tolerance one": "tolerance-one-leray",
    "Frankl–Pach’s shattered matchings in maximal intersecting families": "shattered-matchings",
    "Balachandran–Mathew–Mishra’s linear rank question": "tournament-rank",
    "Girão–Illingworth–Scott–Wood on the growth of non-homotopic multigraphs": "non-homotopic-multigraph-growth",
    "Baader–Jörg–Kosanović on dense curve systems": "dense-curve-systems",
    "Baader–Jörg–Parlier on the crossing number of polynomial curve systems": "polynomial-curve-systems",
    "Baader–Jörg–Kosanović on the growth of sparse curve systems": "sparse-curve-systems",
    "Erdős–Révész on centres of covered cubes": "erdos-revesz-covered-cube-centres",
    "Erdős–Révész on discoveries in short planar windows": "erdos-revesz-planar-short-windows",
    "Erdős’s weighted lemniscate maximum": "erdos-lemniscate-integral-maximum",
    "Chow and Yu on missing-digit measures in independent bases": "chow-yu-independent-bases",
    "Erdős–Reddy’s reciprocal approximation problem": "erdos-reddy-reciprocal-approximation",
    "Erdős–Rényi’s singular radii question": "erdos-renyi-singular-radii",
    "Burr–Erdős’s perturbation questions": "burr-erdos-perturbed-sequences",
    "Conway–Croft–Erdős–Guy’s angle distribution problem": "conway-croft-erdos-guy-angle-distribution",
    "Erdős’s symmetric root count question": "erdos-symmetric-root-counts",
    "Erdős–Szemerédi’s weak Δ-system question": "erdos-szemeredi-weak-delta-systems",
    "Erdős–Galvin–Hajnal’s strong-valency problem": "erdos-galvin-hajnal-strong-valency",
    "Erdős–Freud–Hegyvári’s adjacent gcd prediction": "erdos-adjacent-gcd-permutations",
    "Erdős–Hanani’s signed Cesàro sum problem": "erdos-hanani-signed-cesaro",
    "Finch’s continuous convex maximization problem": "finch-continuous-maximum",
    "Erdős–Weiss’s rearranged dot products": "erdos-weiss-dot-product-rearrangements",
    "The three-colour clique cover problem": "erdos-three-colour-clique-covers",
    "Erdős–Fowler–Sós–Wilson on finite linear spaces": "erdos-fowler-sos-wilson-lines",
    "Erdős–Saks–Sós on induced trees at fixed excess": "erdos-saks-sos-induced-trees",
    "Erdős–Gyárfás–Ordman–Zalcstein on threshold subgraphs": "erdos-threshold-subgraphs",
    "Alavi and coauthors on path irregular hosts": "erdos-irregular-path-hosts",
    "Erdős–Révész on distinct favourite sites": "erdos-revesz-favourite-sites",
    "Erdős’s interpolation length problem": "erdos-interpolation-length",
    "Erdős’s prescribed critical point problem": "erdos-prescribed-critical-points",
    "Erdős’s aggregate power-sum question": "erdos-aggregate-power-sums",
    "Erdős–Purdy–Straus triangle area ratio": "erdos-purdy-straus-areas",
    "Erdős–Loxton’s primorial chain sums": "erdos-loxton-chain-sums",
    "Caccetta–Erdős–Vijayan’s triangle degree triples": "erdos-triangle-degree-triples",
    "Erdős–Faudree–Gyárfás–Schelp girth-six question": "erdos-girth-six",
    "Kothari–Vempala–Wein–Xu’s coloring conjecture": "kvwx-colorability",
    "Erdős’s edge-deletion question at fixed dichromatic number": "erdos-vertex-critical-orientations",
    "Blitvić–Kammoun–Steingrímsson packing cutoff question": "blitvic-kammoun-steingrimsson-packing-cutoff",
    "Erdős–Granville–Pomerance–Spiro conjecture": "erdos-granville-pomerance-spiro",
    "Erdős’s four-cycle threshold conjecture": "erdos-85-four-cycle-threshold",
    "Erdős’s triangle-free bipartization problem for ordered crowns": "erdos-23-vega",
    "Blázsik–Lemons one-intersection conjecture": "blazsik-lemons-one-intersection",
    "Erdős’s bounded blocking-set problem": "erdos-bounded-blocking-set",
    "Komjáth’s property B problem": "komjath-property-b",
    "Erdős–Purdy block-size multiplicity": "erdos-block-size-multiplicity",
    "Multicolor Steiner triple system sail problem": "multicolor-steiner-sail",
    "Searles’ Fibonacci conjecture": "searles-counterexample",
    "Saxton–Yu’s permanent conjecture": "saxton-yu",
    "Signed sets with heterogeneous and biased labels": "borg-signed-set-strictness",
    "Chvátal’s toughness conjecture (partial)": "chvatal-toughness",
    "Conforti–Cornuéjols replication conjecture (partial)": "conforti-cornuejols-rank-three",
    "Stanley’s pure O-sequence conjecture (partial)": "stanley-pure-o-sequence",
    "Abdi–Schwarcz test for ideal clutters": "abdi-schwarcz-mfmc-test",
    "Bermond–Thomassen conjecture": "bermond-thomassen-digons",
    "Erdős–Nešetřil conjecture (partial)": "erdos-nesetril",
    "Harary’s edge reconstruction conjecture (partial)": "edge-reconstruction",
    "Weak Lefschetz in three variables": "ternary-weak-lefschetz",
    "Lipschitz extension on Euclidean products": "naor-extension-products",
    "GNRS conjecture (partial)": "gnrs-edge-sums",
    "Caccetta–Häggkvist conjecture (partial)": "caccetta-haggkvist",
    "Square-lattice connective constant": "square-lattice-saw",
    "Meyniel’s conjecture": "meyniel-cop-number",
    "Erdős’s common-difference discrepancy problem": "erdos-177-discrepancy",
    "Erdős–Pomerance distinct multiples": "erdos-711-distinct-multiples",
    "Humphreys–Verma lifting in characteristic two through rank four": "humphreys-verma-char-two",
    "Koiran’s real τ-conjecture for two products": "koiran-real-tau",
    "The arithmetic Kakeya conjecture": "arithmetic-kakeya",
    "Local stability of the Gaussian tetrahedron": "standard-simplex",
    "Klotz’s logarithmic densities": "klotz-logarithmic-density",
    "Erdős and Graham’s factorial-sum divisibility problem": "erdos-404-factorial-sums",
    "Tyomkyn–Uzzell’s question on the number of vertices with twins": "tyomkyn-uzzell-tradeoff",
    "Dong–Mani–Pham–Tidor’s odd-length conjecture": "odd-linear-equations",
    "Square-lattice hard-core model (partial)": "hard-core-square",
    "Periodic De Gregorio regularity": "de-gregorio-circle",
    "Binary symmetric channel reliability": "bsc-reliability",
    "Trifference and the weighted fourth moment (partial)": "trifference",
    "Costello–Elvin’s interval Ramsey multiplicity limit": "costello-elvin-interval-limit",
    "Erdős–Graham’s proportional discrepancy question (Erdős 176)": "erdos-176-proportional",
    "Yan–Peng disjoint-union conjecture": "yan-peng-disjoint-unions",
    "Ramani’s optimal cost problem for graph-constrained port arrays": "ramani-port-cost",
    "Ramani’s truncated-plane question for generalized crowns": "ramani-crown-blocks",
    "Liu–Song–Yuan on triple expansions of edge-critical trees": "edge-critical-tree-triples",
    "Hou–Wang’s even linear stars and expanded trees": "hou-wang-even-linear-stars",
    "Hou–Wang’s expanded trees with shared minimum-degree neighbors": "hou-wang-shared-neighbors",
    "Yan–Peng linear hypergraph conjecture": "yan-peng-linear-perfection",
    "Babson–Steingrímsson’s higher-degree integrality question": "babson-steingrimsson-integrality",
    "Davies–Kang occupancy conjecture": "davies-kang-occupancy",
    "Rota’s basis conjecture (flag-block transfer)": "rota-flag-block-tilings",
    "Letac’s dice conjecture with at most two representations per sum": "letac-unfair-dice",
    "Triangle-free correspondence packing conjecture": "triangle-free-correspondence-packing",
    "Holroyd–Talbot and unanchored double partitions": "holroyd-talbot",
    "Erdős–Ruzsa prime covers and sparse Jacobsthal gaps": "erdos-ruzsa-prime-covers",
    "Erdős’s primitive sets at prescribed scales": "erdos-primitive-sequence",
    "Kitaev’s half-order bound": "kitaev-word-representation",
    "Clique-free correspondence packing conjecture": "clique-free-correspondence-packing",
    "Erdős–Graham’s optimal power for harmonic overshoots": "erdos-314-harmonic-overshoots",
    "Erdős–Graham on two harmonic intervals": "erdos-288-harmonic-intervals",
    "Burr–Erdős–Graham–Li conjecture on powers": "erdos-124-powers",
    "Overlap-one permutation packings": "blitvic-kammoun-steingrimsson-overlap-one",
    "Erdős–Sárközy squarefree sumsets": "erdos-1109-squarefree-sumsets",
    "Volkmann’s small Davenport conjecture": "extraspecial-davenport",
    "Rectangular sumsets beyond density-zero errors": "rectangular-kneser",
    "Erdős–Hajnal–Tuza local transversal problem": "erdos-616-local-transversals",
    "Square-free cubes with three endpoint labels": "erdos-86-ternary",
    "Exclude multiplicities of plateaued APN maps": "plateaued-apn-exclude-multiplicities",
    "Four-valued binary Niho decimations": "niho-four-values",
    "Shapiro’s separated generators": "erdos-951-shapiro",
    "Erdős–Graham on approximation by unit fractions": "erdos-312-unit-fractions",
    "Local transversals of uniform hypergraphs": "erdos-local-transversals",
    "Erdős–Sárközy–Sós on gaps in Sidon sumsets": "erdos-153-sidon-gaps",
    "Erdős–Harzheim distinct consecutive sums": "erdos-357-distinct-consecutive-sums",
    "Erdős essential-component conjecture": "erdos-1146-expansion",
    "Erdős’s seven-summand problem": "erdos-866-pairwise-sums",
    "Audenaert’s two-row norm-compression conjecture": "audenaert-norm-compression",
    "Strict growth for rectangular density": "bulinski-rectangular-density",
    "Szymanski’s hypercube routing conjecture": "szymanski-almost-all",
    "Erdős–Sós on gaps between triangle Ramsey numbers": "erdos-544-ramsey-gaps",
    "Sudakov’s conjecture on degenerate Ramsey numbers": "sudakov-degenerate-ramsey",
    "Erdős–Pomerance’s mean matching conjecture": "erdos-pomerance-mean-matching",
    "Fox–Sudakov’s eight-cycle exponent question": "fox-sudakov-eight-cycles",
    "Alon–Bucić–Sudakov’s fixed-power conjecture for locally Ramsey graphs": "erdos-805-local-ramsey",
    "Erdős–Graham’s two-set permutation problem": "erdos-197-two-set-permutations",
    "Berge–Fulkerson conjecture (partial)": "berge-fulkerson",
    "Prescribed one-sided logarithmic limits (Erdős 66)": "erdos-66-logarithmic-bases",
    "Maximum degree in path-pairable planar graphs": "planar-path-pairable-degree",
    "Erdős–Graham 349 on geometric floors": "erdos-349-geometric-completeness",
    "Komornik’s upper gap conjecture": "komornik-upper-gaps",
    "Ryser–Brualdi–Stein near-transversals": "ryser-brualdi-stein",
    "Rainbow four-cycles in typical Latin squares": "erdos-810-typical-latin",
    "Ma’s generalized Zalcman conjecture": "ma-zalcman",
    "The real van der Waerden radius under an entry bound": "real-van-der-waerden-radius",
    "Orientations of high-chromatic graphs": "erdos-761-orientations",
    "Grinshpan’s coefficient conjecture": "goodman-multivalent",
    "Order-three symmetry in quadratic 3-to-1 functions": "quadratic-triplicate-functions",
    "Guy’s Sylver Coinage Question 11": "sylver-coinage-grundy-four",
    "Erdős–Herzog–Piranian disk-covering conjecture": "erdos-509-disk-covering",
    "Isosceles sets in three even dimensions": "erdos-503-isosceles",
    "Erdős’s planar unit-distance problem (partial)": "erdos-unit-distance-moments",
    "Erdős–Turán additive basis conjecture (partial)": "erdos-turan-additive-basis",
    "Erdős’s primorial gap problem": "erdos-854-primorial-gaps",
    "Erdős–Purdy equal-volume simplices": "erdos-purdy-simplex-volumes",
    "Turán density on one more vertex than the uniformity": "turan-growing-facets",
    "Ryser’s Latin square conjecture": "ryser-latin-square",
    "Fuglede’s conjecture in cyclic groups above density one thirtieth": "fuglede-cyclic-density",
    "Besicovitch’s planar one-half problem": "besicovitch-half",
    "Erdős similarity for two summands": "erdos-120-similarity",
    "Abelian planar difference sets": "abelian-planar-difference-sets",
    "Erdős’s problem on perfect difference sets": "erdos-1194-perfect-differences",
    "Aharoni–Berger two-pattern cycle blocks": "aharoni-berger-cycle-blocks",
    "Erdős’s triangle threshold under a chromatic constraint": "erdos-1011",
    "Hegyvári–Hennecart–Plagne bounded-gap threshold": "hhp-restricted-sumset-gaps",
    "Erdős–Graham dyadic irrationality problem": "erdos-263-dyadic",
    "Erdős and Graham’s factorial excess": "erdos-400-factorial-excess",
    "Erdős’s barrier heights": "erdos-barrier-heights",
    "Erdős’s minimum overlap problem": "erdos-36-minimum-overlap",
    "Erdős’s Sidon subset problem": "erdos-757-sidon-subsets",
    "Dukes’s step-two inversion conjecture": "dukes-involution-inversions",
    "Erdős 158 on infinite sets with at most two representations": "erdos-158-two-representations",
    "Kurşungöz’s generalized q-Bessel unimodality conjecture": "kursungoz-generalized-q-bessel",
    "Dukes’s parity conjectures for signed involutions": "dukes-signed-involutions",
    "Lehmer and Lehmer’s problem on consecutive power residues": "erdos-436-power-residue-triples",
    "Erdős’s minimum-length unit-fraction conjecture": "erdos-295-unit-fraction-length",
    "Sokal’s Boros–Moll conjecture": "sokal-boros-moll",
    "Erdős’s dissociated-subset problem": "erdos-963-dissociated-subsets",
    "Frankl–Füredi's zero-or-two problem": "frankl-furedi-zero-two",
    "Erdős’s square-mean basis problem": "erdos-1192-quadratic-energy",
    "Jin–Nebel’s unimodality conjecture": "jin-nebel-unimodality",
    "Bressoud–Goulden’s unimodality conjecture": "bressoud-goulden-unimodality",
    "Hart–Rowley’s involution length profile conjectures": "hart-rowley-involution-lengths",
    "Hofstadter’s consecutive-sum sequence": "erdos-423-hofstadter",
    "Erdős’s problem on Sidon subsets of cubes": "erdos-1206-sidon-cubes",
    "Fu–Tang–Han–Zeng’s gamma-positivity conjecture for 123-avoiding derangements": "fu-tang-han-zeng-gamma",
    "Cohen’s logarithmic question on monochromatic progressions": "erdos-187-cohen",
    "Consecutive governors and Erdős’s binomial divisibility problems": "erdos-727-governor-pairs",
    "Hàn–Rödl–Szabó density Folkman conjecture": "bollobas-erdos-tuza-maximum-sets",
    "Erlbacher’s five-positive-summand conjecture": "erdos-866-positive-five",
    "Chung–Erdős–Graham’s covering product problem": "ceg-covering-extrema",
    "Plagne’s exact-order bound for additive bases": "plagne-exact-order",
    "Draganić and Girão’s linear chord question": "linear-chord-fraction",
    "Biggs and Ito’s even-girth question and fixed-radius Moore bounds": "moore-fixed-radius",
    "Green–Ruzsa’s prime sumset prediction": "green-ruzsa-prime-sumsets",
    "Asymptotic degree conjecture for path-pairable graphs": "path-pairable-degree",
    "Malen’s five-colour sphere question": "malen-five-sphere",
    "Regular-simplex sphere covering conjecture": "simplex-sphere-cover",
    "Liu–Mubayi’s conjecture on jumps below 4/9": "liu-mubayi-nonjump",
    "Zhu–Lin’s spectral Turán problem with two extra colors": "chromatic-turan-second-layer",
    "Green’s Problem 12 on the Möbius ladder": "green-12-abelian-mobius-ladder",
    "Hutchinson–Richter–Seymour’s uniform width question": "hutchinson-richter-seymour",
    "Bollobás–Erdős–Tuza conjecture": "erdos-611-clique-transversals",
    "Kotrbčík et al.’s double-torus coloring question": "grunbaum-even-double-torus",
    "The logarithmic gap in Fourier dimension": "fourier-sparsity-dimension",
    "Sharp Fourier rank for plateaued spectra and the dimension of bent families": "plateaued-fourier-rank",
    "Eriksson’s high-dimensional sparse-ruler conjecture": "eriksson-high-dimensional-rulers",
    "Eze–Jajcay’s cage questions and the fixed-degree Moore bounds": "bermond-bollobas-cages",
    "Binary Sidon spaces and cyclic orbit codes at half dimension": "binary-sidon-spaces",
    "Carlet’s linear structure question for APN maps": "carlet-apn-linear-structures",
    "Botsford’s interval-difference and cycle-spectrum conjectures": "botsford-cycle-spectra",
    "Erdős’s minimum-degree problem for four-critical graphs": "erdos-1032-order",
    "Tyomkyn–Uzzell’s twin threshold in strong Turán stability": "tyomkyn-uzzell-twins",
    "Erdős’s spanning hypercube problem": "erdos-1035-spanning-hypercube",
    "Ruzsa’s question on progressions in uniform sets": "ruzsa-uniform-progressions",
    "Cames van Batenburg–Kang’s bounded-codegree graph packing problem": "packing-bounded-codegree",
    "Invariant subcontinua and the plane fixed-point problem": "plane-fixed-point",
    "Cutoff and mixing profiles on expanders": "transitive-expander-cutoff",
    "Ramsey growth, balanced colourings and stability": "erdos-77-ramsey-limit",
    "Shannon capacity and the limits of finite product tests": "shannon-capacity",
    "Relay channels, initial slope and exponential converse": "relay-initial-slope",
    "Erdős–Tuza’s rainbow disjoint-triangles problem": "erdos-tuza-rainbow-triangles",
    "Proper h-conflict-free coloring conjectures": "proper-conflict-free-coloring",
    "Aistleitner–Blomer–Radziwiłł on bounded gaps with Poissonian correlations": "poisson-correlations-bounded-gaps",
    "Ruzsa’s finite attainment problem": "ruzsa-periodic-attainment",
    "Zhu’s vertex coloring game questions": "zhu-coloring-game",
    "Erdős’s nine-color critical graph conjecture": "erdos-917-critical-graphs",
    "Faust–Tait’s fixed-order postage stamp limit": "faust-tait-postage-limit",
    "Rohrbach’s two-stamp problem (Erdős 791)": "rohrbach-finite-bases",
    "Kohonen’s symmetry question for extremal two-stamp bases": "kohonen-extremal-symmetry",
    "Erdős–Freud sumsets and quasi-Sidon sets": "erdos-819-quasi-sidon",
    "Ulam decompositions of triple systems": "ulam-triple-decompositions",
    "Inscribed squares on arms and spirals": "square-peg-arms",
    "Erdős–Szekeres convex polygon conjecture (partial)": "erdos-szekeres-ordered-cluster-profiles",
    "Erdős’s jump problem for triples": "erdos-1075-triples",
    "Erdős’s jump conjecture for 4-graphs": "erdos-1075-uniformity-four",
    "Alon–Friedgut–Kalai–Kindler’s random independent-set conjecture": "afkk-random-induced-subgraphs",
    "Bukh’s algebraically independent distance conjecture": "bukh-independent-distances",
    "Pikhurko–Yang–Zhu’s augmented pentagon problem": "turan-augmented-pentagon",
    "Dyer–Payne–Shalaby–Wicks’s Skolem pivot questions": "rosa-skolem-pivots",
    "Yan–Peng’s sparse hypergraph conjecture": "yan-peng-sparse-perfection",
    "Alon–Erdős–Holzman–Krivelevich clique saturation conjecture": "alon-erdos-holzman-krivelevich",
    "Hall–Tenenbaum’s mean minimum conjecture": "hall-tenenbaum-minimum",
    "Gyárfás–Riasanovsky–Sherman-Bennett’s one-intersection question": "gyarfas-one-intersection",
    "Unrestricted fast Johnson–Lindenstrauss embeddings": "fast-johnson-lindenstrauss",
    "Unavoidable hypergraphs in the dense range": "unavoidable-hypergraphs",
    "Erdős’s triangle degree-sum problem": "erdos-1033-triangle-degree-sums",
    "Mihaila–Thornburgh’s APN inverse-distance question": "apn-inverse-distance",
    "Unavoidable hypergraphs near complete density": "unavoidable-near-complete",
    "Duke–Erdős–Rödl’s strong six-cycle problem": "erdos-584-strong-c6",
    "Erdős’s unit-circle problem": "erdos-104-unit-circles",
    "Ulam decompositions of two odd-uniform hypergraphs": "ulam-odd-decompositions",
    "Keszegh–Pálvölgyi’s Property S conjecture": "keszegh-palvolgyi-property-s",
    "Erdős–Faudree–Ordman’s clique-partition ratio": "erdos-faudree-ordman-clique-ratio",
    "Chae–Lee’s vanishing exponent conjecture": "chae-lee-large-order",
    "Matijasevick’s odd-target conjecture": "erdos-361",
    "Ackelsberg–Richter’s Freiman theorem for density": "ackelsberg-richter-density-freiman",
    "Erdős’s additive irreducibility conjecture for perturbed squares": "erdos-perturbed-squares",
    "Erdős’s square-modulus density question": "erdos-676-square-density",
    "Allen–Böttcher–Skokan–Sudakov’s triangle-free packing question": "abss-triangle-free-packing",
    "Plasma AI’s rainbow seven-cycle questions and exact odd-cycle thresholds": "rainbow-seven-cycle",
    "Duke–Erdős–Rödl’s ten-cycle threshold": "duke-erdos-rodl-ten-cycles",
    "Tengely–Ulas–Zygadło’s fixed-term multiplicity conjecture": "tengely-ulas-zygadlo",
    "Erdős–Selfridge least-common-multiple exceptions": "erdos-1095-uniform-lcm",
    "Online bipartite matching in random vertex order": "random-order-online-matching",
    "Zamir’s modular linear hashing problem": "modular-linear-hashing",
    "Green 27 and sets without unique sums": "green-27-no-unique-sums",
    "Zhang’s uncountable triple rainbow problem": "zhang-uncountable-triple-rainbow",
    "Unit-distance colourings in three and four dimensions": "three-space-chromatic",
    "Heinig’s Andrásfai bipartification conjecture": "heinig-andrasfai-bipartification",
    "Xie–Xu for two successive matroid quotients": "xie-xu-matroid-quotients",
    "Erdős–Lovász Property B problem": "erdos-901-property-b",
    "Fixed off-diagonal Ramsey numbers": "off-diagonal-ramsey-order",
    "Aharoni–Korman’s fish bone conjecture for bounded width": "aharoni-korman-fish-bone",
    "Fox–Wigderson on the order and the values of removal thresholds": "fox-wigderson-removal-thresholds",
    "Gishboliner–Huang–Liu on positive homomorphism thresholds": "homomorphism-threshold-positivity",
    "Gishboliner–Jin–Sudakov on the values of polynomial removal thresholds": "polynomial-removal-thresholds-dense",
    "Huang–Liu on an interval of blowup thresholds": "blowup-threshold-interval",
    "Huang–Liu on accumulation points of blowup thresholds": "blowup-threshold-accumulation-points",
    "Gishboliner–Huang–Liu on homomorphism thresholds of complete tripartite graphs": "homomorphism-threshold-k123",
    "Gishboliner–Huang–Liu on the homomorphism threshold of the gem": "homomorphism-threshold-gem",
    "Krill’s problem on minors and the κ-Erdős–Pósa property": "krill-minor-class-erdos-posa",
    "Krill’s problems on trees and the κ-Erdős–Pósa property": "krill-tree-erdos-posa",
    "Soukup’s problem on girth and homomorphisms": "girth-clique-free-targets",
    "Soukup’s problems on common uncountably chromatic subgraphs": "common-uncountable-chromatic-subgraphs",
    "Soukup’s complementary graph product problem": "soukup-complementary-graph-product",
    "Balan–Jiang factorization constant": "balan-jiang-factorization",
    "Sharp GTZ bound for six equal-norm rows": "gtz-real-submatrices",
    "Bourin’s crossed-Heinz common-shift theorem": "bourin-crossed-heinz",
    "Erdős’s edge-distance problem": "erdos-934-line-diameter",
    "EFX allocations for additive goods (partial)": "efx-additive-goods",
    "Bourin’s crossed-Heinz partial theorems": "bourin-crossed-heinz",
    "Gyárfás–Sumner for edge-stable graphs and shift subgraphs": "gyarfas-sumner-set-defined",
    "Erdős–Hajnal conjecture (partial)": "erdos-hajnal-lifts",
    "Erdős–Hajnal local triangles and global cliques": "erdos-813-local-triangle",
    "Erdős’s arbitrary-cardinal bipartization conjecture": "erdos-arbitrary-cardinal-bipartization",
    "Steinerberger’s one-sided delay rigidity conjecture": "steinerberger-one-sided-delay-rigidity",
    "Buys–van den Heuvel–Kang’s average-degree occupancy conjecture": "buys-van-den-heuvel-kang-occupancy",
    "Dall’Ara–Dumitrescu’s higher-dimensional cube covering question": "dallara-dumitrescu-cube-covering",
    "Lambie-Hanson–Uhrik’s disjoint-type guessing problem": "lambie-hanson-uhrik-disjoint-type-guessing",
    "Steinerberger’s closed-geodesic compactness problem": "steinerberger-closed-geodesic-compactness",
    "Erdős’s all-length unit-fraction problem": "erdos-301-density",
    "Erdős–Galvin–Hajnal’s repeated-pair partition problem": "erdos-galvin-hajnal-repeated-pair-partition",
    "Erdős–Galvin–Hajnal’s four-configuration avoidance problem": "erdos-galvin-hajnal-four-configuration-avoidance",
    "Erdős–Galvin–Hajnal’s link-path partition problem": "erdos-galvin-hajnal-link-path-partition",
    "Erdős–Galvin–Hajnal’s half-overlap hypergraph problem": "erdos-galvin-hajnal-half-overlap-hypergraphs",
    "Erdős–Galvin–Hajnal’s rainbow-star girth problem": "erdos-galvin-hajnal-rainbow-star-girth",
    "Erdős–Galvin–Hajnal’s continuum rainbow-star problem": "erdos-galvin-hajnal-continuum-rainbow-star",
    "Chen’s prescribed-parity exact-one-marker conjecture": "chen-prescribed-parity-exact-one-marker",
    "Chen’s parity-free exact-one-marker conjecture": "chen-parity-free-exact-one-marker",
    "Bardakov–Kozlovskaya’s even-order multivalued-group conjecture": "bardakov-kozlovskaya-even-coefficients",
    "Larsson–Saha–Yokoo’s Figure 17 question": "lsy-figure-17-arithmetic-additive",
    "Larsson–Saha–Yokoo’s periodicity and Gurvich–Vyalyi’s semilinearity conjectures": "planar-subtraction-games",
    "Friman–Nivasch’s Grundy-value-three gap question for i-Mark": "imark-grundy-three-gap",
    "Buratti–Galici–Montinaro–Nakić–Wassermann’s cyclic additive (511, 7, 1)-design question": "cyclic-additive-steiner-511",
    "Bevan’s two-coin asymptotic (OEIS A165885)": "bevan-two-coin-asymptotic",
    "Cameron–Clow’s 2K₂-free path-perfect conjecture": "cameron-clow-twok2-free-path-perfect",
    "Cameron–Clow path-perfectness with a forbidden path and three isolates": "cameron-clow-path-perfect-cut",
    "Cameron–Clow’s claw-free path-perfect conjecture": "cameron-clow-claw-free-path-perfect",
    "Cameron–Clow’s co-diamond path-perfect conjecture": "cameron-clow-co-diamond-path-perfect",
    "Gajser–Mohar’s polynomial normal-cover conjecture": "gajser-mohar-polynomial-normal-cover",
    "de Berg–Sadhukhan–Spieksma’s one-stable domination conjecture": "de-berg-sadhukhan-spieksma-one-stable-domination",
    "de Berg–Sadhukhan–Spieksma’s stable domination threshold": "de-berg-sadhukhan-spieksma-stable-domination-threshold",
    "Fernandes et al.’s two-token chromatic conjecture": "fernandes-two-token-chromatic",
    "Frankl–Gehér–Sagdeev–Tóth’s strictly convex coloring conjecture": "frankl-geher-sagdeev-toth-strict-convexity",
    "de Joannis de Verclos’s projective rigidity conjecture": "de-verclos-projective-rigidity",
    "Erdős–Galvin–Hajnal’s Shelah-graph avoidance problem": "erdos-galvin-hajnal-shelah-graph-avoidance",
    "Erdős–Hajnal’s ordinal-square chromatic problem": "erdos-hajnal-ordinal-square-chromatic",
    "Fallat–Xing rank-two spread conjecture": "fallat-xing-spread",
    "Kostrykin–Makarov–Motovilov subspace perturbation conjectures": "kmm-subspace-perturbation",
    "Abreu–Brondani–de Lima–Oliveira’s adjacency Nordhaus–Gaddum conjecture": "abreu-brondani-adjacency-nordhaus-gaddum",
    "Kempton–Zaitzeff–Muthuprakash’s normalized Nordhaus–Gaddum conjecture": "normalized-nordhaus-gaddum",
    "Barrett–Evans–Hall–Kempton’s spectrally extreme graph conjecture": "barrett-evans-hall-kempton-se",
    "Barrett–Evans–Hall–Kempton’s dandelion conjecture": "barrett-evans-hall-kempton-dandelion",
    "Barrett–Evans–Hall–Kempton’s dandelion conjecture and connected-complement minimum": "barrett-evans-hall-kempton-dandelion",
    "Liang’s slice-period conjecture": "liang-slice-period",
    "Liang’s 0.3123 slice problem": "liang-03123-slice",
    "Plambeck–Siegel infinite quotient conjecture for 0.3312": "plambeck-siegel-03312",
    "Misère Domination Game": "misere-domination-game",
    "Mobile general position complexity": "mobile-general-position-complexity",
    "Permutation digraph general position conjecture": "permutation-digraph-general-position",
    "General position number of oriented trees": "general-position-oriented-trees",
    "Builder–Blocker general position complexity conjecture": "builder-blocker-general-position-complexity",
    "Welton–Khudairi–Tuite terminal-set conjecture": "welton-khudairi-tuite-terminal-set",
    "Fractional general position conjecture for square grids": "fractional-general-position-square-grids",
    "Erdős’s one-third pinned-distance conjecture": "erdos-general-position-pinned-distances",
    "Cioba–Savvas shutout number conjecture": "cioba-savvas-shutout-number",
    "Davies–Jenssen–Perkins–Roberts independence ratio": "triangle-free-independence-ratio",
    "Strong colorability at fixed partition width": "strong-colorability",
    "Alexandersson’s graphical dist conjecture": "alexandersson-graphical-dist",
    "The lower oriented general position NP-hardness conjecture": "lower-oriented-general-position-np-hardness",
    "Oriented general position spectrum nonconstancy conjecture": "oriented-general-position-spectrum-nonconstancy",
    "Welton–Khudairi–Tuite lower general position product conjecture": "welton-khudairi-tuite-lower-gp-product",
    "Chandran–Di Stefano–Haritha–Thomas–Tuite general-position conjecture": "general-position-nordhaus-gaddum",
    "Brown–Cameron’s independence-root sector and stability problems": "brown-cameron-stability",
    "Chandran–Di Stefano–Haritha–Thomas–Tuite monophonic product conjecture": "monophonic-product-nordhaus-gaddum",
    "Mallik–Diwan–Kothari degree-count conjecture": "mallik-diwan-kothari-degree-count",
    "Byrne–Tait’s odd-length Sidon-set question": "byrne-tait-odd-sidon",
    "Nathanson’s linear-form Sidon systems conjecture": "nathanson-sidon-systems",
    "Fiscus–Hurlbert–Myzelev–Pence grid conjecture": "fiscus-grid-game",
    "En Gad–Yaakobi–Jiang–Bruck constant-weight strong WOM coding problem": "constant-weight-strong-wom",
    "Mihaila–Thornburgh’s APN power exclude-multiplicity problem": "dobbertin-exclude-multiplicities",
    "Edel–Pott’s APN switching invariant problem": "inverse-apn-switching",
    "Degree and girth in Terwilliger’s finiteness conjecture": "terwilliger-graph-finiteness",
    "The Steiner triple system sail problem": "steiner-triple-system-sail",
    "Asgarli–Ghioca–Yip blocking-pencil problem": "asgarli-ghioca-yip-blocking-pencil",
    "Erdős–Gyárfás point-degree spectrum conjecture": "erdos-gyarfas-point-degree-spectrum",
    "Gyárfás’s nearly bipartite graph conjecture": "gyarfas-nearly-bipartite",
    "Gyárfás’s planar degree-repetition problem": "gyarfas-planar-degree-repetition",
    "Shumyatsky’s conjugate prime-spectrum conjecture": "shumyatsky-conjugate-prime-spectrum",
    "McNamara–Steingrímsson’s interval rank-unimodality conjecture": "mcnamara-steingrimsson-rank-unimodality",
    "Opposite edges in Conway’s 99-graph problem": "conway-99-transport",
    "Seven upper-half circular chromatic index certificates": "circular-index-upper-half-remaining-deltas",
    "Pantone–Bóna’s third-largest-terminal asymptotic conjecture": "pantone-bona-third-largest-terminal",
    "Pantone–Bóna’s second-smallest-terminal asymptotic conjecture": "pantone-bona-second-smallest-terminal",
    "Pantone–Bóna’s second-largest-terminal asymptotic conjecture": "pantone-bona-second-largest-terminal",
    "Pantone–Bóna’s asymptotic conjecture": "pantone-bona-asymptotic",
    "Hartke–Stolee–West–Yancey matching-excess conjecture": "hartke-stolee-west-yancey-matching-excess",
    "Chappelon–Ramírez Alfonsín–Stamate’s leaf-type conjecture": "chappelon-ramirez-stamate-leaf-type",
    "Prescribed dice tournaments and recurring ties": "jeffries-dice-tournaments",
    "Arista–Rivero's uniqueness conjecture": "arista-rivero-uniqueness",
    "Feldheim–Feldheim’s weighted tail conjecture": "feldheim-weighted-tail",
    "Alon–Pham’s all-density question for random sumsets": "random-sumset-progressions",
    "Johnson’s question on blocks in nearly Sidon sumsets": "johnson-nearly-sidon-blocks",
    "Hegarty’s conjecture on essential subsets in integer bases": "hegarty-essential-subsets",
    "Hajdu–Sárközy’s shifted-power perturbation conjecture": "hajdu-sarkozy-shifted-power-perturbations",
    "Hajdu–Sárközy’s shifted-product total primitivity conjecture": "hajdu-sarkozy-shifted-products",
    "Jeffries’s hypertournament conjecture": "jeffries-hypertournaments",
    "Mauldin’s matrix-ring dimension problem": "mauldin-matrix-subrings",
    "Akbari–Ghandehari–Hadian–Mohammadian’s commuting-graph conjecture": "akbari-ghandehari-hadian-mohammadian-commuting-graphs",
    "Splitting combinatorially rich and PP-rich sets": "splitting-rich-sets",
    "Partitions of polynomial J-sets": "polynomial-j-sets",
    "Hindman–Strauss on images in dense sets and J-sets": "hindman-strauss-density-j",
    "Matrices preserving essential combinatorial richness": "essential-cr-matrix-preimages",
    "Hindman–Strauss on matrix preimages of large sets": "hindman-strauss-largeness",
    "Four strictly different conclusions of the central sets theorem": "central-sets-strict-hierarchy",
    "Unavoidable polynomial equations in J-sets": "unavoidable-equations-j-sets",
    "Yang’s depth conjecture for reciprocal sums": "yang-kappa-depth",
    "Prescribed differences of J-sets": "j-sets-prescribed-differences",
    "Hindman–Leader–Strauss on finite sums and image maximality": "hindman-leader-strauss-consecutive-triples",
    "Ivan–Leader–Zamboni on monochromatic initial sums": "ivan-leader-zamboni-initial-sums",
    "Ackelsberg–Richter’s density sumset stability problem": "ackelsberg-richter-density-stability",
    "Bienvenu–Girard–Lê’s typical order problem for translatable semigroups": "grekos-group-orders",
    "Micheli–Papikian’s Drinfeld isogeny stabilization conjecture": "micheli-papikian-drinfeld-isogeny-stabilization",
    "Chae–Lee’s dense sumset conjecture": "chae-lee-threefold-sumsets",
    "Weetman’s finiteness conjecture": "weetman-locally-strongly-regular",
    "Kusner’s conjecture in Manhattan space": "kusner-l1",
    "Switching for main eigenvalues": "switching-main-eigenvalues",
    "Shramov’s p-Jordan exponent conjecture (Kourovka 21.121(b))": "shramov-kourovka-21-121b-p-jordan",
    "Billey–Konvalinka–Swanson’s tableau log-concavity conjecture": "bks-tableau-log-concavity",
    "Billey–Konvalinka–Swanson’s tableau local limit conjecture": "bks-tableau-local-limit",
    "Billey–Konvalinka–Swanson on rectangular tableaux": "bks-rectangular-tableaux",
    "Bogo–Li’s partial Hasse self-reciprocity conjecture": "bogo-li-pi17-partial-hasse",
    "Djellout–Yang’s Hayashi–Yoshida large-deviation conjecture": "djellout-yang-hayashi-yoshida-ldp",
    "Filipin–Fujita–Jurasić’s triangular D(n)-quadruple conjecture": "filipin-fujita-jurasic-triangular-dn-quadruples",
    "Ferroni–Higashitani’s edge-polytope Ehrhart positivity conjecture": "ferroni-higashitani-edge-polytope-ehrhart",
    "Parashar’s regular constituent conjecture": "parashar-gln-regular-principal-series",
    "Erdős’s reciprocal growth question for consecutive sums": "erdos-consecutive-reciprocal-growth",
    "Lê–Qiu’s order ratio for cyclic groups": "le-qiu-order-ratio",
    "Shiu’s harmonic denominator counting conjecture": "shiu-harmonic-denominators",
    "Erdős–Graham’s two-colour prime covering problem": "erdos-467-two-prime-covers",
    "Erdős–Hajnal–Szemerédi independence-ratio problem": "erdos-hajnal-szemeredi-independence",
    "Erdős–Graham’s integer cutoffs for forbidden subset sums": "erdos-361-critical",
    "Hegyvári–Hennecart–Plagne’s restricted-gap conjecture": "hhp-gap-monotonicity",
    "Martins’s sharp counting question for minimal covering systems": "erdos-1188-covering-systems",
    "Minimal bases of orders four and five": "erdos-nathanson-simultaneous-orders",
    "Ruzsa’s exponent gap for higher sumsets": "ruzsa-higher-sumsets",
    "Griffiths’s question on consecutive restricted sumsets": "griffiths-restricted-sums",
    "Petrov’s question on distinct pair and triple sums": "petrov-pair-triple-sums",
    "Ruzsa’s two-sided stability question at the proposed sublogarithmic rate": "ruzsa-slow-bases",
    "Ge–Lê’s polynomial essential-component problem": "ge-le-essential-components",
    "Grekos’s typical order problem": "grekos-typical-order",
    "Plagne’s asymptotic typical order problem": "grekos-order-growth",
    "Van Doorn–Liu–Tang’s eventual uniqueness question": "eventual-additive-complements",
    "Hegyvári’s conjecture": "hegyvari-floor-doubling",
    "Cilleruelo’s infinite quasi-sum-Sidon question": "cilleruelo-infinite-quasi-sidon",
    "Ma–Tang’s random subset-sum threshold conjecture": "ma-tang-random-subset-sums",
    "Johansen–Helleseth–Kholosha exponential-sum conjectures": "johansen-helleseth-kholosha",
    "Friedgut–Kalai Fourier entropy–influence conjecture": "fei-gated-phase-extensions",
    "Bencs–Csikvári’s Tutte limit for regular graphs": "random-cluster-regular",
    "Realizable limit shapes in planar first-passage percolation": "fpp-limit-shapes",
    "Féray’s cycle limits for positive non-power words": "feray-nonpower-words",
    "Féray’s conjugate-power word-measure conjectures": "feray-conjugate-power-word",
    "Chen’s diameter bound for neighbor counts": "chen-diameter-conjecture",
    "Xu–Zhou’s diameter–Laplacian conjecture": "xu-zhou-laplacian-diameter",
    "Han’s simultaneous spherical-harmonic saturation question": "han-spherical-harmonic-saturation",
    "Steinerberger’s small-average eigenfunction norm question": "steinerberger-small-average-eigenfunction-norms",
    "Klotz’s logarithmic density question for one linear equation": "klotz-linear-equation",
    "Pomerance–Sárközy’s fluctuation conjecture": "pomerance-sarkozy-fluctuations",
    "Ulas’s disjoint-block square-product conjecture": "ulas-disjoint-square-blocks",
    "Kovalev’s linear Lipschitz clustering questions": "kovalev-lipschitz-clustering",
    "Revised Tan–Zhou conjecture": "revised-tan-zhou-luroth",
    "Mauldin’s circle subgroup problem": "mauldin-circle-origami",
    "Simmons–Weiss’s Hausdorff-measure question": "simmons-weiss-hausdorff",
    "Gravgaard–Lee’s mixed Lüroth sumset conjecture": "gravgaard-lee-mixed-luroth",
    "Gravgaard–Lee’s large-digit Lüroth sumset conjecture": "gravgaard-lee-large-luroth",
    "Gravgaard–Lee’s Lüroth diameter question": "gravgaard-lee-diameter-condition",
    "Gravgaard–Lee’s mixed upper/lower Lüroth conjecture": "gravgaard-lee-upper-lower-luroth",
    "Dougherty-Bliss–Galván–Polley–Shuster’s separable derangement conjecture": "separable-derangements-limit",
    "Dougherty-Bliss–Galván–Polley–Shuster’s separable derangement asymptotic conjecture": "separable-derangements-asymptotic",
    "Fan’s interval Riesz capacity-ratio conjecture": "fan-interval-riesz-capacity",
    "Elizalde–Rivera–Zhuang’s big-descent Schur-positivity conjecture": "erz-big-descent-schur",
    "Chern–Fu–Lin’s joint Eulerian equidistribution conjecture": "chern-fu-lin-joint-eulerian",
    "Dukes’s revstack interlacing conjecture": "dukes-revstack",
    "Claesson–Dukes–Steingrímsson’s stack-sorting conjecture": "claesson-dukes-steingrimsson-stack-sorting",
    "Almirón–Moyano-Fernández’s Wilf-module questions": "almiron-moyano-wilf-module-questions",
    "Defant–Engen–Miller’s Lassalle refinement conjecture": "defant-engen-miller-lassalle",
    "Sagan–Wilson’s plactic centralizer conjecture": "sagan-wilson-plactic",
    "Sagan–Wilson’s plactic coefficient-mode conjecture": "sagan-wilson-plactic-mode",
    "Juhnke’s arbitrary-step lattice-path log-concavity conjecture": "juhnke-lattice-paths",
    "Athanasiadis–Chapoton’s polar preorder duality conjecture": "athanasiadis-chapoton-polar-duality",
    "Gawron–Miska–Ulas’s Thue–Morse valuation conjecture": "gawron-miska-ulas-thue-morse-valuation",
    "Sobolewski–Ulas’s binary-partition exception regularity conjecture": "sobolewski-ulas-exception-regularity",
    "Gawron–Ulas’s partition-sign nonperiodicity conjecture": "gawron-ulas-partition-signs",
    "Steinerberger’s greedy-energy Fourier conjecture": "steinerberger-greedy-fourier",
    "Ćurgus–Mascioni’s Fréchet root-matching extremizer question": "curgus-mascioni-frechet",
    "Chern–Fu–Lin’s three-statistic equidistribution conjecture": "chern-fu-lin-three-statistic",
    "Gawron–Miska–Ulas’s Thue–Morse sign-density conjecture": "gawron-miska-ulas-thue-morse-sign-density",
    "Fan–Tringali’s power-monoid length-set conjecture": "fan-tringali-power-monoid-lengths",
    "Sokal’s little Domb and Domb conjectures": "sokal-domb",
    "Sokal’s Apéry moment threshold": "sokal-apery-moment-threshold",
    "Burstein’s descent-top shape-Wilf conjecture": "burstein-descent-top-shape-wilf",
    "Burstein’s A218225 enumeration conjecture": "burstein-a218225-enumeration",
    "Steinerberger’s quantitative Feldheim-tail conjecture": "steinerberger-feldheim-tail",
    "Benfield–Lippard’s stable Waring-gap symmetry conjecture": "benfield-lippard-waring-gap-symmetry",
    "Benfield–Lippard’s stable Waring-gap parity conjecture": "benfield-lippard-waring-gap-parity",
    "Heim–Neuhauser–Tröger’s plane-partition polynomial Turán conjecture": "heim-neuhauser-troeger-plane-partition-turan",
    "Heim–Neuhauser’s plane-partition polynomization conjecture": "heim-neuhauser-plane-partition-polynomization",
    "Heim–Neuhauser’s ordinary D’Arcais root conjecture": "heim-neuhauser-ordinary-darcais-root",
    "Charlton et al.’s distinct D’Arcais zeros question": "darcais-distinct-right-half-plane-zeros",
    "Bonfioli’s double-angle tiling conjecture": "erdos-634-double-angle",
    "Lángi–Wang’s disk-average question for convex tilings": "langi-wang-convex-tiling",
    "Blanco–Criado–Santos on cosimple zonotope containment": "cosimple-zonotope-containment",
    "Bétermin’s FCC/BCC cold-spot conjecture": "betermin-fcc-bcc-cold-spots",
    "Meylender–Thalmaier’s truncated-square conjecture": "meylender-thalmaier-truncated-square",
    "Rossi’s permutohedron characteristic-polynomial conjecture": "rossi-permutohedron-roots",
    "Ferroni–Higashitani’s first-three interior Ehrhart question": "ferroni-higashitani-early-interior-ehrhart",
    "Ferroni–Morales–Panova’s cylindric Ehrhart-positivity conjecture": "fmp-cylindric",
    "Braun–Bruegge’s bicyclic facet conjectures": "braun-bruegge-bicyclic-facets",
    "Braun–Bruegge’s minimum facet conjecture": "braun-bruegge-minimum-facets",
    "Cyrusian–Kaplan’s ordinarization quasipolynomial question": "cyrusian-kaplan-ordinarization",
    "Coulangeon–Lazzarini’s two-shell conjecture": "coulangeon-lazzarini-two-shells",
    "Alexandersson’s parking-function excedance conjecture": "alexandersson-parking-excedance",
    "Nuttall's conjecture": "nuttall-cumulants",
    "Coffey–Smith conjecture": "coffey-smith",
    "Chaudhary–Khmiri–Mazhouda conjecture": "chaudhary-khmiri-mazhouda",
    "Merlini–Sala–Sala conjecture": "merlini-sala-sala",
    "Zeng’s unscaled interlacing question": "zeng-unscaled-interlacing",
    "Alexandersson’s transportation polytope conjecture": "alexandersson-transportation",
    "Wang–Yang's Fuss–Narayana conjecture": "wang-yang-fuss-narayana",
    "Wang–Yang's conjecture": "wang-yang",
    "Tom–Vailaya’s weighted trace conjecture": "tom-vailaya-weighted-trace",
    "Csordas–Vishnyakova conjecture": "csordas-vishnyakova",
    "Cardon–Forgács–Piotrowski–Sorensen–White conjecture": "cardon-zero-sector",
    "Ferroni–Pagaria–Vecchi’s type B real-rootedness conjecture": "ferroni-pagaria-vecchi-type-b",
    "Bell–Skandera conjecture": "bell-skandera",
    "Alexandersson’s border-strip conjecture": "alexandersson-border-strip",
    "Caiolo–Ferroni–Hoster conjecture": "caiolo-ferroni-hoster",
    "Higashitani–Kummer–Michałek conjecture": "hkm-ehrhart",
    "Sample compression and fractional Helly order": "sample-compression-votes",
    "Steinke–Zakynthinou’s agnostic VC learning conjecture": "steinke-zakynthinou-agnostic-vc",
    "Steinke–Zakynthinou agnostic threshold problem": "steinke-zakynthinou-thresholds",
    "Eriksson’s quantum Schrijver and Bethe conjectures": "quantum-schrijver",
    "Johnson's conjecture": "johnson-pfaffian",
    "Brown–Mol's conjecture": "brown-mol",
    "Ekhad–Zeilberger’s most unfair bet conjecture": "ekhad-zeilberger-unfair-bet",
    "Kauers–Koutschan recurrence conjecture": "kauers-koutschan-recurrence",
    "Kovalev's conjecture": "kovalev-hardy-duality",
    "Rivero's tail-equivalence conjecture": "rivero-tail-equivalence",
    "Roos–Seiringer's conjecture": "roos-seiringer-kernel",
    "Pereira–Plosker's trumping conjecture at a boundary zero": "pereira-plosker-trumping",
    "Dospolova–Germanskov–Zaporozhets's conjecture": "dospolova-germanskov-zaporozhets",
    "Chen–Khare–Sahi's conjecture": "chen-khare-sahi-macdonald",
    "Chen–Khare–Sahi’s Jack semiring conjecture": "chen-khare-sahi-jack",
    "Ferreira–Simon's conjecture": "ferreira-simon-beta-prime",
    "Lyon's conjecture": "lyon-gamma-median",
    "Han–Sabag–Kostina–Hassibi's conjecture": "han-sabag-kostina-hassibi",
    "López Pouso–Segura's node conjecture": "lopez-pouso-segura-quadrature",
    "Vishnyakova's conjecture": "vishnyakova-root-radius",
    "Novelli–Thibon's conjecture": "novelli-thibon",
    "Simon's stable-infimum conjecture": "simon-stable-infimum",
    "Simon's Tricomi determinant conjecture": "simon-tricomi-wronskian",
    "López Pouso–Segura's conjectures": "lopez-pouso-segura-bessel",
    "Ferreira–Simon's stochastic-order conjecture": "ferreira-simon-stochastic",
    "Ferreira–Simon's diagonal Mittag–Leffler conjecture": "ferreira-simon-diagonal",
    "McCrea's conjecture": "mccrea-single-crossover",
    "Chen–Kitaev–Zhang's record conjectures": "chen-kitaev-zhang-records",
    "Zhu's generalized Jacobi–Stirling conjecture": "zhu-jacobi-stirling",
    "Baricz–Pogány's asymptotic-coefficient positivity conjecture": "baricz-pogany-coefficients",
    "Gyires’s inequality under rank, moment or spectral bounds": "gyires-rank-two",
    "Malek's conjecture": "malek-subpermanent",
    "Pula–Song–Wanless conjecture": "pula-song-wanless",
    "Jalan–Moshkovitz’s constant-bias problem": "jalan-moshkovitz-abelian-bias",
    "Expanding generators for arbitrary permutation groups": "permutation-group-expanders",
    "Eriksson’s dimension-free Bapat–Gurvits stability question": "bapat-gurvits-stability",
    "Perron root of permanental compounds": "perron-root-permanental-compounds",
    "Ferreira–Simon's Wright log-concavity conjecture": "ferreira-simon-wright",
    "Karp–Vishnyakova–Zhang's gamma-quotient conjecture": "kvz-gamma-quotient",
    "Alexandersson's Fuss–Catalan conjecture": "alexandersson-fuss-catalan",
    "Billey–Konvalinka–Swanson’s skew-tableau normality conjecture": "bks-skew-normality",
    "Sagan–Swanson conjecture": "sagan-swanson-normality",
    "Bernardi–Morales's delta-process conjecture": "bernardi-morales-delta",
    "Gilmore's crossing–nesting conjecture": "gilmore-crossing-nesting",
    "Strict consecutive interlacing of type-D Eulerian polynomials": "chow-conjecture",
    "Non-bent components of quadratic APN maps": "quadratic-apn-mask-bound",
    "Currie's conjecture on complexity 2n+1 and critical exponent": "currie-conjecture-19",
    "Németh–Seberry–Shu conjecture": "nemeth-seberry-shu",
    "Sonntag–Teichert conjecture": "sonntag-teichert",
    "Horňák–Woźniak conjecture": "hornak-wozniak",
    "Circulants with circular chromatic index in the upper half": "circular-index-upper-half-circulants",
    "Graphs with circular chromatic index in the upper half for Δ ≡ 2 mod 4": "circular-index-upper-half-delta-2-mod-4",
    "Graphs with circular chromatic index in the upper half for Δ ≡ 3 mod 4": "circular-index-upper-half-delta-3-mod-4",
    "Sylver Coinage after 16": "sylver-coinage-16",
    "L-solitaire": "l-solitaire-limit-shapes",
    "Three-player War": "spivey-multiplayer-war",
    "Pham denominator degree": "pham-denominator-degree",
    "Batista Egyptian fractions": "batista-egyptian-fractions",
    "CUT Family B": "cut-family-b",
    "CUT arithmetic periodicity": "cut-arithmetic-periodicity",
    "Loneliness on a fixed hyperplane": "loneliness-on-a-hyperplane",
    "Graffiti.pc Conjecture 318": "graffiti-pc-318",
    "Li coefficient sign": "li-coefficient-sign",
    "Markov uniqueness conjecture": "markov-uniqueness",
    "Primitivity of generalized doubly nonnegative matrices": "gdn-primitivity",
    "Sparse random Cayley graphs and forbidden sums": "random-cayley-independence",
    "Erdős–Graham odd-cycle Ramsey ratios": "erdos-554-odd-cycle-ratios",
    "Frankl generating families": "frankl-generator-families",
    "Hadamard order-2396 automorphism obstruction": "hadamard-2396",
    "Erdős–Graham short monochromatic odd cycles": "erdos-609-short-odd-cycles",
    "Hadamard order-2396 partial results": "hadamard-2396",
    "Even orders in the Erdős–Herzog–Piranian distance product problem": "erdos-1045-even",
    "Lonely-runner two insertions": "lonely-runner-two-insertions",
    "Zhang's Question 8.4: deletion values of the lonely runner": "zhang-deletion-values",
    "Shifted lonely runner minimizers and strict covers": "shifted-lonely-runner-counterexamples",
    "Distinct products at even orders": "erdos-425-even-products",
    "Induced cycles with short factors": "induced-cycles-short-factors",
    "Erdős–Gyárfás abelian covers": "erdos-gyarfas-abelian-covers",
    "Erdős–Pach on rare distances": "erdos-132-rare-distances",
    "Erdős’s subset-sum cardinality problem": "erdos-789-simultaneous-congruences",
    "van Doorn–Monticone–Nathanson’s signed three-stamp problem": "signed-three-stamp-exceptional-class",
    "Erdős 607 line sizes": "erdos-607-line-sizes",
    "Growing rectangles": "rectangle-partition-asymptotics",
    "Distance graphs with three missing differences": "distance-graph-densities",
    "Oravcová–Soták conjecture for five to eight distances": "oravcova-sotak",
    "Johnson–Kaya–Matzke conjecture on Babai spectra of paths": "babai-spectrum-paths",
    "Two-difference Motzkin theorem": "two-difference-motzkin",
    "Tight six speeds and critical planes": "tight-six-speeds",
    "Six-speed spectrum": "six-speed-spectrum",
    "Eight-runner equality cases": "tight-seven-speeds",
    "Nine-runner equality case": "tight-eight-speeds",
    "Symmetric four-point density": "symmetric-four-point-density",
    "Packing with two nonmixed gaps": "nonmixed-gap-packing",
    "Haralambis three-difference theorem": "haralambis-three-differences",
    "Five-speed spectrum": "five-speed-spectrum",
    "Tight nine-speed sets": "tight-nine-speeds",
    "Seven-speed spectrum": "seven-speed-spectrum",
    "Eight-speed spectrum": "eight-speed-spectrum",
    "Eleven-through-fourteen-runner equality": "tight-eleven-to-fourteen",
    "Mazák–Zrubák conjecture on complete graphs minus an edge": "circular-index-complete-minus-edge",
    "Circular chromatic index of complete graphs minus a few edges": "circular-index-complete-minus-edges",
    "The binomial equation conjecture of Deng, Tidor and Zhao": "binomial-sidon",
    "Rank and affine obstructions for the Erdős box problem": "erdos-1158-affine-boxes",
    "Fishburn’s regular-polygon threshold": "fishburn-polygon-rigidity",
    "Shallit’s divisibility problem for finite automata": "shallit-divisibility",
    "Černý’s conjecture for swaps and directed three-cycles (partial)": "cerny-two-positions",
    "Dawkins–Nappo–Tong–Zimbizi wild-number conjecture with seven orders remaining": "wild-number-complete-graphs",
}


def landing_lean_status(source_text: str) -> str:
    """Mathematical scope and formalization status are independent axes."""
    explicit = re.search(r"(?im)^\*\*Lean status:\*\*\s*(\w+)\b", source_text)
    if explicit:
        status = explicit.group(1).lower()
        if status not in STATUS_LABELS:
            raise ValueError(f"Unknown landing-page Lean status: {status}")
        return status
    if re.search(r"(?:no Lean formalization|not (?:yet )?formalized|pending Lean formalization)", source_text, re.I):
        return "none"
    raise ValueError("Landing page needs an explicit Lean status")


def escape(value: object) -> str:
    return html.escape(str(value), quote=True)


def nodes(value):
    """Yield every AST node in document order. A caller may edit the node it holds."""
    stack = [value]
    while stack:
        value = stack.pop()
        if isinstance(value, dict):
            yield value
            value = value.get("c")
        if isinstance(value, list):
            stack.extend(item for item in reversed(value) if isinstance(item, (dict, list)))


def plain(value, *, skip_links=False) -> str:
    if isinstance(value, list):
        return "".join(plain(item, skip_links=skip_links) for item in value)
    if not isinstance(value, dict):
        return ""
    kind = value.get("t")
    content = value.get("c", [])
    if kind == "Str":
        return content
    if kind in {"Space", "SoftBreak", "LineBreak"}:
        return " "
    if kind in {"Code", "CodeBlock", "Math"}:
        return content[-1]
    if kind in {"Link", "Image"}:
        return "" if skip_links else plain(content[1])
    if kind == "Header":
        return plain(content[2])
    if kind in {"RawInline", "RawBlock"}:
        return ""
    result = plain(content, skip_links=skip_links)
    if kind in {"Para", "Plain", "BlockQuote"}:
        return result + " "
    return result


def clean_text(value: str) -> str:
    return re.sub(r"\s+", " ", value).strip()


def excerpt(value: str, limit=185) -> str:
    value = clean_text(value)
    if len(value) <= limit:
        return value
    return value[: limit - 1].rsplit(" ", 1)[0].rstrip(".,;:") + "…"


def slugify(value: str) -> str:
    value = unicodedata.normalize("NFKD", value).encode("ascii", "ignore").decode()
    return re.sub(r"[^a-z0-9]+", "-", value.lower()).strip("-")


def git(*args: str) -> str:
    result = subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True)
    return result.stdout.strip() if result.returncode == 0 else ""


def source_dates(sources):
    """Match git log -1 --format=%cI -- PATH for every source in one pass.

    Like Git, follow each path back from HEAD until a commit changes it. A
    merge that keeps the version of a parent is followed to the first such
    parent. Any other merge changed the path itself. Untracked and unusually
    named files are left out for the per-file query.
    """
    commits = [line.split(" ") for line in
               git("log", "--topo-order", "--format=%H %P %cI", "HEAD", "--").splitlines()]
    pairs = [(commit, parent) for commit, *parents, _ in commits for parent in parents]
    history = subprocess.run(
        ["git", "-C", str(ROOT), "-c", "core.quotePath=true", "diff-tree", "--stdin", "--always",
         "--root", "-r", "--name-only", "--no-renames"],
        input="".join(f"{commit} {parent}".strip() + "\n" for commit, parent in pairs), capture_output=True, text=True)
    changes, names = [], None
    headers = {commit for commit, *_ in commits}
    for line in history.stdout.splitlines():
        if line in headers:
            names = set()
            changes.append(names)
        elif line in sources:
            names.add(line)
    if history.returncode or not changes or len(changes) != len(pairs):
        return {}
    changed = dict(zip(pairs, changes))
    dates = {}
    waiting = {commits[0][0]: set(sources)}
    for commit, *parents, date in commits:
        paths = waiting.pop(commit, None)
        for parent in parents:
            if not paths:
                break
            differ = paths & changed[commit, parent]
            paths -= differ
            if parent in waiting:
                waiting[parent] |= paths
            else:
                waiting[parent] = paths
            paths = differ
        if paths:
            dates.update(dict.fromkeys(paths, date))
    return dates


@functools.cache
def pandoc_renders_tag() -> bool:
    """Whether this Pandoc's MathML writer accepts ``\\tag``.

    Pandoc 3.1 (the version Ubuntu 24.04 packages, which CI and the Pages
    host use) renders ``\\tag{n}`` as an equation label. Later 3.x releases
    reject it ("unexpected control sequence \\tag"), which stops the build.
    """
    result = subprocess.run(
        ["pandoc", "--from", "markdown", "--to", "html5", "--mathml"],
        input="$$a=b \\tag{1}$$", capture_output=True, text=True,
    )
    return result.returncode == 0 and "Could not convert TeX math" not in result.stderr


TAG = re.compile(r"\\tag\*?\{([^{}]*)\}")


def portable_tags(formula: str) -> str:
    """Write ``\\tag{n}`` as a trailing ``(n)`` where Pandoc cannot label it."""
    if "\\tag" not in formula or pandoc_renders_tag():
        return formula
    return TAG.sub(lambda match: "\\qquad(\\text{" + match.group(1) + "})", formula)


def prepare_math(formula: str) -> str:
    """Rewrite TeX that GitHub renders and Pandoc rejects: ``{\\bf x}``, ``\\Bigl`` and ``\\tag``."""
    formula = re.sub(r"\{\\(rm|bf|cal)(?![A-Za-z])\s*([^{}]+)\}", r"{\\math\1{\2}}", formula)
    return portable_tags(re.sub(r"\\Bigl(?![A-Za-z]|\s*\.)", r"\\Big", formula))


def pandoc(arguments, *, text=None) -> str:
    result = subprocess.run(["pandoc", *arguments], input=text, capture_output=True, text=True)
    check_pandoc(result.stderr, result.returncode)
    return result.stdout


def check_pandoc(stderr, status):
    if status:
        raise RuntimeError(stderr.strip() or "Pandoc failed")
    if "Could not convert TeX math" in stderr:
        raise RuntimeError("A formula could not be rendered as MathML:\n" + stderr.strip())
    if stderr.strip():
        print(stderr.strip(), file=sys.stderr)


class ConversionCache:
    """Pandoc output on disk, keyed by everything that determines it.

    A conversion depends only on the Pandoc version, the worker script, the
    reader, the mode and the input bytes. A changed input has a new key, so
    entries never need invalidating, only pruning once they fall out of use.
    An unreadable or damaged entry counts as a miss. The directory must hold
    nothing else, because pruning deletes its old files.
    """

    UNUSED_DAYS = 14

    def __init__(self, directory: Path, *identity: bytes):
        self.directory = directory
        self.identity = b"".join(hashlib.sha256(part).digest() for part in identity)

    def path(self, mode: str, data: bytes) -> Path:
        name = hashlib.sha256(self.identity + mode.encode() + b"\0" + data).hexdigest()
        return self.directory / name[:2] / name[2:]

    def get(self, path: Path) -> str | None:
        try:
            output = zlib.decompress(path.read_bytes()).decode()
        except (OSError, zlib.error, UnicodeDecodeError):
            return None
        with suppress(OSError):
            os.utime(path)
        return output

    def put(self, path: Path, output: bytes):
        # Replace atomically: other builds may share the directory.
        temporary = None
        try:
            path.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as stream:
                temporary = stream.name
                stream.write(zlib.compress(output, 1))
            os.replace(temporary, path)
        except OSError:
            if temporary:
                Path(temporary).unlink(missing_ok=True)

    def prune(self):
        oldest = time.time() - self.UNUSED_DAYS * 86400
        for path in self.directory.glob("??/*"):
            with suppress(OSError):
                if path.stat().st_mtime < oldest:
                    path.unlink()


@contextmanager
def pandoc_pool(count, cache_directory=None):
    """Amortize process startup across documents, keeping separate Pandoc reads."""
    version = subprocess.check_output(["pandoc", "--version"], text=True)
    if "+lua" not in version:
        yield None
        return
    worker = ROOT / "site/pandoc-worker.lua"
    cache = cache_directory and ConversionCache(
        cache_directory, version.encode(), worker.read_bytes(), READER.encode())
    available = LifoQueue()
    with ExitStack() as stack:
        for _ in range(count):
            # A file keeps large diagnostics from blocking the output pipe.
            errors = stack.enter_context(tempfile.TemporaryFile(buffering=0))
            proc = stack.enter_context(subprocess.Popen(
                ["pandoc", "lua", str(worker), READER],
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=errors))
            available.put((proc, errors))

        def convert(mode, data):
            path = cache and cache.path(mode, data)
            if path and (output := cache.get(path)) is not None:
                return output + "\n"
            proc, errors = available.get()
            try:
                proc.stdin.write(f"{mode} {len(data)}\n".encode() + data)
                proc.stdin.flush()
                size = proc.stdout.readline()
                if not size:
                    errors.seek(0)
                    raise RuntimeError(errors.read().decode() or "Pandoc stopped unexpectedly")
                output = proc.stdout.read(int(size))
                if len(output) != int(size):
                    raise RuntimeError("Incomplete Pandoc response")
                if errors.tell():
                    errors.seek(0)
                    diagnostic = errors.read().decode()
                    errors.seek(0)
                    errors.truncate()
                    check_pandoc(diagnostic, 0)
                elif path:  # Repeat any diagnostic on the next build.
                    cache.put(path, output)
                return output.decode() + "\n"
            finally:
                available.put((proc, errors))

        yield convert
        while not available.empty():
            proc, errors = available.get()
            proc.stdin.close()
            status = proc.wait()
            errors.seek(0)
            check_pandoc(errors.read().decode(), status)
    if cache:
        cache.prune()


def read_markdown(arguments, *, text=None) -> dict:
    return parse_markdown(pandoc(["--from", READER, "--to", "json", *arguments], text=text))


def parse_markdown(data):
    ast = json.loads(data)
    for node in nodes(ast["blocks"]):
        if node.get("t") == "CodeBlock" and node["c"][0][1] == ["math"]:
            tex = node["c"][1]
            node.update(t="Para", c=[{"t": "Math", "c": [{"t": "DisplayMath"}, tex]}])
        elif node.get("t") == "Math" and node["c"][0]["t"] == "InlineMath":
            tex = node["c"][1]
            if tex.startswith("`") and tex.endswith("`"):
                node["c"][1] = tex[1:-1]
    return ast


@dataclass
class Document:
    source: str
    route: str
    ast: dict
    title: str
    lastmod: str


@dataclass
class Result:
    slug: str
    title: str
    category: str
    status: str
    summary: str
    summary_blocks: list = field(default_factory=list)
    scope: str = "result"
    search: str = ""
    checked_scope: str = ""
    status_page: str = ""


class Builder:
    def __init__(self, output: Path, base_url: str, workers: int, cache: Path | None = None):
        self.output = output.resolve()
        self.base_url = base_url.rstrip("/") + "/"
        self.base_path = urlsplit(self.base_url).path
        self.workers = workers
        self.cache = cache
        self.convert = None
        self.documents: dict[str, Document] = {}
        self.groups: dict[str, list[Document]] = {}
        self.results: list[Result] = []
        self.result_map: dict[str, Result] = {}
        self.pages: list[dict] = []
        self.copied_files: set[str] = set()
        self.commit = git("rev-parse", "HEAD")
        self.commit_date = git("show", "-s", "--format=%cI", "HEAD")
        self.source_dirty = bool(git("status", "--porcelain", "--untracked-files=normal"))

    def url(self, route="") -> str:
        return self.base_path + route

    def canonical(self, route="") -> str:
        return self.base_url + route

    @staticmethod
    def route_for(source: str) -> str:
        if source == "README.md":
            return ""
        if source == "CONTENTS.md":
            return "catalogue/"
        if source == "HISTORY.md":
            return "history/"
        path = PurePosixPath(source)
        if path.name.lower() == "readme.md":
            return str(path.parent).lower() + "/"
        return str(path.with_suffix("")).lower() + "/"

    def read_document(self, document: Document):
        if document.ast:
            return
        source = document.source
        if self.convert:
            document.ast = parse_markdown(self.convert("read", (ROOT / source).read_bytes()))
        else:
            document.ast = read_markdown([str(ROOT / source)])
        title = next((plain(node) for node in document.ast["blocks"] if node.get("t") == "Header"), PurePosixPath(source).stem)
        document.title = SOURCE_TITLES.get(source, clean_text(title))
        if not document.lastmod:
            document.lastmod = git("log", "-1", "--format=%cI", "--", source)

    def read_sources(self):
        sources = {"README.md", "CONTENTS.md", "HISTORY.md"}
        sources.update(path.relative_to(ROOT).as_posix() for path in (ROOT / "results").rglob("*.md"))
        sources.update(path.relative_to(ROOT).as_posix() for path in (ROOT / "docs").rglob("*.md"))
        # Links need every route, but only siblings need one another's titles.
        # Keep the catalogue inputs and parse the rest one result at a time.
        dates = source_dates(sources)
        for source in sorted(sources):
            document = Document(source, self.route_for(source), {}, "", dates.get(source, ""))
            self.documents[source] = document
            parts = source.split("/", 2)
            if parts[0] == "results" and len(parts) == 3:
                self.groups.setdefault(parts[1], []).append(document)
        routes = [document.route for document in self.documents.values()]
        if len(routes) != len(set(routes)):
            raise ValueError("Two source documents produce the same public route")
        for source in ("README.md", "CONTENTS.md", "docs/partial-results.md", *LEAN_STATUS_PAGES):
            if source in self.documents:
                self.read_document(self.documents[source])

    @staticmethod
    def result_slug(value, source: str = "") -> str | None:
        for node in nodes(value):
            if node.get("t") == "Link":
                href = node["c"][2][0]
                if href.startswith(f"{REPOSITORY}/blob/main/results/"):
                    href = href.removeprefix(f"{REPOSITORY}/blob/main/")
                elif source:
                    href = posixpath.normpath(posixpath.join(posixpath.dirname(source), href))
                match = re.match(r"results/([^/]+)(?:/|$)", href)
                if match:
                    return match.group(1)
        return None

    def readme_result_entries(self) -> list[tuple[int, str, str]]:
        """Read the visible table, then the dropdown table; each down its left half, then its right."""
        expected = ["Problem", "Lean verification status"] * 2
        tables = []
        for block in self.documents["README.md"].ast["blocks"]:
            if block.get("t") != "Table":
                continue
            head = block["c"][3][1]
            if head and [clean_text(plain(cell[-1])) for cell in head[0][1]] == expected:
                tables.append(block)
        if not 1 <= len(tables) <= 2:
            raise ValueError("README needs a ranked four-column result table, optionally followed by one dropdown table")
        entries = []
        seen = set()
        for table in tables:
            rows = [row[1] for body in table["c"][4] for row in body[3]]
            if not rows or any(len(row) != 4 for row in rows):
                raise ValueError("README result rows need four columns")
            for offset in (0, 2):
                for index, row in enumerate(rows):
                    problem, verification = row[offset][-1], row[offset + 1][-1]
                    text = clean_text(plain(verification))
                    if not clean_text(plain(problem)) and not text and offset == 2 and index == len(rows) - 1:
                        continue
                    slug = self.result_slug(problem)
                    rank_text = clean_text(plain(problem, skip_links=True))
                    match = re.fullmatch(r"([1-9][0-9]*)\.", rank_text)
                    if not slug or not match or text not in {"✅", "🟢", "🟡", "⬜"}:
                        raise ValueError(f"Invalid README result pair: {slug}, {rank_text!r}, {text!r}")
                    rank = int(match[1])
                    if rank != len(entries) + 1:
                        raise ValueError(f"Invalid README rank for {slug}: {rank}, expected {len(entries) + 1}")
                    if slug in seen:
                        raise ValueError(f"Duplicate README result row: {slug}")
                    seen.add(slug)
                    entries.append((rank, slug, text))
        return entries

    def catalogue_order(self, results):
        """Ranked pairs first, then unranked results in the order listed in the guide."""
        order = [slug for _, slug, _ in self.readme_result_entries()]
        for source in ("docs/partial-results.md", "README.md"):
            for link in nodes(self.documents[source].ast["blocks"]):
                if link.get("t") == "Link":
                    slug = self.result_slug(link, source)
                    if slug in results and slug not in order:
                        order.append(slug)
        return order + [slug for slug in results if slug not in order]

    def read_results(self):
        category = "Mathematics"
        found: dict[str, Result] = {}
        for block in self.documents["CONTENTS.md"].ast["blocks"]:
            if block.get("t") == "Header" and block["c"][0] == 2:
                category = clean_text(plain(block))
            elif block.get("t") == "Table":
                for body in block["c"][4]:
                    for row in body[3]:
                        cells = row[1]
                        if len(cells) < 3:
                            continue
                        slug = self.result_slug(cells[0][-1])
                        if not slug:
                            continue
                        if slug in found:
                            raise ValueError(f"Duplicate catalogue entry for {slug}")
                        status_text = plain(cells[2][-1])
                        if "◐" in status_text or "🟡" in status_text or "Partial" in status_text:
                            status = "partial"
                        elif "☑" in status_text or "✅" in status_text or "Formalized" in status_text or "Complete" in status_text:
                            status = "full"
                        elif "☐" in status_text or "⬜" in status_text or "Not formalized" in status_text:
                            status = "none"
                        else:
                            raise ValueError(f"Unrecognized Lean status for {slug}: {status_text!r}")
                        found[slug] = Result(
                            slug, clean_text(plain(cells[0][-1])), category, status,
                            clean_text(plain(cells[1][-1])), cells[1][-1],
                            scope=catalogue_scope(slug),
                        )
            elif block.get("t") == "BulletList" and "partial" in category.lower():
                for item in block["c"]:
                    slug = self.result_slug(item)
                    if not slug:
                        continue
                    landing = self.documents.get(f"results/{slug}/README.md")
                    if not landing:
                        raise ValueError(f"No landing page for {slug}")
                    self.read_document(landing)
                    source_text = (ROOT / landing.source).read_text()
                    try:
                        status = landing_lean_status(source_text)
                    except ValueError as error:
                        raise ValueError(f"Partial result {slug} needs an explicit Lean status in its README") from error
                    summary_item = json.loads(json.dumps(item))
                    utility_links = {"Local proof", "Frequency proof", "Replay", "Proof", "Reproduce", "Automorphism proof"}
                    for node in nodes(summary_item):
                        if node.get("t") == "Link" and clean_text(plain(node)) in utility_links:
                            node.clear()
                            node.update({"t": "Str", "c": ""})
                    summary = clean_text(plain(summary_item))
                    summary = re.sub(r"(?:\s*·\s*)+$", "", summary)
                    if slug in found:
                        raise ValueError(f"Duplicate catalogue entry for {slug}")
                    found[slug] = Result(
                        slug, landing.title, PARTIAL_CATEGORIES.get(slug, category), status,
                        summary, scope=catalogue_scope(slug, partial_category=category),
                    )
        landing_slugs = {PurePosixPath(source).parts[1] for source in self.documents if re.fullmatch(r"results/[^/]+/README\.md", source)}
        if set(found) != landing_slugs:
            raise ValueError(f"Catalogue/landing-page mismatch: missing {sorted(landing_slugs - set(found))}, extra {sorted(set(found) - landing_slugs)}")
        self.check_authoritative_statuses(found)
        alias_file = ROOT / "site" / "search-aliases.json"
        aliases = json.loads(alias_file.read_text()) if alias_file.exists() else {}
        if not isinstance(aliases, dict) or any(not isinstance(value, list) or any(not isinstance(alias, str) for alias in value) for value in aliases.values()):
            raise ValueError("Search aliases must map result slugs to arrays of strings")
        unknown_aliases = set(aliases) - set(found)
        if unknown_aliases:
            raise ValueError(f"Search aliases reference unknown results: {sorted(unknown_aliases)}")
        order = self.catalogue_order(found)
        for slug in order:
            result = found[slug]
            search_parts = [result.title, result.category, result.summary, slug.replace("-", " ")]
            search_parts.extend(aliases.get(slug, []))
            search_parts.append(result.checked_scope)
            result.search = " ".join(search_parts)
        self.results = [found[slug] for slug in order]
        self.result_map = found

    def check_authoritative_statuses(self, results: dict[str, Result]):
        checked = set()
        for page in LEAN_STATUS_PAGES:
            if page not in self.documents:
                raise ValueError(f"Missing Lean status page: {page}")
            table = next((block for block in self.documents[page].ast["blocks"] if block.get("t") == "Table"), None)
            if table is None:
                raise ValueError(f"The Lean status page {page} has no summary table")
            for body in table["c"][4]:
                for row in body[3]:
                    cells = row[1]
                    label = clean_text(plain(cells[0][-1]))
                    slug = next((slug for name, slug in STATUS_LABEL_SLUGS.items() if label == name or label.startswith(name + " (")), None)
                    if slug is None or slug not in results:
                        raise ValueError(f"Map the Lean summary label to its result slug: {label!r}")
                    if slug in checked:
                        raise ValueError(f"Duplicate authoritative Lean summary row for {slug}")
                    text = clean_text(plain(cells[1][-1]))
                    status = "full" if text.startswith("Complete") else "partial" if text.startswith("Partial") else "none" if text == "Not formalized" else None
                    if status is None:
                        raise ValueError(f"Unknown authoritative Lean status: {label}: {text}")
                    if page not in LEAN_STATUS_HOMES[status]:
                        raise ValueError(f"Move the {text!r} row for {slug} from {page} to {LEAN_STATUS_HOMES[status][0]}")
                    if results[slug].status != status:
                        raise ValueError(f"Stale catalogue status for {slug}: {results[slug].status}; {page} says {status}. Reconcile the source indexes before publishing.")
                    results[slug].checked_scope = clean_text(plain(cells[2][-1]))
                    results[slug].status_page = page
                    checked.add(slug)
        ranked = {slug for slug, result in results.items() if result.scope == "result"}
        # Unranked work with a Lean claim also needs an authoritative status.
        summary_required = ranked | {slug for slug, result in results.items() if result.status != "none"}
        if not summary_required <= checked:
            raise ValueError(f"Lean status summary mismatch: missing {sorted(summary_required - checked)}")
        readme_checked = set()
        for _, slug, text in self.readme_result_entries():
            if slug not in results:
                raise ValueError(f"Unknown README result: {slug}")
            status = {"✅": "full", "🟢": "partial", "🟡": "partial", "⬜": "none"}[text]
            if status != results[slug].status:
                raise ValueError(f"Stale README Lean status for {slug}: {text!r}; expected {results[slug].status}")
            readme_checked.add(slug)
        if readme_checked != ranked:
            raise ValueError(f"README result table does not match current catalogue: {sorted(readme_checked ^ ranked)}")

    def resolve_link(self, raw: str, source: str, *, image=False) -> str:
        if not raw or raw.startswith(("#", "mailto:", "tel:", "data:", "//")):
            return raw
        parsed = urlsplit(raw)
        if parsed.scheme or parsed.netloc:
            return raw
        path = unquote(parsed.path)
        target = posixpath.normpath(posixpath.join(posixpath.dirname(source), path)) if not path.startswith("/") else path.lstrip("/")
        if target.startswith("../"):
            raise ValueError(f"Source link escapes repository: {source}: {raw}")
        if path.endswith("/") or (ROOT / target).is_dir():
            landing = posixpath.normpath(posixpath.join(target, "README.md"))
            if landing in self.documents:
                target = landing
        suffix = ("?" + parsed.query if parsed.query else "") + ("#" + parsed.fragment if parsed.fragment else "")
        if target in self.documents:
            return self.url(self.documents[target].route) + suffix
        target_path = ROOT / target
        if not target_path.exists():
            # Existing source notes sometimes use repository-root links from
            # nested documents. Accept only a real, unambiguous root target.
            root_target = path.lstrip("/")
            if (ROOT / root_target).exists():
                target, target_path = root_target, ROOT / root_target
                if target in self.documents:
                    return self.url(self.documents[target].route) + suffix
            else:
                raise ValueError(f"Broken source link: {source}: {raw}")
        if target_path.suffix.lower() in {".pdf", ".png", ".jpg", ".jpeg", ".webp", ".gif", ".svg"}:
            self.copied_files.add(target)
            return self.url("files/" + quote(target)) + suffix
        kind = "tree" if target_path.is_dir() else "blob"
        return f"{REPOSITORY}/{kind}/main/{quote(target)}" + suffix

    def toc_label_html(self, header: dict, source: str) -> str:
        """Keep formulas in the sidebar without nesting links or copying heading IDs."""
        if not any(node.get("t") == "Math" for node in nodes(header)):
            return escape(clean_text(plain(header)))

        # Only text and math can go inside the existing navigation link.
        inlines = []
        for node in nodes(header["c"][2]):
            kind = node.get("t")
            if kind in {"Str", "Space", "Math"}:
                inlines.append(node)
            elif kind == "Code":
                inlines.append({"t": "Str", "c": plain(node)})
            elif kind in {"SoftBreak", "LineBreak"}:
                inlines.append({"t": "Space"})
        label, _ = self.render_blocks([{"t": "Plain", "c": inlines}], source)
        return label.strip()

    def render_blocks(self, blocks: list, source: str, *, strip_title=False) -> tuple[str, list]:
        # A summary shares its blocks with the catalogue table. Copy just that
        # row's text, never the whole catalogue. Article trees are consumed once.
        ast = self.documents[source].ast.copy()
        ast["blocks"] = blocks if strip_title else json.loads(json.dumps(blocks))
        if strip_title and ast["blocks"] and ast["blocks"][0].get("t") == "Header" and ast["blocks"][0]["c"][0] == 1:
            ast["blocks"].pop(0)
        toc = []
        for node in nodes(ast["blocks"]):
            if node.get("t") in {"Link", "Image"}:
                node["c"][2][0] = self.resolve_link(node["c"][2][0], source, image=node["t"] == "Image")
            elif node.get("t") == "Header":
                node["c"][0] = max(2, node["c"][0])
                if node["c"][0] <= 3:
                    toc.append((node["c"][0], node["c"][1][0], self.toc_label_html(node, source)))
            elif node.get("t") == "Math":
                node["c"][1] = prepare_math(node["c"][1])
        data = json.dumps(ast, ensure_ascii=False, separators=(",", ":"))
        if self.convert:
            rendered = self.convert("render", data.encode())
        else:
            rendered = pandoc(["--from", "json", "--to", "html5", "--mathml", "--wrap=none"], text=data)
        return rendered, toc

    def head(self, title: str, description: str, route: str, *, noindex=False) -> str:
        structured = {
            "@context": "https://schema.org",
            "@type": "CollectionPage" if not route else "WebPage",
            "name": title,
            "description": description,
            "url": self.canonical(route),
            "isPartOf": {"@type": "WebSite", "name": SITE_NAME, "url": self.base_url},
        }
        if route.startswith("results/"):
            slug = route.split("/")[1]
            if slug in EXTERNAL_CREDIT:
                attribution = EXTERNAL_CREDIT[slug]
                structured["creditText"] = (
                    f"Result and proof credited to {attribution.name}; original report: {attribution.url} "
                    f"{attribution.preparation}"
                ).rstrip()
        json_ld = json.dumps(structured, ensure_ascii=False).replace("<", "\\u003c")
        return f'''<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light">
<meta name="theme-color" content="#f7f9f8">
<title>{escape(title)}</title>
<meta name="description" content="{escape(description)}">
<meta name="robots" content="{'noindex,follow' if noindex else 'index,follow'}">
<link rel="canonical" href="{escape(self.canonical(route))}">
<meta property="og:type" content="{'website' if not route else 'article'}">
<meta property="og:site_name" content="{SITE_NAME}">
<meta property="og:title" content="{escape(title)}">
<meta property="og:description" content="{escape(description)}">
<meta property="og:url" content="{escape(self.canonical(route))}">
<meta name="twitter:card" content="summary">
<meta name="twitter:title" content="{escape(title)}">
<meta name="twitter:description" content="{escape(description)}">
<link rel="icon" type="image/svg+xml" href="{escape(self.url('assets/favicon.svg'))}">
<link rel="stylesheet" href="{escape(self.url('assets/site.css'))}">
<script type="application/ld+json">{json_ld}</script>
<script src="{escape(self.url('assets/site.js'))}" defer></script>'''

    def shell(self, content: str, *, title: str, description: str, route: str, source: str | None = None, noindex=False, page_class="detail-page", redirect_to: str | None = None) -> str:
        refresh = f'<meta http-equiv="refresh" content="0; url={escape(redirect_to)}">\n' if redirect_to else ""
        source_link = f'<a href="{REPOSITORY}/blob/main/{quote(source)}">View source</a>' if source else f'<a href="{REPOSITORY}">Source repository</a>'
        revision = f'<a href="{REPOSITORY}/commit/{self.commit}">Source {self.commit[:7]}</a>' if self.commit else ""
        if self.source_dirty:
            revision += '<span class="source-local-note">Local changes</span>'
        return f'''<!doctype html>
<html lang="en">
<head>
{self.head(title, description, route, noindex=noindex)}
{refresh}</head>
<body class="{page_class}">
<a class="skip-link" href="#main">Skip to content</a>
<header class="site-header">
  <div class="container header-inner">
    <a class="brand" href="{self.url()}"><img src="{self.url('assets/favicon.svg')}" alt="" width="28" height="28"><span>{SITE_NAME}</span></a>
    <nav class="site-nav" aria-label="Main navigation">
      <a href="{self.url()}">Results</a>
      <a href="{self.url('docs/verification/')}">Verification</a>
      <a href="{self.url('docs/lean-status/')}">Lean status</a>
      <a href="{REPOSITORY}">GitHub</a>
    </nav>
  </div>
</header>
<main id="main" class="container">
{content}
</main>
<footer class="site-footer">
  <div class="container footer-inner">
    <p>Curated by OpenAI Codex and <a href="https://itsdavis.com/">Cinna Davis</a>. External contributions are credited individually.</p>
    <nav aria-label="Footer navigation">{source_link}<a href="{self.url('catalogue/#primary-sources')}">Primary sources</a><a href="{self.url('history/')}">History</a>{revision}</nav>
  </div>
</footer>
</body>
</html>
'''

    def save_page(self, route: str, rendered: str | list[str], title: str, description: str, source=None, *, lastmod="", noindex=False):
        relative = route + "index.html" if route.endswith("/") or not route else route
        path = self.output / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("w", encoding="utf-8") as stream:
            if isinstance(rendered, str):
                stream.write(rendered)
            else:
                stream.writelines(rendered)
        self.pages.append({"route": route, "file": relative, "title": title, "description": description, "canonical": self.canonical(route), "source": source, "lastmod": lastmod, "noindex": noindex})

    def build_index(self):
        categories = sorted({result.category for result in self.results})
        options = ''.join(f'<option value="{slugify(category)}">{escape(category)}</option>' for category in categories)
        counts = {status: sum(result.status == status for result in self.results) for status in STATUS_LABELS}
        rows = []
        search_entries = []
        for result in self.results:
            route = f"results/{result.slug}/"
            proof = f"results/{result.slug}/PROOF.md"
            if result.summary_blocks:
                summary, _ = self.render_blocks(result.summary_blocks, "CONTENTS.md")
            else:
                summary = f"<p>{escape(result.summary)}</p>"
            label = SCOPE_LABELS.get(result.scope)
            scope_label = f'<span class="scope-label">{label}</span>' if label else ""
            proof_link = f'<a href="{self.url(self.documents[proof].route)}">Proof</a>' if proof in self.documents else ""
            rows.append(f'''<article class="result-row" data-result="{result.slug}" data-search="{escape(result.search)}" data-category="{slugify(result.category)}" data-status="{result.status}" data-scope="{result.scope}">
  <div class="result-main">
    <div class="result-meta"><span>{escape(result.category)}</span>{scope_label}</div>
    <h2 class="result-title"><a href="{self.url(route)}">{escape(result.title)}</a></h2>
    <div class="result-summary">{summary}</div>
  </div>
  <div class="result-side"><span class="status" data-status="{result.status}">{STATUS_LABELS[result.status]}</span><div class="result-links"><a href="{self.url(route)}">Read result</a>{proof_link}</div></div>
</article>''')
            search_entries.append({"slug": result.slug, "title": result.title, "url": self.url(route), "summary": result.summary, "category": result.category, "status": result.status, "scope": result.scope, "search": result.search})
        intro = "Proofs, counterexamples, and partial results in combinatorics and number theory, with reproducible checks and Lean 4 formalizations."
        content = f'''<section class="intro" aria-labelledby="collection-title">
  <h1 id="collection-title" class="intro-title">Solved conjectures</h1>
  <p class="intro-description">{intro}</p>
  <p class="intro-meta">{len(self.results)} research entries · {counts['full']} stated results formalized in Lean · {counts['partial']} partial formalizations · {counts['none']} not formalized</p>
</section>
<section class="catalogue" aria-label="Research catalogue">
  <form class="catalogue-tools" role="search" method="get" action="{self.url()}">
    <div class="search-field"><label for="search">Search results</label><input type="search" id="search" name="q" placeholder="Problem, author, or OEIS number" autocomplete="off" aria-controls="result-list"></div>
    <div class="filter-field"><label for="category">Subject</label><select id="category" name="category"><option value="">All subjects</option>{options}</select></div>
    <div class="filter-field"><label for="lean-status">Lean status</label><select id="lean-status" name="lean"><option value="">All statuses</option><option value="full">Formalized stated result</option><option value="partial">Partial formalization</option><option value="none">Not formalized</option></select></div>
    <button id="clear-filters" class="clear-filters" type="button">Clear filters</button>
  </form>
  <noscript><style>.catalogue-tools{{display:none}}</style><p class="collection-note">All results are listed below. Search and filters require JavaScript.</p></noscript>
  <div class="catalogue-summary"><p id="results-count" aria-live="polite">{len(self.results)} results</p><a href="{self.url('catalogue/')}">Full catalogue and sources</a></div>
  <div id="result-list" class="result-list"><!-- catalogue rows --></div>
  <div id="empty-state" class="empty-state" hidden><h2>No matching results</h2><p>Try a shorter search or clear the filters.</p></div>
</section>
<aside class="collection-note"><p><a href="{self.url('docs/lean-status/')}">What Lean verifies</a> · <a href="{self.url('docs/partial-results/')}">Partial results and supplements</a></p></aside>'''
        title = "Solved mathematical conjectures: proofs and Lean 4 formalizations"
        # Avoid several full-size copies of the inline search text.
        shell = self.shell(content, title=title, description=intro, route="", source="README.md", page_class="index-page")
        head, tail = shell.split("<!-- catalogue rows -->")
        self.save_page("", [head, *rows, tail], title, intro, "README.md", lastmod=self.documents["README.md"].lastmod)
        with (self.output / "search.json").open("w", encoding="utf-8") as output:
            json.dump(search_entries, output, ensure_ascii=False, separators=(",", ":"))
            output.write("\n")

    def sidebar(self, document: Document, result: Result | None, toc: list) -> str:
        sections = []
        if result:
            items = []
            prefix = f"results/{result.slug}/"
            for filename, label in [("README.md", "Result overview"), ("PROOF.md", "Proof"), ("LEAN.md", "Lean details")]:
                source = prefix + filename
                if source in self.documents:
                    current = ' aria-current="page"' if source == document.source else ""
                    items.append(f'<li><a href="{self.url(self.documents[source].route)}"{current}>{label}</a></li>')
            sections.append('<nav class="article-nav" aria-label="Result pages"><h2>Result</h2><ul>' + ''.join(items) + '</ul></nav>')
            other = [doc for doc in self.groups[result.slug] if PurePosixPath(doc.source).name not in {"README.md", "PROOF.md", "LEAN.md"}]
            if other:
                items = ''.join(f'<li><a href="{self.url(doc.route)}"{chr(32) + "aria-current=\"page\"" if doc.source == document.source else ""}>{escape(doc.title)}</a></li>' for doc in other)
                sections.append('<nav class="article-nav" aria-label="Supporting notes"><h2>Supporting notes</h2><ul>' + items + '</ul></nav>')
        if toc:
            items = ''.join(f'<li class="toc-level-{level}"><a href="#{escape(anchor)}">{label_html}</a></li>' for level, anchor, label_html in toc)
            sections.append('<nav class="page-toc" aria-label="On this page"><h2>On this page</h2><ul>' + items + '</ul></nav>')
        return '<aside class="article-sidebar">' + ''.join(sections) + '</aside>'

    def build_group(self, slug: str):
        documents = self.groups[slug]
        for document in documents:
            self.read_document(document)
        if result := self.result_map.get(slug):
            text = [clean_text(plain(doc.ast["blocks"])) for doc in documents]
            result.search = clean_text(" ".join([result.search, *text]))
        for document in documents:
            self.build_document(document)

    def build_document(self, document: Document):
        if document.source == "README.md":
            document.ast.clear()
            return
        self.read_document(document)
        parts = PurePosixPath(document.source).parts
        result = self.result_map.get(parts[1]) if parts[0] == "results" and len(parts) > 1 else None
        original_heading = next((node["c"][1][0] for node in document.ast["blocks"] if node.get("t") == "Header" and node["c"][0] == 1), "page-title")
        result_landing = result is not None and parts[2:] == ("README.md",)
        display_title = result.title if result_landing else document.title
        heading_html = escape(display_title)
        blocks = document.ast["blocks"]
        # Render the original title's math before render_blocks consumes the H1.
        # Catalogue titles and explicit source titles take precedence.
        if (not result_landing and document.source not in SOURCE_TITLES
                and blocks and blocks[0].get("t") == "Header" and blocks[0]["c"][0] == 1
                and any(node.get("t") == "Math" for node in nodes(blocks[0]))):
            heading_html, _ = self.render_blocks([{"t": "Plain", "c": blocks[0]["c"][2]}], document.source)
            heading_html = heading_html.strip()
        body, toc = self.render_blocks(blocks, document.source, strip_title=True)
        document.ast.clear()
        role = ""
        if result and not result_landing:
            folders = parts[2:-1]
            stem = PurePosixPath(parts[-1]).stem
            path_labels = folders if parts[-1] == "README.md" else (*folders, stem)
            role = " / ".join(label.replace("-", " ").capitalize() for label in path_labels)
            if not folders and parts[-1] == "LEAN.md":
                role = "Lean details"
        title = (f"{result.title}: {role}" if result and role else display_title) + f" | {SITE_NAME}"
        if result:
            credit_prefix = f"Proof credited to {EXTERNAL_CREDIT[result.slug].name}. " if result.slug in EXTERNAL_CREDIT else ""
            label = SCOPE_LABELS.get(result.scope)
            scope_prefix = f"{label}. " if label else ""
            role_prefix = role + ". " if role else ""
            snippet = result.summary
            if result.scope == "partial":
                snippet = re.sub(r"^[^.]+\((?:partial|open)\)\.\s*", "", snippet)
            if result.slug in EXTERNAL_CREDIT:
                snippet = re.sub(r"\s*Credited to @JesterInABarrel\.?\s*$", "", snippet)
            description = excerpt(credit_prefix + scope_prefix + role_prefix + snippet)
            parent = f'<a href="{self.url()}">All results</a><span aria-hidden="true">/</span><a href="{self.url(f"results/{result.slug}/")}">{escape(result.title)}</a>'
            # These written supplements fall outside the parent entry’s formalization.
            page_status = result.status
            if document.source in {
                "results/bulinski-rectangular-density/ENDPOINT-COUNTS-REVIEW.md",
                "results/bulinski-rectangular-density/ENDPOINT-COUNTS.md",
                "results/bulinski-rectangular-density/GAPS-REVIEW.md",
                "results/bulinski-rectangular-density/GAPS.md",
                "results/bulinski-rectangular-density/MIDPOINTS-REVIEW.md",
                "results/bulinski-rectangular-density/MIDPOINTS.md",
                "results/bulinski-rectangular-density/PAIR-CHECKS.md",
                "results/bulinski-rectangular-density/SHIFTS-REVIEW.md",
                "results/bulinski-rectangular-density/SHIFTS.md",
                "results/bulinski-rectangular-density/TENTS-REVIEW.md",
                "results/bulinski-rectangular-density/TENTS.md",
                "results/bulinski-rectangular-density/TWO-ROWS.md",
                "results/bulinski-rectangular-density/actions.md",
                "results/bulinski-rectangular-density/diagonal.md",
                "results/bulinski-rectangular-density/paired.md",
                "results/bulinski-rectangular-density/profiles.md",
                "results/cameron-clow-co-diamond-path-perfect/HALL-CONSTRUCTION.md",
                "results/cameron-clow-co-diamond-path-perfect/HAMILTONIAN.md",
                "results/cameron-clow-twok2-free-path-perfect/SELECTORS.md",
                "results/de-berg-sadhukhan-spieksma-one-stable-domination/EXTENSIONS.md",
                "results/erdos-554-odd-cycle-ratios/alternating.md",
                "results/erdos-554-odd-cycle-ratios/alternating-audit.md",
                "results/erdos-611-clique-transversals/BASE.md",
                "results/erdos-611-clique-transversals/INDUCED-BICLIQUES.md",
                "results/erdos-611-clique-transversals/PROOF.md",
                "results/erdos-611-clique-transversals/RECURSION-LIMIT.md",
                "results/erdos-611-clique-transversals/TWO-MEASURES.md",
                "results/erdos-866-pairwise-sums/spectral.md",
                "results/erdos-866-pairwise-sums/spectral-review.md",
                "results/erdos-866-pairwise-sums/spectral-sources.md",
                "results/erdos-arbitrary-cardinal-bipartization/SHIFT-EXPONENT-SHARP.md",
                "results/gyarfas-one-intersection/STARS.md",
                "results/komjath-property-b/WITNESSES.md",
                "results/komornik-upper-gaps/residual-limits.md",
                "results/komornik-upper-gaps/residual-review.md",
                "results/komornik-upper-gaps/three-digit-blocks.md",
                "results/komornik-upper-gaps/three-digit-conjugates.md",
                "results/komornik-upper-gaps/three-digit-review.md",
                "results/plambeck-siegel-03312/FOUR-HEAPS.md",
                "results/erdos-general-position-pinned-distances/CONE-EXPANSION.md",
                "results/erdos-general-position-pinned-distances/CONE-EXPANSION-AUDIT.md",
                "results/letac-unfair-dice/translated-supports.md",
                "results/letac-unfair-dice/translated-supports-audit.md",
                "results/letac-unfair-dice/lighter-weight.md",
                "results/letac-unfair-dice/progression-runs.md",
                "results/letac-unfair-dice/first-group.md",
                "results/letac-unfair-dice/lighter-weight-audit.md",
                "results/lonely-runner-two-insertions/RESIDUE-STABILITY.md",
                "results/lonely-runner-two-insertions/RESIDUE-AUDIT.md",
                "results/blazsik-lemons-one-intersection/AUDIT.md",
                "results/blazsik-lemons-one-intersection/COLOR-COST.md",
                "results/blazsik-lemons-one-intersection/LINEAR-RANK.md",
                "results/blazsik-lemons-one-intersection/LINEAR-REVIEW.md",
                "results/blazsik-lemons-one-intersection/balance.md",
                "results/blazsik-lemons-one-intersection/bounded-rank.md",
                "results/blazsik-lemons-one-intersection/dense-blocks.md",
                "results/blazsik-lemons-one-intersection/four-parts.md",
                "results/blazsik-lemons-one-intersection/hole.md",
                "results/blazsik-lemons-one-intersection/projection.md",
                "results/blazsik-lemons-one-intersection/reconfiguration.md",
                "results/blazsik-lemons-one-intersection/strong-blocks.md",
                "results/blazsik-lemons-one-intersection/two-unrestricted.md",
                "results/blazsik-lemons-one-intersection/two-vertices.md",
                "results/efx-additive-goods/FOUR-AUDIT.md",
                "results/efx-additive-goods/FOUR-REVIEW.md",
                "results/efx-additive-goods/OFFERS.md",
                "results/efx-additive-goods/ROUNDING.md",
                "results/efx-additive-goods/THREE-TYPES.md",
                "results/erdos-357-distinct-consecutive-sums/power-bound.md",
                "results/erdos-357-distinct-consecutive-sums/power-prefix.md",
                "results/erdos-357-distinct-consecutive-sums/power-review.md",
                "results/erdos-general-position-pinned-distances/AXIS-SEPARATION.md",
                "results/erdos-general-position-pinned-distances/EXEMPT-DIRECTIONS-REVIEW.md",
                "results/erdos-general-position-pinned-distances/EXEMPT-DIRECTIONS.md",
                "results/erdos-general-position-pinned-distances/LOCAL-AXES-REVIEW.md",
                "results/erdos-general-position-pinned-distances/LOCAL-AXES.md",
                "results/erdos-general-position-pinned-distances/TIGHT-LISTS.md",
                "results/erdos-hammer-838/CLUSTERS-REVIEW.md",
                "results/erdos-hammer-838/CLUSTERS.md",
                "results/erdos-hammer-838/COUNT-PROFILE.md",
                "results/erdos-hammer-838/FLAT-SUBSTITUTION.md",
                "results/erdos-hammer-838/LOWER-REVIEW.md",
                "results/erdos-hammer-838/LOWER.md",
                "results/erdos-hammer-838/STEEP-SUBSTITUTION.md",
                "results/erdos-local-transversals/fixed-seven/INTEGRAL-AUDIT.md",
                "results/erdos-local-transversals/fixed-seven/INTEGRAL.md",
                "results/green-12-abelian-mobius-ladder/COUNT.md",
                "results/green-12-abelian-mobius-ladder/DISTINCT.md",
                "results/green-12-abelian-mobius-ladder/EXTERIOR-AUDIT.md",
                "results/green-12-abelian-mobius-ladder/EXTERIOR-CHECKS.md",
                "results/green-12-abelian-mobius-ladder/EXTERIOR.md",
                "results/green-12-abelian-mobius-ladder/MOMENT-AUDIT.md",
                "results/green-12-abelian-mobius-ladder/MOMENT.md",
                "results/green-12-abelian-mobius-ladder/ORDERINGS.md",
                "results/green-12-abelian-mobius-ladder/PUNCTURED.md",
                "results/green-12-abelian-mobius-ladder/QUARTER-CHECKS.md",
                "results/green-12-abelian-mobius-ladder/QUARTER.md",
                "results/green-12-abelian-mobius-ladder/VARIANCE-CHECKS.md",
                "results/lambie-hanson-uhrik-disjoint-type-guessing/COUNTABLE-FORCING.md",
                "results/lambie-hanson-uhrik-disjoint-type-guessing/PRESCRIBED-TAIL-COORDINATES.md",
                "results/lambie-hanson-uhrik-disjoint-type-guessing/ROLE-EXCHANGE-TAIL.md",
                "results/lambie-hanson-uhrik-disjoint-type-guessing/SMALL-FORCING-REVIEW.md",
                "results/lambie-hanson-uhrik-disjoint-type-guessing/SMALL-FORCING.md",
                "results/lambie-hanson-uhrik-disjoint-type-guessing/TAIL-COORDINATE.md",
                "results/lambie-hanson-uhrik-disjoint-type-guessing/TAIL-REVIEW.md",
                "results/moore-fixed-radius/diameter-three/SEQUENCES-AUDIT.md",
                "results/moore-fixed-radius/diameter-three/SEQUENCES.md",
                "results/searles-counterexample/EVEN.md",
            }:
                page_status = "none"
            if document.source in {
                "results/pomerance-sarkozy-fluctuations/DEVIATIONS.md",
                "results/pomerance-sarkozy-fluctuations/PROCESS.md",
            }:
                page_status = "partial"
            scope_page = result.status_page or LEAN_STATUS_HOMES[result.status][0]
            status = f'<p class="article-meta"><span class="status" data-status="{page_status}">{STATUS_LABELS[page_status]}</span><a href="{self.url(scope_page.removesuffix(".md") + "/")}">Exact checked scope</a></p>'
            if result.checked_scope:
                status += f'<details class="scope-details"><summary>What Lean checks</summary><p>{escape(result.checked_scope)}</p></details>'
            note = SCOPE_NOTES.get(result.scope)
            scope = f'<p class="scope-note">{escape(note)}</p>' if note else ""
            credit = ""
            if result.slug in EXTERNAL_CREDIT:
                attribution = EXTERNAL_CREDIT[result.slug]
                detail = attribution.preparation or "This is an external contribution."
                credit = f'<p class="credit-note">Result and proof credited to <a href="{escape(attribution.url)}">{escape(attribution.name)}</a>. {escape(detail)}</p>'
        else:
            description = excerpt(f"{display_title} for the solved-conjectures research collection. Read source statements, reproducible checks, and the precise scope of formalization.")
            parent = f'<a href="{self.url()}">All results</a><span aria-hidden="true">/</span><span>{escape(display_title)}</span>'
            status = scope = credit = ""
        content = f'''<nav class="breadcrumbs" aria-label="Breadcrumb">{parent}</nav>
<header class="article-header"><h1 id="{escape(original_heading)}">{heading_html}</h1>{status}{scope}{credit}</header>
<div class="article-layout">{self.sidebar(document, result, toc)}<article class="prose">{body}</article></div>'''
        rendered = self.shell(content, title=title, description=description, route=document.route, source=document.source)
        self.save_page(document.route, rendered, title, description, document.source, lastmod=document.lastmod)

    def build_progressions_redirect(self):
        """Keep the case-sensitive proof link published in Erdős Ledger 1186 working."""
        source = "results/costello-elvin-interval-limit/PROGRESSIONS.md"
        route = source.removesuffix(".md") + "/"
        if (self.output / route / "index.html").exists():
            return  # Case-insensitive filesystems already serve the proof here.
        target = self.url(self.route_for(source))
        title = "Erdős 1186 proof link | Solved conjectures"
        description = "Continue to the proof about monochromatic progression densities on intervals and cycles."
        content = f'<h1>Erdős 1186</h1><p><a href="{escape(target)}">{description}</a></p>'
        rendered = self.shell(content, title=title, description=description, route=route,
                              source=source, noindex=True, redirect_to=target)
        self.save_page(route, rendered, title, description, noindex=True)

    def build_404(self):
        title = "Page not found | Solved conjectures"
        description = "Find a result, proof, or verification note in the solved-conjectures catalogue."
        content = f'<section class="intro error-page"><h1>Page not found</h1><p>This address does not match a published page.</p><p><a href="{self.url()}">Browse and search the catalogue</a></p></section>'
        self.save_page("404.html", self.shell(content, title=title, description=description, route="404.html", noindex=True), title, description, noindex=True)

    def write_sitemap(self):
        ns = "http://www.sitemaps.org/schemas/sitemap/0.9"
        ET.register_namespace("", ns)
        root = ET.Element(f"{{{ns}}}urlset")
        for page in sorted(self.pages, key=lambda page: page["route"]):
            if page["noindex"]:
                continue
            node = ET.SubElement(root, f"{{{ns}}}url")
            ET.SubElement(node, f"{{{ns}}}loc").text = page["canonical"]
            if page["lastmod"]:
                ET.SubElement(node, f"{{{ns}}}lastmod").text = page["lastmod"]
        ET.indent(root, space="  ")
        ET.ElementTree(root).write(self.output / "sitemap.xml", encoding="utf-8", xml_declaration=True)

    def build(self):
        if not shutil.which("pandoc"):
            raise RuntimeError("Pandoc 3.x is required. Install pandoc before building the site.")
        if self.output == ROOT or ROOT in self.output.parents and self.output.parts[-1] in {"results", "docs", "scripts", "site", "lean"}:
            raise ValueError("Refusing to use a source directory as the build output")
        self.output.mkdir(parents=True, exist_ok=True)
        # Only remove a previous output bearing this builder's manifest.
        previous_manifest = self.output / "build-manifest.json"
        if previous_manifest.exists() and json.loads(previous_manifest.read_text()).get("source_repository") != REPOSITORY:
            raise ValueError("Output belongs to a different source repository")
        if previous_manifest.exists() or (self.output / ".site-build-in-progress").exists():
            shutil.rmtree(self.output)
            self.output.mkdir(parents=True)
        elif any(self.output.iterdir()):
            raise ValueError(f"Output must be empty or contain a prior build-manifest.json: {self.output}")
        (self.output / ".site-build-in-progress").write_text("solved-conjectures static site build\n")
        # The publishing repository replaces pandoc_pool with a one-argument version that has its own cache.
        with pandoc_pool(self.workers, *([self.cache] if self.cache else [])) as self.convert:
            self.read_sources()
            self.read_results()
            with ThreadPoolExecutor(max_workers=self.workers) as pool:
                list(pool.map(self.build_group, self.groups))
                self.build_index()
                remaining = (doc for doc in self.documents.values()
                             if not re.match(r"results/[^/]+/", doc.source))
                list(pool.map(self.build_document, remaining))
        self.build_progressions_redirect()
        self.build_404()
        shutil.copytree(ROOT / "site" / "assets", self.output / "assets", dirs_exist_ok=True)
        for source in sorted(self.copied_files):
            target = self.output / "files" / source
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / source, target)
        (self.output / ".nojekyll").write_text("")
        self.write_sitemap()
        manifest = {
            "source_repository": REPOSITORY,
            "source_commit": self.commit,
            "source_commit_date": self.commit_date,
            "source_dirty": self.source_dirty,
            "base_url": self.base_url,
            "math_renderer": "Pandoc native MathML",
            "results": [{"slug": result.slug, "title": result.title, "status": result.status, "scope": result.scope, "category": result.category} for result in self.results],
            "pages": sorted(self.pages, key=lambda page: page["route"]),
        }
        (self.output / "build-manifest.json").write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n")
        (self.output / ".site-build-in-progress").unlink()
        print(f"Built {len(self.results)} result pages and {len(self.pages)} HTML pages in {self.output}")
        print(f"Canonical site: {self.base_url}")
        print(f"Source commit: {self.commit or 'unavailable'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "_site")
    parser.add_argument("--base-url", default=DEFAULT_URL, help="Absolute public site URL including its project path")
    parser.add_argument("--workers", type=int, default=min(8, os.cpu_count() or 2))
    parser.add_argument("--no-cache", action="store_true", help="Convert every document again. Hosted CI always does")
    args = parser.parse_args()
    if urlsplit(args.base_url).scheme not in {"http", "https"}:
        parser.error("--base-url must be an absolute HTTP(S) URL")
    if args.workers < 1:
        parser.error("--workers must be positive")
    cache = None
    if not args.no_cache and not os.environ.get("CI"):
        cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "solved-conjectures-site"
    Builder(args.output, args.base_url, args.workers, cache).build()


if __name__ == "__main__":
    main()




