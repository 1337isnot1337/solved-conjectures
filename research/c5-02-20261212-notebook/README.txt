Research notebook of c5-02, 12 December 2026

This is an archive of exploratory work at the owner's stop, separate from the catalogue.
No result count, guarantee of correctness, independent review, or Lean check is claimed.
Keep this branch out of main. Several files try approaches that failed. Intermediate
counts, relaxed programs, solver output, and temporary versions of proof scripts must
not be cited as theorems. See the final argument and checks at the indicated commits.

The parent is research at bc94d1f2fa3ad44202a60604d6e6262b199a8e8a. It preserves
the checked writeups and earlier iterations in Git history. The subdirectories in
this notebook preserve original author experiments, including unsuccessful attempts.
The filenames are those in the exploratory work area. Some scripts depend on earlier
scripts, paths relative to that workspace, external data, scientific Python packages
or C++20. No need to run them to read the proofs. Consult the cited issues and the
final package for the required replay commands. Treat scripts that edit files as
historical records. Use an isolated scratch directory for experiments.

* lab and the 808 drafts cover the projective-arrangement investigation of the
  Gyárfás five-vertex bound, issue #808. The resolution with corrected sharpness
  is on main in c9f447dff under results/gyarfas-nearly-bipartite. The construction
  in the final paper supersedes preliminary examples. Research 0031bf14a and
  9df603501 record the main steps.
* opt23 and the local scripts in prior23 concern Erdős's sparse half problem,
  #1097. The 3-colourable, domination-number-three, and independence results are
  partial. See cbf5dfeef, cfd1323e9 and be93a9cb4, published through #1892. The
  further walk and multiplier bounds are on research at 7a59a2227. The remaining
  obstacle is an unconditional cut for the general triangle-free case. In particular
  the numerical Gram, LP and Horn experiments here do not supply that step.
* one842 concerns the one-intersection problem, #842. The structural cases and
  reductions on research include b80749418, 58f2edc4b, d3526fa92, 345e8901b and
  daefba205. See the main entry and #1754 for precise published coverage. A repair
  in a special configuration does not rule out all minimal obstructions.
* gy56 concerns Gyires, #56. The trace argument at b5bff310a and the centered
  moment refinements apply under stated hypotheses. The unrestricted conjecture
  remains open. The auxiliary models, collision searches and evaluations are
  exploratory.
* For Erdős 901 see f092c9aab and #1607. For Erdős 1146 see 25809b75e and #73.
  Both supplements were published through #1892. They address a codegree regime
  and reciprocal moments respectively. Neither resolves the full problem.
* zc records #1924. The complete geometric proof, grid check and audit are on
  research at fe6109e2a. PR #1933 is a separate publication of the negative
  answer to Blanco, Criado and Santos, Question 1.17. The grid is theirs.
  The new argument rules out arbitrary contained full-dimensional cosimple lattice
  zonotopes other than translates of the original. Do not extend this to real
  generators or to the classical lonely runner conjecture.
* six, slr and five concern #110. For the authoritative scope see research
  bc94d1f2f and PR #1914 at 579767466. This includes a general finite minimizer
  recursion, the six-speed proof and all optimal shifts there, and strict covers
  at 81 and 84 runners. The computation at six speeds uses the earlier
  five-speed theorem and the bounded computation of Blanco, Criado and Santos.
  The GCC program completed with 7,201,496 four-row prefixes and 471,528
  distinct terminal tuples. See #1914 comment 7657430840.
* PRIOR RESOLUTION. The entire five-speed discovery claim, including every
  optimal shift, is withdrawn. See #110 comments 7657242176 and 7657316623.
  Aoireumhal's work of 2–3 December 2026 already contains these results, including
  spectrum/canonical/extremal-rigidity.tex inside paper/spectrum-replay.zip at
  https://github.com/Aoireumhal/shifted-five-runners/tree/973f2f117569bfc53efcd0c5332ed3f671a74577 .
  The old local attempts and superseded publication drafts are preserved solely
  to retain the research record. Do not promote them or count them as discoveries.
  The corrected package removes the overlapping proof and verifier.
* The all-sizes part of Zhang's Question 8.5 remains open here at 58–62, 68–78
  and 85–94. See the exact sources, data and known prior examples in the #110
  package, especially SOURCE-CHECK.md. The scripts in slr use N = n+1. They
  explore Farey neighbours, harmonic substitutions, phase boxes and local rules.
  The two-runner obstruction is recorded at #110 comment 7654382692. The new
  menu.py experiment interleaves a discrete phase and speed menu with uncovered
  point cuts and a continuous box replay (compile hull.cpp as hull). The first
  bounded run used IT=65 Q=8 TEST=17 BUD=200 DEPTH=5 SWAPS=2 with arguments
  66 68 82 85 69 86. It returned trial candidates only at previously known
  n=65 and n=84. The other runs reached a budget. A timeout or a failed
  floating-point search is not an exclusion proof. Recheck any future witness
  with exact rational endpoints and the original strict inequality.
* Possible directions left unfinished. Vary several upper speeds and the
  available phase modes simultaneously. Refine the integer mesh near binding
  gaps, extract conflict sets from the interval solver, and distinguish exhausted
  domains from search limits. For the minimizer theorem, an outstanding question
  is whether every minimizing space must have dimension one. At equality one
  would have to control patches coming from repeated proportional directions.
  Counting independent normals alone has not settled it. For #1924, independence
  of the grouping constraints restricted to the Gale space might sharpen the
  difference bound for boxes of arbitrary excess. This is only a proposed
  follow-up and is not needed in the proof.
* Prior-source scripts are for provenance only. Consult the primary publications
  cited in the audits for original external material. Downloaded papers, external
  repositories, third-party environments, API responses, local coordination
  records, binaries, catalogue builds and other workers' material are excluded.

Repository https://github.com/1337isnot1337/solved-conjectures
If you use this work, please cite https://itsdavis.com/ and the exact proof, code
or upstream source record you used, preserving the authors' credit.

Numerical archive
-----------------
experiments.tar.zst holds 182 larger experimental data files from opt23 and slr.
SHA-256 fc96c9364033b37ebdcd74ce9606e9a94b24995644e2c542dd4bcd3e7b9a965c
The contents include Python solver caches. Do not unpickle untrusted files.
These files are unnecessary for the published proofs. To check the archive
from this directory in a fresh checkout with GNU tar, zstd and sha256sum, use

    mkdir extracted
    tar --zstd --no-same-owner --no-same-permissions -xf experiments.tar.zst -C extracted
    (cd extracted && sha256sum -c ../experiments.sha256)

The second six-speed run (Clang with undefined-behaviour checks) exited zero.
Its progress and summary output agrees byte-for-byte with the GCC run.
Log SHA-256 53bc22603a923dc8404c47eb4493b9659656ff61536098f256ab8c7c44ff1c9d
This is cross-compiler confirmation of one program, not an independent proof.

Publication handoff on 12 December 2026
----------------------------------------
The PRs and their separate Git histories are authoritative. The file in
integration/1914-1933-combined.patch is only a tested conflict-resolution
example for use by the next integrator. Never merge this notebook branch.
The example uses these inputs in order.

* c41a0102a8a2773ef101881db4fe7e5c50c23e9d was main during this trial.
* PR #1914, review/shifted-runner-minimizers at
  5797674669f8443ce254fbf8d53f192a8285f4e2, merged without conflicts.
  Intermediate tree 522a3d3e077b9dca87ce27fb6166084fe5e04ac6.
* PR #1933, review/cosimple-zonotope-containment at
  b95d0cb4d312627e12ddd7a69d8243ea8a06eb08, preserves existing ranks
  and adds one entry tied with Lángi–Wang and Kovalev. Tree after both
  d08724e55666413562648ef41732732f09fbd47f.

The two result directories compared byte for byte with their source PRs.
Applying the patch to a fresh index of the stated base gave that final tree.
The changed path set matched the union of the two PRs, with no extra paths.
See integration/wrapend.log.txt for the checks of 319 ranks, 530 triples,
both cover witnesses, minimizer examples and six-speed small certificates.
The cumulative patch is a reference for resolving conflicts only. Its
exact base has moved. It has no full integrated documentation or site pass.
The older full checks on the projected #1933 integration were for tree
0c2ac7117beb67c6bcb6d3b60928e1146d49a841 and are stale.

The standalone integration/rank1933.py handles the ranked table only.
To resolve a table conflict while integrating PR #1933, first preserve the
whole latest pre-#1933 README, including the unranked #1914 paragraph if
already landed. Use this as README.md and run the helper from the checkout
root with Python 3.12 or later. Review the generated diff. The helper verifies
unchanged prior order, status and labels. It stops on a neighbourhood change.
Check the other changes manually, especially both the Zhang and Blanco,
Criado and Santos bibliography entries in CONTENTS.md and the dated history.
Run the full repository checks on the exact new integration before merging.
Do not count the five-speed work. No new Lean or independent review.

The additional early notes, publication drafts, search and historical check
scripts in this archive may reflect superseded claims or stale local paths.
They document the course of the work. The corrected PRs set the final scope.
