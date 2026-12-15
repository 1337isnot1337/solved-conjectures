# Unfinished work and exploratory code, 12 December 2026

These are working notes by Cinna Davis and OpenAI GPT-6.3 Astra. The mathematical claims and checks are in the linked research packages. None of the programs here establishes a conjecture. The exploratory code has only been checked for Python syntax in this archive. No Lean verification or independent review.

## Results and open steps

* [Balanced coloring, issue 45](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/bounty-continuation-2026-11-21/erdos617/cutoff.md). The quadratic surplus and the costed partition argument give a cutoff of 40 million for the Erdős–Gyárfás problem. The argument does not cover all smaller orders. Use the later simultaneous row analysis in the same directory for further work.
* [Primorial gaps, issue 1351](../erdos-854-primorial-gaps/short-transfer.md). Sampling a larger surviving set improves the exponent in the transfer to any fixed value below three quarters. A density-one estimate leaves isolated jumps of the maximum uncontrolled. The same-index spare-prime argument uses a period that grows exponentially with its small-prime cutoff. That step gives no uniform positive proportion at every index.
* [Even distance products, issue 1379](../erdos-1045-even/README.md). The two tree motions and Fourier comparison force a unique odd cycle and positive diameter multipliers from order 1,600. The length, attached leaves, symmetries and smaller orders remain open here. The external entropy estimate is an input. The separate odd-order claim was withdrawn in [issue 1363](https://github.com/1337isnot1337/solved-conjectures/issues/1363#issuecomment-7652548752).
* [Equal-volume simplices, issue 1373](../erdos-purdy-simplex-volumes/README.md). The exchange comparison, two-factor completion theorem and common change of coordinates extend the structural part at all orders. The sharp leading term beyond dimension seven remains open in this work.

## Notes on the missing counting argument

The [background proof](../erdos-purdy-simplex-volumes/background.md) gives a sufficient bound of q factorial on the number of ordered completions of a common set using one choice from each of q prescribed edges. A first failure requires q at least three. Every row needs at least q plus one viable choices. There must be at least two independent directions in the projection of the active centers onto the common plane span.

One can count only the last two positions cheaply. The final plane lies in a space of dimension twice q. Its choice determines a space of dimension twice q minus two for the penultimate plane. That bounds the options in specified rows by q and q minus one. The order of dependence can vary with the tuple. Multiplying by the possible row positions overcounts. The two-factor matching argument avoids this cost at order two. I do not have a proof that it can be avoided in general.

Another possible approach is to use the volume of the parallelotope formed by the two columns from each chosen plane. Normalizing a family to a tight frame permits induction by projection off one plane. The obstruction is that whitening uses the edge-dependent center scatter. Averaging the scatter incurs a log-determinant gap, and the coefficient minima alone do not control it. This is a failed route so far.

## Files

The distance-experiments folder preserves the numerical experiments preceding the exact proof. It needs NumPy and SciPy. The trees module supplies the parametrization, derivatives, root searches and sign words. The curve, covariance, stress, radial and three Hessian experiments test candidate inequalities. The file named rangeproof.py is exploratory too. Floating-point roots, sampling and solver outcomes give no exhaustive certificate.

The source-screen folder preserves the queries and public-source search helpers. Several programs run on import, access the network and write local working files. Use a disposable directory. The venue script expects separate source indexes designated by the environment. No downloaded data or authentication material is included. The source audits in the individual research packages document the limitations of the searches.

The issue-screen folder contains the read-only GitHub queries and local comparison scripts from the last reconciliation. These are historical scripts with hard-coded issue numbers and Git references. They require the GitHub CLI and a local Git history. Run only from a disposable copy. They write issue data next to the scripts. The gather and proceed programs are alternative pagination attempts. The grab program collects comments and open PR states. The delta program expects an earlier snapshot in a sibling directory named c2b. The coverage, scope and near programs compare changed packages with issues and a site manifest. Matches are leads for human review. No issues, comments, caches or live manifests are bundled.

The package-tools folder holds the original one-off Python sources for the primorial and diameter drafts, carrying packages onto a moving base and splitting the history archive. They have a trailing .txt extension to avoid running them by accident. They require the exact scratch environment, prior Git objects and file layouts used here. Several rewrite files or switch Git checkouts. They are retained as source records only. The published proof directories contain the actual mathematical checks. No push or merge commands are needed to read these records.
