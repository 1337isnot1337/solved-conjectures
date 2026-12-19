# Hadamard conjecture status update — 2026-12-11

## Finding
The general Hadamard conjecture remains open: existence of a ±1 Hadamard matrix at every order divisible by four is not proved. The order-specific frontier changed after the repository’s earlier audit. Robert Hanson’s public repository [hadamard-2396](https://github.com/roberthansonco/hadamard-2396) is dated 2 December 2026 and supplies a full 2396×2396 matrix, compact certificate, and two exact verifiers; its README states the certificate checks (HH^T=2396I). The public Generalised Superintelligence repository also supplies an independently written certificate verifier for order 2572 at commit [d885022](https://github.com/vatskishan03/Hadamard/tree/d885022144ba6bf4efa8315e14871a3736947527).

## Audit boundary
I have not executed either external verifier in this checkpoint. Therefore this note records a public, reproducible claim and its evidence, not an independent certification by this repository. The November 2026 Egan–Kotsireas–London–Ó Catháin survey predates Hanson’s release and still lists 2396 as the smallest open order. A later bounds ledger reports 2676 as the next listed lower bound, while explicitly marking its order-specific constructions as self-archived and not second-party confirmed. These sources do not yet justify silently replacing the general-conjecture audit with a new “first unresolved order” claim.

## Consequence for this result
The automorphism obstruction, Legendre-pair restrictions, border reduction, and Lean receipts in this directory remain valid as conditional or necessary-condition work, subject to their stated scopes. They no longer constitute progress toward an unconditionally unresolved order unless the 2396 construction claim fails verification. The next research step is to run the exact external verifiers and then audit the post-November frontier sources before choosing a named conjecture target.

No priority claim is made.
