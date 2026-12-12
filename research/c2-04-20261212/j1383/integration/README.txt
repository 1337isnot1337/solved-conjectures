PR #1936. Homelab validation receipts, 12 December 2026 UTC.

Publication source review/erdos-1075-triples
  head     3a7b10552dbd1acfcae8c9bb044ac6f9fc082434
  base     89e791d6338512fc2a9de285cb27e8f0a16cf9ac
  subtree  99184793c44232feecc493ca415b6c871d6328ee  results/erdos-1075-triples
All 20 changed blobs on the remote source match the checked files.

SUPERSEDED projection after #1931. Never use this as a new branch base.
  base tree      2e3f9fd476cc57ab0f221538dfb28fa7a8ccf543
  candidate tree 5e66c152ec67a3245f84dfcf93666cd3b5098aa5
  local commit   eba9d3ad56de652d1f03f5d2527cdbb43141bb33
  result subtree identical to the above
The base was projected locally only. It is not on GitHub. The patch
also inserted a short root history link alongside the daily entry.
The integration preserved all ranked rows and inserted the partial
after the Sidon subset entry and before Gyires under restrictions.
The build manifest lists scope partial and verification none, with
eight proof and reference pages. No independent review, refereeing
or Lean verification.

The four Python checkers in the result folder were run with -I -B.
The README, Markdown, site-builder test, full site build and site audit
all exited zero on this tree. The first rendering request timed out
during TLS negotiation. The complete GitHub math rendering rerun on
the same changed files passed and is recorded in github2.txt.
The build log substitutes a relative path for the old scratch root.

Later main changed outside the projection, including #1818, #1925,
#1826, #1747 and #1939. These checks do not certify that changed tree.
Keep #1936 for a fresh focused integration and repeat site and
documentation verification on the exact current merge. Root HISTORY.md
had grown beyond the Markdown API limit. The source changes only the
daily record linked by that file. No hosted or deployment claim.
