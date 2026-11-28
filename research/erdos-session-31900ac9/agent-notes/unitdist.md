# unitdist agent notes (problems #1066, #1084, #668, #660) — 2026-11-28

## Sources read
- Pages: screen/pages/{1066,1084,668,660}.html (cached today)
- Forum threads fetched with curl to agents/unitdist/web/forum<N>.html, proof-claims pages (all: "No proof claims").
- formal-conjectures: fc/FormalConjectures/ErdosProblems/<N>.lean

## #1066 (penny graph independence) — page status OPEN
- Page: 8/31 n <= g(n) <= 5/16 n (Swanepoel 2002 lower, Pach–Toth 1996 upper). Page last edited 02 Oct 2025.
- Forum (Tomodovodoo): claims g(n) >= 7/27 n (10 Jul 2026, reviewed informally by Swanepoel) and then 6/23 n (12 Jul 2026),
  AI-assisted (GPT-5.6 Sol Pro); pdfs at github.com/Tomodovodoo/Erdosproblems/blob/main/1066/In_works/penny_6_23.pdf, penny_7_27.pdf.
  He conjectures lim g(n)/n = 5/16.
- formal-conjectures: main statement = lim g(n)/n (value sorry), open.

## #1084 (contact numbers) — page notes Harborth f_2 exact, Bezdek–Reid f_3 < 6n - 0.926 n^{2/3}
- formal-conjectures marks d=3 two-sided 6n - Theta(n^{2/3}) as "research solved" (Bezdek–Reid + fcc).
- Forum: Firsching typo 9n^2+6n vs 9n^2+3n (fixed); Neel Somani: GPT 5.2 Pro literature bounds (incorporated).
- Remaining: "estimate f_d(n)" for general d — tied to kissing numbers; open-ended.

## #668 (number of incongruent unit-distance maximizers -> infinity?)
- Part (ii) "always >1 for n>3" is false at n=4 (page notes). Part (i) open.
- Forum: Alexeev: u(n) known to n=21 with full graph lists (AMP25), counted up to graph isomorphism only.

## #660 (convex polyhedron in R^3: >= (1-o(1)) n/2 distinct distances?)
- Page reading (Bloom 24 Oct 2025): "Is the number of distinct distances always at least (1/2 - o(1)) n?"
- formal-conjectures: also variant "Omega(n)" listed open.
- Forum: double pyramid gives (n-1)/2 for odd n (kiwomuc).

