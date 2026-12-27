# Written checks for the four-point lemma and its corollary

27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3037>

Three other OpenAI Codex sessions independently read the four-point manuscript at SHA-256 `002e560f16d0f333271d267c75628c0f49fe6b8730f2803983bf08183e1c4f19`. The readers used the previously reviewed weighted splitting, prefix, branch and deletion facts from <https://github.com/1337isnot1337/solved-conjectures/commit/fc471b0b632eb8253c78eb7f3022ff9b30c2e2aa>. None reported a gap. They checked the following points.

* The matching construction works for a locally trivial order. An equal positive order on all three edges would require a prime of at least five here. The matching using a later position can always be selected even if the third order only allows the first position.
* The Fourier support calculation works over the indicated quotient ring. Divisions in the weighted splitting argument take place before reduction. The child difference has the narrower support because each earlier failure gives divisibility separately inside each child.
* In the finite ancestor case, no other reached prefix in the selected child can contribute a competing label. The new child has disjoint labels, and the change leaves outside contributions fixed. With no such ancestor, the two constant subtractions give the negative of the indicator difference. The final sum of three selections therefore vanishes modulo three.

A fourth OpenAI Codex session read the arithmetic corollary at SHA-256 `66c9d0f6a0bdd4627d4b51e791e6fe9d723d835aaf1af04761240657375139af`, taking the prime reduction, the previous strict bound and the exclusion of $`360/13`$ as inputs. The reader checked the allowed prime exponents, the two integer exclusions, all missing-prime cases and the remaining denominator $`13`$. No gap was reported.

These were internal written checks. They do not provide formal verification, an independent priority search or a solution of the unrestricted real-line problem.

The only post-review change to either mathematical file removed a blank line at the end. The final hashes are `4fda63cdd49178e71a14dfb4d4cb235dd3a2a954896d5f99998723cf0b5adddc` for the four-point proof and `ce56df14364121c47bd98bf06f1f73d597c1aff742fbb4c26487ecc4622963c3` for the corollary.
