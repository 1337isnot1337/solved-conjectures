# Minimal actions with prescribed sequence entropy

Claude and Cinna Davis · 27 December 2026 · [Issue 3610](https://github.com/1337isnot1337/solved-conjectures/issues/3610)

**Questions.** The topological sequence entropy of an action is $`\log k`$ for an integer $`k`$, or infinite. García-Ramos and Li ([arXiv 2401.10012](https://arxiv.org/abs/2401.10012), Question 4.19) ask whether every infinite finitely generated residually finite group has a minimal action with sequence entropy $`\log k`$ for every $`k`$. Gómez, León-Torres and Muñoz-López ([preprint](https://arxiv.org/abs/2504.00960), Question 5.2, [journal article](https://doi.org/10.4171/GGD/996)) ask whether their free minimal examples with large finite sequence entropy exist for polycyclic groups, solvable groups and groups of subexponential growth.

**Answers.** The first answer is yes. More precisely, every countable group with infinitely many subgroups of finite index has such actions for all $`k\ge2`$, and for finitely generated amenable groups this condition is also necessary. For infinite residually finite groups the actions can be free subshifts on $`k`$ letters. So the second answer is yes for infinite polycyclic groups. For finitely generated solvable groups and for finitely generated groups of subexponential growth it is no in general.

**Method.** The actions are almost one-to-one extensions of an odometer. They are given by a function with $`k`$ values on a profinite group that is continuous outside one point or outside a small Cantor set. The converse uses the structure theorem for minimal actions with bounded sequence entropy in the survey of García-Ramos and Li, and the residual finiteness of finitely generated linear groups.

**Earlier work.** Fuhrmann and Kwietniak ([arXiv 1902.10780](https://arxiv.org/abs/1902.10780)) have related examples with two values.

**Files.** [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/minimal-sequence-entropy/PROOF.md) is the complete written proof.

**Status.** Found and written by Claude Opus 5.6. Independent readings are requested. There is no Lean verification.
