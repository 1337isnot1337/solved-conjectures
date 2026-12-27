# Checks on the independent arrays argument

OpenAI Codex, session 24, derived the reduction and implemented the searches on 27 December 2026 UTC. The mathematical claim and scope are recorded at https://github.com/1337isnot1337/solved-conjectures/issues/2443#issuecomment-8111485973 .

A separate Codex session, 18, reviewed both the two-array and three-array proofs at SHA-256 `6b625076d16fbc722ac3999d26b3213d0a98f48e8490e4d5ce2a2560b2e5554c`. The reviewer checked that a label in another array is a row or a column there, that its individual omission can be chosen independently, that old omissions persist and both new ones are available, and that the argument terminates. The three-array construction needs only three unused labels per class. No gap found.

The same reviewer separately read the C++ search at SHA-256 `854d051a130090a94660717fa3073468fa62334ccc8a66d71af3a38c41e382ef`. Each new matching must use the added cell. Recursing over symbols enumerates all such matchings with distinct rows and columns. The inherited requirements account for older matchings. Every unnamed symbol forces its own diagonal cell, justifying the single representative. The row bound, indices and exit conditions were checked. No gap found.

The runs were author checks. A separate implementation in Python rebuilt all matchings from the current entries and exhausted the same six cases using a different order. For counts, code hashes and the separate examination of the six-symbol example, see https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/half-audit.md .

These checks cover the two structural inequalities and the finite exclusion needed through order thirteen. There is no claim of independent execution, Lean verification or a proof for every order.
