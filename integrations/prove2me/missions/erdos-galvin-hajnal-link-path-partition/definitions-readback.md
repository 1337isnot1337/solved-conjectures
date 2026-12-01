# First-order membership theory and finite-pattern sentences

## Language and realization

The language has one binary relation symbol, membership, and logical equality. Its function-symbol types are empty in every arity, so there are no named constants or function symbols. The atomic formula made from terms t and u asserts t ∈ u. A structure consists of a carrier M with a relation interpreting membership. The construction `setTheoryStructure` takes an arbitrary binary relation R on M and interprets its membership symbol as R, as expressed by `setTheoryStructure_relMap`. All references below to elements, subsets, functions, and sets in such a structure concern its own membership relation.

The formula abbreviation `F α` uses α to name free variables. The constructors `m` and `eq` assert membership and equality of the values assigned to two such variables. The builders `all` and `ex` preserve each existing free variable through the left summand of the enlarged variable type and add n fresh variables through the right summand. The resulting formula universally or existentially quantifies an n-tuple of elements of M, respectively. Every new variable ranges over the full carrier. A formula restricts it to an internal set by a membership implication for a universal variable or a membership conjunction for an existential variable. A finite indexed conjunction requires each of its components, with the empty conjunction true. A sentence has no remaining free variables.

Universal closure relabels the free variables indexed by the natural numbers less than n as bound variables and universally closes all n of them. The lemma `realize_universalClosure` equates realization of the closed sentence with realization of the original formula under every assignment of its n parameters. Its proof uses the imported semantics for realization of a block of universal quantifiers and for relabeling variables into the right summand.

## ZF and Choice

The ZF theory is the range of the sentence attached to every `ZFAxiom` index. Its seven individual axioms require extensionality, an empty set, unordered pairing, union, powerset, infinity, and foundation. Extensionality equates two sets with exactly the same members. Pairing produces a set with exactly the two supplied members, allowing them to coincide. Union produces exactly the elements belonging to a member of the input set. Powerset produces exactly the internal subsets of the input set. Infinity gives a set containing an empty set and containing x ∪ {x} whenever it contains x. Foundation requires every nonempty set a to have a member y such that no member of a is also a member of y.

For each natural parameter count n and each membership-language formula φ with n parameters and one final element variable x, Separation supplies a universally closed instance. For all parameter assignments and all sets a there is a set b such that x ∈ b exactly when x ∈ a and φ holds at the chosen parameters and x. The separation relabeling and its assignment identity ensure the parameters retain their values and the final variable receives x. The lemma `realize_separationBody` identifies the body with this exact-membership statement before universal closure.

For each natural parameter count n and each membership-language formula φ with n parameters and final argument and value variables x,y, Replacement supplies a universally closed instance. For all parameter assignments and all sets a, assume that for every x ∈ a there is exactly one y satisfying φ at the chosen parameters and x,y. Then there is a set b such that y ∈ b exactly when some x ∈ a satisfies φ at those parameters and x,y. The witness and uniqueness relabelings substitute the argument x and candidate values y and z in the intended slots. The range relabeling keeps the same x,y order in the exact-image formula. The lemmas `realize_replacementUnique` and `realize_replacementBody` identify the coded uniqueness and exact-image assertions with those semantics. Each formula instance is a separate first-order sentence. The scheme is indexed externally by all formulas with the indicated finite variable lists.

The theorem `ZFAxiom.realize_toSentence_iff_toProp` identifies realization of every indexed sentence with its stated membership-structure proposition. The lemma `ZFAxiom.toProp_of_model` uses realization of a sentence belonging to a model's theory to recover each semantic axiom. The equivalence `model_ZF_iff` uses the model criterion for all sentences in the theory and the fact that ZF is the range of the axiom encoding.

The Choice sentence says that for every set a whose members are all nonempty and whose distinct members are pairwise disjoint, there exists a set c meeting each member of a in exactly one element. The choice set's members outside those intersections are unrestricted. The predicates `IsNonemptyFamily`, `IsPairwiseDisjointFamily`, and `IsChoiceSet` describe these three membership conditions, and `ModelsChoice` universally quantifies the family. The lemma `realize_choiceSentence_iff` connects that semantic assertion to the closed first-order sentence.

ZFC is the union of ZF and the singleton set containing the Choice sentence. The theorem `model_ZFC_iff` uses the imported model-of-union and model-of-singleton criteria to equate ZFC satisfaction with ZF satisfaction and `ModelsChoice`. The theorem `model_ZFC_iff_axioms` combines this with `model_ZF_iff` to give the axiom-by-axiom characterization. The file imports Mathlib's first-order semantics and satisfiability modules. Its header attributes the bundled set-theory code to Zike Liu's ConstructibleUniverse at revision `7f5a7d03d63d9769172f17350bbe8303996e5b53`. The realization lemmas in the bundle connect the coded base axioms to the semantic statements above.

## Internal sets, functions, and cardinality

The subset formula a ⊆ b asserts that each member of a belongs to b. The pair-set formula says that z has exactly x and y as members, with a singleton when x = y. The ordered-pair formula asserts the internal Kuratowski pair ⟨x,y⟩ = {{x},{x,y}} by existentially supplying the inner singleton and pair. The evaluation formula `mapsAt(f,x,y)` says that some member of f is this ordered pair.

The function-graph formula requires every member of f to be an ordered pair with first coordinate in the domain and second coordinate in the codomain. It also requires every member x of the domain to have a value y in the codomain recorded by f, and any recorded value z at x must equal y. The injection formula requires an internal set f satisfying those two requirements and asserts that two inputs with the same recorded value must be equal. Quantification over these function graphs is quantification over elements of M, with ordered-pair and membership conditions imposed internally.

The transitivity predicate for a says that each member of a is a subset of a. The ordinal predicate requires a to be transitive, each member of a to be transitive, and each pair of members of a to be comparable by membership or equality. The nonzero limit-ordinal predicate further requires that a have a member and that each x ∈ a belong to some y ∈ a. The formula `omega(w)` requires w to be such a nonzero limit ordinal and to have no member satisfying that same limit-ordinal predicate. In a model of the base axioms this selects its least nonzero limit ordinal ω.

The formula `omegaOne(a,w)` requires a to be an ordinal, requires that no internal injection from a into w exist, and requires that every member of a admit an internal injection into w. In the closed witnesses w is chosen to satisfy `omega`, so a is the model's least uncountable ordinal ω₁. In these formulas, countable means admitting an injection into w, allowing finite sets. The uncountable condition means that such an internal injection does not exist. These are the model's ω, ω₁, and injections. The ambient Lean carrier can be an arbitrary membership structure.

The cardinal predicate requires an ordinal a with no injection into any ordinal belonging to a. The successor-cardinal predicate requires a cardinal b with a ∈ b and no cardinal lying strictly between a and b in the membership ordering. Here the argument a need only be a cardinal where a caller expressly imposes that condition. The powerset formula requires that the members of p be exactly the internal subsets of a.

The closed sentence `gch` says that for all w and a, if w is ω, a is a cardinal, and w ⊆ a, there exist a successor cardinal b of a and a powerset p of a, with an injection from b into p and one from p into b. In ZFC the two injections express equality of cardinalities, so this is 2^κ = κ⁺ for each infinite cardinal κ, starting at ℵ₀.

## Triple systems and their witnesses

A triple with specified entries a,b,c requires them to be pairwise distinct and to be exactly the members of the triple set. A triple is an edge of h when such a triple set belongs to h. The triple-system condition requires that every member of h be a triple of distinct vertices in the domain. Isolated vertices and an empty edge set are allowed.

To contain a finite pattern with n vertex labels, the triple system must admit a choice of n pairwise distinct domain elements, one for each label. Every listed triple must be an edge under that choice. Additional triples on the selected vertices are allowed. If the list of edges is empty, the choice of n distinct vertices still applies, with the empty choice allowed at n = 0. The exact patterns are given in the following five paragraphs, with labels starting at zero.

The pattern `t₁` has six vertices and requires triples (0, 1, 2), (0, 3, 4), and (1, 3, 5).

The pattern `t₃` has four vertices and requires triples (0, 1, 2), (0, 1, 3), and (0, 2, 3).

The pattern `t₄` has five vertices and requires triples (0, 1, 2), (1, 2, 3), and (2, 3, 4).

The pattern `t₆` has six vertices and requires triples (0, 1, 2), (0, 1, 3), (2, 3, 4), and (0, 4, 5).

The pattern `t₉` has five vertices and requires triples (0, 1, 2), (0, 1, 3), and (2, 3, 4).

The uncountable-independent-set predicate requires an internal subset A of the domain that admits no injection into w and has no edge among any three of its members. With w = ω, this is an uncountable subset of the vertices containing no triple edge.

For a given finite pattern, the closed sentence `noUncountableIndependentCounterexample` requires elements w,a,h such that w is ω, a is ω₁ relative to w, and h is a triple system on a with no copy of the specified pattern and no uncountable independent subset. The `tightPathCounterexample` is this sentence with pattern `t₄`. The `repeatedPairCounterexample` is this sentence with the precise four-edge pattern `t₆`. The latter prohibition applies to the full pattern, so another configuration in which two edges share a pair is allowed unless it supplies a copy of all of `t₆`.

The countable-colorability formula for a triple system requires an internal function from the domain to w such that for every edge with vertices a,b,c and every model element z, the three vertices cannot all have z as their value. When w is ω it allows any number of colors up to countably many. The coloring condition excludes monochromatic triples.

The closed sentence `fourPatternWitness` requires elements w,a,h such that w is ω, a is ω₁ relative to w, and h is a triple system on a that admits no such countable coloring and contains none of the four exact patterns `t₁`, `t₃`, `t₄`, and `t₉`. Its coloring condition is a separate predicate from the uncountable-independent-set condition in the two preceding witnesses.

## Graphs and the Shelah configuration

A graph code g on a given domain requires every member of g to be a pair set of two distinct members of the domain. The adjacency formula for a,b requires a ≠ b and some member of g having exactly a,b as members. This encodes an undirected simple graph by unordered edges.

The graph colorability formula requires an internal function from the domain into w and asserts that two adjacent vertices never have the same value. When w is ω, this is the proper coloring condition with at most countably many colors.

For a vertex a and a set X, the neighborhood condition requires an internal set N whose members are exactly the members of X adjacent to a, and an injection from w into N. With w = ω the condition asserts that a has infinitely many neighbors in X as counted by the model.

The Shelah-graph condition requires internal sets X and Y contained in the domain. X must inject into w and Y must admit no injection into w. For every vertex a in Y, a lies outside X and has a neighborhood in X into which w injects. Thus the two sets are disjoint and each vertex of the uncountable side has infinitely many neighbors on the countable side when w = ω. Their neighborhoods may vary with the vertex. Edges within either side and other cross edges are permitted by the formula. In a ZFC model with domain ω₁, such witnesses have X countably infinite and Y of cardinality ℵ₁.

The closed sentence `shelahAvoidingWitness` requires a model-internal ω and ω₁, and a graph on that ω₁ with no countable proper coloring and no pair of subsets meeting the Shelah-graph condition just given.

## Relative satisfiability and scope

For any closed membership-language sentence p, `independentRelativeToZFC(p)` is an implication between Lean propositions about satisfiability. Its premise is that the bundled ZFC theory is satisfiable. Its conclusion is that the theory obtained by adjoining p to ZFC is satisfiable and that the theory obtained by adjoining the first-order negation of p to ZFC is satisfiable. The two satisfiability assertions can use separate models.

For any such p, `independentRelativeToZFCGCH(p)` has the same premise, satisfiability of ZFC. Its conclusion requires satisfiability of both extensions of ZFC with GCH, one additionally containing p and one additionally containing its first-order negation. Thus the premise is satisfiability of ZFC alone and each conclusion includes GCH. Both relative predicates are implications, so they hold vacuously when their premise fails.

The bundled formulas specify internal membership models and external satisfiability of the resulting sentence sets. The closed witness formulas encode the existence claims, while the relative predicates encode what an independence statement about them would require. The distinctions most relevant to scope are the use of edge-preserving finite embeddings for pattern avoidance, the use of different independence and coloring predicates in the triple-system witnesses, the variable infinite-neighborhood condition in the Shelah configuration, and the ZFC-only satisfiability premise for the GCH variant.
