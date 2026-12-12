# Unreviewed experiments from 12 December 2026

These are exploratory programs, preserved with their original cutoffs. Some execute their scans at import. Use a separate process from the indicated directory. Outputs of these experiments are not proof certificates.

* [Four-set paths](exchanges/pathscan.py) and [packing checks](exchanges/rankcheck.py) explore alternating exchanges, forced faces and exact small covers. The path scan stops at a first excess or at 5,000 samples per size. The rank check tests an auxiliary condition on small anchored families. See [the resulting partial reduction and its checked script](../erdos-719-clique-decomposition/EXCHANGES.md) for the conclusions used on [issue 72](https://github.com/1337isnot1337/solved-conjectures/issues/72).
* [Production matrices](overlap/prodmat.py) and [elimination](overlap/mat2.py) test triangular recurrences and changes of basis for overlap-one counts. The optical-coordinate trials use [decimal](overlap/opt.py) or [rational](overlap/optq.py) arithmetic. [Offset](overlap/opt3.py) and [two](overlap/smtest.py) [smoothing](overlap/top2.py) variants take two integer truncation orders as command-line arguments. Passing a finite test or changing a normalization does not prove moment positivity for the original infinite sequence. The [length-six proof](../2026-11-21-blitvic-kammoun-steingrimsson/SIX.md) and its separate check are the authoritative partial result for [issue 161](https://github.com/1337isnot1337/solved-conjectures/issues/161).
* A separate [Tuza exchange draft](../tuza-conjecture/CONTACT-DRAFT.md) records the local argument and what prevents a global conclusion.

For the two Yan–Peng results, the maintained research versions are [linear perfection](../yan-peng-linear-perfection/GENERAL.md) and [disjoint unions](../yan-peng-disjoint-unions/PROOF.md). Neither depends on these experimental scans.

[Source searches and historical integration scripts](PROVENANCE.md) are preserved separately from the experiments.
