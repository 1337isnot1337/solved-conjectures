# Review of the shared partition construction

**12 December 2026.** The [new theorem](buckets.md) concerns the maximum-cardinality question [#1631](https://github.com/1337isnot1337/solved-conjectures/issues/1631), with the [same primary statements, distinctions and source search](audit.md). It improves the previous range of powers and retains some fixed positive density depending on the power. It does not give the endpoint $2/3$, a linear lower bound, or an answer to sublinearity. No independent mathematical review or Lean verification.

## Self-review

* The record count is for each physical group and includes records from **all** seeds. A point has one record in a given role for each seed. The total number of records in that role can exceed $N$. Edges of the table check store the entries, with only a square-root alphabet cost.
* The failure estimate for a fixed input uses disjoint subsets of requests to certify overload and distinct buckets to certify role failures. The events **within** a permutation need not be independent. The falling-factorial ratio in (3) is an upper bound even if a forbidden set is concentrated on particular roles. Across seeds the input remains fixed. Only after amplifying over all seeds is there a union bound over inputs, which is what permits pins chosen with knowledge of the tables.
* A test label includes the seed because otherwise the decoder of a marking edge would have no bucket. The opposite comparison slot in another group tests the same seed and a single distinguishing bit. One can select a different bit for every pair because the roles of the two groups are different and each bucket has just one group in each role. A comparison slot for an unused counterpart can always give a bit of the verified target.
* In the lower construction only assigned groups use active mode. All use one seed and each bucket sees at most $b$ active polynomials. The upper bound on the independence number only needs the full groups to have distinct targets and all their marks. A partially filled group can never profit from an inconsistent comparison.
* The sorted second-layer list uses the same identifiers as the data units. Its gap comparison is still needed even though the first layer's own target test changed. The higher layers keep all their variants. In particular no repair ever calls for a damaged ordinary unit in a group which the lower construction is using in full.
* The first redundancy exponent now starts $92\eta$ above $2a-1$, so the higher-layer iteration can start even above $3/5$. The number of layers and the number of variants are fixed before taking $N$ to infinity. The constants deteriorate as $a$ approaches $2/3$.

## Computation

Run `python3 check_buckets.py` in this directory with Python 3.12 and assertions enabled, in addition to the [existing scripts](audit.md#reproduction). The checked run used 679 rational exponents and 3,721 higher layers across these inputs. The small assignment test covered 41,728 map, permutation and pin configurations with four requests. There were 26,080 instances with overload and 24,384 with discards in other buckets due to forbidden roles, allowing overlap. The finite calculation also tested 381,900 marking comparisons at distinct evaluation arguments, 625 ordered pairs of identifiers and 45,525 hypergeometric bounds.

These are diagnostics for arithmetic and local assertions. They neither enumerate the large graphs in the proof nor check the asymptotic probabilistic existence argument.
