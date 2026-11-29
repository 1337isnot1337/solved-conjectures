# Bridge-only host contacts

Partial result for [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583). The [fixed-baseline optimizer](JOINT-FACTORS.md) can use some final paths that touch a pending cycle but have no local path inside its bridge-deleted component. Construct the baseline including its bridge splices first, and test splices directly on its final simple paths.

## Which final hosts are new?

Contract the bridge-deleted components. A final baseline path traversing bridges projects to a trail in a forest, so it cannot return to a component. Its portion in a visited component is either one original local path or a single vertex. In the former case all contacts with a pending cycle in that component already lie on the local path, and the legal split test is unchanged on the final path. In the latter case the touch is a new option if it is on the cycle and differs from the mark. It can be a vertex between two paired bridge incidences, or a final endpoint with one bridge incidence. Its bridge-degree parity does not matter. Both orientations are legal because it is the only cycle contact. The marks themselves are still fresh even-bridge U vertices, as in the earlier certificate.

Split the final path at the contact and concatenate each half with one of the two cycle arcs. The paths are simple and keep the two old ends, while the new mark has endpoint multiplicity two. Since this takes place after bridge gluing, no new gluing operation or anchor pairing is needed. The endpoint graph is obtained by subdividing the old final endpoint edge.

## Batching and optimization

The [one-contact rule](ONE-CONTACT-ANCHORS.md) applies to the entire finished path: order the chosen contacts along it and greedily choose arc orientations. For pairwise at-most-one-intersecting cycles, a predecessor arc can forbid at most one orientation of the next arc when the contacts differ. Tied contacts allow just the common contact as the shared vertex. Cycles in different bridge-deleted components are disjoint. Distinct final baseline paths are independent; they may share vertices but the construction never reuses their edges. Thus these options can either use a conservative capacity of one per final edge or the larger capacity certified by this batching rule. The cost and discount rules do not change.

## Example

Let h–a–b–x–h be one pending square, with x its sole subdivision midpoint. Its private bridges are s–h, h–t, a–u, b–v. Make h and x U and all other vertices O. After pairing at h the baseline paths are s–h–t, a–u and b–v; none uses a local path inside the square. The only eligible unused even-bridge singleton fallback distinct from x is h, whose U–U split has shortage four and exceeds the two U credits. Instead split s–h–t into s–h–x and x–b–a–h–t, keeping a–u and b–v. The new O–U–O endpoint component has no shortage. The bridge endpoints at a or b also give valid new one-contact hosts. This is strict for the previous local-path option list, not a counterexample to any earlier special-case theorem.

An independent reconstruction checked 3,500 bridge-host batches with 22,926 marks and the forced square for exact edge coverage and simplicity. A [reproducible Python checker](verify_bridge_hosts.py) is included. The unrestricted Gallai conjecture remains open.
