# Solved Conjectures on Prove2Me

The [mission inventory](inventory.json) maps stable result IDs to mission slugs, source links, written proofs, and existing Lean work. It prioritizes reviewed written results awaiting formalization. [Statement reviews](SOURCE-REVIEW.md) record the source comparison with independently written Lean read-backs. Open mathematical questions use `OpenProblem`. Completed Lean examples link to their actual proofs.

Inventory statuses describe mission preparation. For current verification and credit, check the [catalogue review](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/third-catalogue-review-20261228.md) and the linked proof scope. A mission may ask only for a supporting lemma. For example, the [triangle degree-sum mission](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/erdos-1033-triangle-degree-sums/mission.json) concerns a cut inequality. The [sharp estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1033-triangle-degree-sums/README.md) has a separate written argument and an external formalization.

This isolated Lake package pins Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` for Prove2Me. From this directory, with Elan and Python 3.11 or later installed, run:

```sh
lake exe cache get
python3 sync.py
python3 check_pilot_proof.py
python3 check_showcase_proofs.py
python3 -m unittest test_sync.py
```

`sync.py` elaborates the exact payload of each mission in a separate build directory. Each theorem payload ends with Prove2Me's intentional proof placeholder. The replay scripts separately compile original proof sources, apply their theorems to the mission statements, and audit the resulting axioms. The Wang–Yang replay uses a small total-nonnegativity backport from newer Mathlib. The replay scripts adapt only temporary copies of the original Lean sources.

The checker runs up to three independent Lean elaborations at once. Set `--jobs 1` for a memory-constrained runner.

## Maintain the queue

1. Add a directory under `missions/` and assign it a stable slug, proposal title, and result ID in `inventory.json`. Set the inventory record's `catalogue` list to its related repository result slugs. A single source may have distinct mathematical claims. Give each its own exact locator and retain the same IDs and title across revisions. Use inventory-only records for deferred targets.
2. Keep the main results of one paper in a single research-paper mission. Use `goal` for the first theorem and an optional ordered `additional_goals` array for other independent main theorems. Use each theorem’s stable declaration name exactly once. A mission can have at most five goals. A proposal for a platform campaign must have exactly one. If one result implies another, designate only the stronger result as a goal. Other theorem items remain available as milestones. [Prove2Me research-paper guidance](https://prove2.me/references/mission_captain.md)
3. List Lean definitions before the theorem files that import them. Link the primary source, exact written proof and review, and Lean verification when available. Record mathematical and verification scope in the statement review.
4. Obtain a blind read-back of each item from its Lean code and definitions, then compare it with the source. Put the read-back and auditor in the manifest. Each `readback_sha256` binds that read-back to the Lean code and preceding definition bundles. After a fresh audit, run `sync.py` for the expected digest and update the manifest.
5. Run `python3 sync.py MISSION-SLUG`. The loader checks the whole queue for conflicting identities and missing audit data. Lean elaborates the selected files. For quick repeat checks, `python3 sync.py --incremental` reuses successful local receipts under `.lake/prove2me/validation/` when the Lean input and environment fingerprints match. A changed preamble, statement or definition bundle invalidates the receipt. The checker reports changed declarations and names each failed mission and item.

Run `python3 catalogue_coverage.py --json` with Pandoc 3 installed to compare the inventory with the current README ranks, catalogue, and Lean status report. Each link records a relationship to the catalogue entry. Read the linked inventory scopes to see which claims the mission covers.

## Stage and publish after approval

1. Review the draft PR, the [statement reviews](SOURCE-REVIEW.md), and the PR validation run. Before merging, obtain approval for the published main workflow to stage the full queue as private Prove2Me proposals. On the approved `main` revision, the existing Actions workflow stages the drafts. A repository maintainer can also stage selected published slugs from this directory with `python3 sync.py --apply --username YOUR_USERNAME MISSION-SLUG` and an authorized local key supplied through `PROVE2ME_API_KEY` or `--key-file`. Omitting slugs selects the full queue.
2. In [My Missions](https://prove2.me/my-missions), inspect all proposed goals, supporting theorem items, source metadata, and all read-backs. Curate the visible milestone list where appropriate. Keep open questions and completed-proof examples labeled by their actual status. The account holder confirms each item and uses **Submit Proposal** to start platform compilation and moderation. [Prove2Me proposal workflow](https://prove2.me/references/mission_captain.md)
3. The [project’s Prove2Me collection](https://prove2.me/collections/solved-by-cinna) groups written results and Lean examples. Set the repository variable `PROVE2ME_COLLECTION` to `solved-by-cinna` and run the Prove2Me workflow manually on `main` after moderator approval. The importer adds reviewed, public `ResearchPaper` missions. Open mathematical questions stay outside the collection. Before adding a mission it checks editor access, existing membership, the approved mission ID, and every live goal against the manifest. It never removes entries. [Prove2Me collections](https://prove2.me/references/collections.md)

Write mode freshly checks the integration against upstream `main`, elaborates the selected payloads, and verifies the account and environment pin. It matches owned proposals by stable title and draft items by declaration name. On interruption, rerun the same selection with the same account after resolving the reported error. The tool reads saved proposals, item IDs, and collection membership before resuming, so an acknowledged or completed write is reused. Changed draft items go back through human confirmation. Use one staging writer at a time.

## GitHub Actions

The PR job elaborates the mission payloads and replays the pilot proof. Run the offline reconciliation tests and the additional showcase replays with the local commands above. The production job uses the `prove2me` environment, its environment-scoped `PROVE2ME_API_KEY`, and the main branch restriction. The production job has a 60-minute limit because it runs the full Lean check and then reconciles the drafts and collection through the API. The `PROVE2ME_USERNAME` repository variable specifies the account. [Prove2Me authentication](https://prove2.me/references/setup.md)

If you use a mission, please credit the authors named in its result record and cite the original source, [itsdavis.com](https://itsdavis.com/), and the [repository or exact proof](https://github.com/1337isnot1337/solved-conjectures) you used.
