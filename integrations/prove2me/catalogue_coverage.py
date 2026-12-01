"""Report which entries in the repository catalogue have Prove2Me inventory records."""

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "scripts"))
from build_site import Builder, DEFAULT_URL, REPOSITORY


def catalogue_coverage(builder, inventory):
    catalogue = {result.slug for result in builder.results}
    mapped = defaultdict(list)
    separate = []
    for row in inventory["results"]:
        slugs = row.get("catalogue", [])
        if len(slugs) != len(set(slugs)) or not set(slugs) <= catalogue:
            raise ValueError(f"{row['id']}: invalid catalogue links {slugs}")
        for slug in slugs:
            mapped[slug].append(row)
        if not slugs:
            separate.append(row)

    ranks = {slug: rank for rank, slug, _ in builder.readme_result_entries()}
    results = []
    for result in builder.results:
        source = f"{REPOSITORY}/blob/{builder.commit}/results/{result.slug}/README.md"
        results.append({
            "slug": result.slug,
            "title": result.title,
            "source": source,
            "rank": ranks.get(result.slug),
            "scope": result.scope,
            "summary": result.summary,
            "lean_status": result.status,
            "lean_checked_scope": result.checked_scope,
            "inventory": mapped[result.slug],
        })
    return {
        "source_commit": builder.commit,
        "source_dirty": builder.source_dirty,
        "results": results,
        "other_inventory": separate,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="print the complete coverage report")
    args = parser.parse_args()
    builder = Builder(HERE, DEFAULT_URL, workers=6)
    builder.read_sources()
    builder.read_results()
    inventory = json.loads((HERE / "inventory.json").read_text(encoding="utf-8"))
    report = catalogue_coverage(builder, inventory)
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return
    results = report["results"]
    counts = Counter(row["scope"] for row in results)
    linked = sum(bool(row["inventory"]) for row in results)
    packaged = sum(
        any("mission" in target and target["status"] != "open" for target in row["inventory"])
        for row in results
    )
    print(f"{len(results)} catalogue entries at {report['source_commit']}")
    print(", ".join(f"{count} {scope}" for scope, count in sorted(counts.items())))
    print(f"{linked} have an inventory record; {packaged} have at least one written result in a mission.")
    print(f"{len(report['other_inventory'])} inventory records have no linked catalogue entry.")


if __name__ == "__main__":
    main()
