#!/usr/bin/env python3
"""Regression checks for mathematical scope versus Lean formalization status.
Run with python3 scripts/test_build_site.py. Requires the builder's Pandoc 3.x.
"""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
import zlib

from build_site import Builder, Document, Result, landing_lean_status, pandoc, read_markdown
from build_site import catalogue_scope, LEAN_STATUS_WRITTEN, SCOPE_NOTES
from build_site import nodes, pandoc_pool, parse_markdown, prepare_math, source_dates
from check_readme_verification import parse_results
from check_site import Page, search_metadata


def doc(name, markdown):
    ast = read_markdown([], text=markdown)
    return Document(name, '', ast, name, '')


class StatusChecks(unittest.TestCase):
    def builder(self, partial_status='partial', rows=None, written_rows='', partial_rows=''):
        b = Builder(Path('/tmp/site-status-test'), 'https://example.test/', 1)
        if rows is None:
            rows = '| Frankl generating families | Partial: components checked | Checked components; remaining bridges open. |'
        b.documents = {
            'docs/lean-status.md': doc('docs/lean-status.md', '''| Note | Status | Scope |
| --- | --- | --- |
| L-solitaire | Complete | Stated result. |
''' + rows),
            'docs/lean-status-partial.md': doc('docs/lean-status-partial.md', '''| Note | Status | Scope |
| --- | --- | --- |
''' + partial_rows),
            'docs/lean-status-written.md': doc('docs/lean-status-written.md', '''| Note | Status | Scope |
| --- | --- | --- |
''' + written_rows),
            'README.md': doc('README.md', '''| Problem | Lean verification status | Problem | Lean verification status |
| --- | --- | --- | --- |
| **1.** [Solitaire](results/l-solitaire-limit-shapes/) | ✅ | | |
'''),
        }
        results = {
            'l-solitaire-limit-shapes': Result('l-solitaire-limit-shapes', 'Solitaire', 'Games', 'full', 'Result'),
            'frankl-generator-families': Result('frankl-generator-families', 'Frankl', 'Combinatorics', partial_status, 'Restricted classes', scope='partial'),
        }
        return b, results

    def test_partial_math_with_partial_lean_stays_partial_math(self):
        b, results = self.builder()
        b.check_authoritative_statuses(results)
        self.assertEqual(results['frankl-generator-families'].status, 'partial')
        self.assertEqual(results['frankl-generator-families'].scope, 'partial')
        self.assertIn('remaining bridges', results['frankl-generator-families'].checked_scope)

    def test_partial_math_with_full_formalization_does_not_promote_scope(self):
        b, results = self.builder('full', '| Frankl generating families | Complete | Restricted statement only. |')
        b.check_authoritative_statuses(results)
        self.assertEqual(results['frankl-generator-families'].scope, 'partial')

    def test_full_supplement_needs_a_lean_receipt_but_has_no_rank(self):
        name = 'Strict consecutive interlacing of type-D Eulerian polynomials'
        b, results = self.builder(rows=f'| {name} | Complete | Unweighted strengthening. |')
        del results['frankl-generator-families']
        results['chow-conjecture'] = Result('chow-conjecture', name, 'Combinatorics', 'full', 'Strict interlacing', scope='supplement')
        b.check_authoritative_statuses(results)
        self.assertEqual(results['chow-conjecture'].checked_scope, 'Unweighted strengthening.')
        without_receipt, _ = self.builder(rows='')
        with self.assertRaisesRegex(ValueError, 'summary mismatch'):
            without_receipt.check_authoritative_statuses(results)
        results['chow-conjecture'].scope = 'result'
        with self.assertRaisesRegex(ValueError, 'README result table'):
            b.check_authoritative_statuses(results)

    def test_partial_formalization_requires_authoritative_receipt(self):
        b, results = self.builder(rows='')
        with self.assertRaisesRegex(ValueError, 'summary mismatch'):
            b.check_authoritative_statuses(results)

    def test_unformalized_partial_math_retains_legacy_support(self):
        b, results = self.builder('none', '')
        b.check_authoritative_statuses(results)

    def test_independent_status_disagreement_still_fails(self):
        for status in ('none', 'full'):
            with self.subTest(status=status):
                b, results = self.builder(status)
                with self.assertRaisesRegex(ValueError, 'Stale catalogue status'):
                    b.check_authoritative_statuses(results)

    def test_unknown_or_duplicate_summary_labels_fail(self):
        for rows, error in [
            ('| Unmapped result | Partial | Components |', 'Map the Lean summary label'),
            ('| Frankl generating families | Partial | A |\n| Frankl generating families | Partial | B |', 'Duplicate authoritative'),
        ]:
            with self.subTest(rows=rows):
                b, results = self.builder(rows=rows)
                with self.assertRaisesRegex(ValueError, error):
                    b.check_authoritative_statuses(results)

    def test_not_formalized_rows_live_on_the_written_page(self):
        b, results = self.builder('none', '', '| Frankl generating families | Not formalized | Written proof only. |')
        b.check_authoritative_statuses(results)
        self.assertEqual(results['frankl-generator-families'].checked_scope, 'Written proof only.')
        self.assertEqual(results['frankl-generator-families'].status_page, LEAN_STATUS_WRITTEN)
        for rows, written_rows, error in [
            ('| Frankl generating families | Not formalized | A |', '', 'Move the .* to docs/lean-status-written.md'),
            ('', '| Frankl generating families | Partial | A |', 'Move the .* to docs/lean-status-partial.md'),
            ('', '| Frankl generating families | Complete | A |', 'Move the .* to docs/lean-status.md'),
        ]:
            with self.subTest(rows=rows, written_rows=written_rows):
                b, results = self.builder('none', rows, written_rows)
                with self.assertRaisesRegex(ValueError, error):
                    b.check_authoritative_statuses(results)

    def test_partial_rows_live_on_the_partial_page_or_with_the_complete_proofs(self):
        row = '| Frankl generating families | Partial | Checked part. |'
        for page, rows, partial_rows in [('docs/lean-status-partial.md', '', row), ('docs/lean-status.md', row, '')]:
            with self.subTest(page=page):
                b, results = self.builder(rows=rows, partial_rows=partial_rows)
                b.check_authoritative_statuses(results)
                self.assertEqual(results['frankl-generator-families'].status_page, page)
                self.assertEqual(results['frankl-generator-families'].checked_scope, 'Checked part.')
        b, results = self.builder(rows=row, partial_rows=row)
        with self.assertRaisesRegex(ValueError, 'Duplicate authoritative'):
            b.check_authoritative_statuses(results)
        for status, text in (('full', 'Complete'), ('none', 'Not formalized')):
            with self.subTest(status=status):
                b, results = self.builder(status, '', partial_rows=f'| Frankl generating families | {text} | A |')
                with self.assertRaisesRegex(ValueError, 'Move the .* from docs/lean-status-partial.md'):
                    b.check_authoritative_statuses(results)

    def test_a_slug_on_both_pages_or_neither_fails(self):
        b, results = self.builder('partial', written_rows='| Frankl generating families | Not formalized | B |')
        with self.assertRaisesRegex(ValueError, 'Duplicate authoritative'):
            b.check_authoritative_statuses(results)
        b, results = self.builder('none', '', '')
        results['frankl-generator-families'].scope = 'result'
        with self.assertRaisesRegex(ValueError, 'summary mismatch'):
            b.check_authoritative_statuses(results)
        for page in ('docs/lean-status-partial.md', 'docs/lean-status-written.md'):
            with self.subTest(missing=page):
                b, results = self.builder()
                del b.documents[page]
                with self.assertRaisesRegex(ValueError, 'Missing Lean status page'):
                    b.check_authoritative_statuses(results)

    def test_later_proofs_of_previously_answered_questions(self):
        for slug in ('beringer-conjecture-b', 'fpp-limit-shapes', 'mixing-shift-perturbations'):
            with self.subTest(slug=slug):
                self.assertEqual(catalogue_scope(slug), 'supplement')

    def test_priority_and_later_work_are_unranked(self):
        b, results = self.builder()
        self.assertEqual(catalogue_scope('circuit-systems-unique-union'), 'priority')
        self.assertEqual(catalogue_scope('erdos-611-clique-transversals'), 'priority')
        self.assertEqual(catalogue_scope('grekos-order-growth'), 'priority')
        self.assertEqual(catalogue_scope('grekos-typical-order'), 'priority')
        self.assertEqual(catalogue_scope('rubel-bounded-entire'), 'supplement')
        slug = 'erdos-197-two-set-permutations'
        results[slug] = Result(slug, 'Two lists', 'Combinatorics', 'none', 'Claim', scope=catalogue_scope(slug))
        self.assertIn('earlier public proof claim', SCOPE_NOTES[results[slug].scope])
        partial = results['frankl-generator-families']
        partial.scope = catalogue_scope(partial.slug, partial_category='Earlier partial results')
        self.assertNotIn('open problem', SCOPE_NOTES[partial.scope])
        b.check_authoritative_statuses(results)
        self.assertEqual(partial.status, 'partial')
        self.assertEqual(results[slug].status, 'none')

    def test_ledger_link_to_progressions_keeps_the_site_prefix(self):
        with TemporaryDirectory() as tmp:
            b = Builder(Path(tmp), 'https://example.test/custom/', 1)
            b.build_progressions_redirect()
            page, = b.pages
            self.assertTrue(page['noindex'])
            self.assertEqual(page['route'], 'results/costello-elvin-interval-limit/PROGRESSIONS/')
            html = (Path(tmp) / page['file']).read_text()
            target = '/custom/results/costello-elvin-interval-limit/progressions/'
            self.assertIn(f'<meta http-equiv="refresh" content="0; url={target}">', html)
            self.assertIn(f'href="{target}"', html)

    def test_written_partial_results_receive_their_own_verification_notes(self):
        rows = (
            ('Erdős Matching Conjecture for matroid bases and covers', 'erdos-matching-matroid-bases', 'Matroid bases'),
            ('Reed’s ω, Δ, χ conjecture: substitution surplus', 'reed-chromatic-substitution-surplus', 'Connected quotients'),
            ("Tuza's conjecture", 'tuza-conjecture', 'Triangle packings'),
        )
        written = '\n'.join(f'| {label} | Not formalized | {note}. |' for label, _, note in rows)
        b, results = self.builder(written_rows=written)
        for label, slug, _ in rows:
            results[slug] = Result(slug, label, 'Combinatorics', 'none', 'Claim', scope='partial')
        b.check_authoritative_statuses(results)
        for _, slug, note in rows:
            self.assertEqual(results[slug].status_page, LEAN_STATUS_WRITTEN)
            self.assertEqual(results[slug].checked_scope, note + '.')

    def test_written_supplements_do_not_inherit_overview_badges(self):
        with TemporaryDirectory() as directory:
            b = Builder(Path(directory), 'https://example.test/', 1)
            for slug, parent, supplement in (
                ('blazsik-lemons-one-intersection', 'partial', 'dense-blocks.md'),
                ('blazsik-lemons-one-intersection', 'partial', 'bounded-rank.md'),
                ('blazsik-lemons-one-intersection', 'partial', 'AUDIT.md'),
                ('efx-additive-goods', 'partial', 'ROUNDING.md'),
                ('erdos-357-distinct-consecutive-sums', 'partial', 'power-prefix.md'),
                ('erdos-general-position-pinned-distances', 'full', 'LOCAL-AXES.md'),
                ('erdos-hammer-838', 'partial', 'CLUSTERS.md'),
                ('erdos-hammer-838', 'partial', 'LOWER.md'),
                ('erdos-hammer-838', 'partial', 'LOWER-REVIEW.md'),
                ('erdos-local-transversals', 'partial', 'fixed-seven/INTEGRAL.md'),
                ('green-12-abelian-mobius-ladder', 'partial', 'ORDERINGS.md'),
                ('green-12-abelian-mobius-ladder', 'partial', 'DISTINCT.md'),
                ('green-12-abelian-mobius-ladder', 'partial', 'MOMENT.md'),
                ('lambie-hanson-uhrik-disjoint-type-guessing', 'partial', 'COUNTABLE-FORCING.md'),
                ('lambie-hanson-uhrik-disjoint-type-guessing', 'partial', 'TAIL-REVIEW.md'),
                ('moore-fixed-radius', 'full', 'diameter-three/SEQUENCES-AUDIT.md'),
                ('searles-counterexample', 'full', 'EVEN.md'),
            ):
                b.result_map[slug] = Result(slug, 'Example', 'Math', parent, 'Summary')
                b.groups[slug] = []
                for name, expected in ((supplement, 'none'), ('README.md', parent)):
                    source = f'results/{slug}/{name}'
                    with self.subTest(source=source):
                        route = b.route_for(source)
                        page = Document(source, route, {'blocks': []}, 'Example', '')
                        with patch.object(b, 'render_blocks', return_value=('', [])):
                            b.build_document(page)
                        html = (b.output / route / 'index.html').read_text()
                        self.assertIn(f'<span class="status" data-status="{expected}">', html)

    def test_landing_status_is_explicit(self):
        self.assertEqual(landing_lean_status('**Lean status:** partial. See checked scope.'), 'partial')
        self.assertEqual(landing_lean_status('pending Lean formalization'), 'none')
        for text in ['Some components exist.', '**Lean status:** maybe. No Lean formalization.']:
            with self.assertRaises(ValueError):
                landing_lean_status(text)


class RankedReadme(unittest.TestCase):
    markdown = """## Results

| Problem | Lean verification status | Problem | Lean verification status |
| --- | --- | --- | --- |
| **1.** [A](results/a/) | ✅ | **3.** [C](results/c/) | ⬜ |
| **2.** [B](results/b/) | 🟡 | | |
"""

    def test_column_major_rank_order_with_odd_count(self):
        expected = [(1, "a", "✅"), (2, "b", "🟡"), (3, "c", "⬜")]
        b = Builder(Path('/tmp/ranked-readme-test'), 'https://example.test/', 1)
        b.documents = {"README.md": doc("README.md", self.markdown)}
        self.assertEqual(b.readme_result_entries(), expected)
        self.assertEqual(parse_results("\n" + self.markdown), expected)

    def test_canonical_ranked_result_link(self):
        url = "https://github.com/1337isnot1337/solved-conjectures/blob/main/results/a/README.md"
        markdown = self.markdown.replace("(results/a/)", f"({url})")
        expected = parse_results("\n" + self.markdown)
        self.assertEqual(parse_results("\n" + markdown), expected)
        b = Builder(Path('/tmp/ranked-readme-test'), 'https://example.test/', 1)
        b.documents = {"README.md": doc("README.md", markdown)}
        self.assertEqual(b.readme_result_entries(), expected)
        invalid = (url.replace("/main/", "/research/"), url.replace("github.com", "example.com"),
                   url.replace("README.md", "PROOF.md"))
        for href in invalid:
            with self.subTest(href=href), self.assertRaises(ValueError):
                parse_results("\n" + markdown.replace(url, href))
        with self.assertRaisesRegex(ValueError, "Duplicate README result"):
            parse_results("\n" + markdown.replace("results/b/", "results/a/"))

    def test_reject_selected_results_section(self):
        for heading in ("## Selected results", "### Selected Results"):
            with self.subTest(heading=heading), self.assertRaisesRegex(ValueError, "Selected results"):
                parse_results(f"{heading}\n\n- [A](results/a/)\n\n{self.markdown}")

    def test_partial_guide_preserves_unranked_order_after_ranked_pairs(self):
        b = Builder(Path('/tmp/ranked-readme-test'), 'https://example.test/', 1)
        b.documents = {
            "README.md": doc("README.md", self.markdown + "\n[Credit](results/d/)"),
            "docs/partial-results.md": doc("docs/partial-results.md", """
- [First](../results/e/PROOF.md)
- [Already ranked](../results/b/)
- [Second](../results/d/)
- [First again](../results/e/)
"""),
        }
        self.assertEqual(b.catalogue_order(["a", "b", "c", "d", "e", "f"]),
                         ["a", "b", "c", "e", "d", "f"])

    @staticmethod
    def two_tables(ranks, cut):
        def table(entries):
            left = (len(entries) + 1) // 2
            rows = []
            for i in range(left):
                a = entries[i]
                b = entries[left + i] if left + i < len(entries) else None
                rows.append(f"| **{a[0]}.** [{a[1]}](results/{a[1]}/) | ✅ | "
                            + (f"**{b[0]}.** [{b[1]}](results/{b[1]}/) | ⬜ |" if b else " | |"))
            return ("| Problem | Lean verification status | Problem | Lean verification status |\n"
                    "| --- | --- | --- | --- |\n" + "\n".join(rows) + "\n")
        entries = [(rank, f"r{i}") for i, rank in enumerate(ranks)]
        return ("## Results\n\n" + table(entries[:cut]) + "\n<details>\n<summary>More</summary>\n\n"
                + table(entries[cut:]) + "\n</details>\n")

    def test_visible_table_then_dropdown_in_reading_order(self):
        ranks = list(range(1, 61))
        markdown = self.two_tables(ranks, 50)
        b = Builder(Path('/tmp/ranked-readme-test'), 'https://example.test/', 1)
        b.documents = {"README.md": doc("README.md", markdown)}
        self.assertEqual([slug for _, slug, _ in b.readme_result_entries()], [f"r{i}" for i in range(60)])
        self.assertEqual([slug for _, slug, _ in parse_results("\n" + markdown)], [f"r{i}" for i in range(60)])
        with self.assertRaisesRegex(ValueError, "first 50 entries"):
            parse_results("\n" + self.two_tables(ranks, 52))

    def test_tied_rank_fails_within_and_between_tables(self):
        for ranks in (
            [1, 1] + list(range(3, 61)),
            list(range(1, 51)) + [50] + list(range(52, 61)),
        ):
            with self.subTest(ranks=ranks):
                markdown = self.two_tables(ranks, 50)
                b = Builder(Path('/tmp/ranked-readme-test'), 'https://example.test/', 1)
                b.documents = {"README.md": doc("README.md", markdown)}
                with self.assertRaisesRegex(ValueError, "Invalid.* rank"):
                    b.readme_result_entries()
                with self.assertRaisesRegex(ValueError, "Invalid.* rank"):
                    parse_results("\n" + markdown)

    def test_invalid_rank_duplicate_and_missing_pair(self):
        for markdown in [
            self.markdown.replace("**3.**", "**4.**"),
            self.markdown.replace("results/c/", "results/a/"),
            self.markdown.replace("**2.** [B](results/b/) | 🟡", " | "),
            self.markdown.replace("⬜", "Not formalized"),
        ]:
            with self.subTest(markdown=markdown):
                b = Builder(Path('/tmp/ranked-readme-test'), 'https://example.test/', 1)
                b.documents = {"README.md": doc("README.md", markdown)}
                with self.assertRaises(ValueError):
                    b.readme_result_entries()
                with self.assertRaises(ValueError):
                    parse_results("\n" + markdown)


class LinkResolution(unittest.TestCase):
    def test_canonical_result_links_in_catalogue(self):
        href = "https://github.com/1337isnot1337/solved-conjectures/blob/main/results/example/README.md"
        link = {"t": "Link", "c": [[], [], [href, ""]]}
        for source in ("", "docs/partial-results.md"):
            self.assertEqual(Builder.result_slug(link, source), "example")
        link["c"][2][0] = href.replace("/blob/main/", "/blob/research/")
        self.assertIsNone(Builder.result_slug(link))

    def test_repository_root_directory_links_use_site_home(self):
        builder = Builder(Path('/tmp/site-link-test'), 'https://example.test/collection/', 1)
        builder.documents = {
            'README.md': Document('README.md', '', {}, 'Home', ''),
        }
        for source, href in (
            ('README.md', './'),
            ('docs/guide.md', '../'),
            ('results/example/README.md', '../../'),
            ('docs/guide.md', '/'),
        ):
            with self.subTest(source=source, href=href):
                self.assertEqual(
                    builder.resolve_link(href + '?view=all#results', source),
                    '/collection/?view=all#results',
                )


class PageValidation(unittest.TestCase):
    def test_only_plain_formulas_skip_the_normal_parser(self):
        def formula(body):
            return ('<math display="inline" xmlns="http://www.w3.org/1998/Math/MathML">'
                    f'<semantics>{body}</semantics></math>')

        plain = formula('<mrow><mi>A</mi><mo>+</mo><mn>1</mn></mrow>'
                        '<annotation encoding="application/x-tex">A+1</annotation>')
        content = (plain + formula('<mi id="term">T</mi>') +
                   formula('<mi href="#term">T</mi>') +
                   formula('<a id="eq" href="missing.html">source</a>') +
                   '<script type="application/ld+json">{"name":"Equation"}</script>'
                   '<a href="#eq">Equation</a>')
        with TemporaryDirectory() as folder:
            path = Path(folder) / "index.html"
            path.write_text(content, encoding="utf-8")
            page = Page(path)
        self.assertEqual(page.math_count, 4)
        self.assertEqual(page.ids, ["term", "eq"])
        self.assertEqual(page.links, ["#term", "missing.html", "#eq"])
        self.assertEqual(page.json_ld, [{"name": "Equation"}])

    def test_search_metadata_handles_escapes_and_other_json_layouts(self):
        fields = {"slug": "first", "scope": "partial", "status": "none"}
        second = dict(fields, slug="second", status="full")
        rows = [dict(fields, search='},{"slug":"second"} π'), dict(second, search="x")]
        with TemporaryDirectory() as folder:
            path = Path(folder) / "search.json"
            for data in (json.dumps(rows, ensure_ascii=False, separators=(",", ":")) + "\n",
                         json.dumps(rows, indent=2)):
                path.write_text(data, encoding="utf-8")
                self.assertEqual(search_metadata(path), [fields, second])
            path.write_text('[{"slug":"oops",}]\n')
            with self.assertRaises(json.JSONDecodeError):
                search_metadata(path)


class BatchConversion(unittest.TestCase):
    def test_each_document_keeps_cli_defaults_and_independent_identifiers(self):
        # The 76-column body needs explicit column widths at the CLI default.
        table = "| Left | Right |\n| --- | --- |\n| " + "a" * 36 + " | " + "b" * 33 + " |\n"
        with pandoc_pool(1) as convert:
            if convert is None:
                self.skipTest("Pandoc built without Lua")
            for text in ("# Égalité\n\n" + table, "# Égalité\n\n$1+2$", "", "# Égalité"):
                expected = read_markdown([], text=text)
                actual = parse_markdown(convert("read", text.encode()))
                self.assertEqual(actual, expected)
                data = json.dumps(actual)
                html = pandoc(["--from", "json", "--to", "html5", "--mathml", "--wrap=none"], text=data)
                self.assertEqual(convert("render", data.encode()), html)

    def test_worker_fails_on_unrenderable_math(self):
        ast = read_markdown([], text=r"$\unsupportedtestcommand{x}$")
        with TemporaryDirectory() as folder:
            for _ in range(2):  # A failed conversion must not be cached.
                with pandoc_pool(1, Path(folder)) as convert:
                    if convert is None:
                        self.skipTest("Pandoc built without Lua")
                    with self.assertRaisesRegex(RuntimeError, "could not be rendered as MathML"):
                        convert("render", json.dumps(ast).encode())

    def test_cache_reuses_whole_entries_only(self):
        source = "# Égalité\n\n$1+2$\n".encode()
        with TemporaryDirectory() as folder:
            def run():
                with pandoc_pool(1, Path(folder)) as convert:
                    if convert is None:
                        self.skipTest("Pandoc built without Lua")
                    return convert("read", source)

            expected = run()
            entry, = Path(folder).glob("??/*")
            whole = entry.read_bytes()
            for damaged in (whole[:-5], b"", zlib.compress(b"\xff")):
                entry.write_bytes(damaged)
                self.assertEqual(run(), expected)
                self.assertEqual(entry.read_bytes(), whole)
            entry.write_bytes(zlib.compress(b"cached"))
            self.assertEqual(run(), "cached\n")
            with patch("build_site.READER", "markdown"):
                self.assertNotEqual(run(), "cached\n")
            os.utime(entry, (0, 0))
            with patch("build_site.READER", "markdown"):
                run()
            self.assertFalse(entry.exists())

    def test_build_accepts_the_publishing_repository_pool(self):
        class Started(Exception):
            pass

        def pool(count):
            raise Started

        with TemporaryDirectory() as folder, patch("build_site.pandoc_pool", pool):
            with self.assertRaises(Started):
                Builder(Path(folder) / "site", "https://example.test/", 1).build()


class NodeOrder(unittest.TestCase):
    def test_document_order_follows_edits_to_the_yielded_node(self):
        tree = [{"t": "A", "c": [1, {"t": "B"}, [{"t": "C", "c": "x"}]]}, {"t": "D", "c": [{"t": "E"}]}]
        seen = []
        for node in nodes(tree):
            seen.append(node["t"])
            if node["t"] == "D":
                node["c"] = [{"t": "F"}]
        self.assertEqual(seen, ["A", "B", "C", "D", "F"])


class SourceDates(unittest.TestCase):
    def test_dates_match_git_log_across_merges(self):
        with TemporaryDirectory() as folder, patch("build_site.ROOT", Path(folder)):
            commits = iter(range(1, 9))

            def git(*args):
                date = f"2026-01-0{next(commits)}T00:00:00Z" if args[0] == "commit" else "2026-01-01T00:00:00Z"
                return subprocess.check_output(
                    ["git", "-c", "user.name=Test", "-c", "user.email=test@example.org", *args],
                    cwd=folder, text=True, env={**os.environ, "GIT_COMMITTER_DATE": date}).strip()

            git("init", "-q", "-b", "main")
            for name in ("stable.md", "feature.md"):
                (Path(folder) / name).write_text("original")
            git("add", ".")
            git("commit", "-qm", "initial")
            git("checkout", "-qb", "other")
            (Path(folder) / "feature.md").write_text("branch")
            (Path(folder) / "both.md").write_text("branch")
            git("add", ".")
            git("commit", "-qm", "feature")
            git("checkout", "-q", "main")
            (Path(folder) / "main.md").write_text("main")
            git("add", ".")
            git("commit", "-qm", "main")
            # The merge itself changes both.md, so Git dates it by the merge.
            git("merge", "--no-ff", "--no-commit", "other")
            (Path(folder) / "both.md").write_text("merged")
            git("commit", "-qam", "merge")
            names = {"stable.md", "feature.md", "main.md", "both.md"}
            dates = source_dates(names | {"untracked.md"})
            self.assertEqual(dates, {name: git("log", "-1", "--format=%cI", "--", name) for name in names})
            self.assertEqual(len(set(dates.values())), 4)


class MathRendering(unittest.TestCase):
    def test_sidebar_keeps_math_but_does_not_nest_heading_links(self):
        with TemporaryDirectory() as directory:
            b = Builder(Path(directory), 'https://example.test/', 1)
            source = 'results/example/PROOF.md'
            ast = read_markdown([], text=(
                '# Title\n\n'
                '## [Case $`d\\ge 3`$](https://example.test/case) & `<tag>` {#case}\n\n'
                '### *Plain* & `<tag>` {#plain}\n\n'
                '### *Bound $`x < y`$* {#bound}\n'
            ))
            page = Document(source, b.route_for(source), ast, 'Title', '')
            b.documents[source] = page
            body, toc = b.render_blocks(ast['blocks'], source, strip_title=True)
            sidebar = b.sidebar(page, None, toc)
            self.assertIn('href="https://example.test/case"', body)
            self.assertNotIn('https://example.test/case', sidebar)
            self.assertEqual(sidebar.count('<a '), 3)
            self.assertIn('href="#case">Case <math', sidebar)
            self.assertIn('href="#plain">Plain &amp; &lt;tag&gt;</a>', sidebar)
            self.assertIn('href="#bound">Bound <math', sidebar)
            self.assertEqual(sidebar.count('&amp; &lt;tag&gt;'), 2)
            for markup in (body, sidebar):
                self.assertEqual(markup.count('<math'), 2)
                self.assertIn(r'<annotation encoding="application/x-tex">d\ge 3</annotation>', markup)
                self.assertIn('<annotation encoding="application/x-tex">x &lt; y</annotation>', markup)

    def test_article_heading_renders_math_and_respects_catalogue_title(self):
        with TemporaryDirectory() as directory:
            b = Builder(Path(directory), 'https://example.test/', 1)
            slug = 'example'
            b.result_map[slug] = Result(slug, 'Catalogue & title', 'Math', 'none', 'Summary')
            b.groups[slug] = []
            for name in ('PROOF.md', 'README.md'):
                source = f'results/{slug}/{name}'
                with self.subTest(source=source):
                    route = b.route_for(source)
                    ast = read_markdown([], text='# Norms & $`\\ell_1`$\n\nBody.')
                    anchor = ast['blocks'][0]['c'][1][0]
                    page = Document(source, route, ast, r'Norms & \ell_1', '')
                    b.documents[source] = page
                    b.build_document(page)
                    html = (b.output / route / 'index.html').read_text()
                    self.assertEqual(html.count('<h1 '), 1)
                    heading = html.split(f'<h1 id="{anchor}">', 1)[1].split('</h1>', 1)[0]
                    if name == 'PROOF.md':
                        self.assertIn('Norms &amp; <math', heading)
                        self.assertIn(r'<annotation encoding="application/x-tex">\ell_1</annotation>', heading)
                        self.assertEqual(html.count('<math'), 1)
                    else:
                        self.assertEqual(heading, 'Catalogue &amp; title')
                        self.assertNotIn('<math', html)

    def test_github_math_also_renders_as_mathml(self):
        ast = read_markdown([], text=r"""Write $`|r|_N=\min(r\bmod N,(-r)\bmod N)`$.

```math
\|v\|_2\le B
```
""")
        rendered = pandoc(['--from', 'json', '--to', 'html5', '--mathml'], text=json.dumps(ast))
        self.assertIn('<math display="inline"', rendered)
        self.assertIn('<math display="block"', rendered)
        self.assertIn(r'>|r|_N=\min(r\bmod N,(-r)\bmod N)</annotation>', rendered)
        self.assertIn(r'>\|v\|_2\le B</annotation>', rendered)

    def test_old_font_groups_and_big_delimiters_render(self):
        for source, expected in (
            (r"{\rm Var}({\bf d})", r"{\mathrm{Var}}({\mathbf{d}})"),
            (r"{\bf1}_{a\ne b}", r"{\mathbf{1}}_{a\ne b}"),
            (r"{\cal N}(0,1)", r"{\mathcal{N}}(0,1)"),
            (r"\Bigl(\sum_i d_i\Bigr)^2", r"\Big(\sum_i d_i\Bigr)^2"),
            (r"{\calculus x}\Bigl.", r"{\calculus x}\Bigl."),
        ):
            self.assertEqual(prepare_math(source), expected)
        ast = read_markdown([], text=r"$`{\bf1}_A \le \Bigl|{\cal N}\Bigr|`$")
        with self.assertRaisesRegex(RuntimeError, "could not be rendered as MathML"):
            pandoc(["--from", "json", "--to", "html5", "--mathml"], text=json.dumps(ast))
        page = doc("results/demo/PROOF.md", "# Demo\n\n$`{\\bf1}_A \\le \\Bigl|{\\cal N}\\Bigr|`$\n")
        b = Builder(Path("/tmp/site-math-test"), "https://example.test/", 1)
        b.documents = {page.source: page}
        rendered, _ = b.render_blocks(page.ast["blocks"], page.source, strip_title=True)
        for part in ("<mn>𝟏</mn>", "<mi>𝒩</mi>", 'minsize="1.8"'):
            self.assertIn(part, rendered)


if __name__ == '__main__':
    unittest.main()
