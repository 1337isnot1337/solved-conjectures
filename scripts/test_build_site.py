#!/usr/bin/env python3
"""Regression checks for mathematical scope versus Lean formalization status.
Run with python3 scripts/test_build_site.py. Requires the builder's Pandoc 3.x.
"""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from build_site import Builder, Document, Result, landing_lean_status, pandoc, read_markdown
from build_site import catalogue_scope, SCOPE_NOTES
from build_site import pandoc_pool, parse_markdown, source_dates
from check_readme_verification import parse_results
from check_site import Page, search_metadata


def doc(name, markdown):
    ast = read_markdown([], text=markdown)
    return Document(name, '', ast, name, '')


class StatusChecks(unittest.TestCase):
    def builder(self, partial_status='partial', rows=None, written_rows=''):
        b = Builder(Path('/tmp/site-status-test'), 'https://example.test/', 1)
        if rows is None:
            rows = '| Frankl generating families | Partial: components checked | Checked components; remaining bridges open. |'
        b.documents = {
            'docs/lean-status.md': doc('docs/lean-status.md', '''| Note | Status | Scope |
| --- | --- | --- |
| L-solitaire | Complete | Stated result. |
''' + rows),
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
        for rows, written_rows, error in [
            ('| Frankl generating families | Not formalized | A |', '', 'Move the .* to docs/lean-status-written.md'),
            ('', '| Frankl generating families | Partial | A |', 'Move the .* to docs/lean-status.md'),
        ]:
            with self.subTest(rows=rows, written_rows=written_rows):
                b, results = self.builder('none', rows, written_rows)
                with self.assertRaisesRegex(ValueError, error):
                    b.check_authoritative_statuses(results)

    def test_a_slug_on_both_pages_or_neither_fails(self):
        b, results = self.builder('partial', written_rows='| Frankl generating families | Not formalized | B |')
        with self.assertRaisesRegex(ValueError, 'Duplicate authoritative'):
            b.check_authoritative_statuses(results)
        b, results = self.builder('none', '', '')
        results['frankl-generator-families'].scope = 'result'
        with self.assertRaisesRegex(ValueError, 'summary mismatch'):
            b.check_authoritative_statuses(results)
        b, results = self.builder()
        del b.documents['docs/lean-status-written.md']
        with self.assertRaisesRegex(ValueError, 'Missing Lean status page'):
            b.check_authoritative_statuses(results)

    def test_priority_and_later_work_are_unranked(self):
        b, results = self.builder()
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
        with pandoc_pool(1) as convert:
            if convert is None:
                self.skipTest("Pandoc built without Lua")
            ast = read_markdown([], text=r"$\unsupportedtestcommand{x}$")
            with self.assertRaisesRegex(RuntimeError, "could not be rendered as MathML"):
                convert("render", json.dumps(ast).encode())


class SourceDates(unittest.TestCase):
    def test_merge_changes_need_per_file_history(self):
        with TemporaryDirectory() as folder, patch("build_site.ROOT", Path(folder)):
            def git(*args):
                return subprocess.check_output(
                    ["git", "-c", "user.name=Test", "-c", "user.email=test@example.org", *args],
                    cwd=folder, text=True).strip()

            git("init", "-q", "-b", "main")
            for name in ("stable.md", "feature.md"):
                (Path(folder) / name).write_text("original")
            git("add", ".")
            git("commit", "-qm", "initial")
            first = git("show", "-s", "--format=%cI")
            git("checkout", "-qb", "other")
            (Path(folder) / "feature.md").write_text("branch")
            git("commit", "-qam", "feature")
            git("checkout", "-q", "main")
            git("merge", "--no-ff", "-qm", "merge", "other")
            dates = source_dates({"stable.md", "feature.md", "untracked.md"})
            self.assertEqual(dates["stable.md"], first)
            self.assertFalse(dates.get("feature.md"))
            self.assertNotIn("untracked.md", dates)


class MathRendering(unittest.TestCase):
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

    def render_formula(self, tex, *, display=True):
        from build_site import prepare_math
        rewritten = prepare_math(tex)
        kind = "DisplayMath" if display else "InlineMath"
        ast = {"pandoc-api-version": [1, 23], "meta": {}, "blocks": [{"t": "Para", "c": [{"t": "Math", "c": [{"t": kind}, rewritten]}]}]}
        return rewritten, pandoc(["--from", "json", "--to", "html5", "--mathml", "--wrap=none"], text=json.dumps(ast))

    def test_legacy_font_switches_respect_group_scope_and_nesting(self):
        cases = [
            (r"{\bf 1}_{x_i\ne b_i}", r"{\mathbf{1}}_{x_i\ne b_i}", "<mn>𝟏</mn>"),
            (r"2^{-{\bf1}_{a\ne b}-{\bf1}_{a\ne c}}", r"2^{-{\mathbf{1}}_{a\ne b}-{\mathbf{1}}_{a\ne c}}", "<mn>𝟏</mn>"),
            (r"{\cal N}(0,1)", r"{\mathcal{N}}(0,1)", "<mi>𝒩</mi>"),
            (r"W_{1,\rm par}", r"W_{1,\mathrm{par}}", '<mi mathvariant="normal">p</mi>'),
            (r"{\bf x + {\rm y} + z}", r"{\mathbf{x + {\mathrm{y}} + z}}", '<mi>𝐱</mi><mo mathvariant="bold">+</mo><mi mathvariant="normal">y</mi><mo mathvariant="bold">+</mo><mi>𝐳</mi>'),
            (r"{\bf a \rm b \it c \tt d \sf e}", r"{\mathbf{a }\mathrm{b }\mathit{c }\mathtt{d }\mathsf{e}}", '<mi>𝐚</mi><mi mathvariant="normal">b</mi><mi>𝑐</mi><mi>𝚍</mi><mi>𝖾</mi>'),
            (r"{\bf \{a, b\}}", r"{\mathbf{\{a, b\}}}", '<mo stretchy="false" form="prefix" mathvariant="bold">{</mo><mi>𝐚</mi>'),
            (r"\begin{aligned}\bf a &= b \\ c &= {\cal D}\end{aligned}", r"\begin{aligned}\mathbf{a }&= b \\ c &= {\mathcal{D}}\end{aligned}", "<mi>𝐚</mi>"),
            (r"{\bf a \choose b}", r"{\mathbf{a }\choose b}", '<mfrac linethickness="0"><mi>𝐚</mi><mi>b</mi></mfrac>'),
        ]
        for source, expected, snippet in cases:
            rewritten, html = self.render_formula(source)
            self.assertEqual(rewritten, expected, source)
            self.assertIn(snippet, html, source)
        # Existing {\rm x} form stays byte-identical to the prior rewrite.
        rewritten, _ = self.render_formula(r"E_{\rm str}(u)")
        self.assertEqual(rewritten, r"E_{\mathrm{str}}(u)")
        # Escaped line break \\bf is not a font switch.
        rewritten, _ = self.render_formula(r"\begin{aligned}a \\bf\end{aligned}")
        self.assertEqual(rewritten, r"\begin{aligned}a \\bf\end{aligned}")

    def test_font_switches_respect_left_right_and_reject_uncertain_groups(self):
        rewritten, html = self.render_formula(r"\left(\bf x + y\right) + z")
        self.assertEqual(rewritten, r"\left(\mathbf{x + y}\right) + z")
        self.assertIn("<mi>𝐱</mi>", html)
        self.assertIn("<mi>𝐲</mi>", html)
        self.assertIn("<mi>z</mi>", html)
        self.assertNotIn("<mi>𝐳</mi>", html)

        rewritten, html = self.render_formula(r"\left\{\bf x \middle| y\right\} + z")
        self.assertEqual(rewritten, r"\left\{\mathbf{x }\middle| \mathbf{y}\right\} + z")
        self.assertIn("<mi>𝐱</mi>", html)
        self.assertIn("<mi>𝐲</mi>", html)
        self.assertIn("<mi>z</mi>", html)

        rewritten, html = self.render_formula(r"{\bf \left( x \right) + y}")
        self.assertEqual(rewritten, r"{\mathbf{\left( x \right) + y}}")
        self.assertIn("<mi>𝐱</mi>", html)
        self.assertIn("<mi>𝐲</mi>", html)

        for broken in (r"{\bf x", r"\left( {\bf x \right)}", r"x_\bf 1", r"{\sl x}", r"{\sc x}"):
            with self.assertRaisesRegex(RuntimeError, "could not be rendered as MathML"):
                self.render_formula(broken)

    def test_sized_delimiters_cover_all_sizes_and_preserve_supported_forms(self):
        # Unsupported \Bigl and *m forms rewrite to equivalent sized delimiters.
        cases = [
            (r"\Bigl(x + \frac{1}{2}\Bigr)", r"\Big(x + \frac{1}{2}\Bigr)", 'minsize="1.8" maxsize="1.8"'),
            (r"\Bigl|\frac{a}{b}\Bigr|", r"\Big|\frac{a}{b}\Bigr|", 'minsize="1.8" maxsize="1.8"'),
            (r"\Bigl\{x\Bigr\}", r"\Big\{x\Bigr\}", 'minsize="1.8" maxsize="1.8"'),
            (r"\{x \bigm| x > 0\}", r"\{x \big| x > 0\}", 'minsize="1.2" maxsize="1.2"'),
            (r"\{x \Bigm| x > 0\}", r"\{x \Big| x > 0\}", 'minsize="1.8" maxsize="1.8"'),
            (r"\{x \biggm\| x > 0\}", r"\{x \bigg\| x > 0\}", 'minsize="2.4" maxsize="2.4"'),
            (r"\{x \Biggm\vert x > 0\}", r"\{x \Bigg\vert x > 0\}", 'minsize="3.0" maxsize="3.0"'),
            (r"A \Bigl\backslash B + C \big\uparrow D", r"A \backslash B + C \uparrow D", "∖"),
        ]
        for source, expected, snippet in cases:
            rewritten, html = self.render_formula(source)
            self.assertEqual(rewritten, expected, source)
            self.assertIn(snippet, html, source)

        # Forms Pandoc already accepts stay unchanged so existing pages remain byte-identical.
        for preserved in (
            r"\big(x\big)", r"\bigl(x\bigr)", r"\Big(x\Big)", r"\Big(x\Bigr)",
            r"\bigg[x\bigg]", r"\biggl[x\biggr]", r"\Bigg\{x\Bigg\}", r"\Biggl\{x\Biggr\}",
        ):
            rewritten, html = self.render_formula(preserved)
            self.assertEqual(rewritten, preserved)
            self.assertIn("<math ", html)

        # Null or non-delimiter targets after \Bigl must fail rather than render a visible dot.
        for bad in (r"\Bigl. x \Bigr)", r"\Bigl x"):
            with self.assertRaisesRegex(RuntimeError, "could not be rendered as MathML"):
                self.render_formula(bad)

    def test_text_and_mbox_preserve_text_mode_and_rewrite_nested_math(self):
        cases = [
            (r"\text{for ${\bf x}\in S$ and $\Bigl(a+b\Bigr)$}", r"\text{for ${\mathbf{x}}\in S$ and $\Big(a+b\Bigr)$}", "<mi>𝐱</mi>"),
            (r"\mbox{when ${\rm Var}({\bf d}) \ge 0$}", r"\mbox{when ${\mathrm{Var}}({\mathbf{d}}) \ge 0$}", "<mi>𝐝</mi>"),
            (r"\text{50% of ${\bf x}$ and cost \$5}", r"\text{50% of ${\mathbf{x}}$ and cost \$5}", "<mi>𝐱</mi>"),
            (r"\text{if \(\Bigl(x\Bigr)\)}", r"\text{if \(\Big(x\Bigr)\)}", 'minsize="1.8" maxsize="1.8"'),
        ]
        for source, expected, snippet in cases:
            rewritten, html = self.render_formula(source)
            self.assertEqual(rewritten, expected, source)
            self.assertIn(snippet, html, source)

        for bad_text in (r"\text{hello {\bf world}}", r"\mbox{hello {\rm world}}"):
            with self.assertRaisesRegex(RuntimeError, "could not be rendered as MathML"):
                self.render_formula(bad_text)

    def test_render_blocks_rewrites_legacy_math_end_to_end(self):
        b = Builder(Path("/tmp/site-math-test"), "https://example.test/", 1)
        page = doc("results/demo/PROOF.md", r"""# Demo

Let ${\bf d}=(d_1,\ldots,d_n)$ and ${\cal N}(0,1)$ satisfy $W_{1,\rm par}\ge 0$.

```math
\Bigl(\sum_{i=1}^n d_i\Bigr)^2 \le n\sum_{i=1}^n d_i^2, \qquad \{x \Bigm| x > 0\}.
```
""")
        b.documents = {"results/demo/PROOF.md": page}
        rendered, _ = b.render_blocks(page.ast["blocks"], "results/demo/PROOF.md", strip_title=True)
        self.assertIn("<mi>𝐝</mi>", rendered)
        self.assertIn("<mi>𝒩</mi>", rendered)
        self.assertIn('<mi mathvariant="normal">p</mi>', rendered)
        self.assertIn('minsize="1.8" maxsize="1.8"', rendered)


if __name__ == '__main__':
    unittest.main()
