#!/usr/bin/env python3
"""Compare each source equation with the TeX GitHub actually sends to its renderer."""

import argparse
from difflib import SequenceMatcher
import hashlib
import html
import json
from pathlib import Path
import re
import subprocess
import sys
import time

from build_site import ROOT, nodes, read_markdown
from check_lean_docs import MARKDOWN, change_base


RENDERER = re.compile(r'<math-renderer\b[^>]*\bjs-(inline|display)-math\b[^>]*>(.*?)</math-renderer>', re.S)
MATH_ERROR = re.compile(r'\\operatorname\b|\\begin\{aligned\}(?:(?!\\end\{aligned\}).)*?\\tag\b', re.S)


def rendered_formulas(markup):
    for mode, body in RENDERER.findall(markup):
        delimiter = '$$' if mode == 'display' else '$'
        tex = html.unescape(body).removeprefix(delimiter).removesuffix(delimiter)
        # GitHub also escapes HTML entities inside inline Markdown code spans.
        if mode == 'inline':
            tex = html.unescape(tex)
        yield mode, ' '.join(tex.split())


# GitHub's secondary limit allows 900 REST points a minute, and each POST costs 5, so
# at most 180 renders a minute. Stay below that, and wait out a limit if one is hit anyway.
MIN_INTERVAL = 0.4
RATE_LIMIT_WAITS = (60, 120, 180, 240, 300)
_last_request = [0.0]


def github_markdown(source):
    payload = json.dumps({'mode': 'gfm', 'text': source}, ensure_ascii=False)
    for wait in (*RATE_LIMIT_WAITS, None):
        delay = _last_request[0] + MIN_INTERVAL - time.monotonic()
        if delay > 0:
            time.sleep(delay)
        _last_request[0] = time.monotonic()
        result = subprocess.run(['gh', 'api', 'markdown', '--input', '-'],
                                input=payload, text=True, capture_output=True)
        if result.returncode == 0:
            return result.stdout
        if wait is None or 'rate limit' not in result.stderr.lower():
            raise subprocess.CalledProcessError(result.returncode, result.args, result.stdout, result.stderr)
        print(f'GitHub rate limit; retrying in {wait} seconds.', file=sys.stderr, flush=True)
        time.sleep(wait)


# The Markdown API has an approximately 400 KB render limit. Measure the
# actual serialized request in UTF-8, with headroom for API limit differences.
MARKDOWN_REQUEST_BUDGET = 350_000


def render_chunks(source, budget=None):
    if budget is None:
        budget = MARKDOWN_REQUEST_BUDGET

    def fits(piece):
        return len(json.dumps({'mode': 'gfm', 'text': piece},
                              ensure_ascii=False).encode('utf-8')) <= budget

    if fits(source):
        return [source]
    from markdown_it import MarkdownIt

    lines = source.splitlines(keepends=True)
    # Top-level token starts never fall inside a fence, list, quote, or table.
    parser = MarkdownIt('commonmark').enable('table')
    starts = {0, len(lines)}
    starts.update(t.map[0] for t in parser.parse(source)
                  if t.level == 0 and t.map)
    starts = sorted(starts)
    chunks = []
    current = ''
    for start, end in zip(starts, starts[1:]):
        block = ''.join(lines[start:end])
        if not fits(block):
            raise ValueError('A top-level Markdown block exceeds the GitHub render budget.')
        if current and not fits(current + block):
            chunks.append(current)
            current = ''
        current += block
    if current:
        chunks.append(current)
    if ''.join(chunks) != source:
        raise ValueError('Markdown split did not reproduce the source exactly.')
    return chunks


def source_formulas(source):
    expected = []
    for node in nodes(read_markdown([], text=source)['blocks']):
        if node.get('t') != 'Math':
            continue
        kind, tex = node['c']
        if MATH_ERROR.search(tex):
            return [], f'GitHub rejects this formula. Use mathop with mathrm for named operators and place tags outside aligned: {tex}'
        if kind['t'] == 'DisplayMath' and re.search(r'<[A-Za-z]', tex):
            return [], rf'Use \lt before a letter in display math. GitHub reads it as an HTML tag: {tex}'
        expected.append(('display' if kind['t'] == 'DisplayMath' else 'inline', ' '.join(tex.split())))
    return expected, None


def check_document(source):
    expected, error = source_formulas(source)
    if error or not expected:
        return error
    try:
        chunks = render_chunks(source)
    except ValueError as exc:
        return str(exc)
    if len(chunks) > 1:
        split_expected = []
        for chunk in chunks:
            formulas, error = source_formulas(chunk)
            if error:
                return error
            split_expected.extend(formulas)
        if split_expected != expected:
            return 'Markdown split changes the source formula sequence.'
    actual = [formula for chunk in chunks
              for formula in rendered_formulas(github_markdown(chunk))]
    if actual != expected:
        for op, i, j, k, end in SequenceMatcher(None, expected, actual, autojunk=False).get_opcodes():
            if op != 'equal':
                return f'formula {i + 1}: expected {expected[i:j][:1]}, GitHub rendered {actual[k:end][:1]}'
    return None


# Formulas that GitHub drops, as they look after the Markdown is rendered.
DROPPED = re.compile(r"\$(?:<code>((?:(?!</code>).)*)</code>|([^\s$<](?:[^$<]*[^\s$<])?))\$</(a|em)>", re.DOTALL)
INLINE = re.compile(r"\$(<code>|[^\s$<][^$]*(?<!\s)\$)")
ITALIC = re.compile(r"(?<![\w$\\>-])\$(?![\s$<])([^$]*?</?em>[^$]*)(?<!\s)\$(?![\w$])")
SPANS = {"a": "link", "em": "italic span"}


def dropped_formulas(source):
    """Yield (line, message) for math that GitHub shows as code or runs into later text."""
    title = source.split("\n", 1)[0]
    again = source.find(title, len(title)) if title.startswith("# ") else -1
    if again >= 0:
        yield source.count("\n", 0, again) + 1, ("the page's opening is repeated here. JavaScript's replace() turns $` in a replacement "
                                                 "string into the text before the match, so pass a function instead")
    lists, displays, mixed = [], [], set()
    for token in MARKDOWN.parse(source):
        if token.type in {"bullet_list_open", "ordered_list_open"}:
            lists.append(token.map[0])
        elif token.type in {"bullet_list_close", "ordered_list_close"}:
            lists.pop()
        elif token.type == "fence" and token.info.strip() == "math" and lists:
            displays.append((lists[0], token.map[0] + 1))
        elif token.type == "inline":
            markup = MARKDOWN.renderer.renderInline(token.children, MARKDOWN.options, {})
            if lists and INLINE.search(markup):
                mixed.add(lists[0])
            for match in DROPPED.finditer(markup):
                span = SPANS[match[3]]
                yield token.map[0] + 1, (f"GitHub drops the formula {match[1] or match[2]} because it ends the {span}. "
                                         f"Put the formula outside the {span}, or put text or punctuation after it")
            for match in ITALIC.finditer(markup):
                yield token.map[0] + 1, (f"Markdown reads _ or * in the formula {re.sub('</?em>', '_', match[1])} as italics. "
                                         "Write it as $`...`$")
    for start, line in displays:
        if start in mixed:
            yield line, ("GitHub shows this math fence as code because its list also has inline math. "
                         r"Write it as $`\displaystyle ...`$ or move it out of the list")


# GitHub's renderer can change, so a pass counts for a week.
PASS_LIFETIME = 7 * 24 * 3600


class Passes:
    """Documents that already passed in this clone, stored in its .git directory.

    A result depends on the document, the checker, Pandoc and GitHub's renderer. The key
    covers the first three. A fresh checkout, as in CI, starts empty and renders everything.
    """

    def __init__(self):
        common = subprocess.check_output(['git', 'rev-parse', '--path-format=absolute', '--git-common-dir'],
                                         cwd=ROOT, text=True).strip()
        self.directory = Path(common, 'github-math-passes')
        self.directory.mkdir(exist_ok=True)
        self.checker = hashlib.sha256(subprocess.check_output(['pandoc', '--version']))
        for name in ('check_github_math.py', 'build_site.py'):
            self.checker.update(Path(__file__).with_name(name).read_bytes())

    def entry(self, source):
        key = self.checker.copy()
        key.update(source.encode())
        return self.directory / key.hexdigest()

    def recent(self, source):
        try:
            return time.time() - self.entry(source).stat().st_mtime < PASS_LIFETIME
        except FileNotFoundError:
            return False

    def record(self, source):
        try:
            self.entry(source).touch()
        except OSError:
            pass  # An earlier run made the directory, and .git is read-only now.


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--changed-since', help='check Markdown changed on HEAD since it left this commit or branch')
    args = parser.parse_args()
    if args.changed_since and args.changed_since.strip('0'):
        command = ['git', 'diff', '--name-only', '--diff-filter=ACMR', '-z',
                   change_base(ROOT, args.changed_since), 'HEAD']
    else:
        command = ['git', 'ls-files', '-z']
    tracked = subprocess.check_output([*command, '--', '*.md', '*.markdown', '*.mdx'], cwd=ROOT).decode()
    paths = tracked.split('\0')[:-1]
    passes = None
    if command[1] == 'diff':  # A check of the whole tree always asks GitHub again.
        try:
            passes = Passes()
        except OSError:
            pass  # .git is read-only in some sandboxes.
    failures = reused = 0
    for name in paths:
        source = (ROOT / name).read_text(encoding='utf-8')
        if not any(marker in source for marker in ('$', 'math', r'\(', r'\[')):
            continue
        if passes and passes.recent(source):
            reused += 1
            continue
        try:
            error = check_document(source)
        except subprocess.CalledProcessError as exc:
            sys.exit(f'{name}: {exc.stderr or exc}')
        if error:
            failures += 1
            print(f'{name}: {error}', file=sys.stderr)
            for line, cause in dropped_formulas(source):
                print(f'{name}:{line}: {cause}', file=sys.stderr)
        elif passes:
            passes.record(source)
    print(f'Checked GitHub math rendering for {len(paths)} Markdown files.')
    if reused:
        print(f'{reused} of them passed here within the last week and were not sent again.')
    return bool(failures)


if __name__ == '__main__':
    sys.exit(main())
