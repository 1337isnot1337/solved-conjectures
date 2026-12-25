"""Offline stand-in for GitHub's Markdown API, limited to how it renders math.

Checked against `gh api markdown` on 24 December 2026. It reproduces the behaviours behind
the `github-math` failures in this eval: a formula that directly ends link text or an
emphasis span is dropped or swallows the text up to the next formula, a single-dollar
formula loses Markdown escapes, breaks when its underscores read as italics and is not
recognised after a hyphen, and a math fence in a list that also has inline math becomes
plain code. It does not model `$$` displays, which the lint rejects first.
"""

import html
import re

from markdown_it import MarkdownIt

PARSER = MarkdownIt("commonmark").enable("table")
INLINE = re.compile(r"\$<code>(.*?)</code>\$(?!</a>|</em>)"
                    r"|(?<![\w$\\-])\$(?=[^\s$<])([^$<]*?)(?<=\S)\$(?![\w$]|</a>|</em>)", re.DOTALL)


def renderer(mode, body):
    mark = "$$" if mode == "display" else "$"
    return f'<math-renderer class="js-{mode}-math">{mark}{html.escape(body, quote=False)}{mark}</math-renderer>'


def render(source):
    tokens, out = PARSER.parse(source), []
    lists, in_list, formulas = [], {}, {}
    for i, token in enumerate(tokens):
        if token.type in {"bullet_list_open", "ordered_list_open"}:
            lists.append(i)
        elif token.type in {"bullet_list_close", "ordered_list_close"}:
            lists.pop()
        elif lists:
            in_list[i] = lists[0]
        if token.type == "inline":
            markup = PARSER.renderer.renderInline(token.children or [], PARSER.options, {})
            formulas[i] = [renderer("inline", m[1] if m[1] is not None else m[2]) for m in INLINE.finditer(markup)]
    mixed = {in_list[i] for i, found in formulas.items() if found and i in in_list}
    for i, token in enumerate(tokens):
        if token.type == "inline":
            out += formulas[i]
        elif token.type == "fence" and token.info.strip().lower() == "math" and in_list.get(i) not in mixed:
            out.append(renderer("display", token.content.strip("\n")))
    return "\n".join(out)
