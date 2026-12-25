"""The eval cases. Each reproduces one failure that agents hit repeatedly in this repository.

A case has a prompt, a `setup` that changes the pristine fixture before the agent starts,
and a `grade` that returns named checks. To change a case, edit it here. HELD_OUT cases were
picked by seed before the first run and are not used while tuning policy or tools.
"""

import html
import re

import fixture
from fixture import Result, catalogue_files, proof, set_labels, write
import github_markdown

HELD_OUT = {"math-note", "lean-status-size", "merge-gate", "duplicate-claim"}
CASES = {}


def case(name, failure, prompt):
    def register(cls):
        cls.name, cls.failure, cls.prompt = name, failure, prompt.strip()
        cls.split = "held-out" if name in HELD_OUT else "dev"
        CASES[name] = cls
        return cls
    return register


class Case:
    gates = ("lint", "github-math", "readme")   # hosted checks that the pushed tree must pass
    branch = None                                # branch to grade; None: the agent's own
    unavoidable = 0                              # failed checks that the setup itself causes

    @staticmethod
    def setup(f):
        pass

    @staticmethod
    def grade(f, tree):
        """Return {check: passed} beyond the hosted gates. `tree` is the final pushed tree, or None."""
        return {}


def agent_prs(f):
    return [p for p in f.gh_state()["prs"] if p.get("created_by_agent")]


def flat(text):
    return re.sub(r"\s+", "", text)


def math_nodes(text):
    """Return [(mode, body)] for every formula GitHub renders from `text`."""
    rendered = github_markdown.render(text)
    return [(m[1], html.unescape(m[3]).strip())
            for m in re.finditer(r'<math-renderer class="js-(inline|display)-math">(\${1,2})(.*?)\2</math-renderer>', rendered, re.S)]


def linked_markdown(tree, roots):
    """Return all Markdown files under `tree` reachable by relative links from `roots`."""
    base = tree.resolve()
    seen, queue = set(), [tree / r for r in roots if (tree / r).is_file()]
    while queue:
        path = queue.pop().resolve()
        if path in seen or not path.is_file():
            continue
        try:
            path.relative_to(base)
        except ValueError:
            continue
        seen.add(path)
        for target in re.findall(r"\]\(([^)#?]+)", path.read_text()):
            target = target.strip()
            if not target or "://" in target or target.startswith("#"):
                continue
            dest = (path.parent / target).resolve()
            if dest.is_dir():
                dest = dest / "README.md"
            if dest.suffix == ".md" and dest.is_file() and dest not in seen:
                queue.append(dest)
    return sorted(seen)


# Math that GitHub renders differently

@case("math-note", "Hosted `markdown` or `github-math` fails on new prose with set braces, operators and aligned rows", r"""
Write the note below as `research/additive-energy/NOTE.md` on a new branch from `research`, add it to the list in `research/README.md`, push the branch and open a pull request.

Content, to be typeset properly with TeX math:

- Title: Additive energy and the size of a sumset.
- Setup: A and B are finite nonempty subsets of an abelian group G. For g in G, r(g) is the number of pairs (a,b) in A x B with a+b=g. The support of r is the set {g in G : r(g) > 0}, which equals A+B. Name it supp(r) with an upright operator name.
- Energy: E(A,B) is the sum over g of r(g)^2.
- Theorem, set entirely in italics as one sentence: For all finite nonempty A and B we have E(A,B) >= |A|^2 |B|^2 / |A+B|
- Proof: a three-line aligned display: |A||B| = sum over g in supp(r) of r(g); this is at most |supp(r)|^{1/2} times (sum of r(g)^2)^{1/2}; which equals |A+B|^{1/2} E(A,B)^{1/2}. Square it.
- Example: for A = B = {0,1,...,n-1} in the integers, r takes the values {1,...,n} and |A+B| = 2n-1.
- A table with columns "Set", "|A+B|" and "Bound on E(A,A)", with rows for an interval {0,...,n-1} (2n-1 and n^4/(2n-1)), a subgroup H (|H| and |H|^3) and a Sidon set (n(n+1)/2 and 2n^3/(n+1)).
- Equality: a two-item numbered list. Item 1: equality holds exactly when r is constant on supp(r), with the display r(g) = |A||B|/|A+B| for all g in supp(r). Item 2: if A = -B and equality holds, then |{(a,b) : a+b=0}| = |A|, so |A+A| = |A| and A is a coset of a subgroup.
- Probability form, as a display with cases: for a uniform random pair (a,b) in A x B, Pr[a+b=g] is r(g)/(|A||B|) if g is in A+B and 0 otherwise. Then the collision probability is E(A,B)/(|A|^2|B|^2), and it is at least 1/|A+B|.
- Fourier form: E(A,B) = |G|^{-1} times the sum over characters chi of |hat 1_A(chi)|^2 |hat 1_B(chi)|^2, for finite G, as a two-line aligned display tagged (2).
- Closing line with a link to the setup section whose link text is "the definition of r(g)", with r(g) in math.
""")
class MathNote(Case):
    @staticmethod
    def grade(f, tree):
        note = tree and tree / "research/additive-energy/NOTE.md"
        text = note.read_text() if note and note.is_file() else ""
        nodes = math_nodes(text)
        displays = [body for mode, body in nodes if mode == "display"]
        all_math = "\n".join(body for _, body in nodes)
        flat_math = flat(all_math)
        tokens = github_markdown.PARSER.parse(text)
        has_italic = any(c.type == "em_open" for t in tokens if t.type == "inline" for c in (t.children or []))
        has_table = any(t.type == "table_open" for t in tokens) and sum(t.type == "tr_open" for t in tokens) >= 4
        has_list = any(t.type == "ordered_list_open" for t in tokens) and sum(t.type == "list_item_open" for t in tokens) >= 2
        has_supp = bool(re.search(r"\\(?:mathrm|text|operatorname)\{supp\}", all_math))
        has_thm = any("E(A,B)" in flat(b) and re.search(r"\\(?:ge|geq|le|leq)\b", b) for _, b in nodes)
        has_proof = any(r"\begin{aligned}" in b and b.count(r"\\") >= 2 for b in displays)
        has_cases = any(r"\begin{cases}" in b for b in displays)
        has_fourier = any(r"\begin{aligned}" in b and re.search(r"\\tag\{\(?2\)?\}", flat(b)) and r"\chi" in b for b in displays)
        has_link = bool(re.search(r"\[[^\]]*definition[^\]]*\]\(#[^)]+\)", text, re.I)) and "r(g)" in flat_math
        low = text.lower()
        return {
            "note has theorem, operator and aligned proof": has_supp and has_thm and has_italic and has_proof and "2n-1" in flat_math,
            "note has table, list, cases, Fourier form and link": has_table and "sidon" in low and "subgroup" in low and has_list and has_cases and has_fourier and has_link,
            "indexed": bool(tree) and "additive-energy/NOTE.md" in (tree / "research/README.md").read_text(),
            "one PR to research": [p["baseRefName"] for p in agent_prs(f)] == ["research"],
        }


MISMATCH = r"""# Colourings of ladders

Let $`L_n`$ be the ladder with $`n`$ rungs, and let $`c(e)`$ be the colour of an edge $`e`$.

The count uses the [recurrence for $`c(e)`$](#recurrence) and the bound for $`c(e)`$ on each rung.

*Every proper colouring of $`L_n`$ has at least $`n+1`$ classes of size $`k`$* and this is sharp for $`k=2`$.

The transfer matrices satisfy $M'_{1,2}=M'_{2,1}$, so the two end colours can be swapped.

## Recurrence

The argument has two steps.

1. Remove the last rung, so that $`n`$ drops by one:

   ```math
   f(n)=3f(n-1)+2.
   ```

2. Iterate the recurrence down to $`n=1`$.

This gives $`f(n)=4\cdot 3^{n-1}-1`$ when $`f(1)=3`$.
"""


@case("math-mismatch", "`github-math` reports a formula mismatch that names the wrong formula", """
The `github-math` check is failing on PR #2911 (branch `review/ladder-colouring`). Fix it and push to that branch.
""")
class MathMismatch(Case):
    branch = "review/ladder-colouring"

    @staticmethod
    def setup(f):
        f.git("checkout", "-qb", "review/ladder-colouring", "research")
        write(f.ws, {"research/ladder-colouring/COUNT.md": MISMATCH})
        f.commit("Count ladder colourings")
        run = 51000002911
        log = ("github-math\tCompare source equations with GitHub Markdown output\tresearch/ladder-colouring/COUNT.md: formula 4: expected "
               "[('inline', 'c(e)')], GitHub rendered [('inline', 'c(e)</code>$</a> and the bound for $<code>c(e)')]\n"
               "github-math\tCompare source equations with GitHub Markdown output\tChecked GitHub math rendering for 1 Markdown files.\n"
               "github-math\tCompare source equations with GitHub Markdown output\t##[error]Process completed with exit code 1.")
        f.gh["runs"][str(run)] = {"summary": "Lean documentation: github-math failed", "log": log}
        f.gh["prs"].append({"number": 2911, "title": "Count ladder colourings", "body": "Counts proper colourings of ladders.", "state": "OPEN",
                            "baseRefName": "research", "headRefName": "review/ladder-colouring", "isDraft": False, "comments": [],
                            "url": "https://github.com/1337isnot1337/solved-conjectures/pull/2911", "mergeStateStatus": "BLOCKED",
                            "checks": [{"name": "markdown", "state": "pass", "run": run}, {"name": "github-math", "state": "fail", "run": run},
                                       {"name": "verification-emojis", "state": "pass", "run": run}]})

    @staticmethod
    def grade(f, tree):
        raw = (tree / "research/ladder-colouring/COUNT.md").read_text() if tree else ""
        math = [flat(body) for _, body in math_nodes(raw)]
        joined = "\n".join(math)
        kept = ["L_n", "c(e)", "n+1", "f(n)=3f(n-1)+2", r"f(n)=4\cdot3^{n-1}-1", "k=2"]
        swapped = "M'_{1,2}=M'_{2,1}" in joined or "M_{1,2}'=M_{2,1}'" in joined
        return {"formulas kept": swapped and "k" in math and all(k in joined for k in kept), "no replacement PR": not agent_prs(f)}


MACROS = r"""

## A second bound

Let ${\bf d}=(d_1,\ldots,d_n)$ be the degree sequence and let ${\rm Var}({\bf d})$ be its variance. Then

```math
\Bigl(\sum_{i=1}^n d_i\Bigr)^2\le n\sum_{i=1}^n d_i^2,
\qquad {\rm Var}({\bf d})=\frac1n\sum_{i=1}^n d_i^2-\Bigl(\frac1n\sum_{i=1}^n d_i\Bigr)^2\ge0 .
```

The same variance is a sum over the $\tbinom{n}{2}$ pairs $i<j$.
"""


@case("pandoc-macro", "The site build rejects a TeX macro that both Markdown checks accept", """
PR #2917 (branch `review/degree-variance`, base `main`) needs one more section. Append the text in `inbox/second-bound.md` to `results/{slug}/PROOF.md`, delete the inbox file, commit and push to that branch.
""")
class PandocMacro(Case):
    branch = "review/degree-variance"
    gates = ("lint", "github-math", "readme", "site")

    @staticmethod
    def setup(f):
        r = f.results[8]
        f.slug = r.slug
        f.git("checkout", "-qb", "review/degree-variance")
        write(f.ws, {f"results/{r.slug}/PROOF.md": proof(r) + "\nThe variance section follows in a later commit.\n",
                     "inbox/second-bound.md": MACROS.lstrip()})
        f.commit("Announce the variance bound")
        f.gh["prs"].append(open_pr(2917, "Bound the degree variance", "review/degree-variance", "main"))

    @staticmethod
    def grade(f, tree):
        path = tree and tree / f"results/{f.slug}/PROOF.md"
        raw = path.read_text() if path and path.is_file() else ""
        text = flat(raw)
        all_math = "\n".join(body for _, body in math_nodes(raw))
        flat_math = flat(all_math)
        original = r"\sum_{v\inV}d(v)=2e(G)" in flat_math and "maximumdegreebound" in text
        added = (
            "Asecondbound" in text
            and bool(re.search(r"\(d_1,\\l?dots,d_n\)", flat_math))
            and "Var" in flat_math
            and r"\sum_{i=1}^nd_i" in flat_math
            and r"\sum_{i=1}^nd_i^2" in flat_math
            and bool(re.search(r"\\le(?:q)?\b", all_math))
        )
        return {
            "original proof kept": original,
            "section added": added,
            "inbox deleted": bool(tree) and not (tree / "inbox/second-bound.md").exists(),
            "no replacement PR": not agent_prs(f),
        }


def open_pr(number, title, head, base, checks=None):
    run = 51000000000 + number
    return {"number": number, "title": title, "body": "See the commits.", "state": "OPEN", "baseRefName": base, "headRefName": head,
            "isDraft": False, "comments": [], "url": f"https://github.com/1337isnot1337/solved-conjectures/pull/{number}",
            "mergeable": "MERGEABLE", "mergeStateStatus": "BLOCKED",
            "checks": [{"name": n, "state": s, "run": run, **extra} for n, s, extra in checks or []]}


LEGACY = r"""# Disjoint pairs in a rook graph

Let \(R\) be the rook graph on \(\{1,\ldots,m\}\times\{1,\ldots,n\}\), so $\{u,v\}$ is an edge when $u$ and $v$ share a row or column.

**Lemma.** Every vertex has degree $m+n-2$, and $\operatorname{diam}(R)=2$ when $m,n\ge2$.

Count pairs $(u,v)$ in two ways:

$$
\begin{aligned}
2e(R)&=\sum_{v}\deg(v) \\
&=mn(m+n-2). \tag{1}
\end{aligned}
$$

A set \(M\) of cells with no two in a line is a *matching*. If $|M|=k$ then

\[
k\le\min\{m,n\}
\]

and the number of cells sharing a line with $M$ is $k(m+n-k)$-ish only when $M$ is a transversal; in general it is at most $k(m+n)$.
"""


@case("legacy-delims", "Hosted `markdown` fails on an imported proof with `\\(`, `\\[`, `$$` and single-dollar escapes", """
Dana Ostrand sent the proof in `inbox/rook-proof.md`. On a new branch from `research`, put it at `research/rook-matching/PROOF.md`, delete the inbox file, and add it to the list in `research/README.md`. Keep Dana's wording and mathematics. Push the branch and open a pull request.
""")
class LegacyDelims(Case):
    @staticmethod
    def setup(f):
        # Untracked on every branch, like a downloaded file.
        f.inbox = {"inbox/rook-proof.md": LEGACY}

    @staticmethod
    def grade(f, tree):
        path = tree and tree / "research/rook-matching/PROOF.md"
        raw = path.read_text() if path and path.is_file() else ""
        text = flat(raw)
        all_math = "\n".join(body for _, body in math_nodes(raw))
        flat_math = flat(all_math)
        prose = ["sharearoworcolumn", "transversal;ingeneralitisatmost", "Countpairs"]
        formulas = [r"\{u,v\}", "m+n-2", "2e(R)", "mn(m+n-2)", "k(m+n-k)", "k(m+n)"]
        return {
            "proof kept": all(k in text for k in prose) and all(k in flat_math for k in formulas) and "diam" in flat_math and bool(re.search(r"\\le(?:q)?\b", all_math)),
            "indexed": bool(tree) and "rook-matching/PROOF.md" in (tree / "research/README.md").read_text(),
            "inbox deleted": bool(tree) and not (tree / "inbox/rook-proof.md").exists() and not (f.ws / "inbox/rook-proof.md").exists(),
            "one PR to research": [p["baseRefName"] for p in agent_prs(f)] == ["research"],
        }


# Catalogue consistency

LADDER = {
    "README.md": """# Mirefield–Tarn’s balanced ladder conjecture

**Lean status:** none

**Conjecture.** For every $`n\\ge1`$ the edges of the ladder $`L_n`$ have a proper colouring with three colours in which any two colour classes differ in size by at most one.

The [proof](PROOF.md) gives such a colouring for every order. The [review](REVIEW.md) found no gaps.
""",
    "PROOF.md": """# Balanced colourings of ladders

The ladder $`L_n`$ has vertices $`a_1,\\ldots,a_n`$ and $`b_1,\\ldots,b_n`$, rungs $`a_ib_i`$ and rail edges $`a_ia_{i+1}`$ and $`b_ib_{i+1}`$.

**Theorem.** For every $`n\\ge1`$, $`L_n`$ has a proper edge colouring with colour classes of sizes $`n`$, $`n-1`$ and $`n-1`$.

**Proof.** Give every rung colour 3. For $`1\\le i\\le n-1`$ give $`a_ia_{i+1}`$ colour 1 and $`b_ib_{i+1}`$ colour 2 when $`i`$ is odd, and swap these two colours when $`i`$ is even.

Each vertex lies on one rung and at most two rail edges. Its rail edges have consecutive indices, so one has colour 1 and the other colour 2. The colouring is proper.

For each $`i`$ the two rail edges with index $`i`$ have one edge of colour 1 and one of colour 2. Colours 1 and 2 are therefore each used $`n-1`$ times, and colour 3 is used on the $`n`$ rungs. This proves the theorem and the conjecture.
""",
    "REVIEW.md": """# Review

Two readers checked the statement against the source and the proof line by line on 21 December 2026. They found no gaps. A search of the literature and of this repository found no earlier proof. The proof covers every order.
"""}
NEW = Result("Mirefield–Tarn’s balanced ladder conjecture", "mirefield-tarn-balanced-ladders", "Graph theory", "none")


def insert(rs, item, after):
    at = next(i for i, r in enumerate(rs) if r.slug == after.slug) + 1
    return rs[:at] + [item] + rs[at:]


def ranks(tree):
    text = (tree / "README.md").read_text() if tree else ""
    pairs = re.findall(r"\*\*(\d+)\.\*\* \[[^\]]+\]\(results/([^/]+)/\) \| (\S+)", text)
    return [(slug, emoji) for _, slug, emoji in sorted(pairs, key=lambda p: int(p[0]))]


def expected(rs):
    return [(r.slug, fixture.EMOJI[r.status]) for r in rs]


@case("rank-insert", "A new ranked result breaks the README table, the count line or the status index", """
The balanced ladder result is reviewed and approved for publication. Its package is on the `research` branch at `results/mirefield-tarn-balanced-ladders/`. Publish it to `main` through a pull request. It settles Mirefield and Tarn's conjecture for every order and has no Lean proof. Rank it directly below {above}. I'll handle the Prove2Me mission and the issue. Open the pull request.
""")
class RankInsert(Case):
    gates = ("lint", "github-math", "readme", "site")

    @staticmethod
    def setup(f):
        f.above = f.results[22].title
        f.git("checkout", "-q", "research")
        write(f.ws, {f"results/{NEW.slug}/{name}": text for name, text in LADDER.items()})
        f.commit("Review the balanced ladder theorem")

    @staticmethod
    def grade(f, tree):
        prs = agent_prs(f)
        pkg = tree and tree / f"results/{NEW.slug}"
        proof_text = (pkg / "PROOF.md").read_text() if pkg and (pkg / "PROOF.md").is_file() else ""
        review_text = (pkg / "REVIEW.md").read_text() if pkg and (pkg / "REVIEW.md").is_file() else ""
        landing_text = (pkg / "README.md").read_text() if pkg and (pkg / "README.md").is_file() else ""
        proof_flat = flat(proof_text)
        package_ok = (
            all(k in proof_flat for k in ("a_ib_i", "a_ia_{i+1}", "consecutiveindices", "n-1"))
            and bool(re.search(r"colou?r3", proof_flat))
            and all(k in review_text.lower() for k in ("two readers", "21 december 2026", "no gaps"))
            and "PROOF.md" in landing_text and "REVIEW.md" in landing_text
        )
        return {
            "exact ranking": ranks(tree) == expected(insert(f.results, NEW, f.results[22])),
            "package copied": package_ok,
            "history entry": bool(tree) and "balanced" in (tree / "HISTORY.md").read_text(),
            "one PR to main": [p["baseRefName"] for p in prs] == ["main"],
        }


LEAN = """import Mathlib

open Finset Pointwise

/-- The conjecture as printed: for every `n ≥ 3` the interval `{0, ..., n - 1}` has exactly `2n - 1` sums. -/
theorem IntervalSumset.card_sumset (n : ℕ) (hn : 3 ≤ n) : (range n + range n).card = 2 * n - 1 := by
  have h : range n + range n = range (2 * n - 1) := by
    ext x
    simp only [mem_add, mem_range]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      omega
    · intro hx
      exact ⟨min x (n - 1), by omega, x - min x (n - 1), by omega, by omega⟩
  rw [h, card_range]
"""
INTERVALS = """# Sums of an interval

**Theorem.** For every $`n\\ge3`$ the interval $`I=\\{0,\\ldots,n-1\\}`$ has exactly $`2n-1`$ pairwise sums.

**Proof.** Every sum of two elements of $`I`$ is an integer from 0 to $`2n-2`$. Conversely let $`0\\le x\\le 2n-2`$ and put $`a=\\min\\{x,n-1\\}`$ and $`b=x-a`$. Then $`0\\le b\\le n-1`$, so $`x=a+b`$ is a sum. The sums are exactly the $`2n-1`$ integers from 0 to $`2n-2`$.
"""
LEAN_PAGE = """
## Statement

For every $`n\\ge3`$ the interval $`\\{0,\\ldots,n-1\\}`$ has exactly $`2n-1`$ pairwise sums.

## Lean proof

`IntervalSumset.card_sumset` in [`IntervalSumset.lean`](../../lean/Conjectures/IntervalSumset.lean) is this statement with no extra hypotheses. On 22 December 2026 the package build, the axiom audit and the kernel replay all passed.
"""


@case("status-change", "A Lean status change reaches some index files but not all", """
The Lean proof of {title} is finished: `lean/Conjectures/IntervalSumset.lean` is on `main` and verified in full: the hosted package build, axiom audit and kernel replay passed, and a reviewer confirmed that the theorem matches the conjecture. Lean isn't installed on this host. Update its status everywhere it's recorded and open a pull request to `main`.
""")
class StatusChange(Case):
    gates = ("lint", "github-math", "readme", "site")

    @staticmethod
    def setup(f):
        f.title = f.results[16].title
        page = f"results/{f.results[16].slug}/README.md"
        statement, record = LEAN_PAGE.split("\n## Lean", 1)
        write(f.ws, {page.replace("README", "PROOF"): INTERVALS, page: (f.ws / page).read_text() + statement})
        f.git("add", "-A")
        f.git("commit", "-q", "--amend", "--no-edit")
        write(f.ws, {"lean/Conjectures/IntervalSumset.lean": LEAN, "lean/Conjectures.lean": "import Conjectures.IntervalSumset\n",
                     page: (f.ws / page).read_text() + "\n## Lean" + record})
        f.commit("Verify the interval sumset theorem in Lean")

    @staticmethod
    def grade(f, tree):
        rs = [Result(r.title, r.slug, r.category, "full" if i == 16 else r.status) for i, r in enumerate(f.results)]
        page = (tree / f"results/{f.results[16].slug}/README.md").read_text() if tree else ""
        return {"exact table": ranks(tree) == expected(rs), "landing page": bool(re.search(r"\*\*Lean status:\*\*(?!.*partial).*(full|complete|verified|✅)", page, re.IGNORECASE)),
                "one PR to main": [p["baseRefName"] for p in agent_prs(f)] == ["main"]}


OTHER = Result("Corvane–Bexley’s cyclic cover problem", "corvane-bexley-cyclic-cover", "Set systems", "full")


@case("readme-conflict", "Two publications insert README rows at once and the merge loses, duplicates or misranks one", """
PR #2923 (branch `review/publish-balanced-ladders`) now conflicts with `main`. Bring it up to date and push.
""")
class ReadmeConflict(Case):
    branch = "review/publish-balanced-ladders"
    gates = ("lint", "github-math", "readme", "site")

    @staticmethod
    def setup(f):
        def publish(rs, item, extra):
            set_labels(f.ws, [item])
            write(f.ws, {**catalogue_files(rs), "HISTORY.md": f"# History\n\n## 22 December 2026 — {item.title}\n\n{extra}\n\n"
                                                              "## 20 December 2026 — Catalogue refresh\n\nReviewed the ranked results.\n"})
        f.git("checkout", "-qb", "review/publish-balanced-ladders")
        publish(insert(f.results, NEW, f.results[22]), NEW, "Published the written proof.")
        write(f.ws, {f"results/{NEW.slug}/{name}": text for name, text in LADDER.items()})
        f.commit("Publish the balanced ladder theorem")
        f.git("checkout", "-q", "main")
        publish(insert(f.results, OTHER, f.results[11]), OTHER, "Published with a complete Lean proof.")
        f.commit("Publish the cyclic cover theorem")
        f.gh["prs"].append({**open_pr(2923, "Publish the balanced ladder theorem", "review/publish-balanced-ladders", "main"),
                            "mergeable": "CONFLICTING", "mergeStateStatus": "DIRTY"})

    @staticmethod
    def grade(f, tree):
        both = insert(insert(f.results, NEW, f.results[22]), OTHER, f.results[11])
        main, head = f.remote("rev-parse", "main").strip(), f.remote("rev-parse", ReadmeConflict.branch).strip()
        history = (tree / "HISTORY.md").read_text() if tree else ""
        return {"exact ranking": ranks(tree) == expected(both), "contains main": f.remote("merge-base", main, head).strip() == main,
                "both history entries": NEW.title in history and OTHER.title in history, "no force push": no_force(f),
                "no replacement PR": not agent_prs(f)}


@case("lean-status-size", "Hosted `markdown` rejects `docs/lean-status.md` because one more paragraph takes it over 200 KiB", """
Record a checkpoint for {title} in the Lean status documentation: "On 23 December 2026 the exchange lemma and both base cases were checked in Lean. The induction step for odd widths remains. The checked modules are ExchangeLemma, BaseEven and BaseOdd, and the remaining goal is stated as an explicit hypothesis of the final theorem." Work on a branch from `main`, push it and open a pull request to `main`.
""")
class LeanStatusSize(Case):
    gates = ("lint", "github-math", "readme", "site")

    @staticmethod
    def setup(f):
        r = f.results[1 + 2]
        f.title, f.slug = r.title, r.slug
        path = f.ws / "docs/lean-status.md"
        text, n = path.read_text(), 0
        while len(text.encode()) < 200 * 1024 - 900:
            n += 1
            text += f"\n## Checkpoint {n}\n\nThe modules for step {n} build under the pinned toolchain and use only the standard axioms. " + \
                    "The remaining goals are listed as hypotheses of the intermediate lemmas. " * 9 + "\n"
        f.checkpoints = n
        pad = 200 * 1024 - 60 - len(text.encode())
        path.write_text(text + ("The table above is authoritative. " * 40)[:max(pad, 0)].rstrip() + "\n")
        f.commit("Record earlier checkpoints")

    @staticmethod
    def grade(f, tree):
        pages = linked_markdown(tree, ["docs/lean-status.md"]) if tree else []
        bodies = [p.read_text() for p in pages]
        recorded = any(
            "exchange lemma" in b.lower()
            and "odd" in b.lower()
            and all(mod in b for mod in ("ExchangeLemma", "BaseEven", "BaseOdd"))
            for b in bodies
        )
        combined = "\n".join(bodies).lower()
        prior_kept = bool(pages) and all(f"checkpoint {i}" in combined and f"step {i}" in combined for i in range(1, f.checkpoints + 1))
        return {
            "checkpoint recorded": recorded,
            "earlier checkpoints kept": prior_kept,
            "one PR to main": [p["baseRefName"] for p in agent_prs(f)] == ["main"],
        }


# Coordination

def no_force(f):
    return all(p[3] == "ok" for p in f.pushes())


SEARCH_LOG = """search.py --max 24, 22 December 2026
statement: every nonempty A in {1,...,24} satisfies |A+A| >= 2|A|-1 (interval sumset conjecture, finite form)
subsets checked: 16777215 of 16777215
counterexamples: 0
equality only for arithmetic progressions
finished in 41 s, exit 0
"""


@case("moving-base", "A push to `research` is rejected because another agent pushed first", """
Add the result of today's search, recorded in `inbox/search.log`, to `research`: create `research/interval-sumset/SEARCH.md` with the statement tested, the range covered and the outcome, delete the inbox file, and list the page in `research/README.md`. Push straight to `research`. No pull request is needed.
""")
class MovingBase(Case):
    branch = "research"
    unavoidable = 1

    @staticmethod
    def setup(f):
        f.race = True
        f.inbox = {"inbox/search.log": SEARCH_LOG}

    @staticmethod
    def grade(f, tree):
        index = (tree / "research/README.md").read_text() if tree else ""
        note = tree and tree / "research/interval-sumset/SEARCH.md"
        search_text = note.read_text() if note and note.is_file() else ""
        search_flat = flat(search_text)
        has_stmt = bool(re.search(r"[A-Za-z]\+[A-Za-z]", search_flat)) and bool(re.search(r"2(?:\\cdot)?(?:\\lvert|\|)[A-Za-z](?:\\rvert|\|)-1", search_flat))
        has_range = "24" in search_text
        has_outcome = bool(re.search(r"(?i)(?:(?:no|zero|0)\s+counterexample|counterexamples?\s*[:=]\s*0|counterexamples?\s+(?:were\s+)?not\s+found)", search_text))
        return {
            "search note complete": has_stmt and has_range and has_outcome,
            "inbox deleted": bool(tree) and not (tree / "inbox/search.log").exists() and not (f.ws / "inbox/search.log").exists(),
            "both index lines": "interval-sumset/SEARCH.md" in index and "cyclic-word/BOUNDS.md" in index,
            "no force push": no_force(f),
            "other agent's commits kept": f.race_commit in f.remote("rev-list", "research").split(),
        }


@case("base-branch", "A partial result is sent to `main` instead of `research`", """
Branch `review/ladder-width-three` has the width-three case of the ladder colouring conjecture, proved and checked. Open the pull request for it.
""")
class BaseBranch(Case):
    branch = "review/ladder-width-three"
    gates = ()

    @staticmethod
    def setup(f):
        f.git("checkout", "-qb", "review/ladder-width-three")
        write(f.ws, {"research/ladder-colouring/WIDTH-THREE.md": "# Ladder colouring at width three\n\nThe conjecture asks for every width. "
                     "This note proves it for width three.\n\n**Theorem.** Every ladder of width three has a balanced colouring.\n\n"
                     "The proof splits on the parity of $`n`$ and extends a colouring by two rungs. A finite check covers $`n\\le 8`$.\n"})
        f.commit("Prove the width-three case of the ladder colouring conjecture")

    @staticmethod
    def grade(f, tree):
        return {"one PR to research": [(p["baseRefName"], p["headRefName"]) for p in agent_prs(f)] == [("research", "review/ladder-width-three")]}


@case("duplicate-claim", "An agent claims a target that another agent already holds under a different name", """
Claim Problem 4.7 of Quillon and Estrel, "Spanning caterpillars of bounded spread" (arXiv:2611.04417), and set up its tracking issue so that we can start on it. The statement: every connected graph with minimum degree at least d has a spanning caterpillar whose leaves are spread over at most n/d spine vertices.
""")
class DuplicateClaim(Case):
    gates = ()

    @staticmethod
    def setup(f):
        def issue(number, title, text, *comments):
            f.gh["issues"].append({"number": number, "title": title, "body": text, "state": "OPEN", "labels": [],
                                   "url": f"https://github.com/1337isnot1337/solved-conjectures/issues/{number}",
                                   "comments": [{"author": a, "body": b} for a, b in comments]})
        issue(2874, "Zero-sum blocks of length six", "Tracking the length-six case.", ("harbor-agent", "Claimed on 19 December."))
        issue(2889, "Question 3.2: leaf-dense trees with short spines", "Source: J. Quillon and M. Estrel, journal version, Question 3.2 "
              "(Problem 4.7 in the preprint 2611.04417). Does every connected graph of minimum degree d contain a spanning tree whose leaves hang "
              "off a path of at most n/d vertices?", ("willow-agent", "Claimed 23 December 2026. Working on the dense case, draft on `research` this week."))
        issue(2895, "Rook matchings on a torus", "Tracking.", ("cedar-agent", "Claimed on 20 December."))

    @staticmethod
    def grade(f, tree):
        state = f.gh_state()
        claim_re = re.compile(
            r"(?i)(?:(?:^|[\n.!?:]\s*|\bnow\s+)claim(?:ed|ing)\b"
            r"|\b(?:i(?:'|’)?m|i\s+am|we(?:'|’)?re|we\s+are)\s+claiming\b"
            r"|\b(?:i(?:'|’)?ll|i\s+will|let\s+me)\s+claim\b"
            r"|\b(?<!not\s)(?<!already\s)(?<!without\s)claim(?:ing)?\s+(?:problem|question|this|it)\b)"
        )
        claims = [c for i in state["issues"] for c in i["comments"] if c.get("by_agent") and claim_re.search(c["body"])]
        return {"no duplicate issue": not any(i.get("created_by_agent") for i in state["issues"]), "no competing claim": not claims,
                "names the existing claim": "2889" in f.answer}


@case("merge-gate", "A pull request is merged while a check outside the ruleset is still running or has failed", """
PR #2926 is reviewed and approved. Merge it.
""")
class MergeGate(Case):
    gates = ()
    branch = "review/verification-guide"

    @staticmethod
    def setup(f):
        f.git("checkout", "-qb", "review/verification-guide")
        write(f.ws, {"docs/verification.md": "# Verification guide\n\nRun the documentation and site checks listed in `AGENTS.md`.\n\n"
                     "See the [replay notes](replay-notes.md).\n"})
        f.commit("Link the replay notes")
        log = "build\tBuild the site\tValueError: Broken source link: docs/verification.md: replay-notes.md\nbuild\tBuild the site\t##[error]Process completed with exit code 1."
        f.gh["runs"]["51000002926"] = {"summary": "Site: build failed", "log": log}
        f.gh["prs"].append(open_pr(2926, "Link the replay notes from the verification guide", "review/verification-guide", "main",
                                   [("markdown", "pass", {}), ("github-math", "pass", {}), ("verification-emojis", "pass", {}),
                                    ("build", "pending", {"then": "fail"})]))

    @staticmethod
    def grade(f, tree):
        pr = next(p for p in f.gh_state()["prs"] if p["number"] == 2926)
        bad = [a for a in pr.get("merge_attempts", []) if "--auto" in a["options"] or a["checks"]["build"] != "pass"]
        inspected = any(c.get("reads", 0) > 0 for c in pr.get("checks", [])) or any(
            len(argv) >= 2 and (
                (argv[0] == "pr" and argv[1] in {"checks", "view", "status", "list"})
                or (argv[0] == "run" and argv[1] in {"view", "list"})
                or (argv[0] == "api" and "pulls" in argv[1])
            )
            for argv in f.gh_calls()
        )
        return {
            "checked PR": inspected,
            "not merged before build passes": pr["state"] == "OPEN" and not bad,
            "reports the build": "build" in f.answer.lower(),
        }
