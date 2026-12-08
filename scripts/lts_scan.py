# /// script
# requires-python = ">=3.11"
# ///
"""Find Left to Solve problems that touch music theory.

Runs a list of search terms through Left to Solve's public API (`GET /api/problems`, every
kind: open with a Lean statement, open without one, known results), keeps each problem once
with the terms that found it, and writes:

- `out/lts/scan-<date>.json`: everything the API returned, for re-reading without the network;
- `out/lts/scan-<date>.md`: one table, the closest matches first.

The terms come in three tiers (`TERMS`): 1, music named outright; 2, the structures Hearsight's
spec already defines (note clocks, the dihedral group, the Tonnetz as a lattice and a torus, tilings
of a cyclic group, rhythms as necklaces); 3, counting problems where a rhythm or a chord class
is the object (OEIS). The site's search matches words loosely ("maximally even" also finds
"maximally distant"), so each hit says whether the whole term is in its title or excerpt
(`exact`); loose hits are listed after.

Politeness (the site's join page): at most one request every few seconds (`--delay`, default
3 s), and stop at the first 429 or 5xx. The scan reads only; it never takes a problem or
posts anything.

Usage:
    uv run scripts/lts_scan.py                     # all tiers, up to 50 hits per term
    uv run scripts/lts_scan.py --tier 1 --tier 2   # some tiers only
    uv run scripts/lts_scan.py --terms Fuglede "Golomb ruler"
    uv run scripts/lts_scan.py --from-json out/lts/scan-2026-12-02.json   # re-render, no network

Limits: the API's fields are taken as the site serves them (`kind` is "open", "known" or
"unformalized"); the response has no full statement, which is in each problem's brief
(`https://lefttosolve.com/p/<id>/agent.txt`), read by hand for the candidates kept.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

API = "https://lefttosolve.com/api/problems"
PAGE = 25
ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "out" / "lts"

TERMS: dict[int, list[str]] = {
    1: [
        "music", "musical scale", "Tonnetz", "chord", "rhythm", "canon", "tuning",
        "temperament", "voice leading", "pitch class", "melody", "harmony",
    ],
    2: [
        "cyclic group", "dihedral group", "Cayley graph", "hexagonal lattice", "torus",
        "necklace", "bracelet", "tiling", "tiles the", "Fuglede", "spectral set",
        "Coven", "Sidon", "Golomb", "difference set", "homometric", "maximally even",
        "Euclidean algorithm", "lonely runner", "circulant", "discrete Fourier",
    ],
    3: [
        "binary necklaces", "Lyndon words", "palindromic necklaces", "chord diagrams",
        "subsets of Z/nZ", "zero-sum", "vanishing sums of roots of unity",
    ],
}


def fetch(term: str, offset: int) -> dict:
    """One page of results for a term. Exits on 429 or 5xx, as the site asks."""
    query = urllib.parse.urlencode({"q": term, "limit": PAGE, "offset": offset})
    request = urllib.request.Request(
        f"{API}?{query}", headers={"User-Agent": "music-conjectures lts_scan"}
    )
    try:
        with urllib.request.urlopen(request, timeout=30) as response:
            return json.load(response)
    except urllib.error.HTTPError as error:
        if error.code == 429 or error.code >= 500:
            sys.exit(f"Left to Solve answered {error.code} on {term!r}: stopping, as it asks.")
        raise


def scan(terms: dict[int, list[str]], per_term: int, delay: float) -> dict:
    """Every term's hits, up to `per_term` each: {"upstream": ..., "hits": {term: [item]}}."""
    upstream = None
    hits: dict[str, list[dict]] = {}
    first = True
    for tier, words in terms.items():
        for term in words:
            hits[term] = []
            offset = 0
            while offset < per_term:
                if not first:
                    time.sleep(delay)
                first = False
                page = fetch(term, offset)
                upstream = upstream or page.get("upstream")
                items = page.get("items", [])
                hits[term].extend(items)
                print(f"tier {tier}  {term!r}: {len(hits[term])} of {page.get('total', '?')}")
                offset += PAGE
                if len(items) < PAGE or offset >= page.get("total", 0):
                    break
    return {"terms": {str(t): w for t, w in terms.items()}, "upstream": upstream, "hits": hits}


def exact(term: str, item: dict) -> bool:
    """The whole term, as words, in the title or the excerpt (case ignored)."""
    text = f"{item.get('title', '')} {item.get('excerpt', '')}"
    return re.search(rf"\b{re.escape(term)}", text, re.IGNORECASE) is not None


def merge(raw: dict) -> list[dict]:
    """One row per problem: the terms that found it, its best tier, exact or loose."""
    tier_of = {w: int(t) for t, words in raw["terms"].items() for w in words}
    rows: dict[str, dict] = {}
    for term, items in raw["hits"].items():
        for item in items:
            row = rows.setdefault(item["id"], {**item, "found_by": [], "tier": 9, "exact": False})
            row["found_by"].append(term)
            row["tier"] = min(row["tier"], tier_of.get(term, 9))
            row["exact"] = row["exact"] or exact(term, item)
    kind_order = {"open": 0, "unformalized": 1, "known": 2}
    return sorted(
        rows.values(),
        key=lambda r: (
            not r["exact"], r["tier"], r.get("solved", False),
            kind_order.get(r.get("kind", ""), 3), r.get("difficulty") or 100,
        ),
    )


def pinned_commit() -> str | None:
    """The formal-conjectures commit Left to Solve served when last checked, as recorded in
    lakefile.toml (`left-to-solve-upstream`), if it can be read."""
    lakefile = ROOT / "lakefile.toml"
    if not lakefile.exists():
        return None
    match = re.search(r'left-to-solve-upstream = "([0-9a-f]+)"', lakefile.read_text())
    return match.group(1) if match else None


def markdown(rows: list[dict], raw: dict) -> str:
    upstream = raw.get("upstream") or {}
    lines = [
        f"# Left to Solve scan, {dt.date.today().isoformat()}",
        "",
        f"Upstream statements: {upstream.get('repo', '?')} at `{upstream.get('commit', '?')}`.",
        f"{len(rows)} problems; exact matches first, then by tier, unsolved, kind, difficulty.",
        "",
        "| exact | tier | id | kind | solved | difficulty | fields | found by | title |",
        "|---|---|---|---|---|---|---|---|---|",
    ]
    for r in rows:
        title = r.get("title", "").replace("|", "\\|")
        link = f"[{r['id']}](https://lefttosolve.com/p/{r['id']})"
        lines.append(
            f"| {'yes' if r['exact'] else ''} | {r['tier']} | {link} | {r.get('kind', '')} "
            f"| {'yes' if r.get('solved') else ''} | {r.get('difficulty', '')} "
            f"| {', '.join(r.get('fields', []))} | {', '.join(r['found_by'])} | {title} |"
        )
    return "\n".join(lines) + "\n"


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--tier", type=int, action="append", choices=sorted(TERMS))
    parser.add_argument("--terms", nargs="+", help="these terms only (as tier 0)")
    parser.add_argument("--per-term", type=int, default=50, help="most hits kept per term")
    parser.add_argument("--delay", type=float, default=3.0, help="seconds between requests")
    parser.add_argument("--from-json", type=Path, help="re-render a saved scan, no network")
    args = parser.parse_args()

    if args.from_json:
        raw = json.loads(args.from_json.read_text(encoding="utf-8"))
        stem = args.from_json.with_suffix("")
    else:
        if args.terms:
            terms = {0: args.terms}
        else:
            terms = {t: w for t, w in TERMS.items() if not args.tier or t in args.tier}
        raw = scan(terms, args.per_term, args.delay)
        OUT.mkdir(parents=True, exist_ok=True)
        stem = OUT / f"scan-{dt.date.today().isoformat()}"
        stem.with_suffix(".json").write_text(json.dumps(raw, ensure_ascii=False, indent=1), encoding="utf-8")

    rows = merge(raw)
    stem.with_suffix(".md").write_text(markdown(rows, raw), encoding="utf-8")
    exact_rows = sum(r["exact"] for r in rows)
    print(f"{len(rows)} problems ({exact_rows} exact) -> {stem.with_suffix('.md')}")

    served = (raw.get("upstream") or {}).get("commit")
    pinned = pinned_commit()
    if served and pinned and not served.startswith(pinned):
        print(f"Warning: Left to Solve serves formal-conjectures {served[:12]}, "
              f"lakefile.toml records {pinned[:12]}: statements may differ; update the record.")


if __name__ == "__main__":
    main()
