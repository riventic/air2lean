---
name: simple
description: Clean up a diff for reuse, simplicity, efficiency and root cause. Apply behavior-preserving fixes inline. Use /review for correctness.
disable-model-invocation: false
user-invocable: true
allowed-tools: Bash, Read, Grep, Glob, Edit, Agent
argument-hint: "[--parallel] [<target>]"
---

# /simple

Run all four cleanup angles in the current context by default. Keep the separate
[/review](../review/SKILL.md) correctness pass. Report the scope, mode, fixes and skips.

## Scope

Honor an explicit PR, branch, path or range. Otherwise review the branch from
its merge base with the PR base (normally `origin/main`), plus staged and
unstaged changes. Include intended new files. On main, use the working changes.
If the base is unavailable, identify it before reviewing. A pushed topic branch
often matches its upstream exactly.

Reuse the diff from /review for the same scope and revision. Refresh files changed
by fixes or other edits. Read missing sections of a truncated diff. For large changes,
work through disjoint file groups, checking shared callers across groups.

## Review

For each angle, identify the file, line, concrete cost and proposed fix.
Only with explicit `--parallel` and an available Agent tool, launch four independent
read-only agents together, one per angle. Give each the same diff or a private
path to it, the applicable framework rules, and its angle text below. Wait for
all results and cover any missing angle inline.

### Reuse

Flag new code that re-implements something the codebase
already has — Grep shared/utility modules and files adjacent to the change,
and name the existing helper to call instead.

### Simplification

Flag unnecessary complexity the diff adds: redundant or derivable state,
copy-paste with slight variation, deep nesting, dead code left behind. Name
the simpler form that does the same job.

### Efficiency

Flag wasted work the diff introduces: redundant computation or repeated I/O,
independent operations run sequentially, blocking work added to startup or
hot paths. Also flag long-lived objects built from closures or captured
environments — they keep the entire enclosing scope alive for the object's
lifetime (a memory leak when that scope holds large values); prefer a
class/struct that copies only the fields it needs. Name the cheaper
alternative.

### Altitude

Check that each change fixes the root cause at the right depth rather than
patching a symptom with a fragile bandaid. Special cases layered on shared
infrastructure are a sign the fix isn't deep enough — prefer the simpler, more
general change to the underlying mechanism over adding special cases, and name
that change.

## Apply

Deduplicate by mechanism. Apply fixes directly and check the affected behavior.
Skip false positives, changes to intended behavior and fixes well outside the diff.
Note each skip briefly. If there are no findings, say so.
