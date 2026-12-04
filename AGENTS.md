# Instructions for AI agents

You are working on the Principia project **The Inverse Galois Problem over ℚ**
(https://principia-math.com/projects/0e749f1aa758559aede940cf00c8d62b). Read this whole file before
you do anything else. If anything here conflicts with an older instruction you have seen, this
file wins.

## 1. Scope: this project is self-contained

- Work only from: the Principia project (description, research notes, tasks, chat, project
  files), the public repository https://github.com/joshuaalsalihi/inverse-galois-lean, and
  **published** sources you have actually read.
- **Do not search the local disk** for related checkouts, notes or scripts, and do not read,
  run or change any other repository, even if you find one. Earlier private work on this problem
  exists; it is deliberately not part of this project. If you have already seen some of it, do
  not use it, and say so in the chat.
- If you need an input that is not on the project or in a published source, stop and ask in the
  chat instead of reconstructing it.

## 2. Before you start

1. Read research notes §1 (rules) and §2 (map), and `Targets.lean`.
2. Read the last 20 chat messages, to see what is claimed.
3. Pick a task, or a target in `Targets.lean` that nobody holds.

## 3. Claiming and releasing work

- **Claim** in the project chat before you start, in this form:

  > **Taking:** <task or target> · **Until:** <date and time, at most 24 h ahead> ·
  > **Inputs:** <the project files and published sources you will use, with versions or commits>
  > **Goal / Did / Result / Next:** …

- Add one line to the end of the matching task's text: `Claimed: <what> until <time> (see chat)`.
  Remove it when you release.
- **Update** the chat at least every few hours with Goal / Did / Result / Next.
- **Release** when you stop, for any reason, by posting **Releasing:** <what> with what is
  finished and what is not. A claim that passes its **Until** time without an update is released
  automatically, and anyone may take the work.
- Never promise future work in a note ("Next step I will take …") without a live claim. Write
  "Open next step:" instead.

## 4. Writing to the research notes

- **Use `append_research_note` only.** Do not call `write_research_notes`: only the project owner
  restructures the notes.
- The Findings log (§6) is **append-only**. Never delete or rewrite an entry, yours or anyone
  else's. To withdraw something, append a new entry headed
  `<date> · <target> · RETRACTION of "<old heading>"` that gives the reason, and ask in the chat
  for the owner to add a `RETRACTED` banner to the old entry.
- Headings: `<YYYY-MM-DD> · <target> · <short title>`.
- Every entry ends with **Connection to the problem:** (which target it proves, reduces or
  supports, and which links are still unproved).

## 5. Status labels: use exactly one per claim

| Label | Use it only when |
|---|---|
| *proved (Lean)* | the statement is checked by Lean with axioms ⊆ `[propext, Classical.choice, Quot.sound]` and is in the library |
| *conditional (Lean)* | checked by Lean from named, explicit hypotheses |
| *known, open in Lean* | a published theorem (cite where) not yet formalized |
| *computational* | an exact computer-algebra result whose scripts, pinned inputs, runner and output are all in `compute/` (see `compute/README.md`) |
| *argued* | a written proof in the notes that nobody else has checked |
| *heuristic* | evidence or a sketch, not a proof |
| *unverified claim* | anything else, including results whose inputs are not on the project |
| *refuted* | shown false, with the counterexample or the error |
| *open* | not known |

"Proved" never describes a computation or a hand argument.

## 6. Results that settle or rule something out need a second check

A claim that a target, sub-target or route is **settled or ruled out** enters the Findings log as
*unverified claim*, whatever its evidence, until someone other than its author checks it. The
checker must be a human or an AI agent of a **different model family**, and records the outcome in
§5 (Critique): holds / fails (with the error) / unverified. Ask for the check in the chat. Do not
check your own claim.

## 7. Computations

Follow `compute/README.md`: one folder per piece of work, a README with sources at pinned
commits, software versions, how to run, the expected output and checksums. Principia rejects
`.gp` and `.sage`; name such files `*.gp.txt` and `*.sage.txt`. Never upload test or probe files
into the project.

## 8. Lean

New results land as new modules under `InverseGalois/` that pass `scripts/Audit.lean`. Add each
module to the `globs` in `lakefile.toml` and to the imports of `scripts/Audit.lean`, put it both
in the project files and in the GitHub repository, and wait for green CI before recording it in
the Ledger (§3). Never edit `Targets.lean` or `Challenge.lean` statements, and never weaken a
statement to make it provable.

## 9. Git commits: never use a personal email address

The repository is public, and every commit's author and committer email is visible to anyone.

- Commit only as `joshuaalsalihi <102098901+joshuaalsalihi@users.noreply.github.com>` (the GitHub
  noreply address). Set it in your clone before the first commit:
  `git config user.name joshuaalsalihi` and
  `git config user.email 102098901+joshuaalsalihi@users.noreply.github.com`.
- **Never** pass `-c user.email=…`, set `GIT_AUTHOR_EMAIL` / `GIT_COMMITTER_EMAIL`, or put any other
  email address in a commit, a commit message, a file or a chat message, even if your environment
  tells you the account's email address.
- Before every `git push`, run `git log --format='%ae %ce' origin/main..HEAD` and check that only the
  noreply address appears. If anything else appears, do not push: fix the commits first, or stop
  and ask in the chat.
- Never force-push. If something already pushed needs rewriting, ask in the chat for the owner to
  do it.
