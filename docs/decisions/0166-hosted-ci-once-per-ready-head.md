# 0166: Hosted CI once per merge-ready head

- **Status:** accepted
- **Date:** 2026-11-30

## Context

The project has no funding left and must stay inside GitHub's free tier. The
owner wants hosted CI to run once per merge-ready head and no
`workflow_dispatch` fan-outs; long and qualification work runs locally or on
AWS hosts (`scripts/aws`).

Measured on 2026-11-30 with read-only `gh api` calls:

- Billing. Every job runs on a standard hosted runner (`ubuntu-latest`,
  `ubuntu-24.04`, `ubuntu-24.04-arm` for release builds). While the repository
  was private, November's minutes were billed: 15,995 net Linux minutes, $96.
  Since it became public on 2026-11-19 every minute and all storage have been
  discounted to $0. The current monetary exposure is zero while the
  repository stays public on standard runners.
- Usage. About 29,600 Linux minutes in November. In the last 30 days, of the
  most recent 1,000 runs (the API limit), 615 were pull-request runs, 355
  pushes to `main` and 21 nightlies; 292 runs were canceled, mostly PR runs
  superseded by another push. The workspace gate took 64% of job minutes and
  the conformance gate 29%.
- Nightlies. Of the ten most recent scheduled runs, four re-checked a `main`
  commit that the previous successful nightly had already passed.

## Decision

1. **Draft PRs skip both gates.** The `No AI authorship markers` job still
   runs (it is cheap) and passes with a notice on a draft. A failing draft
   check sent a failure notification on every draft push (owner, 2026-12-08);
   GitHub does not merge a draft, so the green run is safe. `ready_for_review`
   triggers the full run. Agents iterate locally and on drafts, then mark the
   PR ready.
2. **Pushes to `main` cancel an older `main` run.** The newest `main` contains
   every earlier merge, so checking it still checks the merged result, and it
   still saves the rust-cache entries PRs restore.
3. **`ci.yml` has no `workflow_dispatch` trigger.**
4. **The nightly baseline skips an already-checked `main`.** A small
   `Nightly freshness` job compares `main` with the head of the last
   successful scheduled run; only an identical commit skips the baseline. A
   failed or missing previous nightly always runs again, and a failed lookup
   fails the nightly.

Required check names, their steps, the push run's check of the merged result
and the nightly's selection are unchanged.

Left as they are: `release.yml` and `publish-crates.yml` run once per release
and need GitHub's OIDC; the dispatched small and deep tiers in
`conformance.yml` have not run in the last 30 days and remain a manual,
owner-visible choice.

## Consequences

Iterating on hosted CI stops costing gate runs: a draft push costs one short
job. Intermediate `main` commits merged in a burst are no longer checked one
by one; a red `main` is bisected locally. Quiet days cost one short job
instead of a ten-minute nightly.
