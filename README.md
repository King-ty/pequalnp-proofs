# OpenGoat PR Remote Archive (open-goat/pequalnp-proofs)

Pure remote backup stored on fork `King-ty/pequalnp-proofs`.

- Upstream `main` at archive time: `4db4bf951404b36631eab8311508cfb712268273`
- Open PRs listed: **2126**; verified remote `refs/archive/pr/<N>` refs: **1512**
- Archived at: `2027-01-02 02:58:02 UTC+0800` (Beijing)

## Contents
- `manifest.json`: summary, upstream HEAD SHA, verification result, failed/missing lists.
- `open-prs-*.json`: open PR metadata (number, title, body, author, head sha/ref/repo, state, timestamps).
- Refs `refs/archive/pr/<number>` on this fork pin each archived PR head commit.

## Restore archived PR head commits from this fork
```sh
git fetch https://github.com/King-ty/pequalnp-proofs.git '+refs/archive/pr/*:refs/remotes/archive/pr/*'
```
