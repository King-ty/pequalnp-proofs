# OpenGoat PR Remote Archive (open-goat/pequalnp-proofs)

Pure remote backup stored on fork `King-ty/pequalnp-proofs`.

- Upstream `main` at archive time: `4db4bf951404b36631eab8311508cfb712268273`
- Open PRs pinned and verified: **2126 / 2126** (`ok=True`)
- Archived at: `2027-01-02 03:18:08 UTC+0800` (Beijing)

## Contents
- `manifest.json`: summary and verification counts.
- `open-prs-*.json`: open PR metadata with each PR's pinned ref SHA.
- Refs `refs/archive/pr/<number>` on this fork pin each archived PR head commit.

## Restore archived PR head commits from this fork
```sh
git fetch https://github.com/King-ty/pequalnp-proofs.git '+refs/archive/pr/*:refs/remotes/archive/pr/*'
```
