# Reproducing the paper and the finite checks

[Paper, version 1.0](protective-withdrawal-v1.0.pdf) · [Contents of the repository](README.md)

## What each program checks

**[verify-recovery.py](verify-recovery.py) · §3.3 and Appendix A.3.** Both departmental rules apply, requests are at least five rounds apart and a break removes up to 10.5 units. The program works in units of 3.5. It checks the quiet step and all fifteen choices of the first holder in the four-row table for scaled capacity seven. For the lower bound, it represents sets of states by shared decision diagrams and iterates the two operators in Appendix A.3 at scaled capacity six.

| Checkpoint | Result |
| --- | ---: |
| States after five quiet iterations | 1,918,868,854 |
| States after six quiet iterations, with the same set as after five | 1,918,868,854 |
| Retained four-round continuations per forced holder | 252 |
| States after ten iterations of $\Phi$ from $S_0$ | 30,181,884 |
| States after eleven iterations | 128,948 |
| States after twelve iterations | 0 |

Appendix A.3 explains why every winning state survives each iteration. Emptiness excludes scaled capacity six. The upper bound and the integral scaling give the minimum of 24.5 for this recovery rule. The value 29 in §3.1 concerns the original recovery rule.

**[verify-pools.py](verify-pools.py) · §§3.1, A.2 and C.3.** The program constructs eligible holders from the break sets and tests all 4,096 subsets of the twelve departmental names, keeping the three outside readers available. The minimum addition for some finite capacity is four names, with 30 possibilities. The minimum at capacity 29 is six names, with three possibilities.

**[verify-figures.py](verify-figures.py) · Figures 1–3.** This reads the TikZ sources. For the two rows of Figure 2 the largest gaps for reader 1 are six and four. Across all fifteen readers and fifteen cyclic starting positions, the numbers of empty windows are ten and zero. Figure 3 allocates six slots per date and admits three, two and three new claims in the three examples.

These are finite checks. The arguments for general parameters appear in the paper.

## Running a check

The recorded runs used Python 3.12.13 on Linux with the standard library and assertions enabled. All three programs exited successfully. The programs use no network services or external datasets. Timing and memory figures printed by the scripts depend on the machine.

Run one check at a time in a resource-limited container. The commands below assume Docker with cgroup v2, the image already present locally and the repository root as the working directory. On a shared machine, reserve the machine's calculation slot first and release it only after the container has stopped. Set `check` to `figures`, `pools` or `recovery`. The recovery check is the largest.

```sh
check=figures
docker run --rm --pull=never --network=none \
  --cpus=1 --memory=1536m --memory-swap=1536m --pids-limit=16 \
  --read-only --user=65534:65534 --cap-drop=ALL \
  --security-opt=no-new-privileges --log-driver=none \
  --ulimit core=0:0 --ulimit fsize=1048576:1048576 \
  --mount "type=bind,source=$PWD/verify-$check.py,target=/check.py,readonly" \
  --mount "type=bind,source=$PWD/figures,target=/figures,readonly" \
  python:3.12-slim-bookworm timeout --signal=KILL 710s sh -ec '
    cd /sys/fs/cgroup
    test "$(cat memory.max)" = 1610612736
    test "$(cat memory.swap.max)" = 0
    test "$(cat cpu.max)" = "100000 100000"
    test "$(cat pids.max)" = 16
    exec python3 -I -B -u /check.py
  '
```

## Rebuilding the PDF

The [LaTeX source](protective-withdrawal-v1.0.tex) contains the typeset bibliography. It uses the three vector PDFs under [figures](figures/). The [Markdown source](protective-withdrawal-v1.0.md) uses PNG previews and [CSL JSON](references.json). For the typeset paper, run these commands from a clean copy of the repository with TeX Live 2026 and Latin Modern installed.

```sh
for pass in 1 2 3
do
  SOURCE_DATE_EPOCH=1797552000 pdflatex -no-shell-escape -interaction=nonstopmode \
    -halt-on-error protective-withdrawal-v1.0.tex || exit 1
done
```

Three passes reproduced the distributed PDF byte for byte with pdfTeX 1.40.29. Other TeX installations may produce different bytes. To regenerate a figure, run pdfLaTeX on its standalone TikZ source from the figures directory. The following example regenerates the first figure and its preview in a working copy.

```sh
(
  cd figures || exit 1
  SOURCE_DATE_EPOCH=1797552000 pdflatex -no-shell-escape -halt-on-error allowance-cycle.tex &&
  pdftocairo -singlefile -png -r 320 allowance-cycle.pdf allowance-cycle
)
```

## Checking the distribution

Run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` in the repository root before rebuilding. The [manifest](SHA256SUMS) covers all distributed files except itself.
