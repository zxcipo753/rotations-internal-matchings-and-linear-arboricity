# Rotations, internal matchings, and linear arboricity

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669) · December 11, 2026

Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Read the paper](paper/main.pdf) · [Zenodo DOI 10.5281/zenodo.25087270](https://doi.org/10.5281/zenodo.25087270) · [Source repository](https://github.com/zxcipo753/rotations-internal-matchings-and-linear-arboricity)

For every finite simple graph $G$ of maximum degree $d\ge1$, with $L=\log_2(d+1)$, we prove

$$
\operatorname{la}(G)\le \lfloor d/2\rfloor+\min\{12L,\,8L+48\}.
$$

The bound is uniform in the number of vertices. For $d\ge37$ we also obtain $d/2+12L-28$. The coefficient of $L$ in the asymptotic estimate is $37/(4\log_2(9/4))<7.907$. The Linear Arboricity Conjecture remains open.

The main structural theorem concerns a minimum spanning linear forest with some endpoint occurrences fixed. If $C$ is the set of reachable free ends, every matching of $G[C]$ has at most $|E(F[C])|$ edges in every representative $F$ of the rotation class. In an $r$-regular graph this leads to an endpoint selection rule with at most four filtered second-pass offers per vertex. Further results include a spanning path cover with at most $\lfloor 2n/(r+2)\rfloor$ paths, two local criteria for avoiding prescribed endpoints, and a logarithmic lower bound on selection loads in an abstract family of offers.

## Build the paper

From the repository root, run

```sh
tectonic paper/main.tex
```

Tectonic reads [the manuscript](paper/main.tex) and [the bibliography](paper/references.bib) and writes `paper/main.pdf`.

## Reproduce the finite checks

The [standalone verifier](verification/verify_general_lac.py) uses the Python standard library and runs on Python 3.8 or later. Both commands run the full suite.

```sh
python3 -W error -I -B verification/verify_general_lac.py
python3 -W error -O -B verification/verify_general_lac.py
```

| Check | Reproduced count |
| --- | ---: |
| Small regular graph inputs | 29 |
| Complete rotation classes | 1,755 |
| Forest/class representatives | 70,409 |
| Forbidden subsets scanned / satisfying a stated condition / searched for a witness | 5,288 / 817 / 881 |
| Two-release cases on the 34-vertex isolate example | 30 |
| Complete decompositions / peeling rounds | 26 / 20 |
| Rational selection updates, pair / postponed repair | 40 / 63 |
| Selected second-pass identities | 25 |
| Nonempty grouped cycle-factor colorings | 29 |

The 64 additional forbidden-set searches have $r=2$ and $a=1$. The two peeling rules each run 13 decompositions. The postponed-repair runs include one unused opportunity. The isolate example separately exercises two selections at one center, a witness edge absent at the midpoint, mixed neighboring freezes and arrival at a fixed occurrence. The program checks constant estimates by integer-power and rational comparisons and runs an additional floating-point sweep through degree 2,048. The general theorems have analytic proofs in the manuscript.

The manuscript and documentation are licensed under CC BY 4.0 and the verifier under the MIT License. [License terms](LICENSE)
