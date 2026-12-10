# Strong 18-, 19-, and 20-edge-coloring of graphs of maximum degree four and large girth

Peiwei Wu and Qian Peng · December 11, 2026. Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au). [Peiwei Wu’s ORCID](https://orcid.org/0009-0008-3096-1669) · [Qian Peng’s ORCID](https://orcid.org/0009-0009-2486-2485)

[Manuscript (PDF)](paper/strong_19_edge_coloring_high_girth_quartic.pdf) · [LaTeX source](paper/strong_19_edge_coloring_high_girth_quartic.tex) · [Version DOI 10.5281/zenodo.25065841](https://doi.org/10.5281/zenodo.25065841) · [Concept DOI 10.5281/zenodo.25053077](https://doi.org/10.5281/zenodo.25053077)

A strong edge-coloring partitions the edges into induced matchings. Throughout, conflicts on a prescribed set of edges are measured in the entire graph.

| Edges to be colored | Minimum girth | Palettes | Strong colors | Certified upper bound on $(68/25)DP$ |
| --- | ---: | :---: | ---: | ---: |
| All edges of a subquartic graph | 19 | 10 + 10 | 20 | 218,973 / 1,000,000 |
| All edges of a subquartic graph | 25 | 9 + 10 | 19 | 963,337 / 1,000,000 |
| All edges of a subquartic graph | 37 | 8 + 10 | 18 | 809,372 / 1,000,000 |
| Any prescribed spanning two-factor of a quartic graph | 47 | 5 + 5 | 10 | 501,032 / 1,000,000 |

A balanced orientation couples the two outgoing assignments at each vertex. Rooting a critical obstruction at an edge allows its two endpoint loads to be tested together. The proof handles a shared frontier by negative correlation, and uses independent edge ranks to select a root. The manuscript also proves the stronger degeneracy splits $(9,9)$, $(8,9)$ and $(7,9)$ for the whole graph at girths 21, 27 and 39, and $(4,4)$ for a prescribed factor at girth 125.

At arbitrary girth, let $D$ consist of the edges at which the depth-ten two-sided nonbacktracking tree repeats a vertex. A ten-coloring of the conflict graph on $D$ suffices for a strong twenty-coloring of the whole graph. The good-root budget is at most one millionth. In particular, triangles and squares are allowed if every cycle of length at most 21 has a unicyclic induced distance-11 neighborhood and distinct such cycles have distance at least 24.

Every selected star forest in a subquartic graph is strongly eight-colorable. Every minimum-ten conflict core $S$ with selected loads at most three has at least $|S|/5$ edges whose endpoints both have selected load at least two. At girth at least seven, an 11-vertex-critical induced core with these loads has at least $|S|/95$ sites of conflict degree at least eleven.

The sharp numbers of conflicting pairs among the twelve neighbors of a factor edge are 43, 26 and 15 at girths at least five, six and seven. For every odd girth $n\ge5$ a five-vertex-critical residual on $2n-1$ sites has clique number four. Every component of its four-color one-hole slide graph satisfies $E-V-F_2\ge(2/15)V$. The paper also gives a quartic, 4-vertex-connected, essentially 6-edge-connected example with 23 conflicts at a square edge, and evaluates full-scope counting, cluster-expansion and alternative palette bounds. The unrestricted degree-four twenty-color conjecture remains open.

## Reproduce the finite certificates

Use Python 3.8 or later with its standard library. From the repository root run

```sh
OMP_NUM_THREADS=1 python3 -I -B verification/verify.py
OMP_NUM_THREADS=1 python3 -O verification/verify.py
```

Each run prints `PASS` and writes the same deterministic JSON beside the script. The summary contains all 34 exact rational edge-root bounds, the vertex-rooted degeneracy certificates, the 6,128-matrix census, the odd-cycle slide counts and the method comparisons. The program uses explicit runtime checks in both interpreter modes. The probabilistic implications, graph reductions and all-girth and all-odd-cycle arguments are proved in the paper. [Verifier](verification/verify.py) · [Exact results](verification/verification_summary.json)

## Build and check the release

```sh
SOURCE_DATE_EPOCH=1796947200 tectonic paper/strong_19_edge_coloring_high_girth_quartic.tex
shasum -a 256 -c SHA256SUMS.txt
```

The archived PDF was built with Tectonic 0.17.0. The archive includes the manuscript, its source, the verifier, exact results, citation metadata and license. The external manifest covers the archive and each file inside it. [Release archive](https://github.com/zxcipo753/strong-19-edge-coloring-high-girth-quartic/releases/download/v3.0.0/strong-19-edge-coloring-high-girth-quartic-v3.0.0.tar.gz) · [SHA-256 manifest](https://github.com/zxcipo753/strong-19-edge-coloring-high-girth-quartic/releases/download/v3.0.0/SHA256SUMS.txt)

The manuscript, figure, documentation and numerical certificates are licensed under CC BY 4.0. The verification program is licensed under the MIT License. [License terms](LICENSE)
