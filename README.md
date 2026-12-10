# Strong 18-, 19-, and 20-edge-coloring of graphs of maximum degree four and large girth

Peiwei Wu and Qian Peng, December 11, 2026. Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au). [Peiwei Wu’s ORCID](https://orcid.org/0009-0008-3096-1669) · [Qian Peng’s ORCID](https://orcid.org/0009-0009-2486-2485)

[Manuscript (PDF)](paper/strong_19_edge_coloring_high_girth_quartic.pdf) · [LaTeX source](paper/strong_19_edge_coloring_high_girth_quartic.tex) · [Version DOI 10.5281/zenodo.25060156](https://doi.org/10.5281/zenodo.25060156) · [Concept DOI 10.5281/zenodo.25053077](https://doi.org/10.5281/zenodo.25053077)

A strong edge-coloring partitions the edges into induced matchings. In the table, degeneracies refer to the two induced subgraphs of the square of the line graph, with conflicts measured in the entire graph.

| Graph and edges to be colored | Minimum girth | Degeneracy bounds | Strong colors sufficient |
| --- | ---: | :---: | ---: |
| All edges, maximum degree at most four | 21 | 9 and 9 | 20 |
| All edges, maximum degree at most four | 27 | 8 and 9 | 19 |
| All edges, maximum degree at most four | 39 | 7 and 9 | 18 |
| Any prescribed spanning two-factor of a quartic graph | 125 | 4 and 4 | 10 |

For twenty and nineteen colors the girth thresholds drop from 903 to 21 and from 1959 to 27, improvements by factors of 43 and about 72.6. The ten-color threshold for a prescribed factor drops from 903 to 125, a factor of about 7.2. The eighteen-color conclusion at girth 39 saves two colors compared with the conjectured degree-four bound. The unrestricted Erdős–Nešetřil conjecture remains open. Mao’s twenty-color result at girth 41 assumes a proper four-edge-coloring. [Earlier thresholds](https://doi.org/10.5281/zenodo.25053078) · [Mao’s manuscript](https://github.com/congyuemao/strong-edge-colouring-research/blob/main/docs/MANUSCRIPT_zh.md)

A balanced orientation couples the two class assignments at each physical vertex. A degree identity gives pointwise bounds on a high-minimum-degree core along each rooted branch. Outward-rounded rational probabilities then certify simultaneous avoidance by the symmetric Lovász local lemma. The prescribed-factor proof uses independent coins on its edges.

The sharp maxima of the number of conflicting pairs among the twelve neighbors of a factor edge are **43, 26 and 15** at girth at least five, six and seven. The girth-five census checks 6,128 matrices. At every odd girth $n\ge5$, a set of $2n-1$ edges induces a clique-number-four, five-vertex-critical conflict graph. Its double-star load is at most four and every component of its four-color one-hole slide graph satisfies $(E-V-F_2)/V\ge 2/15$. Here $V$, $E$ and $F_2$ count states, moves and two-color cycles.

## Reproduce the certificates

From the repository root, use Python 3.8 or later with its standard library.

```sh
OMP_NUM_THREADS=1 python3 -B verification/verify.py
```

The verifier prints `PASS` and writes the deterministic JSON summary beside the script. It records rational upper probabilities by class and maximum load, the four final bounds, the local census, the projective-plane controls and selected slide components. The paper proves the statements quantified over all graphs and all odd girths. [Verifier](verification/verify.py) · [Exact results](verification/verification_summary.json)

## Build and check the release

From a checkout of this release, Tectonic 0.17.0 and the same TeX bundle reproduce the archived PDF. The second command checks the archive and its inputs.

```sh
SOURCE_DATE_EPOCH=1796947200 tectonic paper/strong_19_edge_coloring_high_girth_quartic.tex
shasum -a 256 -c SHA256SUMS.txt
```

The release archive contains the paper, source, verifier, exact results, citation metadata and license. The external checksum manifest covers the archive and each repository file it contains. [Release archive](https://github.com/zxcipo753/strong-19-edge-coloring-high-girth-quartic/releases/download/v2.0.0/strong-19-edge-coloring-high-girth-quartic-v2.0.0.tar.gz) · [SHA-256 manifest](https://github.com/zxcipo753/strong-19-edge-coloring-high-girth-quartic/releases/download/v2.0.0/SHA256SUMS.txt)

The manuscript, figure, documentation and numerical certificates are licensed under CC BY 4.0. The verification program is licensed under the MIT License. [License terms](LICENSE)
