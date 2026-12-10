# Strong 19- and 20-edge-coloring of graphs of maximum degree four and large girth

Peiwei Wu ([ORCID](https://orcid.org/0009-0008-3096-1669)) and Qian Peng ([ORCID](https://orcid.org/0009-0009-2486-2485)). Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).

[Read the preprint](paper/strong_19_edge_coloring_high_girth_quartic.pdf) · [LaTeX source](paper/strong_19_edge_coloring_high_girth_quartic.tex) · [Exact verification results](verification/verification_summary.json) · [Zenodo DOI: 10.5281/zenodo.25053078](https://doi.org/10.5281/zenodo.25053078)

| Conclusion | Independent-transversal cuts | Local-lemma cuts |
| --- | ---: | ---: |
| Ten colors on every spanning two-factor of a quartic graph, hence twenty on a graph of maximum degree at most four | girth ≥ 903 | girth ≥ 2450 |
| Nineteen colors on a graph of maximum degree at most four | girth ≥ 1959 | girth ≥ 6121 |

An induced matching cuts the cycles of a two-factor into short paths. Random phases split the remaining edges into three classes with 2-degenerate conflict graphs. Choosing one induced matching of cuts across two factors gives the nineteen-color bound. The paper also derives a necessary four-color residual condition for a counterexample at girth six. Explicit nine- and thirteen-edge sets in the Levi graph of the projective plane of order three illustrate its limits. The general degree-four conjecture remains open.

## Reproduce the calculations

From the repository root, run the verifier with Python 3.8 or later. It uses only the standard library.

```sh
OMP_NUM_THREADS=1 python3 verification/verify.py
```

A successful run prints `PASS` and regenerates [the deterministic JSON summary](verification/verification_summary.json). The verifier checks the rational branching recurrence, cut and dependency bounds, the five-cycle blow-up and projective-plane controls, and the slide-surplus arithmetic. For both incidence-graph witnesses it gives the physical edge pairs, clique number, double-star load and labeled coloring counts after every vertex deletion. It also checks edge-critical spanning subgraphs and enumerates the nine-edge witness's 648-state slide component. The uniform existence and degeneracy arguments are proved in the paper.

## Build the paper

The TikZ figure and bibliography are embedded in the source. With a standard [Tectonic](https://tectonic-typesetting.github.io/) installation, run

```sh
tectonic paper/strong_19_edge_coloring_high_girth_quartic.tex
```

The PDF is written next to the source. A first build needs access to the Tectonic resource bundle. To reproduce the archived PDF byte for byte with the same bundle, use Tectonic 0.17.0 and set `SOURCE_DATE_EPOCH=1796860800` before building.

## License

The manuscript, figure, documentation and numerical certificates are licensed under CC BY 4.0. The verification program is licensed under the MIT License. [License terms](LICENSE)
