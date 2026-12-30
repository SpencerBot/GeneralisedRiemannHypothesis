# Andante vAlpha · Lean verification

The three builds below are self-contained at the level of project sources. Lean, Mathlib and their dependencies are separate installations. The top-level project joins the two window modules. The arithmetic proofs keep the toolchains against which their proof objects were checked.

| Target | Lean | Pinned Mathlib | What is checked |
| --- | --- | --- | --- |
| [Window project](AndanteFenster.lean) | 4.35.0 | [56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) | 27 theorem declarations with their explicit hypotheses |
| Dirichlet | 4.35.0 | [56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) | Dirichlet critical line, ordinary RH, conditional product transfer |
| Dedekind | 4.34.1 | [d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) | Critical line for the pole-removed function over number fields |

## Start with the finite check

At the corner s = 1/4 the factor at 257 changes the error relative to a fixed approximation. [EM.corner](Hodge.lean) derives an error above 1/2 for the modified function from the original error budget and the boundary lower bound. The analytical estimates are inputs. [Fenster.md](Fenster.md) states the scope of the window comparison, including the quantifiers in H2. [Anschluss.lean](Anschluss.lean) proves six one-sided transfer results. [Fenster.log](Fenster.log) records the integrated build.

## Reproduce

From this directory run the following commands with Python 3.10 or later. The first uses only the standard library and compares archived evidence, then checks the 80 finite entry calculations. The second expands both sets of sources into a new directory. The third is a separate full build and kernel replay and needs Elan, access to the pinned dependencies and a fresh destination.

~~~sh
python3 -IB check.py
python3 -IB check.py --extract local-sources
python3 -IB check.py --extract rebuild --build
~~~

For just the joint window target use the root project.

~~~sh
lake exe cache get
lake build AndanteFenster
~~~

[Andante-vAlpha-Belege.zip](Andante-vAlpha-Belege.zip) preserves the two arithmetic source trees, including all manifests, licenses and proof entry points in Lean/Dirichlet and Lean/Zahlkoerper. [Kernel-Replay.zip](Kernel-Replay.zip) records the new checks starting from empty kernel environments. Each dependency count refers to the union of declarations for its named targets. No count is a count of pages formalized.

## Dependencies

The arithmetic branches reuse substantial prior formal work. The Dirichlet project builds on the compact Lean development by Anthropic after Levent Alpöge. The Dedekind argument uses four arithmetic inputs from openai/math. See the [notice](NOTICE), the two archived README files and the replay code for precise inclusions and exclusions. These are applications of Mathlib. No upstream Mathlib merge is claimed.
