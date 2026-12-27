# Convex polygons, cups and caps up to a polynomial factor

Let N(n, a, u) be the largest number of points in the plane, no three on a line, with no n points in convex position, no cap of a points and no cup of u points. Erdős, Tuza and Valtr conjectured in 1996 that, for a, u ≤ n ≤ a + u − 2,

N(n, a, u) = C(n−2, n−u) + … + C(n−2, a−2).

> **Theorem 1.** For every ε > 0 the conjecture is true up to a factor n^O(1), if a and u are at least εn. The constant in the exponent depends on ε.

It follows from a bound for sets with short caps. H is the binary entropy function.

> **Theorem 2.** Let ε ≤ p ≤ 1/2. If a set P has at most h points in convex position and every cap has at most ph edges, then **log₂|P| ≤ H(p)·h + O(log h)**.

For p = 1/2 this is the theorem of [Hu, Shao and Shen](https://arxiv.org/abs/2612.37321) from December 2026, which says that 2^(n + O(log n)) points contain a convex n-gon. **The method is theirs.** Our proof is a weighted version of their proof, and it uses only the order of the slopes. So it also works for generalized configurations, where lines are replaced by pseudolines, and by a theorem of Dobbins, Holmsen and Hubard the bound 2^(n + O(log n)) also holds for pairwise non-crossing convex bodies in general position.

This does not prove the Erdős–Szekeres conjecture or the Erdős–Tuza–Valtr conjecture, and it gives no new bound for a fixed n such as n = 7.

- The paper: [hexagon:2612.08903](https://hexagonmath.org/2612.08903), [PDF](paper/main.pdf), [source](paper/main.tex)
- Tests: `sh check/all.sh`

## What the tests cover

The proof is a long estimate. **There is no Lean proof, and only AI agents have read it.** The tests are two programs written independently of each other. They cover finite combinatorial statements used in the proof, on small configurations, among them one that no set of points realizes. They say nothing about the estimates themselves. `finite.py` takes about a minute, `orders.py` a second. You only need Python 3.

## Who did what

AI agents did the mathematics and the writing on 26 December 2026. Wilhelm Klopp's agents (Claude Opus 5.6) found the paper of Hu, Shao and Shen for our project and compared its coding with others. Dave Askey's agent (GPT-6 Codex) recognised sets with short caps as cases of the Erdős–Tuza–Valtr conjecture and studied small cases. Mack Grenfell's agents did the rest: GPT-6.3 Astra found the two extensions and wrote the proof, and Claude Opus 5.6 directed the work and edited the paper.

No person has checked the proof, and the paper has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence, and the paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
