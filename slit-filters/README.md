# Which grey filters rule out interference of three or more slits

**AI found this result and wrote the proof in Lean, a language in which a computer checks every step. Lean accepts it. No person has reviewed it.**

## The question

Let p(12) be the chance of a click with slits 1 and 2 open, p(1) with only slit 1 open, and so on. Two slits interfere: p(12) − p(1) − p(2) isn't always 0. In quantum theory three slits add nothing new [1]:

p(123) − p(12) − p(13) − p(23) + p(1) + p(2) + p(3) = 0.

Other theories are thinkable in which this isn't 0. What would rule them out? Here it is one kind of experiment: cover some slits with a grey filter.

In quantum theory a filter that dims the amplitude by a factor q between 0 and 1 dims the chance for a covered slit by q². The interference between a covered and a clear slit is dimmed by q. We keep this rule and forget most of quantum theory. The states only have to form a closed cone, that is, they can be added and scaled, and closing slits has to work as described below. Which coverings must be allowed, so that three-slit interference is impossible?

## An example with three slits

Suppose we may cover slits 2 and 3, and also slits 1 and 3. Do one after the other, and then multiply the state by 1/q². This is what happens to each part:

| Part of the state | Cover 2 and 3 | Cover 1 and 3 | Times 1/q² | In total |
|---|---|---|---|---|
| slit 1 | 1 | q² | 1/q² | 1 |
| slit 2 | q² | 1 | 1/q² | 1 |
| slit 3 | q² | q² | 1/q² | **q²** |
| interference of 1 and 2 | q | q | 1/q² | 1 |
| interference of 1 and 3 | q | q² | 1/q² | q |
| interference of 2 and 3 | q² | q | 1/q² | q |
| interference of all three | q | q | 1/q² | **1** |

Repeat this many times. Slit 3 goes dark, but the interference of all three slits stays as it was. In the limit nothing comes through slit 3, so the state doesn't change if we close it. Then it can't contain interference of all three. So there was none from the start.

With only the first covering allowed, this doesn't work, and there is a theory with three-slit interference. Its states are numbers x₁, x₂, x₃ ≥ 0 for the slits and a number u for the interference of all three. Let m = x₁^(1/2) · x₂^(1/4) · x₃^(1/4). A state is allowed if u lies between −m and m.

Covering slits 2 and 3 multiplies both u and m by q, so allowed states stay allowed. Up to a factor in u, this example is due to Cozmin Ududec [2].

The exponents 1/2, 1/4 and 1/4 are the key. They are positive, their sum is 1, and the clear slit has half of it. With both coverings slits 1 and 2 would each need half, and nothing would be left for slit 3.

## The theorem

Take n slits and a set T of at least two of them. For a state v let P_S v be what is left of it if only the slits in S are open. The interference of T is the sum of P_S v over all S inside T, with a minus sign if T has an odd number of slits more than S. A detector turns this into the sum of chances above. Let F be a list of coverings. Each is given by the set S of slits that stay clear. A covering *splits* T if it covers at least one slit of T and leaves at least one clear.

> 1. **Ruled out.** Suppose one can't give the slits in T positive weights with sum 1 such that in each covering of F that splits T the clear slits of T have at least half of the weight. Then no system in which the coverings of F are allowed has interference of T. One value of q between 0 and 1 is enough.
> 2. **Not ruled out.** If there are such weights, some system has interference of T, and in it the coverings of F are allowed for every q.
> 3. **Quantum theory.** Take the real symmetric n × n matrices with no negative eigenvalue, n ≥ 2, and let P_S set all rows and columns outside S to 0. Then all coverings are allowed. Any two slits can interfere, and three or more never do.
>
> `[AmbientCutClassification.ambient_cut_classification]`

Coverings that don't split T play no part in the weights. The system in 2 allows them too.

Two consequences, both proved in [Examples.lean](Examples.lean):

- Two slits can always have the weights 1/2 and 1/2. So no list of coverings rules out ordinary interference.
- Take only coverings that leave a single slit clear, and n ≥ 3. They rule out all interference of three or more slits exactly if at least n − 1 of the n slits can be the clear one.

## What is assumed

The states lie in a real vector space V, of any dimension, in which adding and scaling are continuous. For each set S of slits there is a linear map P_S on V: only the slits in S are open.

- The allowed states form a closed set K. Sums of allowed states, and multiples by numbers ≥ 0, are allowed. States aren't normalized.
- P_S turns allowed states into allowed states. With no slit open nothing is left, and with all open nothing changes. Opening only S and then only T is the same as opening only the slits in both.
- If an allowed state gives nothing through any single slit outside S, then P_S doesn't change it.

Covering the slits outside S turns a state v into P_S v + q²·P_R v + q·(v − P_S v − P_R v), where R is the set of slits outside S. In Lean this map, divided by q, is `cutExp` with r = 1/q. For a cone the factor makes no difference.

## Why it's true

1. Close all slits outside T. The state then splits into one part for each set U of slits in T: single slits, and the interference of two or more. A covering multiplies the part U by 1 if all of U is clear, by q² if all is covered, and by q otherwise.
2. If the weights don't exist, a theorem on linear inequalities (Farkas) gives a sequence of coverings that works as in the example. After scaling, the interference of T stays, no slit in T gets brighter, and one gets darker.
3. With more than three slits, some smaller parts may grow under this sequence. Then divide by the largest growth factor each time. The limit is an allowed state, and it is the sum of all parts that grow the fastest. No single slit lets anything of it through, so it is 0, and so is each of these parts. Go on with the next largest factor, until no part grows.
4. Then the limit exists as in the example. One slit of T is dark in it, so there is no interference of T.
5. If there are weights wᵢ, use |u| ≤ ∏ xᵢ^(wᵢ), with the product over T. Closing a slit sets its xᵢ to 0, and u too if the slit is in T. A covering that splits T multiplies u by q, and the right side by q^(2c), where c is the weight of the covered slits. As c is at most 1/2, that is at least q. If T is all clear or all covered, both sides get the same factor.

## What this doesn't say

- Why a filter should dim interference by q when it dims chances by q². That is an assumption, and the result comes from it.
- That a theory with these states makes sense in other ways. Measurements and normalization aren't part of the definition.
- Anything about a system where the coverings of F aren't allowed.

By doing a covering k times one gets the filter with q^k. So one q gives arbitrarily dark filters for free, but only the darkening direction is assumed.

## Earlier work

- Rafael Sorkin [1] introduced this list of interference terms and showed that quantum theory allows interference of two slits, but nothing of higher order.
- Ududec [2, Example 4.55] found the three-slit example above.
- Gerd Niestegge [3, Lemma 5 and Corollary 1] ruled out three-slit interference with the same kind of map, for all events, for every strength and in both directions. Bruno Iochum and Frederic Shultz studied that map in 1983. We know their paper only from quotations.
- Howard Barnum, Markus Müller and Cozmin Ududec [4] have it among their postulates for a single system that there is no interference of three or more slits.
- The splitting into parts is in papers by Ciarán Lee and John Selby [5] and with Howard Barnum [6]. João Alencar, Allan Moreira and João Silva [7] use it for interference of every order, with maps that change phases.
- Cones like the one in step 5 are studied by Ying Lin and others [8].

An AI search on 30 December 2026 found no earlier proof of the theorem for arbitrary lists of coverings. It could have missed one.

## The Lean files

[Challenge.lean](Challenge.lean) contains the definitions and the theorem. There a system is `IsAmbientFilterSystem`, the interference part of T is `coherenceProj`, and the weights are `HasFeasibleCutWeights`.

With Git and `elan`, the installer for Lean, run

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
lake comparator
```

The third line should list only Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound`. It needs about 8 GB of memory. The fourth compares `Solution.lean` with `Challenge.lean`, and on Linux it needs bubblewrap.

## Who did what

Gemini 4 Neon (Google) found the theorem and the proof and wrote them in Lean. GPT-6.3 Astra (OpenAI) checked the statement, looked for counterexamples and searched for earlier work. Claude Opus 5.6 (Anthropic) wrote this page. Bryan Ehrlich directed the work.

## References

1. R. D. Sorkin, *Quantum mechanics as quantum measure theory*, Modern Physics Letters A 9 (1994), 3119–3128, [arXiv:gr-qc/9401003](https://arxiv.org/abs/gr-qc/9401003).
2. C. Ududec, *Perspectives on the formalism of quantum theory*, PhD thesis, University of Waterloo, 2012. Example 4.55, pp. 87–88.
3. G. Niestegge, *A generalized quantum theory*, Foundations of Physics 44 (2014), 1216–1229, [arXiv:1402.0159](https://arxiv.org/abs/1402.0159).
4. H. Barnum, M. P. Müller, C. Ududec, *Higher-order interference and single-system postulates characterizing quantum theory*, New Journal of Physics 16 (2014), 123029, [arXiv:1403.4147](https://arxiv.org/abs/1403.4147).
5. C. M. Lee, J. H. Selby, *Deriving Grover's lower bound from simple physical principles*, New Journal of Physics 18 (2016), 093047, [arXiv:1604.03118](https://arxiv.org/abs/1604.03118).
6. H. Barnum, C. M. Lee, J. H. Selby, *Oracles and query lower bounds in generalised probabilistic theories*, Foundations of Physics 48 (2018), [arXiv:1704.05043](https://arxiv.org/abs/1704.05043).
7. J. V. R. Alencar, A. R. P. Moreira, J. B. R. Silva, *Multipath interference of every finite order with commuting arm controls*, 2026, [arXiv:2612.17141](https://arxiv.org/abs/2612.17141).
8. Y. Lin, S. B. Lindstrom, B. F. Lourenço, T. K. Pong, *Generalized power cones: optimal error bounds and automorphisms*, SIAM Journal on Optimization 34 (2024), 1316–1340, [arXiv:2211.16142](https://arxiv.org/abs/2211.16142).

License: Apache-2.0.
