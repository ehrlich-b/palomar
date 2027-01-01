# How far can odds stray from the weights if skipping a step hardly changes them?

**AI found these proofs and wrote them in Lean, a language in which a computer checks every step. Lean accepts them. No person has reviewed them.**

Suppose every result of an experiment happens, each to a later version of the person who did it. What odds of seeing each result, from 0 to 1, should the person write down beforehand?

Each result has a weight (in quantum theory, its squared amplitude), and results split step by step into finer ones, which share it. Every step lasts some time. The odds add up to 1, the parts of a result share its odds, and nothing depends on the future. The demand is that skipping a step changes the odds of any set of results in the next step by at most ε. It may have been tested only for steps of one duration, τ.

![The same results with every step and with one step skipped. The odds of the same set, 0.51 and 0.50, may differ by at most ε.](skip.svg)

**Then every step shares out the odds by weight, to within ε.** This holds for any set of results. As long as ε ≤ 1, no smaller number would do.

**With a limit on the number of results, this can fail.** Even if skipping changes nothing at all for steps of every duration but one, a result of weight 0.98 can get the odds 0.

## A small example

In a step that lasts τ, one result splits into *left* and *right*, each of weight 1/2, and a rule gives them the odds 0.56 and 0.44. In the next step nothing splits, but the two names are exchanged. Each half keeps its odds, so the one now called left has 0.44.

Skip the step that lasts τ. Then one result splits into left and right, exactly as before, and left has 0.56. Skipping has changed the odds of left by 0.12, so ε is at least 0.12. [Swap.lean](Swap.lean) proves this.

## Why I wanted to know

*This is the reason for the question. Nothing in this section is proved.*

Quantum theory offers a weight for each result: a squared length. These weights add up when a state splits into parts at right angles. But that alone doesn't tell anybody which odds to write down.

I wanted to know how far the odds can stray from the weights if it hardly matters whether a short step is skipped.

## The rules

A *step* is a finite list of results with different names, and it lasts for some time. Each result has a weight greater than 0, and the weights add up to 1. Each result comes from one result of the step before, and the weights of all that come from the same one add up to its weight. A result may also pass on unsplit, under the same name or another. A *history* is an endless sequence of steps.

One rule gives odds to every result in every history. It meets three conditions.

1. *The odds add up*: to 1 in each step, and to the odds of a result for all that come from it.
2. *Nothing depends on the future.* The odds depend only on the steps so far, their links, and how long the earlier ones lasted.
3. *Skipping changes little.* Fix a duration τ > 0 and a number ε ≥ 0. If a step after the start lasts exactly τ, remove it and link the next step to the one before. This changes the odds of any set of results there by at most ε.

## The theorems

Let a result have the weight M and the odds w. *Sharing by weight* gives a part of weight x the odds w·x/M.

**Any number of results, one duration tested.**

- In one step, the odds of any set of results differ by at most ε from sharing by weight. After n steps, they differ by at most n·ε from sharing the odds at the start. If the start is a single result, that means: the odds are the weights, to within n·ε.
- For n ≥ 1, ε > 0 and n·ε ≤ 1, neither can be improved: for any δ > 0 some rule passes the test for all durations and is off by at least n·ε − δ after n steps.

**At most D results in each step, D ≥ 3, and ε = 0.** The three conditions are asked only for such histories.

- If a step has at most D − 2 results, the next one shares out the odds exactly by weight. Testing one duration is enough.
- If it has D − 1, one result can split into two. Equal parts get equal odds. For unequal parts there is a history in which any shares are possible, if only one duration is tested.
- If every duration is tested, the odds are the weights in every history that starts with a single result.
- If every duration but one is tested, a result of any weight below 1 can get the odds 0.

## Why it's true

Let one result split into parts of weights 0.7 and 0.3, in a step that lasts τ. In the next step put ten pieces of weight 0.1, seven from the first part. Do this in ten ways, so that each piece comes from the first part in seven of them. That part has the same odds in all ten, by condition 2. Skip the step, and the ten ways are one, with one list of odds. So the odds of the first part are within ε of the sum for its seven pieces. On average this sum is 7/10 of the total. Other weights may need finer pieces, and a limit D may leave no room for them.

The bound can't be improved when 0 < n·ε ≤ 1: a result can lose a tiny piece n times, and a rule may give each piece the odds ε. Skip the step between two losses, and the two pieces get ε together, not 2ε.

## What this doesn't show

- That every result happens, or that anybody is there to see it.
- That a real device allows every split, or that a step leaves no trace.
- Why there are odds at all, or why anybody should accept the three conditions.

## Earlier work

The question belongs to the study of probability in many-worlds quantum theory [8]. The theory of dividing money by claims asks a similar one [1, 2, 4].

- *ε = 0:* Pere Timoner Lledó [1] and Josep M. Izquierdo and Pere Timoner [2] prove the like for dividing money by claims. Bas C. van Fraassen [3] gets sharing by weight from a symmetry.
- *At most D − 2 results:* this follows, with some work, from a theorem of Biung-Ghi Ju, Eiichi Miyagawa and Toyotaka Sakai [4]. Benedetto, Koprowski and Nolan [5] find a similar difference between two and three.
- *The bound ε* also follows from averaging arguments of Jouini, Schachermayer and Touzi [6] and of Walter Schachermayer and Maxime Sylvestre [7].
- *Quantum theory:* Anthony J. Short [8] gets squared amplitudes as probabilities, if they depend only on the present state, absent results get 0, and groups of results that don't mix keep their totals.
- An AI search on 29 December 2026 (general web, arXiv, RePEc) found no earlier proof that the bounds can't be improved, or that one untested duration matters so much. It could have missed one.

## The Lean files

[Challenge.lean](Challenge.lean) contains the definitions and both statements. It calls the list of a step a `Page`, its results `lines`, a duration a `wait` and the odds a forecast.

| In words | Lean |
|---|---|
| Any number of results | `ForecastBound.sharp_forecast_bound` |
| At most D results | `ForecastBound.capped_forecast_bound` |

With Git and `elan`, the installer for Lean, run

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
lake comparator
```

The third line should list only Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound`. The fourth compares `Solution.lean` with `Challenge.lean`, and on Linux it needs bubblewrap.

## Who did what

Claude Opus 5.6 (Anthropic) found the bounds for single results and showed that they can't be improved. An earlier sketch and one earlier Lean file are by Claude Opus 5.5. GPT-6.3 Astra (OpenAI) found the proofs for sets of results and for a limit D, and completed the Lean files. It took over an earlier version of the first theorem by Claude Opus 5.6, which also wrote this page, after drafts by Gemini 4 Neon (Google) and GPT-6.3 Astra. Bryan Ehrlich directed the work.

## References

1. Pere Timoner Lledó, *Rationing problems: Extensions and Multi-issue analysis*, thesis, 2016. [Theorem 4.3](https://diposit.ub.edu/server/api/core/bitstreams/fe6fd88b-8189-472d-80ec-f2acadbb3827/content#page=120).
2. Josep M. Izquierdo, Pere Timoner, *Decentralized rationing problems and the proportional rule*, manuscript, 2018. [Theorem 2](https://diposit.ub.edu/server/api/core/bitstreams/379ddadd-82f0-4369-b53c-cb6735c068bd/content#page=6). Published in Economics Letters 175 (2019), 88–91.
3. Bas C. van Fraassen, *Laws and Symmetry*, 1989. [Chapter 13, Section 4](https://joelvelasco.net/teaching/120/vanfraassen__Laws_and_Symmetry.pdf#page=351).
4. Biung-Ghi Ju, Eiichi Miyagawa, Toyotaka Sakai, *Non-Manipulable Division Rules in Claim Problems and Generalizations*, manuscript, 2005. [Corollary 11](https://kuwpaper.ku.edu/2003Papers/200307Ju-Miyagawa-Sakai.pdf#page=23).
5. John J. Benedetto, Paul J. Koprowski, John S. Nolan, *A generalization of Gleason's frame function for quantum measurement*, arXiv:2001.06738. Example 5.7 and Lemma 5.8.
6. E. Jouini, W. Schachermayer, N. Touzi, *Law Invariant Risk Measures have the Fatou Property*. [Proof of Lemma 4.2, steps 1 and 2](https://www.mat.univie.ac.at/~schachermayer/pubs/preprnts/prpr0123.pdf#page=12).
7. Walter Schachermayer, Maxime Sylvestre, *Adapted law invariant risk measures have the Fatou property*, arXiv:2612.37834. Proposition 4.1.
8. Anthony J. Short, *Probability in many-worlds theories*, arXiv:2106.16145. Section 3 and Theorem 2.
