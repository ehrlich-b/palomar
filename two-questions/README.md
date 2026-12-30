# Two questions, one quantum bit: a complex one does better than a real one

**AI found this result and wrote the proof in Lean, a language in which a computer checks every step. Lean accepts it. No person has reviewed it.**

## The question

Alice and Bob each get one of four labels: 00, 01, 10 or 11. Alice sends Bob one quantum bit. Bob then wants to know one of two things:

- **Same or different?** Is Alice's label the same as his?
- **One more bit.** What is her first bit, or her second, or are her two bits different? He picks one of these three.

Alice doesn't know what he will ask. The two may agree on a plan beforehand and use common coin tosses, but they share no entanglement. For fixed labels and a fixed question we average over the coin. Then we take the worst case over labels and questions. Decimals are rounded.

States of a quantum bit are points of a ball. If only real numbers are allowed in its matrices, they are points of a disc. **For "same or different" alone, the disc is as good as the ball. If Alice and Bob insist on the best plan for it and also want the extra bit, the ball does better:**

| | real quantum bit (disc) | complex quantum bit (ball) |
|---|---|---|
| Smallest error for "same or different" | 0.2287 | 0.2287 |
| Coin values needed for that | 4 | 3 |
| Then the best chance to get the extra bit right | **0.7459** | **0.7765** |
| Coin values needed for both | 9 | 7 |

The coin may be unfair, with any finite number of values. The table says how many it needs at least, and some plan gets by with that many.

## The plans

In every plan with the smallest error for "same or different", each coin value calls for one of two kinds of round. The plans described here are best at both questions. Rounds of the first kind have total chance 0.5773, those of the second kind 0.4227.

**Four labels.** Alice's four states are directions with sum 0. Bob measures along the direction for his label. If the angle between the two directions is θ, he says "same" with chance (1 + cos θ)/2.

- In the ball, use the corners of a regular tetrahedron. Equal labels always give "same", different ones with chance 1/3. For the extra bit, Bob measures along the axis from the midpoint of the two states for the answer 0 to the midpoint of the two for the answer 1. He is right with chance (1 + 1/√3)/2 ≈ 0.7887, for each of the three questions.
- In the disc, use the corners of a square, in one of three orders. Neighbours give "same" with chance 1/2, opposite corners never. Each two labels are opposite in one of the three orders, so on average that is 1/3 again. But a square can answer only two of the three questions, with chance (1 + 1/√2)/2 ≈ 0.8536. For the third Bob has to guess. On average he is right with chance 0.7357.

**Two labels.** The coin picks two of the four labels. Alice's state points to 82.2° for one, to −82.2° for the other, and to 180° for the rest. If Bob's label was picked, he measures along 48.9° or −48.9°. If not, he says "different". For the extra bit he is right with chance 0.7598 on average. All this lies in a plane, so the disc does as well as the ball.

The six pairs are equally likely, and so are the three orders of the square. Then the chance is the same for every label and question. Together the ball gives 0.5773 · 0.7887 + 0.4227 · 0.7598 ≈ 0.7765, and the disc 0.5773 · 0.7357 + 0.4227 · 0.7598 ≈ 0.7459. **The difference comes from the rounds with four labels. In a plane, each of them leaves at least one of the three questions to guessing.**

The numbers of coin values: for both questions one needs all six pairs of labels, and with them one tetrahedron or three squares. That makes 7 and 9. For "same or different" alone, two pairs that contain each label once are enough, with one tetrahedron, or with one square and one line that has two labels at each end. That makes 3 and 4.

## The theorem

Let b ≈ 0.7282 be the one number between 0 and 1 with b³ + 2b² + 9b = 8, and s = √(1 + b), t = √(3 − b). Then

- e = b/(1 + 3b) ≈ 0.2287 is the smallest error,
- α = 4e/(3 − s(1 − b/2)) ≈ 0.4227 is the total chance of the rounds with two labels,
- h = (3 − b + 2st)/12 ≈ 0.5196, so (1 + h)/2 ≈ 0.7598 is their best chance for the extra bit, averaged over labels and questions,
- R = (1 + αh + (1 − α)·(√m)/3)/2 is the best chance for the extra bit in the worst case, if the error is e, with m = 2 for the disc and m = 3 for the ball.

> Let the states be the points x of a ball of radius 1 in any dimension d ≥ 2, and the tests all those whose chance of "yes" is a + v·x, between 0 and 1 on the whole ball.
>
> 1. No plan has an error below e.
> 2. Error e needs at least 4 coin values if d = 2, and at least 3 if d ≥ 3. Some plan has exactly that many.
> 3. A plan with error e gets the extra bit right with chance at most R, where m is the smaller of d and 3.
> 4. Error e and chance R together need at least 9 coin values if d = 2, and at least 7 if d ≥ 3. Some plan has exactly that many.
>
> `[JointEqualityXor.joint_equality_xor_frontier]`

For d = 2 and d = 3 this is the real and the complex quantum bit. [MatrixBridge.lean](JointEqualityXor/MatrixBridge.lean) checks the usual formulas for that: which points give density matrices ρ, which tests give matrices with 0 ≤ E ≤ 1, and that the chance is tr(Eρ). That b exists, and that the two chances R differ by more than 0.03, is proved in [Examples.lean](Examples.lean).

## Why it's true

1. Add up the chances that Bob says "same" for the 4 equal pairs of labels, and subtract b times the sum of these chances for the 12 different pairs. In one round this gives at most 4(1 − b). A plan with error ε gives at least 4(1 − ε) − 12bε. So ε is at least e.
2. If the error is e, every round gives exactly 4(1 − b). Only the two kinds of round above do that, and their total chances are fixed.
3. In a round with four labels, let v₁, v₂ and v₃ be the averages of Alice's four directions, taken with a minus sign where the answer to question 1, 2 or 3 is 1. Bob is right with chance at most (1 + |vₖ|)/2 on average over the labels. The three vectors are perpendicular, and their squared lengths have sum 1. So the sum of their lengths is at most √3 in space and √2 in a plane. In a round with two labels the lengths are (3 − b)/4 for the question on which the two agree, and st/4 for the other two. Averaging gives R.
4. If the bound for the extra bit is reached too, all six pairs of labels must have the same chance, and the rounds with four labels must be tetrahedra, or squares in all three orders.

## What this doesn't say

- What can be reached if the error for "same or different" may be larger than e. Without that demand, a complex quantum bit gets the extra bit right with chance (1 + 1/√3)/2 ≈ 0.7887. This is known [1].
- Anything about more than four labels, or several quantum bits.
- What entanglement allows.
- How many fair coin tosses are needed. Counted are the values of one coin, which may be unfair.

## Earlier work

- Armin Tavakoli and others [1, Eq. 15 and Appendix C] treat the extra bit alone: the same three questions, the same tetrahedron and the value 0.7887. Vaisakh M and others [2] treat such questions more generally.
- Common coin tosses in tasks of this kind were studied by Andris Ambainis and others [3].
- "Same or different" with short messages is called *quantum fingerprinting*. Rolf Horn and others [4, Theorem 4] find the smallest errors for classical messages with common coin tosses, when equal labels are always recognised. For one quantum bit J. Niel de Beaudrap [5] treats the case where both send a message to a third person.
- Josep Batle and Adam Bednorz [6] compare real and complex quantum systems in other tasks.

An AI search on 30 December 2026 found no earlier proof by others of the values 0.7459 and 0.7765, of the numbers of coin values, or of the error e. It could have missed one.

## The Lean files

[Challenge.lean](Challenge.lean) contains the definitions and the theorem. There d is the dimension of the ball, `Protocol` is a plan, `EqErrorLe` bounds the error for "same or different", and `XorRecoveryGe` the chance for the extra bit.

With Git and `elan`, the installer for Lean, run

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
lake comparator
```

The third line should list only Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound`. It needs about 8 GB of memory. The fourth compares `Solution.lean` with `Challenge.lean`, and on Linux it needs bubblewrap.

## Who did what

GPT-6.3 Astra (OpenAI) found the smallest error e and proved it in Lean, in files of ours that aren't public. Gemini 4 Neon (Google) found the rest and wrote the proof in Lean. GPT-6.3 Astra checked the statement and searched for earlier work. Claude Opus 5.6 (Anthropic) wrote this page and recalculated the plans. Bryan Ehrlich directed the work.

## References

1. A. Tavakoli, M. Smania, T. Vértesi, N. Brunner, M. Bourennane, *Self-testing non-projective quantum measurements in prepare-and-measure experiments*, Science Advances 6 (2020), [arXiv:1811.12712](https://arxiv.org/abs/1811.12712).
2. Vaisakh M, R. K. Patra, M. Janpandit, S. Sen, A. Chaturvedi, M. Banik, *Mutually unbiased balanced functions & generalized random access codes*, Physical Review A 104 (2021), 012420, [arXiv:2105.03932](https://arxiv.org/abs/2105.03932).
3. A. Ambainis, D. Leung, L. Mancinska, M. Ozols, *Quantum random access codes with shared randomness*, 2008, [arXiv:0810.2937](https://arxiv.org/abs/0810.2937).
4. R. T. Horn, A. J. Scott, J. Walgate, R. Cleve, A. I. Lvovsky, B. C. Sanders, *Classical and quantum fingerprinting with shared randomness and one-sided error*, Quantum Information and Computation 5 (2005), 258, [arXiv:quant-ph/0501021](https://arxiv.org/abs/quant-ph/0501021). Theorem 4.
5. J. N. de Beaudrap, *One-qubit fingerprinting schemes*, Physical Review A 69 (2004), 022307, [arXiv:quant-ph/0309036](https://arxiv.org/abs/quant-ph/0309036).
6. J. Batle, A. Bednorz, *Optimal classical and quantum real and complex dimension witness*, Physical Review A 105 (2022), 042433, [arXiv:2202.03197](https://arxiv.org/abs/2202.03197).

License: Apache-2.0.
