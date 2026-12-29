# Measure a, then b: five laws leave only one rule, √a·b·√a, in infinite dimension

**AI found this proof and wrote it in Lean, a language in which a computer checks every step. Lean accepts it. No person has reviewed it.**

## The question

Send a photon through a filter that dims some polarisations without blocking them, then through a second filter. How likely is it to pass both?

Quantum theory describes a filter, or any other yes-or-no question, by an **effect**: a bounded operator a with 0 ≤ a ≤ I on a complex Hilbert space H (in finite dimension, a Hermitian matrix with all eigenvalues between 0 and 1). If the state is the unit vector v, the answer is yes with probability ⟨v, a v⟩. The identity I is the question that always gets a yes, and I − a is a with yes and no swapped.

"First a, then b, and yes both times" is again such a question, so it has an effect of its own, a∘b. The usual formula, the *Lüders rule*, is

> a∘b = √a · b · √a,

where √a is the positive square root of a. But a only says how likely a yes is, not what the measurement does to the system. So the formula is a choice. Gudder and Greechie [1] wrote down five laws for one rule ∘ that covers all effects. In 2005 Gudder [2] asked whether √a·b·√a is the only rule for the effects of a Hilbert space that obeys them.

In finite dimension from 2 up it isn't. Liu and Wu [3, Theorem 4.3] found that a^(1/2+i) · b · a^(1/2−i) obeys them too, and remark that t·i works as well as i, for any real number t. Google DeepMind has [a Lean proof of this](https://github.com/google-deepmind/formal-papers-2008/tree/fccc872ec03febdc118c79bbf900afb300682070/arxiv/0812.0630). **This entry shows that in infinite dimension only √a·b·√a obeys the five laws.** So the laws leave a choice for one or more qubits, if their number is finite, but none for a single mode of light, whose dimension is infinite.

**For readers from quantum information.** The effect a fixes p = tr(aρ), the chance of a yes, but not the *instrument*, that is, what a yes does to the state. The Lüders instrument has the Kraus operator K = √a. If p > 0, a yes turns ρ into K·ρ·K\* divided by p, and the effect for two yeses is K\*·b·K. The rule with t·i has K = a^(1/2−it) instead. This gives a component with eigenvalue λ > 0 the extra phase e^(−it·ln λ). The first yes is equally likely in both cases, but the components interfere differently when b follows. The laws don't assume that there is a single Kraus operator, or complete positivity. Step 1 below derives both, with X = K\*.

## The five laws

A **rule** is any map that takes two effects to an effect. It isn't assumed to be continuous or to be given by a formula. The laws are those of [3], for any effects a, b, c. "The order of a and b doesn't matter" means a∘b = b∘a.

- **S1.** If b + c ≤ I, then a∘(b + c) = a∘b + a∘c. *The chances of two answers that exclude each other add up, after a as well.*
- **S2.** I∘b = b. *Asking first what always gets a yes changes nothing.*
- **S3.** If a∘b = 0, then b∘a = 0. *If two yeses are impossible in one order, they are impossible in the other.*
- **S4.** If the order of a and b doesn't matter, then the order of a and I − b doesn't matter either, and a∘(b∘c) = (a∘b)∘c for every c. *Swapping yes and no can't make the order matter, and a and b may then be treated as one question before c.*
- **S5.** If the order of c and a doesn't matter, nor that of c and b, then the order of c and a∘b doesn't matter, nor that of c and a + b when a + b ≤ I. *What gets along with two questions gets along with what is built from them.*

## The theorem

> Let H be a complex Hilbert space.
> 1. If H is infinite-dimensional, √a·b·√a is the only rule that obeys the five laws.
> 2. If H has finite dimension 2 or more, √a·b·√a obeys them, but other rules do too.
> 3. In dimension 0 and 1 it is the only one again.

That √a·b·√a obeys the laws in every dimension was known (Gudder and Nagy [9]). Part 2 is Liu and Wu's result, proved again here in a different way and for every real t ≠ 0 `[SequentialProduct.exists_twisted_rule]`. Part 1 needs only S1, S2 and S4 `[SequentialProduct.eq_squareRootRule_of_three_laws]`. Names in brackets are Lean theorems.

None of S1, S2 and S4 can be left out of part 1. The rule a∘b = 0 breaks only S2, and a∘b = ‖a‖·b breaks only S4. The rule with I∘b = b, a∘I = a, and a∘b = 0 if neither is I breaks only S1. (This is easy to check by hand and isn't part of the Lean files.)

## A second rule for 2 × 2 matrices

Let a = diag(1, 1/4), and let b have all four entries equal to 1/2: it is the projection onto v = (1, 1)/√2. Take t = π/ln 4 ≈ 2.27. Then (1/4)^(it) = e^(−iπ) = −1, so

> √a = diag(1, 1/2) and a^(1/2+it) = diag(1, −1/2).

Let the system start in the state v.

| Rule | a∘b | State after the first yes | Chance of two yeses |
|---|---|---|---|
| √a·b·√a | [[1/2, 1/4], [1/4, 1/8]] | (1, 1/2) | 9/16 |
| a^(1/2+it)·b·a^(1/2−it) | [[1/2, −1/4], [−1/4, 1/8]] | (1, −1/2) | 1/16 |

The states are given up to a factor. Both rules give the first yes the same chance, 5/8, and both obey all five laws on 2 × 2 matrices.

![With two levels the usual rule gives two yeses the chance 9/16, another rule gives 1/16, and both obey the laws. In infinite dimension only the usual rule does.](two-rules.svg)

*The arrows show the state on the Bloch sphere, dashed before the first yes and solid after it. The rooms are explained in Step 3.*

## Why infinite dimension leaves no choice

More room might allow more rules. But it also brings more pairs a, b on which a rule can break a law.

**Step 1. The laws leave a choice of phase, and nothing else.** This holds in every dimension. S1 lets b ↦ a∘b extend to a linear map on all bounded operators. With S2 and S4 it follows that p∘b = p·b·p for every projection p, that is, if p² = p (Shen and Wu [4, Theorem 2.1] have this from all five laws). If a is invertible, the map b ↦ a^(−1/2)·(a∘b)·a^(−1/2) keeps I fixed, preserves ≤ both ways and reaches every bounded operator. By a theorem of Kadison [11] it then respects squares: the image of x² is the square of the image of x. So it either keeps the order in all products or reverses it in all. It leaves everything that commutes with a unchanged, so by S4 the map for a is the map for √a done twice, and two reversals cancel. So it is b ↦ U·b·U\* for a unitary U ([7, Lemma 5.8] has this argument for a with finitely many values). For any other a, cut off the part near 0 and let the cut shrink. What is cut off is small because a∘b ≤ a. The result: for every a there is an X with X·X\* = a and

> a∘b = X·b·X\* for all b,

and X commutes with everything that commutes with a. So X is √a times a *phase*, an operator that is unitary where a isn't 0. In the example it is diag(1, −1). `[Twist.BH.shape_three, Twist.BH.partial_phase]`

It follows that **the order of a and b doesn't matter only if ab = ba**. Let X belong to a and Y to b. If a∘b = b∘a, S4 used both ways gives XY = w·YX for a number w with |w| = 1, and the Fuglede–Putnam theorem on normal operators turns this into ab = ba. `[Twist.BH.compatible_three]`

**Step 2. In infinite dimension all phases come from one number t.** Let H be infinite-dimensional and separable. X is only determined up to a number of absolute value 1. To fix this number, see H as two copies of itself, take effects a that are I on the second copy, and choose their phases to be I there too. By S4 the phases of commuting effects then multiply. So if a is r > 0 on one part of the first copy and 1 on the rest, its phase is a number ψ(r) of absolute value 1 on that part, and ψ(rr′) = ψ(r)ψ(r′). Write an invertible a as e^x with x self-adjoint, and choose a real number s with ψ(e^(−2π)) = e^(−2πis). Divide the phase of e^x by e^(isx). What is left depends only on the unitary e^(ix). Call it F(e^(ix)). By the laws, F respects changes of basis and products of commuting unitaries.

The first copy again splits into infinitely many copies, numbered by the integers. Let V move each copy to the next, and let W be e^(ix) on every copy. Multiplying copy number n by e^(inx) is a change of basis that turns V into V·W, so it turns F(V) into F(V)·F(W). Comparing them copy by copy gives F(e^(ix)) = e^(ikx), with one integer k for all x. So the phase of a is a^(it) with t = s + k. The Lean files extend this to every effect a on H. `[Twist.BH.phase]`

**Step 3. Only t = 0 survives.** In a full hotel with infinitely many rooms, every guest can move up one room, and room 0 is free. The operator S(x₀, x₁, …) = (0, x₀, x₁, …) on square-summable sequences does this. No finite matrix can. Let H be two copies of the space of these sequences, and P the projection onto the first. From S one builds a unitary U that maps the first copy into itself, but not onto itself. So U·P·U\* < P. `[Twist.shift_data]` For t ≠ 0 let q = e^(−π/|t|), so that q^(it) = −1. Start with a₀ = P + q(I − P) and b₀ = qP + (I − P). With U, the implicit function theorem moves the pair a little, to effects a and b with a∘b = b∘a but ab ≠ ba. By Step 1 that breaks S4. So t = 0. `[Twist.pair, Twist.fails_S4]`

**Step 4. Every infinite-dimensional H.** All separable ones look alike. In a larger H the rule induces one on suitable separable subspaces, and every vector lies in one of these. `[Twist.BH.unique, Twist.BH.unique_all]`

**Why finite dimension is different.** For matrices a and b let X = a^(1/2+it) and D = bX − Xb. Then tr(D\*D) = 2·tr(b·(b∘a − a∘b)). If a∘b = b∘a, the right side is 0, so D = 0, and ab = ba. A pair as in Step 3 can't exist. `[Twist.trace_identity, Twist.finite_laws]`

## Two questions this settles

Both are in Higuchi's survey [10, version 0.6.1, p. 28]. AI made and checked the two answers. They aren't part of the Lean files.

- Research Problem 1: *Do phases that fit together on commuting effects always give a rule that obeys the laws?* (Does (5.3) follow from (2.2) and (2.3) in every JBW-algebra?) **No.** On ℓ²(ℤ) the phases a^(it) with t = π/ln 4 fit together. But as in Step 3, some effects a and b don't commute and still have a∘b = b∘a.
- Research Problem 2: *Suppose a rule on ℓ²(ℕ) obeys the laws and is √a·b·√a for every invertible a = λI + K with K of finite rank. Is it so for every invertible a, without assuming continuity in a?* **Yes.** The five laws alone force it.

## Earlier work

That √a·b·√a is the only rule has been proved from a duality between effects and states and some continuity [5], and from laws that tie all von Neumann algebras together [6]. Van de Wetering [7, Theorem 5.9] comes closest, with the five laws in every dimension and two more conditions: the rule is continuous in a, and it respects all symmetries of the operators on H, including the transpose, which rules out every t ≠ 0 from dimension 2 up.

Some papers state the rules with t for a general Hilbert space, for example Section 5 of [7] (arXiv version 1). Liu and Wu, whom they cite, prove them only in finite dimension. In infinite dimension those with t ≠ 0 break S4, by Step 3. Liu, Wu and Wu [8] read the phase as something that happens to the system between the two measurements.

An AI literature search on 29 December 2026 found no earlier proof of part 1 from the five laws alone. It didn't cover Google Scholar, MathSciNet, Chinese databases or GitHub's code search, and could have missed one.

## What this doesn't say

- It says nothing about a single device. For one effect a, quantum theory allows any phase.
- It doesn't list all rules in finite dimension. For n × n matrices with n ≥ 3, and rules that are also continuous in a, an earlier entry by the same author, PALOMAR-2026-08-22-000006, shows that the rules with t are all there are.
- Real and quaternionic Hilbert spaces, and algebras smaller than all bounded operators, aren't covered.

## Where to look, and how to check it

[Challenge.lean](Challenge.lean) contains the definitions and the theorem, `SequentialProduct.squareRootRule_only_iff`: √a·b·√a obeys the laws, and it is the only rule that does if and only if the dimension is infinite, 0 or 1. This is the file to read, because Lean checks the proofs, not whether the theorem there says what this page says. `Solution.lean` contains the proof, and [OneRule.lean](OneRule.lean) lists the files behind it in reading order.

To check it you need Git and `elan`, the installer for Lean. In this folder run

```
lake exe cache get
lake build
echo 'import Solution #print axioms SequentialProduct.squareRootRule_only_iff' | lake env lean --stdin
lake comparator
```

The third line should list only Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound`. The fourth checks that `Solution.lean` proves the very theorem that `Challenge.lean` states. It takes some minutes, and on Linux it needs bubblewrap.

## Who did what

Claude Fable 5.2 (Anthropic) and GPT-6.3 Astra (OpenAI) found the proof, under the direction of Bryan Ehrlich. GPT-6.3 Astra wrote the Lean proofs. Claude Opus 5.6 put them into their present form and wrote this page. Gemini 4 Neon (Google) suggested changes to the page and drafted the picture. Two separate runs of GPT-6.3 Astra checked the result. One stated the theorem in Lean from the words alone and derived its version from an earlier arrangement of these files. The other rebuilt the present files, ran `lake comparator --paranoid` and compared the statement with this page.

## References

1. S. Gudder, R. Greechie, *Sequential products on effect algebras*, Reports on Mathematical Physics 49 (2002), 87–111.
2. S. Gudder, *Open problems for sequential effect algebras*, International Journal of Theoretical Physics 44 (2005), 2199–2206.
3. Liu Weihua, Wu Junde, *A uniqueness problem of the sequence product on operator effect algebra E(H)*, Journal of Physics A 42 (2009), 185206, arXiv:0812.0630.
4. Shen Jun, Wu Junde, *Sequential product on standard effect algebra E(H)*, Journal of Physics A 42 (2009), 345203, arXiv:0905.0596.
5. S. Gudder, F. Latrémolière, *Characterization of the sequential product on quantum effects*, Journal of Mathematical Physics 49 (2008), 052106, arXiv:0803.3867.
6. A. Westerbaan, B. Westerbaan, *A universal property for sequential measurement*, Journal of Mathematical Physics 57 (2016), 092203, arXiv:1603.00410.
7. J. van de Wetering, *Three characterisations of the sequential product*, Journal of Mathematical Physics 59 (2018), 082202, arXiv:1803.08453.
8. Liu Weihua, Wu Zhaoqi, Wu Junde, *Remarks on the sequential products*, arXiv:1009.2593 (2010).
9. S. Gudder, G. Nagy, *Sequential quantum measurements*, Journal of Mathematical Physics 42 (2001), 5212–5222.
10. J. R. Higuchi, *Sequential Effect Algebras: Algebraic Structure, Measurement Composition, Rigidity and Classification*, version 0.6.1, 25 December 2026, https://zenodo.org/records/25633565.
11. R. V. Kadison, *A generalized Schwarz inequality and algebraic invariants for operator algebras*, Annals of Mathematics 56 (1952), 494–503.

The five laws and Gudder's question are taken from [3]. References [3] to [8] were read in their arXiv versions. [1], [2], [9] and [11] are cited from later papers.

License: Apache-2.0.
