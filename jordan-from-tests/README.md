# Laws for yes-or-no tests made one after another force a Jordan algebra, in any dimension

**AI found this proof and wrote it in Lean, a language in which a computer checks every step. Lean accepts it. No person has reviewed it.**

## The question

Two polarising filters at right angles block all light. Slip a third one between them at a slant, and some light comes through. Put it behind them instead, and it stays dark. So when yes-or-no tests follow one another, their order matters.

Quantum theory describes such tests by operators on a Hilbert space. Keep only some laws for tests: how their chances add, how a test can be weakened, how one test follows another, and that certain limits exist. What can a system of tests that obeys these laws look like?

Such a system is called a *convex normal sequential effect algebra*. The only known examples were intervals from 0 to 1 in JB-algebras, a kind of algebra explained below. **This entry proves that there are no others, in any dimension.** In finite dimension this was known.

In 2020 A. Westerbaan, B. Westerbaan and van de Wetering raised "the question whether all convex normal SEAs come from JB-algebras in this way" [1, p. 20]. In October 2026 Higuchi stated it as Open Problem 1.1 [2]. In 2018 van de Wetering had asked whether the laws with limits of sequences force a Jordan algebra [9, last section]. They do. The proof here even gives a JB-algebra.

**For readers from quantum information.** In the language of generalised probabilistic theories, such a system is a set of effects that can be mixed, with one fixed rule for "first x, then y" that depends only on the two effects, not on the instrument. Quantum theory has such a rule, for example √x·y·√x, and so has ordinary probability. A system whose states form a square, a common toy model, has none.

## The laws

The tests, called **effects**, form a set E with three operations.

**Sum.** x ⊕ y is defined for some pairs. Think of two tests whose yeses exclude each other: x ⊕ y says yes if one of them does. Order and brackets don't matter. The effect 0 never says yes, and 1 always does. Each x has exactly one partner x′ with x ⊕ x′ = 1, which is x with yes and no swapped. Nothing but 0 can be added to 1. We write x ≤ y if x ⊕ z = y for some z.

**Scaling.** For a number r from 0 to 1, rx is x with each yes passed on only with probability r. The usual laws hold: r(sx) = (rs)x, 1x = x, rx ⊕ sx = (r + s)x if r + s ≤ 1, and r(x ⊕ y) = rx ⊕ ry.

**Product.** x∘y means "first x, then y, and yes both times". It is defined for all pairs and needn't be continuous in x. "The order of x and y doesn't matter" means x∘y = y∘x.

- **S1.** x∘(y ⊕ z) = x∘y ⊕ x∘z. *Chances that exclude each other still add up after x.*
- **S2.** 1∘x = x. *Asking first what always says yes changes nothing.*
- **S3.** If x∘y = 0, then y∘x = 0. *If two yeses are impossible in one order, they are impossible in the other.*
- **S4.** If the order of x and y doesn't matter, then the order of x and y′ doesn't matter either, and x∘(y∘z) = (x∘y)∘z for every z. *Swapping yes and no can't make the order matter, and x and y may then be treated as one test before z.*
- **S5.** If the order of z and x doesn't matter, nor that of z and y, then the order of z and x∘y doesn't matter, nor that of z and x ⊕ y if it is defined. *What gets along with two tests gets along with what is built from them.*

**Limits.** Call a nonempty family of effects *directed* if any two members lie below a third. *Normal* means that N1 to N3 hold.

- **N1.** Every directed family has a least upper bound.
- **N2.** x∘ turns the least upper bound of a directed family into that of the images.
- **N3.** If the order of x and each member doesn't matter, then the order of x and the least upper bound doesn't matter.

## What a JB-algebra is

If operators a and b are Hermitian, ab needn't be. The symmetric product a•b = (ab + ba)/2 is. It is commutative and bilinear, and instead of being associative it obeys the *Jordan identity* ((a•a)•b)•a = (a•a)•(b•a). A vector space with such a product is a *Jordan algebra*.

A **JB-algebra** is a complete normed real vector space with such a product and a unit 1, whose norm fits the squares: ‖a•b‖ ≤ ‖a‖·‖b‖, ‖a•a‖ = ‖a‖², and ‖a•a‖ ≤ ‖a•a + b•b‖. One writes a ≤ b if b − a is a square. The bounded Hermitian operators on a Hilbert space are an example. So are the bounded real functions on a set, which belong to ordinary probability, and the Hermitian 3 × 3 matrices of octonions, which fit on no Hilbert space.

## The theorem

An effect p is *sharp* if p∘p = p: after a yes, the same test says yes again. A *state* ω gives each effect a probability, so that ω(1) = 1, ω(x ⊕ y) = ω(x) + ω(y) and ω(rx) = rω(x).

> Let E be a convex normal sequential effect algebra. Then there are a JB-algebra A and a one-to-one map from E onto all a in A with 0 ≤ a ≤ 1, such that
> 1. the map keeps 0, 1, the order, sums and scaling, and x ⊕ y is defined whenever the sum in A is at most 1, and only then;
> 2. x∘x becomes the square x•x;
> 3. if p is sharp, p∘x becomes 2 p•(p•x) − p•x, which for operators is p·x·p.
>
> Moreover, for all sharp p and q,
> 4. if a state ω has ω(p) = 1, then ω(p∘x) = ω(x) for every x (*compressibility*: a sharp test that is certain to say yes changes no later chance);
> 5. q∘(p∘q) = (q∘p)∘(q∘p) (*quadraticity*: for operators both sides are q·p·q·p·q).

The order in item 1 answers Higuchi's Open Problem 1.1. Items 4 and 5 answer Open Problem 2.1. The theorem also gives a positive answer to Problem 8.1, on systems without atoms, and rules out the counterexample requested in 8.3. The proof also works without N2. `[Bridge.jordan_no_normal]`

## An example with numbers

Take 2 × 2 matrices, p = diag(1, 0), and q with all four entries 1/2. Both are sharp. The usual formula p∘x = p·x·p gives

> p∘q = diag(1/2, 0) and p′∘q = diag(0, 1/2), and by hand p•q = [[1/2, 1/4], [1/4, 0]].

So the symmetric product can be read off from tests alone:

> p•q = ½ (q + p∘q − p′∘q).

But p•q = q•p must hold. That amounts to

> p∘q ⊕ p′∘q′ = q∘p ⊕ q′∘p′.  (★)

The left side is the test "p and q give the same answer, with p first". So **the chance that two sharp tests agree doesn't depend on which comes first.** In the example this chance is 1/2 in every state. (`SequentialJordan/Example.lean` checks that this product obeys all the laws.)

## How the proof goes

The work is to get (★) from the laws. Names in brackets are files and subfolders of `SequentialJordan`.

**Step 1. A space.** E is the interval from 0 to 1 in an ordered real vector space V (a theorem of Gudder and Pulmannová [5], proved again here). If 0 = 1, there are no states and A is 0. Otherwise the size ‖x‖ is the greatest probability a state gives x. For each x the map y ↦ x∘y extends to a linear map on V. By the limits, every effect has "binary digits", x = ½p₁ + ¼p₂ + ⅛p₃ + …, with sharp pₙ. `[Space, Product/Setting, Jordan/Product]`

**Step 2. The best chance of two yeses is the same in both orders:** ‖p∘q‖ = ‖q∘p‖ for sharp p and q. For matrices this is clear, because p·q·p and q·p·q have the same eigenvalues apart from 0. From the laws it is by far the longest part. If it failed, there would be nonzero sharp effects e and f and numbers l < t with t·e ≤ e∘f and f∘e ≤ l·f. Work below the smallest sharp effect above both, and fix the answers of all sharp tests whose order never matters. For some such choice there is an ε > 0 such that in every three-outcome measurement at least one outcome has probability at most 1 − ε in every state, just as for a qubit. Then one state gives probability 1/2 to e, f and every other test for which each answer can be certain in a state of its own. By symmetry, the chance of a yes on f given a yes on e equals the chance of a yes on e given a yes on f. That contradicts l < t. `[Product/StrictWitness, Geometry/Balance, Geometry/PointGap, Geometry/Glue]`

**Step 3. From the best chance to every chance.** For sharp p and s ≥ 1 there is a linear map on V that takes p to s·p, fixes p′ and keeps the order in both directions. With such maps and Step 2 one shows that the two sides of (★) differ by at most 2⁻ⁿ for every n, so they are equal. `[Product/Setting]`

**Step 4. The algebra.** Define p•x = ½(x + p∘x − p′∘x). By (★) it is symmetric for sharp effects. Extend it through the binary digits to all effects, and linearly to V. Approximating effects by finite weighted sums of orthogonal sharp effects gives the Jordan identity, ‖a•a‖ = ‖a‖² and x•x = x∘x, and the bound on ‖a•b‖ then follows. `[Jordan]`

**Step 5. The two laws.** Let p be sharp and ω(p) = 1. For an effect x and 0 < t ≤ 1, the square of p′ − t·x is positive. Multiplied out and tested in the state ω, this gives ω(x) ≤ ω(p∘x) + t. As t can be as small as we like, ω(x) ≤ ω(p∘x). The same holds for x′. But ω(x) and ω(x′) add up to 1, and so do ω(p∘x) and ω(p∘x′), so ω(p∘x) = ω(x). Quadraticity is a case of the "fundamental formula" that holds in every Jordan algebra. `[Compression, Quadratic]`

## Earlier work

- *In finite dimension* van de Wetering [3] proved the order representation for laws that also ask for continuity in the first test, and Higuchi [2, Theorem 3.8] without that.
- *In any dimension* it was known with compressibility and quadraticity as two more laws (B. Westerbaan and van de Wetering [4, Theorem 75], after van de Wetering [3, Theorem 4]).
- It was also known if the associated real space is a Hilbert space for an inner product making every left action symmetric (van de Wetering [9, Definition 4.23 and Theorem 4.26]), and for a kind of system built from smallest sharp effects, with a norm-continuous product (van de Wetering [10, Theorem 5.2.35]).
- Others have assumed (★): Niestegge [11] as an axiom for probabilities, Jenčová and Pulmannová [8, Theorem 4.2] as a test for being a JB-algebra. Roelands and Tiersma [12] characterise JB-algebras among ordered spaces without tests.
- *The other way round*, the effects of every JB-algebra have a product that obeys S1 to S5 (van de Wetering [13]). A. and B. Westerbaan's public repository proves this in Lean, and for JBW-algebras also with limits [14]. The theorem with compressibility and quadraticity as extra laws is stated there without proof.

An AI literature search on 29 December 2026, continued on 31 December with GitHub's code search, found no earlier proof of the general case. It did not cover Google Scholar, MathSciNet or Chinese databases, and could have missed one.

## What this doesn't say

- It doesn't say which JB-algebras have such a product.
- It doesn't say that x∘y is the usual √x·y·√x. On complex 2 × 2 matrices x^(1/2+i)·y·x^(1/2−i) obeys S1 to S5 as well (Liu and Wu [6]). Another entry by the same author, *Measure a, then b: five laws leave only one rule, √a·b·√a, in infinite dimension*, shows that on the effects of an infinite-dimensional complex Hilbert space the usual formula is the only one.
- The laws are taken to hold exactly. No laboratory can test N1, which speaks of infinitely many effects. But some rule about limits is needed: without one there is a counterexample (van de Wetering [10, Example 2.2.8]). Whether completeness in the norm would do is open here.

## Where to look, and how to check it

[Challenge.lean](Challenge.lean) contains the definitions and the first three statements below. It is the file to read, because Lean checks the proofs, not whether the statements say what this page says.

| In words | Lean |
|---|---|
| E has the order of the interval from 0 to 1 in a JB-algebra | `NormalSEA.order_representation` |
| Items 1, 2 and 3 | `NormalSEA.representation` |
| Items 4 and 5 | `NormalSEA.compressible_and_quadratic` |
| The JB interval representation with limits of sequences [9, Definitions 2.1 to 2.4] | `Bridge.jordan` |

The fourth is in `SequentialJordan/Jordan/OfEffectAlgebra.lean`, and the others are derived from it. To check them you need Git and `elan`, the installer for Lean. In this folder run

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

The second line takes about ten minutes. The third should list only Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound`. On Linux with bubblewrap, `lake comparator` also compares `Solution.lean` with `Challenge.lean`.

## Who did what

GPT-6.3 Astra (OpenAI) and Claude Fable 5.2 (Anthropic) found the proof, under the direction of Bryan Ehrlich. GPT-6.3 Astra wrote the Lean for Steps 1, 3 and 5 and most of Step 2. Claude Fable 5.2 wrote the end of both parts of Step 2, and Step 4. Claude Opus 5.6 put the files into their present form and wrote this page. Gemini 4 Neon (Google) suggested changes to it, and a separate run of GPT-6.3 Astra compared the statements with Higuchi's text and corrected the page. The file `EffectAlgebra.lean` and parts of `JordanAlgebra.lean` come from the public library Tau Ceti. `OrderUnitSpace.lean` comes from an earlier entry by the same author, PALOMAR-2026-08-22-000006.

## References

1. A. Westerbaan, B. Westerbaan, J. van de Wetering, *The three types of normal sequential effect algebras*, Quantum 4 (2020), 378, arXiv:2004.12749.
2. J. R. Higuchi, *Partial representation results and open problems for convex normal sequential effect algebras*, 13 October 2026, doi:10.5281/zenodo.23338557. Definitions 2.1 and 2.2, Open Problems 1.1 and 2.1.
3. J. van de Wetering, *Sequential product spaces are Jordan algebras*, Journal of Mathematical Physics 60 (2019), 062201, arXiv:1803.11139.
4. B. Westerbaan, J. van de Wetering, *A computer scientist's reconstruction of quantum theory*, Journal of Physics A 55 (2022), 384002, arXiv:2109.10707.
5. S. Gudder, S. Pulmannová, *Representation theorem for convex effect algebras*, Commentationes Mathematicae Universitatis Carolinae 39 (1998), 645–659.
6. Liu Weihua, Wu Junde, *A uniqueness problem of the sequence product on operator effect algebra E(H)*, Journal of Physics A 42 (2009), 185206, arXiv:0812.0630.
7. S. Gudder, R. Greechie, *Sequential products on effect algebras*, Reports on Mathematical Physics 49 (2002), 87–111. This is where sequential effect algebras come from.
8. A. Jenčová, S. Pulmannová, *Spectral order unit spaces and JB-algebras*, Journal of Mathematical Analysis and Applications 520 (2023), 126911, arXiv:2208.08740.
9. J. van de Wetering, *Three characterisations of the sequential product*, Journal of Mathematical Physics 59 (2018), 082202, arXiv:1803.08453.
10. J. van de Wetering, *Quantum Theory from Principles, Quantum Software from Diagrams*, thesis, Radboud University, 2021, arXiv:2101.03608.
11. G. Niestegge, *Why do the quantum observables form a Jordan operator algebra?*, International Journal of Theoretical Physics 43 (2004), 35–46, arXiv:1001.3797.
12. M. Roelands, S. Tiersma, *An order-theoretic characterization of JB-algebras*, arXiv:2507.09526.
13. J. van de Wetering, *Commutativity in Jordan operator algebras*, arXiv:1912.01903.
14. *Theses of Abraham and Bas Westerbaan*, https://github.com/westerbaan/theses/tree/679be251fbdfc924f93977555788b3eb931c230e, folder `lean/Papers`: `sea16_jb_unconditional_all` and `sea16_jbw_unconditional` in `SEA`, `WeteringSequentialJB` in `REC`.

The laws are those of [2, Definition 2.1], and S1 to S5 among them come from Gudder and Greechie [7]. [5] and [7] are cited from later papers.

License: Apache-2.0.
