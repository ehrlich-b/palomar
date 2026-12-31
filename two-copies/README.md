# If products describe two copies of a system, it is made of complex matrices

**This is a Lean proof of a published theorem, Theorem 3 of John van de Wetering's *Sequential product spaces are Jordan algebras* [1]. AI wrote it. In Lean a computer checks every step, and Lean accepts it. No person has reviewed it.**

Quantum theory uses complex matrices. A single system could do without them: real symmetric matrices obey the same laws for measuring one thing after another. So why complex ones?

Because of two copies. **Suppose the seven laws below hold both for one finite-dimensional system and for a pair of copies. Assume that the observables of the pair form the full real tensor product, that products of tests are tests, and that testing two products one after the other is the same as testing each copy by itself. Then the observables of the system are exactly the lists of complex Hermitian matrices of some fixed sizes.** The match is linear, takes 1 to 1 and keeps the order both ways. Lists of 1 × 1 matrices give ordinary probability.

## An example by counting

A real symmetric 2 × 2 matrix has 3 numbers, two on the diagonal and one above it. If the observables of the pair form the full real tensor product, there are 3 · 3 = 9 numbers. Two copies have four joint results that exclude each other: 00, 01, 10 and 11. By the laws each result needs one number, and each of the six pairs of results needs one more, as in a single copy. That makes 10. So two real copies can't obey the laws this way, whatever the rule for measuring is. [Examples.lean](Examples.lean) proves this.

![Products of two real copies give 9 numbers, and four joint results need 10.](count.svg)

In general, take two results in one block and count only what belongs to them, also in the 3 × 3 case. Each result takes one number. If the pair needs d more, the tensor product gives (2+d)² numbers for the four joint results, while four results and their six pairs need 4+6d.

| Matrices | d | Products give | Needed |
|---|---|---|---|
| real | 1 | 9 | 10 |
| **complex** | **2** | **16** | **16** |
| quaternionic | 4 | 36 | 28 |
| octonionic, 3 × 3 | 8 | 100 | 52 |

For each integer d ≥ 1 there is a system called a *spin factor*, with 2+d numbers, in which at most two states can be told apart with certainty. Among these only the quantum bit (d = 2) fits.

## What is assumed

The observables form a finite-dimensional ordered real vector space with a positive unit 1. Every x lies between −r·1 and r·1 for some r ≥ 0. If x ≤ y + (1/n)·1 for every positive integer n, then x ≤ y. A *test* is an observable between 0 and 1, and it says yes or no. The test 1 always says yes, and 0 never does. The test a∘b means "a, then b, and yes both times". Two tests *commute* if a∘b = b∘a. The laws are those of van de Wetering [1]:

1. a∘(b + c) = a∘b + a∘c if b + c is a test.
2. a∘b is continuous in a.
3. 1∘a = a.
4. If a∘b = 0, then b∘a = 0.
5. If a commutes with b, then a∘(b∘c) = (a∘b)∘c for every c.
6. If a commutes with b, then also with 1 − b. If a commutes with c too, then also with b + c if that is a test.
7. If a commutes with b and with c, then also with b∘c.

About two copies it is assumed that

- they obey the seven laws together,
- the observables of the pair form the full real tensor product: if the xᵢ are a basis for one copy, the products xᵢ⊗xⱼ are a basis for the pair (*local tomography*),
- a⊗b is a test if a and b are, and
- for all tests a, b, c and d, (a⊗b)∘(c⊗d) = (a∘c)⊗(b∘d).

Theorem 3 of [1] writes the last line for all observables a, b, c and d. But ∘ is defined for tests, so tests are meant here. For a, b ≥ 0 and any c, d the line then follows by scaling and because ∘ is linear in the second place.

## Why it's true

1. The seven laws make the system a *Jordan algebra* [1, Theorem 1], and two copies together as well. Each such algebra splits into simple blocks. For Hermitian matrices the Jordan product is (ab + ba)/2.
2. Take two results in one block that exclude each other and can't be split further. They bring 1 number each, and d ≥ 1 more lie between them. Together that is 2+d.
3. For a sharp test p (p∘p = p), the map x ↦ p∘x extends to a linear projection onto the part that belongs to p. By the last assumption the projection for p⊗q is the tensor product of those for p and q, so the dimensions multiply. So each joint result takes 1 · 1 = 1 number and can't be split further. The pairs 00–01, 00–10, 01–11 and 10–11 differ in one copy only, so d numbers lie between them. For 00–11 it is d as well: multiplying by an element between 00 and 01 carries what lies between 01 and 11 to what lies between 00 and 11, one to one. Likewise for 01–10.
4. So (2+d)² = 4+6d, and d = 2. In the list of all Jordan algebras of this kind, only complex matrices have d = 2 in every block with more than one result.

Van de Wetering's proof compares whole blocks. This one looks at two results at a time.

## What this doesn't say

- Which rule a∘b is. The theorem states only a∘a = a².
- That any list of complex matrices fits together with its copy. [Examples.lean](Examples.lean) shows it for a bit and for a quantum bit.
- That quantum theory with real numbers is impossible. Two real copies fit into real 4 × 4 matrices, which have 10 numbers. But the tenth, Y⊗Y with the Pauli matrix Y, isn't a sum of products of real observables, so local tomography fails.

## Earlier work

Harald Hanche-Olsen [2], Howard Barnum and Alexander Wilce [3] and Gerd Niestegge [4, Theorem 7.3] have similar results. They start with Jordan algebras, not with laws for measuring. In [4] there are two copies as well.

The list of Jordan algebras in step 4 is by Pascual Jordan, John von Neumann and Eugene Wigner (1934), and Robert R. MacGregor's Lean libraries already contain it. All laws but the second are those of Stanley Gudder and Richard Greechie (2002).

An AI search on 30 December 2026 found no earlier formal proof of the theorem. It found Lean files that compare dimensions, one of them by the same author, `LocalTomography.lean` in [sequential-products-lean](https://github.com/ehrlich-b/sequential-products-lean): from size 2 up, the dimensions multiply as two copies need for complex matrices, but not for real and quaternionic ones.

## The Lean files

[Challenge.lean](Challenge.lean) contains the definitions and the theorem, `LocalTomography.complex_of_self_composite`. There V is the space of observables, a test is an `Effect`, and the list of matrices is `Blocks`.

With Git and `elan`, the installer for Lean, run

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
lake comparator
```

The third line should list only Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound`. It needs about 10 GB of memory. The fourth compares `Solution.lean` with `Challenge.lean`, and on Linux it needs bubblewrap.

## Who did what

The theorem is John van de Wetering's. Claude Opus 5.6 (Anthropic) wrote the Lean proof of the count. The files for step 1 and for the list of Jordan algebras are older, by GPT-6.1 Terra, GPT-6.1 Sol, GPT-6.2 Sol and GPT-6.3 Astra (OpenAI) and by Claude models. GPT-6.3 Astra compared the result with the paper, wrote [Challenge.lean](Challenge.lean) and proved that squares are kept. Gemini 4 Neon (Google) moved everything to the present version of Lean and wrote [Examples.lean](Examples.lean). Claude Opus 5.6 also searched for earlier work and wrote this page. Bryan Ehrlich directed the work.

## References

1. J. van de Wetering, *Sequential product spaces are Jordan algebras*, Journal of Mathematical Physics 60 (2019), 062201, [arXiv:1803.11139](https://arxiv.org/abs/1803.11139). Definitions 1, 2 and 4, Theorem 1, and Theorem 3 on p. 19 of arXiv version 3.
2. H. Hanche-Olsen, *JB-algebras with tensor products are C\*-algebras*, in Operator Algebras and their Connections with Topology and Ergodic Theory, Springer, 1985, 223–229.
3. H. Barnum, A. Wilce, *Local tomography and the Jordan structure of quantum theory*, Foundations of Physics 44 (2014), 192–212.
4. G. Niestegge, *Local tomography and the role of the complex numbers in quantum mechanics*, Proceedings of the Royal Society A 476 (2020), 20200063, [arXiv:2001.11421](https://arxiv.org/abs/2001.11421).

[2] and [3] are cited from [1].
