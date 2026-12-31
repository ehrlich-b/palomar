# Measure a, then b: from size 3 up, complex matrices leave one number free, real and quaternionic ones none

**AI found this proof and wrote it in Lean, a language in which a computer checks every step. Lean accepts it. No outside expert has reviewed the Lean files.**

## The question

You know how likely a measurement is to say yes. What may the state look like after a yes?

In quantum theory with n levels, the chance of a yes is given by an **effect**, a Hermitian n × n matrix a with 0 ≤ a ≤ 1. In the state ρ it is p = tr(aρ). Let a∘b be the effect "a, then b, and yes both times". If p > 0, then after a yes to a, b says yes with chance tr((a∘b)ρ)/p. These chances for all b fix the state after the yes.

The usual formula is the *Lüders rule* a∘b = √a·b·√a. But a alone doesn't force it, because a device can also shift phases. Van de Wetering [2] wrote down seven laws, listed below, for one rule ∘ that covers all effects. The laws mention only effects, so one can also ask about matrices of real numbers, quaternions or octonions, and about two-level systems with a disc or a larger ball in place of the Bloch ball. **This entry finds every rule that obeys the laws, for these systems:**

| System | Size | Rules |
|---|---|---|
| quantum theory: complex Hermitian matrices | n ≥ 3 | a^(1/2+it)·b·a^(1/2−it), one for each real number t |
| the qubit | n = 2 | the same formula, but t may depend on the axis of a (see below) |
| real symmetric matrices | n ≥ 1 | only √a·b·√a |
| quaternionic Hermitian matrices | n ≥ 3 | only √a·b·√a |
| octonionic Hermitian matrices | n = 3 | only √a·b·√a, read as below |
| two levels, states form a disc | d = 2 | only √a·b·√a |
| two levels, states form a ball in ℝ^d (d = 3 is the qubit) | d ≥ 3 | infinitely many |

With t, a yes turns ρ into K·ρ·K†/p, where K = a^(1/2−it). On the eigenvectors of a with eigenvalue λ > 0, K is multiplication by √λ·e^(−it·ln λ). On those with λ = 0 it is 0. So compared with the Lüders rule, t only adds phases.

On a complex Hilbert space of infinite dimension the laws leave only the Lüders rule, even without continuity (S2). The companion entry [8] shows this.

## An example with three levels

Let a = diag(1, 1/4, 1), let the system start in v = (1, 1, 1)/√3, and let b be the projection onto v. For t = π/ln 4 ≈ 2.27 the extra phase of the middle level is −1.

| t | State after a yes to a, up to a factor | Chance of two yeses |
|---|---|---|
| 0 | (1, 1/2, 1) | 25/36 |
| π/ln 4 | (1, −1/2, 1) | 9/36 |

The yes to a has chance 3/4 either way.

## The seven laws

A rule takes two effects to an effect. Write a ~ b if a∘b = b∘a. The laws hold for all effects a, b and c.

- **S1.** If b + c ≤ 1, then a∘(b + c) = a∘b + a∘c.
- **S2.** For fixed b, a∘b is continuous in a, also where a has the eigenvalue 0. (Distances are measured by the largest absolute eigenvalue.)
- **S3.** 1∘a = a.
- **S4.** If a∘b = 0, then b∘a = 0.
- **S5.** If a ~ b, then a∘(b∘c) = (a∘b)∘c.
- **S6.** If a ~ b, then a ~ 1 − b. If also a ~ c and b + c ≤ 1, then a ~ b + c.
- **S7.** If a ~ b and a ~ c, then a ~ b∘c.

The numbers are those of [2]. Without S2, the other six say the same as the five laws of Gudder and Greechie [1]. The companion entry [8] numbers those differently: S2 to S5 stand for other laws there.

## The theorem

A *system* here is a finite-dimensional *Euclidean Jordan algebra*: a real space of observables with a symmetric product x•y, which for matrices is (xy + yx)/2. The exact conditions are in Challenge.lean. The effects are the elements between 0 and 1. √a·b·√a stands for 2√a•(√a•b) − a•b. For real, complex and quaternionic matrices that is the ordinary product. For octonions, where products depend on the brackets, it is the definition.

A system is *given* in a form if a linear one-to-one map onto that form keeps 1 and •. Two rules are equal if they agree on every pair of effects.

> 1. **Matrices.** For a system given in one of the four matrix forms, in the sizes of the table and with n ≥ 3 for complex matrices, the rules in the table obey the laws, and no others do. Different t give different rules. Both powers a^(1/2±it) are 0 on the kernel of a. `[matrix_classification]`
> 2. **Two levels.** For a system given in the form whose states are a ball in ℝ^d, d ≥ 2, every rule is the Lüders rule followed by a rotation, and the possible rotations are described next. `[spin_factor_classification]`
> 3. **Blocks.** For a system given as a finite product of systems (for matrices: block-diagonal matrices), a rule is one rule for each block, chosen independently. This gives every rule exactly once. The blocks can be any systems. `[block_decomposition]`

**The rotation in part 2.** An observable is a number and a vector in ℝ^d. For a qubit, (s, w) means s·1 + w·σ. In general (s, w)•(r, y) = (sr + w·y, sy + rw). The eigenvalues of a = (s, w) are λ± = s ± |w|. For w ≠ 0 and λ₋ > 0, let v = w/|w| be the axis. Apply the Lüders rule to b, which gives a new number and a new vector. Then rotate the part of that vector perpendicular to v by

exp(ln(λ₊/λ₋)·A(v)),

where the real d × d matrix A(v) generates a rotation, A(v)ᵀ = −A(v), that leaves the axis alone, A(v)v = 0. A must be continuous in v, with A(−v) = −A(v). Each such A gives exactly one rule, and each rule comes from exactly one A. If w = 0, then a∘b = s·b. If w ≠ 0 and λ₋ = 0, the Lüders rule leaves nothing perpendicular to w, so there is nothing to rotate. In Lean the formula is called `spinProduct`.

By hand one sees: for d = 2 only A = 0 is possible, and for every d ≥ 3 there are infinitely many A. For the qubit, d = 3, A amounts to a continuous function t(v) with t(−v) = t(v): each axis v has its own t. If a is diagonal along v, the rule is a^(1/2+i·t(v))·b·a^(1/2−i·t(v)).

## Why complex numbers are different

Take n ≥ 3 and a diagonal effect a with eigenvalues λ₁, …, λₙ > 0. By S1 the map b ↦ a∘b extends to a linear map on all observables. Follow it by b ↦ a^(−1/2)·b·a^(−1/2). Together they keep 1 and, both ways, the order ≤. (For the way back, use S5 with the inverse of a, scaled to be an effect.) So they also keep the product • [7]. They leave diagonal matrices alone. By S5, multiplying two diagonal effects means doing their maps one after the other. By S2 the map is continuous in a. If λⱼ = λₖ, the entry bⱼₖ stays as it is. So each bⱼₖ turns at a constant speed in ln(λⱼ/λₖ).

For different j, k, l, let b have entries only in the places jk and kj, and c only in kl and lk. Then b•c has the entry bⱼₖ·cₖₗ/2 in place jl. As • is kept, all entries turn alike: bⱼₖ is multiplied by e^(g·ln(λⱼ/λₖ)) for one number g, with real part 0 and gx = xg for every matrix entry x. Among the complex numbers that is g = it. Real numbers, quaternions and octonions have only g = 0.

For complex matrices, t could still depend on the basis. Change two basis vectors and keep a third: comparing the phases between that one and the plane of the other two forces the same t. Such moves connect all bases. Continuity covers the eigenvalue 0.

## What this doesn't say

- That every system is a finite product of systems from the table isn't proved here. It is a theorem of Jordan, von Neumann and Wigner [6].
- It says nothing about a single device. For one effect a, quantum theory allows any phase.
- Tensor products aren't covered.

## Earlier work

- Liu and Wu [3, Theorem 4.3 and Remark 1] found the rules with t for complex matrices, for every real t. Shen and Wu [4, Example 3.2] let t change with the axis of a qubit in any way, even without continuity. So S2 matters.
- Van de Wetering proved the laws other than S2 for the Lüders rule on every system [5, Theorem A.6]. A. and B. Westerbaan's public repository already proves this in Lean [10]. Among the rules that are continuous in a, only this one respects all linear symmetries of the system, that is, all linear maps onto itself that keep 1 and, both ways, the order ≤ [5, Theorem 5.11].
- PALOMAR-2026-08-22-000006, by the same author, shows that no other rules obey the laws on real symmetric matrices of every size and on complex Hermitian ones with n ≥ 3. Its repository, but not its registered statement, also shows that the complex ones do obey them. Here both directions are stated, and quaternionic and octonionic matrices, two-level systems with d ≥ 2 and finite products are added.
- Higuchi [9] classifies the rules on such systems without assuming continuity, and treats the continuous complex and qubit cases too. Two other things are assumed there: that numbers from 0 to 1 can be pulled out of a and b, and that p∘b = p·b·p for projections p. Here both follow from S1 to S7.

## Where to look, and how to check it

Read [Challenge.lean](Challenge.lean): it has the definitions and the theorems, and Lean can't check whether they say what this page says. [Models.lean](Models.lean) proves separately that each matrix and two-level system named here exists. With `elan`, the installer for Lean, run

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
lake comparator
```

The third line should list only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. It needs about 10 GB of memory. The fourth compares `Solution.lean`, which has the proofs, with `Challenge.lean`. On Linux it needs bubblewrap.

## Who did what

Claude Opus 4.8 and 5.5 and Claude Fable 5, 5.1 and 5.2 (Anthropic) developed the proof. GPT models (OpenAI) checked it. GPT-6.1, GPT-6.2 and GPT-6.3 (OpenAI) wrote the Lean proofs using a library by Claude models. Gemini 4 (Google) wrote `Challenge.lean` and ported the proofs to Lean 4.38.0-rc2. Claude Opus 5.6 drafted this page. OpenAI Codex reviewed the entry and suggested edits. Bryan Ehrlich directed the work.

## References

1. S. Gudder, R. Greechie, *Sequential products on effect algebras*, Reports on Mathematical Physics 49 (2002), 87–111.
2. J. van de Wetering, *Sequential product spaces are Jordan algebras*, Journal of Mathematical Physics 60 (2019), 062201, arXiv:1803.11139. Definition 2.
3. Liu Weihua, Wu Junde, *A uniqueness problem of the sequence product on operator effect algebra E(H)*, Journal of Physics A 42 (2009), 185206, arXiv:0812.0630.
4. Shen Jun, Wu Junde, *Sequential product on standard effect algebra E(H)*, Journal of Physics A 42 (2009), 345203, arXiv:0905.0596.
5. J. van de Wetering, *Three characterisations of the sequential product*, Journal of Mathematical Physics 59 (2018), 082202, arXiv:1803.08453.
6. P. Jordan, J. von Neumann, E. Wigner, *On an algebraic generalization of the quantum mechanical formalism*, Annals of Mathematics 35 (1934), 29–64.
7. H. van Imhoff, M. Roelands, *Order isomorphisms between cones of JB-algebras*, Studia Mathematica 254 (2020), 179–198, arXiv:1904.09278. Corollary 2.5.
8. B. Ehrlich, *Measure a, then b: five laws leave only one rule, √a·b·√a, in infinite dimension*, companion entry.
9. J. R. Higuchi, *Sequential Effect Algebras: Algebraic Structure, Measurement Composition, Rigidity and Classification*, [v0.6.1, §11](https://zenodo.org/records/25633565), Theorems 11.7 and 11.8.
10. *Theses of Abraham and Bas Westerbaan*, https://github.com/westerbaan/theses/tree/679be251fbdfc924f93977555788b3eb931c230e, `lean/Papers/SEA/JordanSEA.lean`, theorem `sea16_eja`.

References [2] to [5] and [7] were read in their arXiv versions, whose numbering is used here. [1] and [6] are cited from later papers.

License: Apache-2.0.
