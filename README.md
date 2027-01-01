# Measure a, then b: what can the rule be?

**AI found the proofs of the first three results below, and of those under "Other questions", and wrote them in Lean, a language in which a computer checks every step. The other entries were written mostly by AI. Bryan Ehrlich directed the work. Nothing here has been peer reviewed.**

Send a photon through a filter that dims some polarisations, then through another. How likely is it to pass both? Quantum theory describes the filters by operators a and b, and passing both usually by √a·b·√a, the *Lüders rule*. But the operators don't say what the filters do to the photon, so other rules are possible.

Five laws by Gudder and Greechie restrict them. One says: if no photon gets through a and then b, none gets through b and then a. The laws leave a choice for any finite number of qubits, and [none](one-rule/README.md) for a single mode of light, which has infinite dimension.

In the picture a = diag(1, 1/4), b is the projection onto (1, 1)/√2, and the photon starts in that state. The last panel is an idea from the proof: in a hotel with infinitely many rooms every guest can move up one, and room 0 is free.

![With two levels, two rules obey the laws. In infinite dimension only the usual one does.](one-rule/two-rules.svg)

*Yes means that the photon passes. The arrows show its state, dashed before the first filter, solid after it.*

| Result | Who had what before | What it doesn't say |
|---|---|---|
| [In infinite dimension, five laws leave only √a·b·√a.](one-rule/README.md) | Finite dimension allows others: Liu and Wu (2009), in Lean by Google DeepMind. Infinite, two more conditions: van de Wetering (2018). | What one device does, or which rules finite dimension allows. |
| [In any dimension, laws for tests made one after another force a Jordan algebra.](jordan-from-tests/README.md) | In finite dimension van de Wetering (2019) assumed continuity in the first test and Higuchi (2026) did without it. Any dimension, with two more laws: van de Wetering, B. Westerbaan. | Which rule for "a, then b" holds, or which Jordan algebras have one. |
| [In finite dimension, all rules that also depend continuously on a.](continuous-rules/README.md) Complex matrices from size 3 leave one number free, real and quaternionic ones none, a qubit many. | Liu and Wu (2009): the complex rules obey the laws. Higuchi (2026): without continuity, with two other assumptions. [Our August entry](https://palomar-registry.org/entry?id=PALOMAR-2026-08-22-000006&version=1): no others for real matrices, and for complex ones from size 3. | That every system is made of the kinds listed there, or anything about a single device. |
| [If products describe two copies of a system, it is made of complex matrices.](two-copies/README.md) | Van de Wetering (2019) proved the theorem. This is a Lean proof of it. | Which rule for "a, then b" holds, or anything about infinite dimension. |

## Other questions about quantum theory

| Result | Who had what before | What it doesn't say |
|---|---|---|
| [Which grey filters rule out interference of three or more slits.](slit-filters/README.md) | Ududec (2012): a system with three-slit interference. Niestegge (2014): there is none if all such filters are allowed, in both directions. | Why a filter should dim interference as it does in quantum theory. |
| [Two questions, one quantum bit: a complex one does better than a real one.](two-questions/README.md) | Tavakoli and others (2020): the best plan for the second question alone. | What entanglement allows, or plans that aren't the best for the first question. |
| [If skipping a step hardly changes the odds of any set of results, every step shares the odds out nearly by weight.](odds-and-weights/README.md) Here the parts of a result share its odds, and nothing depends on the future. With a limit on the number of results it can fail. | With no change at all: Timoner (2016), for dividing money by claims. Short (2023): squared amplitudes, if the odds depend only on the present state, absent results get 0, and groups that don't mix keep their totals. | That every result happens, or why there are odds at all. |

## Known theorems

Older entries in the public registry Palomar, mostly about *Jordan algebras*, such as the observables of quantum theory with the product (ab + ba)/2. All but "Powers" are in finite dimension.

- [The order determines the product](https://palomar-registry.org/entry?id=PALOMAR-2026-08-23-000005&version=1)
- [Spectral theorem](https://palomar-registry.org/entry?id=PALOMAR-2026-08-23-000006&version=1)
- [The product alone gives an inner product](https://palomar-registry.org/entry?id=PALOMAR-2026-08-29-000001&version=1)
- [Splitting into blocks](https://palomar-registry.org/entry?id=PALOMAR-2026-08-29-000008&version=1)
- [Powers multiply as usual](https://palomar-registry.org/entry?id=PALOMAR-2026-08-21-000009&version=1) (Albert)
- [Wigner's theorem for real spaces](https://palomar-registry.org/entry?id=PALOMAR-2026-08-21-000001&version=1)
- Hurwitz's theorem: [dimensions 1, 2, 4 and 8](https://palomar-registry.org/entry?id=PALOMAR-2026-08-29-000015&version=1), and [the four number systems](https://palomar-registry.org/entry?id=PALOMAR-2026-08-29-000018&version=1)

## Something else

[Antihydra](antihydra/README.md) is a small Turing machine. A semilinear inductive invariant can't prove that it never stops. An earlier public note by mfornet proves more.

Each folder's README explains the proof and how to check it. License: [Apache-2.0](LICENSE).
