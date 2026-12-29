/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import OneRule.AllSpaces
public import OneRule.FiniteSpace
public import OneRule.Line

/-!
# The library behind `Solution.lean`

An order in which to read it:

* `Basic`: effects, the five laws and the twisted rules `a^(1/2 + i t) · b · a^(1/2 - i t)`;
* `Sandwich`, `Textbook`: the rule `√a · b · √a` obeys the five laws in every dimension;
* `FiniteMatrix`, `FiniteSpace`: in finite dimension every twisted rule obeys them too;
* `Core`, `Pair`, `NoTwist`: in infinite dimension no twisted rule with `t ≠ 0` does;
* `OrderUnitSpace`, `Linear`, `Compress`, `Commuting`, `Auto`, `Shape`, `Compatible`: a rule that
  obeys the laws is `b ↦ X b X⋆` for each `a`, with `X` equal to `√a` up to a phase;
* `Character`, `Period`, `Blocks`, `Corner`, `Rotation`, `Fourier`, `Split`, `Phase`: in infinite
  dimension all phases come from one real number, so the rule is a twisted rule;
* `Separable`, `AllSpaces`: only the textbook rule is left;
* `Line`: dimension 0 and 1.
-/
