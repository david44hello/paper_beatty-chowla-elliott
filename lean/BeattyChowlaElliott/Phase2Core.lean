/-
Copyright 2026 Dave Goel.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
    http://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-/
module

public import BeattyChowlaElliott.Core
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Phase 2 Core Definitions and `hper_prod`-Free Interface for `BeattyChowlaElliott`

Additive definitions for Targets 11 and 12 (leaving `BeattyChowlaElliott/Core.lean` and
Targets 1–10 byte-identical):

- `QLinearIndepOne`: rational linear independence of `{1, α_1, ..., α_k}` over `ℚ`
  (integer-combination form `c₀ + ∑_j c_j α_j = 0 → c₀ = 0 ∧ ∀ j, c_j = 0`);
- `FrantzikinakisIndepInput`: pretentious-branch Frantzikinakis input replacing the
  assumed joint periodic-approximant equidistribution `hper_prod` (Eq. 5.20) with
  `QLinearIndepOne α` (Target 11 derives Eq. (5.20) from this independence hypothesis);
- `iteratedShiftProd`: `r`-fold multiplicative shift correlation arising from `r`
  iterations of van der Corput differencing (Eq. 7.27, proved in Target 12).
-/

@[expose] public section

namespace BeattyChowlaElliott

open scoped BigOperators

/-- Rational linear independence of `{1, α_0, ..., α_{k-1}}` over `ℚ` (integer-combination form):
if `c₀ + ∑_j c_j α_j = 0` with `c₀, c_j ∈ ℤ`, then `c₀ = 0` and every `c_j = 0`. -/
public def QLinearIndepOne {k : ℕ} (α : Fin k → ℝ) : Prop :=
  ∀ (c₀ : ℤ) (c : Fin k → ℤ),
    (c₀ : ℝ) + ∑ j : Fin k, (c j : ℝ) * α j = 0 → c₀ = 0 ∧ ∀ j : Fin k, c j = 0

/-- Pretentious-branch Frantzikinakis input with `hper_prod` REMOVED and replaced by
`QLinearIndepOne α` (`1, α_1, ..., α_k` linearly independent over `ℚ`).
Target 11 unconditionally derives Eq. (5.20) from this independence hypothesis via
multidimensional Weyl equidistribution on `UnitAddTorus (Fin k)` and Portmanteau weak
convergence, and deduces individual ordinary means, ordinary product factorization, and
logarithmic product factorization for Theorem 1.1(1) (pretentious branch). -/
public structure FrantzikinakisIndepInput where
  /-- Number of Beatty sites `k ≥ 1`. -/
  k : ℕ
  hk : 1 ≤ k
  /-- Fixed positive real slopes `α_j > 0` with `{1, α_1, ..., α_k}` `ℚ`-linearly independent. -/
  α : Fin k → ℝ
  hα : ∀ j, 0 < α j
  hindep : QLinearIndepOne α
  /-- Arbitrary real offsets `β_j`. -/
  β : Fin k → ℝ
  /-- Fixed real multiplicative functions `f_j : ℕ → [-1, 1]`. -/
  f : Fin k → ℕ → ℝ
  hf_bound : ∀ j n, |f j n| ≤ 1
  hf_mult : ∀ j, IsMultFn (fun n => (f j n : ℂ))
  /-- Associated real completely multiplicative periodic characters `χ_j` of conductors `q_j ≥ 1`. -/
  χ : Fin k → ℕ → ℝ
  q : Fin k → ℕ
  hq : ∀ j, 1 ≤ q j
  hχ_bound : ∀ j n, |χ j n| ≤ 1
  hχ_mult : ∀ j, IsCompMultFn (fun n => (χ j n : ℂ))
  hχ_per : ∀ j n, χ j (n + q j) = χ j n
  hχ_val : ∀ j p, Nat.Prime p → q j < p → χ j p = 1 ∨ χ j p = -1
  /-- Pretentious convergence `∑_p (1 - f_j(p) χ_j(p)) / p < ∞` (Eq. 5.13). -/
  hpret : ∀ j, Summable (fun p : Nat.Primes => (1 - f j p.val * χ j p.val) / (p.val : ℝ))

/-- `r`-fold multiplicative shift correlation arising from `r` steps of van der Corput
differencing (Eq. 7.27):
- `r = 0`: `a(m)`;
- `r + 1`: `r`-fold shift product of `k ↦ a(k) * star (a (k + l_r))`. -/
public def iteratedShiftProd (a : ℤ → ℂ) : (r : ℕ) → (Fin r → ℕ) → ℤ → ℂ
  | 0, _, m => a m
  | r + 1, l, m =>
      iteratedShiftProd (fun k => a k * star (a (k + (l (Fin.last r) : ℤ))))
        r (fun i => l i.castSucc) m

end BeattyChowlaElliott
