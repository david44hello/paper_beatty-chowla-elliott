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
public import BeattyChowlaElliott.Phase2Core

/-!
# Frozen Statement Challenge for `BeattyChowlaElliott`

Exact theorem statements (`theorem ... := by sorry`) for all 12 headline targets
checked by Lake Comparator (`comparator.json`) for
*The Chowla and Frantzikinakis Beatty Conjectures Hold in Ordinary Averages*.

- **Targets 1–4, 6–9, and 12** (plus Clauses 1–2 of **Target 11**) are standalone unconditional
  Lean 4 + Mathlib theorems proving the paper's structural mechanisms (collision-free divisor
  sampling, binary entropy deficit and Gibbs comparison, universal Farey spacing
  `O_{c,C}(1/M + D/X)` and `O_{c,C}(1/M + 1/P)`, connected-component fair-sign Walsh algebra,
  squarefree mask truncation, nested generalized-polynomial recursion and finite 1D Sturmian
  carry budget, disjoint-class-to-overlapping short-interval reduction, uniform
  ordinary-to-logarithmic partial summation, abstract mean-zero sign reductions for all three
  Proposition 1.7 return-window obstructions, small-prime periodic approximation and resonance
  merging, pretentious-distance triangle inequality and Rademacher unit-phase lift, `p`-adic
  centering algebra, logarithmic Taylor expansion, single-step and `r`-cube zero-wraparound
  cell lemmas, `r`-fold discrete Leibniz rule, basis linear independence, closed-box `O(X)`
  and Vandermonde `O(X^{m₀-1})` height extraction, monotone-cotangent Abel summation bound,
  one-step and `r`-fold iterated van der Corput differencing, full small-`c` `O(X)` sharpness
  witness at every order `k ≥ 2`, multidimensional Weyl equidistribution on `(AddCircle 1)^d`,
  and joint periodic-function equidistribution along Beatty sequences Eq. 5.20).
- **Targets 5, 10, and 11 (Clause 3)** prove quantitative reductions from structured intermediate
  paper estimates (`MovingSlopeSamplingInput`, `FrantzikinakisCellInput`, `ElliottMomentInput`,
  and the `hper_prod`-free `FrantzikinakisIndepInput`, all four witnessed as inhabited interfaces
  in `BeattyChowlaElliott/ConsistencyWitnesses.lean` and `TorusEquidistribution.lean`).
  Note that `beattyPos` maps nonpositive values to `0` via `Int.toNat` (asymptotically harmless).
-/

@[expose] public section

namespace BeattyChowlaElliott

open scoped BigOperators

/-! ### Target 1 — Collision-Free Divisor Sampling and Entropy Deficit (Unconditional) -/

/-- **Target 1 (Sec. 2.1 Eq. (2.2), Prop. 3.1, Lemmas 3.2–3.4(1), Sec. 3.2, Lemma 3.5 — Unconditional):**
1. Uniform Beatty preimage multiplicity bound `M_{c, C} = ⌊(2C + 1) / c⌋ + 1` (Eq. 2.2);
2. Inverse-branch reduction `n = ⌊m / α₀⌋ + c_ν` with `|c_ν| ≤ 1 + ⌈(2C + 1) / c⌉` (Eq. 3.26);
3. Lemma 3.2(1): relative offset bound `|Δ_{j,d,i}| ≤ (2C + C_ρ + 3)(H + Q)` (Eq. 3.10) and
   squarefree divisibility equivalence `p ∣ (v / d) ↔ (p ∣ d ∧ p² ∣ v) ∨ (¬(p ∣ d) ∧ p ∣ v)`;
4. Lemma 3.2(2): exact collision-freeness across distinct equal-size squarefree divisors (Eq. 3.9);
5. Lemma 3.4(1): fixed rational-ratio prime exclusion for `p > b(C + 1)`;
6. Lemma 3.3 binary entropy deficit `b² / 2 ≤ log 2 - h₂((1 + b) / 2)`, Lemma 3.5 Gibbs entropy
   comparison `H(P) ≤ C H(Q)` (Eq. 3.27), and Prop. 3.1 sampling ratio `[1/3, 2/3]` & exponent
   decay `θ V U⁻¹ → 0` for `0 < ξ < 1 / (8s + 1)` (Eqs. 3.18, 3.25). -/
theorem target1_collision_freeness_and_entropy_deficit :
    (∀ (c C α β : ℝ) (e : ℕ → ℤ) (N : ℕ) (m : ℤ),
      0 < c → c ≤ α → |β| ≤ C → (∀ n, |(e n : ℝ)| ≤ C) →
      ((Finset.Icc 1 N).filter (fun n => perturbedBeatty α β e n = m)).card ≤
        multiplicityBound c C) ∧
    (∀ (c C α₀ β₀ : ℝ) (e₀ : ℕ → ℤ) (n : ℕ) (m : ℤ),
      0 < c → c ≤ α₀ → |β₀| ≤ C → |(e₀ n : ℝ)| ≤ C →
      perturbedBeatty α₀ β₀ e₀ n = m →
      ∃ cν : ℤ,
        |(cν : ℝ)| ≤ 1 + ((Nat.ceil ((2 * C + 1) / c) : ℕ) : ℝ) ∧
        (n : ℤ) = ⌊(m : ℝ) / α₀⌋ + cν) ∧
    (∀ (C Cρ ρ : ℝ) (H Q d i : ℕ) (x m y : ℤ),
      0 ≤ C → 0 < ρ → ρ ≤ Cρ → 1 ≤ H → 1 ≤ Q →
      (d : ℝ) ≤ 2 * (Q : ℝ) → (i : ℝ) ≤ (H : ℝ) →
      (d : ℤ) * m = x + (i : ℤ) → |(y : ℝ) - ρ * (m : ℝ)| ≤ C + 1 →
      |(((d : ℤ) * y - ⌊ρ * (x : ℝ)⌋ : ℤ) : ℝ)| ≤
        (2 * C + Cρ + 3) * ((H : ℝ) + (Q : ℝ))) ∧
    (∀ (p d v : ℕ), Nat.Prime p → Squarefree d → d ∣ v →
      (p ∣ (v / d) ↔ (p ∣ d ∧ p ^ 2 ∣ v) ∨ (¬ (p ∣ d) ∧ p ∣ v))) ∧
    (∀ (S P₁ P₂ : Finset ℕ) (v y₁ y₂ : ℕ),
      (∀ p ∈ S, Nat.Prime p) → P₁ ⊆ S → P₂ ⊆ S →
      P₁.card = P₂.card → P₁ ≠ P₂ →
      (∏ p ∈ P₁, p) ∣ v → (∏ p ∈ P₂, p) ∣ v →
      (∏ p ∈ P₁, p) * y₁ = (∏ p ∈ P₂, p) * y₂ →
      ∃ p ∈ S, p ∣ (v / ∏ q ∈ P₁, q) ∧ p ∣ y₁) ∧
    (∀ (a b p : ℕ) (C : ℝ) (m y : ℤ),
      0 < b → 0 ≤ C → Nat.Prime p → ((b : ℝ) * (C + 1)) < (p : ℝ) →
      |(y : ℝ) - ((a : ℝ) / (b : ℝ)) * (m : ℝ)| ≤ C + 1 →
      (b : ℤ) * y ≠ (a : ℤ) * m →
      ¬ ((p : ℤ) ∣ m ∧ (p : ℤ) ∣ y)) ∧
    (∀ b : ℝ, -1 ≤ b → b ≤ 1 →
      b ^ 2 / 2 ≤ Real.log 2 - binaryEntropy ((1 + b) / 2)) ∧
    (∀ (n : ℕ) (P Q : Fin n → ℝ) (C : ℝ),
      IsProbDist P → IsProbDist Q → 0 ≤ C → (∀ i, P i ≤ C * Q i) →
      shannonEntropy P ≤ C * shannonEntropy Q) ∧
    (∀ (D : Finset ℕ) (Q : ℝ), 0 < Q → D.Nonempty →
      (∀ d ∈ D, Q ≤ (d : ℝ) ∧ (d : ℝ) < 2 * Q) →
      (1 : ℝ) / 3 ≤ (D.card : ℝ) / (3 * Q * ∑ d ∈ D, ((d : ℝ)⁻¹)) ∧
      (D.card : ℝ) / (3 * Q * ∑ d ∈ D, ((d : ℝ)⁻¹)) ≤ 2 / 3) ∧
    (∀ (s : ℕ) (ξ : ℝ), 1 ≤ s → 0 < ξ → ξ < 1 / (8 * (s : ℝ) + 1) →
      2 * ξ < (1 - ξ) / (2 * (s : ℝ)) ∧
      Filter.Tendsto
        (fun u : ℝ => Real.exp ((2 * ξ - (1 - ξ) / (2 * (s : ℝ))) * u ^ 2))
        Filter.atTop (nhds 0)) := by
  sorry

/-! ### Target 2 — Universal Farey Spacing, Fair-Sign Walsh Algebra, and Squarefree Masks (Unconditional) -/

/-- **Target 2 (Lemma 4.1 Eqs. (4.2)–(4.4), Sec. 4.2 Eqs. (4.8)–(4.10), Sec. 4.3 Eq. (4.21) — Unconditional):**
1. Farey cross-difference separation `|a₁/b₁ - a₂/b₂| ≥ 1 / (4 L²)` for distinct fractions of height `≤ 2L`;
2. Universal moving-slope intermediate-height bound `O_{c,C}(1/M + D/X)` (Lemma 4.1, Eq. 4.3);
3. Universal moving-slope common-prime collision bound `O_{c,C}(1/M + 1/P)` (Lemma 4.1, Eq. 4.4);
4. Rational-extension invariance, `IsRootedPartition (heightRoot M b)`, and exact connected-component
   fair-sign Walsh expectation & odd-block residual identity (Sec. 4.2, Eqs. 4.8–4.10);
5. Uniform squarefree-mask truncation error `O_{c,C}(1/R)` along moving Beatty forms (Sec. 4.3, Eq. 4.21). -/
theorem target2_farey_spacing_and_component_sign_algebra :
    (∀ (a₁ b₁ a₂ b₂ L : ℕ), 0 < b₁ → 0 < b₂ → 0 < L →
      ratHeight a₁ b₁ ≤ 2 * L → ratHeight a₂ b₂ ≤ 2 * L →
      (a₁ : ℝ) / (b₁ : ℝ) ≠ (a₂ : ℝ) / (b₂ : ℝ) →
      (1 : ℝ) / (4 * (L : ℝ) ^ 2) ≤ |(a₁ : ℝ) / (b₁ : ℝ) - (a₂ : ℝ) / (b₂ : ℝ)|) ∧
    (∀ (c C : ℝ), 0 < c → c ≤ C →
      ∃ K_f : ℝ, 0 < K_f ∧ ∃ X₀ : ℕ,
        ∀ (X I_lo I_hi M D : ℕ) (α₁ α₂ β₁ β₂ : ℝ) (e₁ e₂ : ℕ → ℤ),
          X₀ ≤ X → X ≤ I_lo → I_hi ≤ 2 * X → 1 ≤ M → M ≤ D →
          c ≤ α₁ → α₁ ≤ C → c ≤ α₂ → α₂ ≤ C → |β₁| ≤ C → |β₂| ≤ C →
          (∀ n, |(e₁ n : ℝ)| ≤ C) → (∀ n, |(e₂ n : ℝ)| ≤ C) →
          (((Finset.Icc I_lo I_hi).filter (fun n =>
            M < ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ∧
            ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ≤ D)).card : ℝ) / (X : ℝ) ≤
              K_f * (1 / (M : ℝ) + (D : ℝ) / (X : ℝ))) ∧
    (∀ (c C : ℝ), 0 < c → c ≤ C →
      ∃ K_p : ℝ, 0 < K_p ∧ ∃ X₀ : ℕ,
        ∀ (X I_lo I_hi M P : ℕ) (α₁ α₂ β₁ β₂ : ℝ) (e₁ e₂ : ℕ → ℤ),
          X₀ ≤ X → X ≤ I_lo → I_hi ≤ 2 * X → 1 ≤ M → 2 ≤ P →
          c ≤ α₁ → α₁ ≤ C → c ≤ α₂ → α₂ ≤ C → |β₁| ≤ C → |β₂| ≤ C →
          (∀ n, |(e₁ n : ℝ)| ≤ C) → (∀ n, |(e₂ n : ℝ)| ≤ C) →
          (((Finset.Icc I_lo I_hi).filter (fun n =>
            M < ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ∧
            ∃ p ∈ (Finset.Icc P (beattyPos α₁ β₁ e₁ n)).filter Nat.Prime,
              p ∣ beattyPos α₁ β₁ e₁ n ∧ p ∣ beattyPos α₂ β₂ e₂ n)).card : ℝ) / (X : ℝ) ≤
              K_p * (1 / (M : ℝ) + 1 / (P : ℝ))) ∧
    (∀ (ℓ : ℕ → ℤ) (d a b : ℕ), IsSignCompMult ℓ → 1 ≤ d → 1 ≤ a → 1 ≤ b →
      ratSignExt ℓ (d * a) (d * b) = ratSignExt ℓ a b) ∧
    (∀ (k M : ℕ) (b : Fin k → ℕ), IsRootedPartition (heightRoot M b)) ∧
    (∀ (k : ℕ) (root : Fin k → Fin k) (ℓ : ℕ → ℤ) (b : Fin k → ℕ) (J : Finset (Fin k)),
      IsRootedPartition root → IsSignCompMult ℓ →
      fairSignExpect root (walshMonomial J) ℓ b =
        (if oddRoots root J = ∅ then (compRatioProd root ℓ b J : ℂ) else 0) ∧
      walshMonomial J (fun j => ℓ (b j)) - fairSignExpect root (walshMonomial J) ℓ b =
        (if oddRoots root J = ∅ then 0
          else (compRatioProd root ℓ b J : ℂ) * ∏ r ∈ oddRoots root J, (ℓ (b r) : ℂ))) ∧
    (∀ (c C : ℝ), 0 < c → c ≤ C →
      ∃ K_sf : ℝ, 0 < K_sf ∧ ∃ X₀ : ℕ,
        ∀ (X I_lo I_hi R : ℕ) (α β : ℝ) (e : ℕ → ℤ),
          X₀ ≤ X → X ≤ I_lo → I_hi ≤ 2 * X → 1 ≤ R →
          c ≤ α → α ≤ C → |β| ≤ C → (∀ n, |(e n : ℝ)| ≤ C) →
          ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc I_lo I_hi,
            |sqfreeMask (beattyPos α β e n) - truncSqfreeMask R (beattyPos α β e n)| ≤
              K_sf / (R : ℝ)) := by
  sorry

/-! ### Target 3 — Nested Floors, Moving-Orbit Reduction, and Partial Summation (Unconditional) -/

/-- **Target 3 (Sec. 4.4 Eqs. (4.23)–(4.25), Prop. 3.6 disjoint-class reduction, Sec. 5.2 Eq. (5.11) — Unconditional):**
1. Exact nested-floor error recursion `E_{r+1}(n)` (Eq. 4.24) and uniform bound `|E_r(n)| ≤ K_r`;
2. Finiteness and exact 1D Beatty increment-word complexity bound `≤ H + 1` (Sturmian carry budget);
3. Disjoint-class-to-overlapping short-interval reduction (Prop. 3.6 residue-class step);
4. Uniform ordinary-to-logarithmic partial summation on `(U, V]` as `V / U → ∞` (Eq. 5.11). -/
theorem target3_nested_floors_and_short_interval_reduction :
    (∀ (r : ℕ) (a β : Fin (r + 1) → ℝ) (n : ℕ),
      nestedError (r + 1) a β n =
        ⌊Int.fract (nestedEffSlope (r + 1) a * (n : ℝ)) -
          a (Fin.last r) * Int.fract (nestedEffSlope r (fun i => a i.castSucc) * (n : ℝ)) +
          a (Fin.last r) *
            (nestedError r (fun i => a i.castSucc) (fun i => β i.castSucc) n : ℝ) +
          β (Fin.last r)⌋) ∧
    (∀ (r : ℕ) (C : ℝ), 0 ≤ C →
      ∃ K_r : ℝ, 0 ≤ K_r ∧
        ∀ (a β : Fin r → ℝ), (∀ i, |a i| ≤ C) → (∀ i, |β i| ≤ C) →
          ∀ n : ℕ, |(nestedError r a β n : ℝ)| ≤ K_r) ∧
    (∀ (α β : ℝ) (H : ℕ),
      (Set.range (fun t : ℤ => fun h : Fin H =>
        ⌊α * ((t + (h.val : ℤ) : ℤ) : ℝ) + β⌋ - ⌊α * (t : ℝ) + β⌋)).Finite ∧
      Set.ncard (Set.range (fun t : ℤ => fun h : Fin H =>
        ⌊α * ((t + (h.val : ℤ) : ℤ) : ℝ) + β⌋ - ⌊α * (t : ℝ) + β⌋)) ≤ H + 1) ∧
    (∀ (K : Type*) [Nonempty K] (A : ℕ → ℕ → ℂ) (g : K → ℕ → ℂ) (L : ℕ → ℕ),
      (∀ X n, ‖A X n‖ ≤ 1) → (∀ x h, ‖g x h‖ ≤ 1) →
      (∀ X ≥ 1, 1 ≤ L X ∧ L X ≤ X) →
      (∀ r : ℕ → ℕ, (∀ X ≥ 1, 1 ≤ r X ∧ r X ≤ L X) →
        Filter.Tendsto
          (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ q ∈ Finset.range ((X - r X) / L X + 1),
            ⨆ x : K, ‖∑ h ∈ Finset.range (L X), A X (r X + q * L X + h) * g x h‖)
          Filter.atTop (nhds 0)) →
      Filter.Tendsto
        (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 X,
          ⨆ x : K, ‖((L X : ℂ)⁻¹) * ∑ h ∈ Finset.range (L X), A X (m + h) * g x h‖)
        Filter.atTop (nhds 0)) ∧
    (∀ (a : ℕ → ℂ) (M : ℝ) (A : ℂ),
      (∀ n, ‖a n‖ ≤ M) →
      Filter.Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, a n)
        Filter.atTop (nhds A) →
      ∀ ε > 0, ∃ R₀ : ℝ, 1 < R₀ ∧
        ∀ U V : ℕ, 1 ≤ U → R₀ ≤ (V : ℝ) / (U : ℝ) →
          ‖((Real.log ((V : ℝ) / (U : ℝ)) : ℂ)⁻¹) *
            ∑ n ∈ Finset.Ioc U V, a n / (n : ℂ) - A‖ ≤ ε) := by
  sorry

/-! ### Target 4 — Return-Window Obstructions and Nilrotation/Boundary Tools (Unconditional) -/

/-- **Target 4 (Proposition 1.7(1)–(3) abstract mean-zero sign reductions & Corollary 1.5(2)–(3) core — Unconditional):**
1. Prop. 1.7(1): countable measurable window `U ⊆ [0, 1)` matching `{n ≥ 1 | ℓ n = 1}` along
   `{n θ}` with correlation `→ 1/2` for any irrational `θ` and mean-zero sign sequence `ℓ`;
2. Prop. 1.7(2): set `A ⊆ ℕ` containing `2ℕ` and matching `2 ∣ n ∨ ℓ n = 1` on `n ≥ 1` with
   correlation `→ 1/4` whenever `ℓ(2m) = -ℓ(m)` for all `m ≥ 1` and `ℓ` has mean zero;
3. Prop. 1.7(3): explicit open subset `U ⊆ AddCircle 1` containing `0` with Lebesgue measure
   `volume U ≤ 3/40 < 1/10` and arbitrarily large `X` achieving correlation `≥ 1/4` on both
   `[1, X]` and `[X, 2X]`;
4. Cor. 1.5(2)–(3) core: nilpotent polynomial expansion `(a - 1)^d = 0 → a^h = ∑_{j<d} C(h,j)(a-1)^j`
   (Eq. 5.21) and metric Urysohn separator for disjoint closed sets (Eq. 5.22). -/
theorem target4_return_window_obstructions_prop17 :
    (∀ (θ : ℝ) (ℓ : ℕ → ℤ), Irrational θ →
      (∀ n, ℓ n = 1 ∨ ℓ n = -1) →
      Filter.Tendsto (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X, (ℓ n : ℝ))
        Filter.atTop (nhds 0) →
      ∃ U : Set ℝ, U.Countable ∧ MeasurableSet U ∧ U ⊆ Set.Ico 0 1 ∧
        (∀ n : ℕ, 1 ≤ n → (Int.fract ((n : ℝ) * θ) ∈ U ↔ ℓ n = 1)) ∧
        Filter.Tendsto
          (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
            U.indicator (fun _ => (1 : ℝ)) (Int.fract ((n : ℝ) * θ)) * (ℓ n : ℝ))
          Filter.atTop (nhds (1 / 2))) ∧
    (∀ (ℓ : ℕ → ℤ),
      (∀ n, ℓ n = 1 ∨ ℓ n = -1) →
      (∀ m : ℕ, 1 ≤ m → ℓ (2 * m) = -ℓ m) →
      Filter.Tendsto (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X, (ℓ n : ℝ))
        Filter.atTop (nhds 0) →
      ∃ A : Set ℕ, (∀ m : ℕ, 2 * m ∈ A) ∧
        (∀ n : ℕ, 1 ≤ n → (n ∈ A ↔ (2 ∣ n ∨ ℓ n = 1))) ∧
        Filter.Tendsto
          (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
            A.indicator (fun _ => (1 : ℝ)) n * (ℓ n : ℝ))
          Filter.atTop (nhds (1 / 4))) ∧
    (∀ (θ : ℝ) (ℓ : ℕ → ℤ), Irrational θ →
      (∀ n, ℓ n = 1 ∨ ℓ n = -1) →
      Filter.Tendsto (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X, (ℓ n : ℝ))
        Filter.atTop (nhds 0) →
      ∃ U : Set (AddCircle (1 : ℝ)),
        IsOpen U ∧ (0 : AddCircle (1 : ℝ)) ∈ U ∧
        MeasureTheory.volume U ≤ ENNReal.ofReal (3 / 40) ∧
        ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ 1 ≤ X ∧
          (1 : ℝ) / 4 ≤ ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
            U.indicator (fun _ => (1 : ℝ)) (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) * (ℓ n : ℝ) ∧
          (1 : ℝ) / 4 ≤ ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc X (2 * X),
            U.indicator (fun _ => (1 : ℝ)) (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) * (ℓ n : ℝ)) ∧
    (∀ (R : Type*) [Ring R] (a : R) (d : ℕ), (a - 1) ^ d = 0 →
      ∀ h : ℕ, a ^ h = ∑ j ∈ Finset.range d, (Nat.choose h j : R) * (a - 1) ^ j) ∧
    (∀ (Y : Type*) [MetricSpace Y] (F₀ F₁ : Set Y),
      IsClosed F₀ → IsClosed F₁ → Disjoint F₀ F₁ →
      ∃ g : Y → ℝ, Continuous g ∧ (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧
        (∀ y ∈ F₀, g y = 0) ∧ (∀ y ∈ F₁, g y = 1)) := by
  sorry

/-! ### Target 5 — Quantitative Reduction for Theorems 1.2, 1.3, and Corollary 1.6 -/

/-- **Target 5 (Conditional Dyadic Moving-Slope & Pairwise-Irrational Reduction for Theorems 1.2 & 1.3):**
Given `S : MovingSlopeSamplingInput` (the paper's masked fixed-height-`M` odd-block bound `≤ C_samp / M`
uniform across fixed squarefree cutoffs `R` and masks on dyadic intervals `I_X ⊆ [X, 2X]`):
1. **Theorem 1.3 (Weighted dyadic Liouville sign law):** For every test `Ψ : (Fin S.k → ℤ) → ℂ`,
   `X⁻¹ ∑_{n ∈ I_X} w_X(n) (Ψ(ℓ(b(n))) - 𝔼_σ[Ψ(Σ^{(D_X)}(n))]) → 0`;
2. **Theorem 1.3 (Squarefree-mask extension, Eq. 4.22):** For every test
   `Φ : (Fin S.k → ℤ) → (Fin S.k → ℝ) → ℂ`, retaining actual squarefree indicators `μ²(b_j(n))`,
   `X⁻¹ ∑_{n ∈ I_X} w_X(n) (Φ(ℓ(b(n)), Q(b(n))) - 𝔼_σ[Φ(Σ^{(D_X)}(n), Q(b(n)))]) → 0`;
3. **Theorem 1.2(2) (Pairwise-irrational zero-edge threshold & `2^{-k}` dyadic sign uniformity):**
   Whenever `S.α` is constant in `X` with pairwise irrational ratios `α_i / α_j ∉ ℚ` (`i ≠ j`),
   every fixed-height graph `G_M(n)` has zero edges on `I_X` for all sufficiently large `X`, whence
   every sign pattern `ε ∈ {-1, 1}^k` satisfies `X⁻¹ ∑_{n ∈ I_X} w_X(n) (1_{ℓ(b(n)) = ε} - 2^{-k}) → 0`. -/
theorem target5_thm12_thm13_cor16_moving_slope_and_chrst (S : MovingSlopeSamplingInput) :
    (∀ Ψ : (Fin S.k → ℤ) → ℂ,
      Filter.Tendsto
        (fun X : ℕ => ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
          S.w X n *
            (Ψ (fun j => S.ℓ (beattyPos (S.α X j) (S.β X j) (S.e X j) n)) -
              fairSignExpect
                (heightRoot (S.D X) (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n))
                Ψ S.ℓ (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n)))
        Filter.atTop (nhds 0)) ∧
    (∀ Φ : (Fin S.k → ℤ) → (Fin S.k → ℝ) → ℂ,
      Filter.Tendsto
        (fun X : ℕ => ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
          S.w X n *
            (Φ (fun j => S.ℓ (beattyPos (S.α X j) (S.β X j) (S.e X j) n))
                (fun j => sqfreeMask (beattyPos (S.α X j) (S.β X j) (S.e X j) n)) -
              fairSignExpect
                (heightRoot (S.D X) (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n))
                (fun z => Φ z (fun j => sqfreeMask (beattyPos (S.α X j) (S.β X j) (S.e X j) n)))
                S.ℓ (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n)))
        Filter.atTop (nhds 0)) ∧
    ((∀ X j, S.α X j = S.α 0 j) →
      (∀ i j : Fin S.k, i ≠ j → Irrational (S.α 0 i / S.α 0 j)) →
      (∀ M : ℕ, 1 ≤ M → ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
        heightRoot M (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n) = id) ∧
      (∀ ε : Fin S.k → ℤ, (∀ j, ε j = 1 ∨ ε j = -1) →
        Filter.Tendsto
          (fun X : ℕ => ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
            S.w X n *
              ((if (fun j => S.ℓ (beattyPos (S.α X j) (S.β X j) (S.e X j) n)) = ε
                then (1 : ℂ) else 0) - ((2 : ℂ) ^ S.k)⁻¹))
          Filter.atTop (nhds 0))) := by
  sorry

/-! ### Target 6 — Periodic Approximation and Resonance Merging (Unconditional) -/

/-- **Target 6 (Lemma 5.1 Eqs. (5.4), (5.6), Sec. 5.3 Eq. (5.14), Theorem 5.2 Eq. (5.17) — Unconditional):**
1. Divergent-loss finite-prime upper bound `|f(m)| ≤ ∏_{p ∈ P} ...` and exact CRT limiting mean
   `∏_{p ∈ P} (1 - (1 - |f(p)|)(1/p - 1/p²))` (Eq. 5.4);
2. Small-prime truncation `L¹` approximation `Y⁻¹ ∑_{m ≤ Y} |f(m) - P_{R,J}(m) u_R(m)|` (Eq. 5.6);
3. Real-character periodic approximation `U_{f,R,J}`: exact periodicity modulo `q ∏_{p ≤ R} p^J`
   and exact `L¹` error bound with numerator `1 - f(p) χ(p)` (Eq. 5.14);
4. Exact resonance merging factorization `∏_{j ∈ G} f_j(A_j m) = V_G(m) F_G(m)`, multiplicativity
   of `F_G`, and exact periodicity of `V_{G,J}` modulo `∏_{p ∈ P_G} p^J` (Theorem 5.2, Eq. 5.17). -/
theorem target6_periodic_approximation_and_resonance_merging :
    (∀ (f : ℕ → ℂ) (P : Finset ℕ),
      IsMultFn f → (∀ m, ‖f m‖ ≤ 1) → (∀ p ∈ P, Nat.Prime p) →
      (∀ m ≥ 1, ‖f m‖ ≤ ∏ p ∈ P, (if p ∣ m ∧ ¬ (p ^ 2 ∣ m) then ‖f p‖ else 1)) ∧
      Filter.Tendsto
        (fun Y : ℕ => ((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y,
          ∏ p ∈ P, (if p ∣ m ∧ ¬ (p ^ 2 ∣ m) then ‖f p‖ else 1))
        Filter.atTop
        (nhds (∏ p ∈ P, (1 - (1 - ‖f p‖) * ((p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹))))) ∧
    (∀ (f : ℕ → ℂ) (R J Y : ℕ),
      IsMultFn f → (∀ m, ‖f m‖ ≤ 1) → 1 ≤ J → 1 ≤ Y →
      ((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y,
        ‖f m - smallPrimeTrunc f R J m * roughPhase f R m‖ ≤
          (∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime, ((p : ℝ) ^ J)⁻¹) +
          (∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime,
            ((1 - ‖f p‖) / (p : ℝ) + 2 / (p : ℝ) ^ 2))) ∧
    (∀ (f χ : ℕ → ℂ) (q R J : ℕ),
      1 ≤ q → q ≤ R → 1 ≤ J → (∀ n, χ (n + q) = χ n) →
      ∀ m ≥ 1,
        periodicApprox f χ R J (m + q * ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, p ^ J) =
          periodicApprox f χ R J m) ∧
    (∀ (f χ : ℕ → ℝ) (R J Y : ℕ),
      IsMultFn (fun n => (f n : ℂ)) → IsCompMultFn (fun n => (χ n : ℂ)) →
      (∀ m, |f m| ≤ 1) → (∀ m, |χ m| ≤ 1) →
      (∀ p, Nat.Prime p → R < p → χ p = 1 ∨ χ p = -1) →
      1 ≤ J → 1 ≤ Y →
      ((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y,
        ‖(f m : ℂ) - periodicApprox (fun n => (f n : ℂ)) (fun n => (χ n : ℂ)) R J m‖ ≤
          (∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime, ((p : ℝ) ^ J)⁻¹) +
          (∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime,
            ((1 - f p * χ p) / (p : ℝ) + 2 / (p : ℝ) ^ 2))) ∧
    (∀ (k : ℕ) (A : Fin k → ℕ) (f : Fin k → ℕ → ℂ),
      (∀ j, 0 < A j) → (∀ j, IsMultFn (f j)) →
      IsMultFn (mergedMult A f) ∧
      (∀ m ≥ 1, ∏ j : Fin k, f j (A j * m) = mergedSmall A f m * mergedMult A f m) ∧
      (∀ J ≥ 1, ∀ m ≥ 1,
        mergedSmallTrunc A f J (m + ∏ p ∈ groupBadPrimes A, p ^ J) =
          mergedSmallTrunc A f J m)) := by
  sorry

/-! ### Target 7 — Pretentious Distance, Rademacher Randomization, and Centering Algebra (Unconditional) -/

/-- **Target 7 (Theorem 2.3(6) Eq. (2.8), Lemma 6.2 Eqs. (6.9), (6.11), (6.19)–(6.20), Lemma 6.4 — Unconditional):**
1. Pretentious distance triangle inequality (Eq. 2.8) and finite-prime transfer (Eq. 6.27);
2. Rademacher unit-phase lift `ω₁, ω₂ ∈ S¹` with `(ω₁ + ω₂)/2 = z` and deterministic real-part
   identity `Re(z ω̄_±) = |z|²`, plus finite-expectation deterministic realization bound (Lemma 6.4);
3. Local `p`-adic factor bounds `|ν_p| ≤ 1`, `|ν_p - 1| ≤ 2 / (p - 1)` (Eq. 6.9);
4. Exact fixed dilation `S_W(dn) = d S_W(n)`, `B_W(dn) = F(d) B_W(n)`, `R_W(dn) = F(d) R_W(n)`
   and unit-disk bounds (Eq. 6.11);
5. Local product expansion error, contraction product telescoping, and alternating binomial
   cancellation `∑_{I ⊆ Fin m} (-1)^{m - |I|} = 0` for `m ≥ 1` (Eqs. 6.19–6.20). -/
theorem target7_pretentious_distance_randomization_and_centering :
    (∀ a b c : ℂ, ‖a‖ ≤ 1 → ‖b‖ = 1 → ‖c‖ = 1 →
      1 - (a * star c).re ≤ 2 * (1 - (a * star b).re) + 2 * (1 - (b * star c).re)) ∧
    (∀ (f ω χ : ℕ → ℂ) (t : ℝ) (q X : ℕ),
      (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖ω n‖ = 1) → (∀ n, ‖χ n‖ ≤ 1) →
      (∀ p, Nat.Prime p → ¬ (p ∣ q) → ‖χ p‖ = 1) →
      pretentiousDistSq f
          (fun n => χ n * Complex.exp (Complex.I * ((t * Real.log (n : ℝ)) : ℂ))) X ≤
        2 * pretentiousDistSq f ω X +
        2 * pretentiousDistSq ω
          (fun n => χ n * Complex.exp (Complex.I * ((t * Real.log (n : ℝ)) : ℂ))) X +
        ∑ p ∈ ((Finset.Icc 1 X).filter Nat.Prime).filter (fun p => p ∣ q), 2 / (p : ℝ)) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 →
      ∃ ω₁ ω₂ : ℂ, ‖ω₁‖ = 1 ∧ ‖ω₂‖ = 1 ∧ (ω₁ + ω₂) / 2 = z ∧
        (z * star ω₁).re = ‖z‖ ^ 2 ∧ (z * star ω₂).re = ‖z‖ ^ 2 ∧
        1 - (z * star ω₁).re ≤ 2 * (1 - ‖z‖) ∧
        1 - (z * star ω₂).re ≤ 2 * (1 - ‖z‖)) ∧
    (∀ (n : ℕ) (C : (Fin n → Bool) → ℂ),
      ∃ σ : Fin n → Bool, ‖((2 : ℂ) ^ n)⁻¹ * ∑ τ : Fin n → Bool, C τ‖ ≤ ‖C σ‖) ∧
    (∀ (g : ℂ) (p : ℕ), ‖g‖ = 1 → 2 ≤ p →
      ‖localPadicFactor g p‖ ≤ 1 ∧ ‖localPadicFactor g p - 1‖ ≤ 2 / ((p : ℝ) - 1)) ∧
    (∀ (F H g : ℕ → ℂ) (mX : ℂ) (W z d n : ℕ),
      IsCompMultFn H → IsCompMultFn g → (∀ m, 1 ≤ m → F m = H m * g m) →
      (∀ m, 1 ≤ m → ‖F m‖ = 1) → (∀ m, 1 ≤ m → ‖H m‖ = 1) → (∀ m, 1 ≤ m → ‖g m‖ = 1) → ‖mX‖ ≤ 1 →
      1 ≤ d → d ≤ W → 1 ≤ n →
      ‖centeringModel mX H g W z n‖ ≤ 1 ∧
      ‖centeringResidual F mX H g W z n‖ ≤ 1 ∧
      smoothPart W (d * n) = d * smoothPart W n ∧
      centeringModel mX H g W z (d * n) = F d * centeringModel mX H g W z n ∧
      centeringResidual F mX H g W z (d * n) = F d * centeringResidual F mX H g W z n) ∧
    (∀ (m : ℕ) (z : Fin m → ℂ) (ε : ℝ), 0 ≤ ε → (∀ i, ‖z i - 1‖ ≤ ε) →
      ‖(1 + ∑ i : Fin m, (z i - 1)) - ∏ i : Fin m, z i‖ ≤
        (1 + ε) ^ m - 1 - (m : ℝ) * ε) ∧
    (∀ (ι : Type*) (s : Finset ι) (a b : ι → ℂ),
      (∀ i ∈ s, ‖a i‖ ≤ 1 ∧ ‖b i‖ ≤ 1) →
      ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖) ∧
    (∀ m : ℕ, 1 ≤ m → ∑ I : Finset (Fin m), (-1 : ℂ) ^ (m - I.card) = 0) := by
  sorry

/-! ### Target 8 — Torus Taylor Expansion, Discrete Leibniz, Basis Independence, and Vandermonde (Unconditional) -/

/-- **Target 8 (Lemma 7.1, Lemma 7.2(1) single-step, Eq. (7.19), Lemma 7.3, Theorem 1.4 Parts 2 & 4 — Unconditional):**
1. Uniform logarithmic Taylor expansion error bound `2 (∑ |t_j|) (C_q / X)^{D+1}` (Lemma 7.1, Eq. 7.8);
2. Single-step zero-wraparound cell property for coordinate diameter `< 1/4` and `|δ| < 1/2` (Lemma 7.2(1));
3. Exact `r`-fold finite-difference expansion & discrete Leibniz product rule (Eq. 7.19);
4. Linear independence on `[1, 2]` of `{log u, u⁻¹, ..., u⁻ᴰ}` and `{u⁻ʰ, ..., u⁻⁽ʰ⁺ᴰ⁾}` (Lemma 7.3);
5. Independent-slope `O(X)` height extraction from bounded `M_1(y)` on a closed box (Eq. 7.28);
6. General-slope Vandermonde height inversion `max_j |t_j| ≤ C_v K X^{m₀ - 1}` (Eqs. 7.29–7.30). -/
theorem target8_torus_taylor_leibniz_and_vandermonde :
    (∀ (k D : ℕ) (α t q : Fin k → ℝ) (X u C_q : ℝ),
      0 ≤ C_q → 1 ≤ u → u ≤ 2 → 0 < X → (∀ j, 0 < α j) →
      (∀ j, |q j| ≤ C_q) → C_q / X ≤ 1 / 2 →
      |∑ j : Fin k, t j * Real.log (α j * X * u * (1 + q j / (X * u))) -
        (∑ j : Fin k, t j * Real.log (α j * X)) -
        (∑ j : Fin k, t j) * Real.log u -
        ∑ a ∈ Finset.Icc 1 D,
          ((-1 : ℝ) ^ (a + 1) / ((a : ℝ) * X ^ a * u ^ a)) * ∑ j : Fin k, t j * (q j) ^ a| ≤
        (∑ j : Fin k, |t j|) * 2 * (C_q / X) ^ (D + 1)) ∧
    (∀ (b : ℕ) (C : Set (Fin b → ℝ)) (y y' δ : Fin b → ℝ),
      (∀ u ∈ C, ∀ v ∈ C, ∀ ν, |u ν - v ν| < 1 / 4) →
      y ∈ C → y' ∈ C → (∀ ν, |δ ν| < 1 / 2) →
      (∀ ν, ∃ m : ℤ, y' ν - y ν - δ ν = (m : ℝ)) →
      y' = y + δ) ∧
    (∀ (r : ℕ) (l : Fin r → ℤ) (F : ℤ → ℝ) (m : ℤ),
      iteratedDiff r l F m = finsetDiff Finset.univ l F m) ∧
    (∀ (r : ℕ) (S : Finset (Fin r)) (l : Fin r → ℤ) (F G : ℤ → ℝ) (m : ℤ),
      finsetDiff S l (fun n => F n * G n) m =
        ∑ J ∈ S.powerset, finsetDiff J l F m * finsetDiff (S \ J) l G (m + ∑ i ∈ J, l i)) ∧
    (∀ (D : ℕ) (c : Fin (D + 1) → ℝ),
      (∀ u ∈ Set.Icc (1 : ℝ) 2, ∑ a : Fin (D + 1), c a * archBasis a.val u = 0) →
      ∀ a, c a = 0) ∧
    (∀ (h D : ℕ) (c : Fin (D + 1) → ℝ),
      (∀ u ∈ Set.Icc (1 : ℝ) 2, ∑ a : Fin (D + 1), c a * u ^ (-((h + a.val : ℕ) : ℤ)) = 0) →
      ∀ a, c a = 0) ∧
    (∀ (k : ℕ) (α β_tilde lo hi t : Fin k → ℝ) (D₀ : ℕ) (X K : ℝ),
      (∀ j, 0 < α j) → (∀ j, lo j < hi j) → 1 ≤ D₀ → 0 < X → 0 ≤ K →
      (∀ y : Fin k → ℝ, (∀ j, lo j ≤ y j ∧ y j ≤ hi j) →
        |X⁻¹ * ∑ j : Fin k, t j * (β_tilde j - ((D₀ : ℝ) / α j) * y j)| ≤ K) →
      ∀ j : Fin k, |t j| ≤ (2 * K * α j / ((D₀ : ℝ) * (hi j - lo j))) * X) ∧
    (∀ (m₀ : ℕ) (q_pts : Fin m₀ → ℝ), 1 ≤ m₀ → Function.Injective q_pts →
      ∃ C_v : ℝ, 0 ≤ C_v ∧
        ∀ (X K : ℝ) (t : Fin m₀ → ℝ), 1 ≤ X → 0 ≤ K →
          (∀ a : Fin m₀, |∑ j : Fin m₀, t j * (q_pts j) ^ (a : ℕ)| ≤ K * X ^ (a : ℕ)) →
          ∀ j : Fin m₀, |t j| ≤ C_v * K * X ^ (m₀ - 1)) := by
  sorry

/-! ### Target 9 — Second-Derivative Cotangent Bound, van der Corput, and `O(X)` Sharpness (Unconditional) -/

/-- **Target 9 (Lemma 7.4 Eq. (7.26), Eq. (7.27), and Theorem 1.4(1) Sharpness — Unconditional):**
1. Exact cotangent reciprocal identity `(e^{id} - 1)⁻¹ = -1/2 - (i/2) cot(d/2)` (Lemma 7.4);
2. Monotone-cotangent Abel-summation exponential sum bound `‖∑_{n=a}^b e^{iF(n)}‖ ≤ 4 / sin(δ/2)`
   whenever the increments `F(n+1) - F(n)` are monotone and stay in `(2πk + δ, 2π(k+1) - δ)` (Lemma 7.4);
3. Exact one-step van der Corput differencing inequality (Eq. 7.27 foundation);
4. Unconditional Theorem 1.4(1) `∃ c > 0` sharpness witness at every order `k ≥ 2`: for any positive
   slopes `α_j` and offsets `β_j`, opposite-twist phases `n^{±icX}` give correlation `> 1/2` on
   `(X, 2X]` for all sufficiently large `X`. -/
theorem target9_second_derivative_cotangent_and_sharpness_witness :
    (∀ d : ℝ, Real.sin (d / 2) ≠ 0 →
      (Complex.exp (Complex.I * (d : ℂ)) - 1)⁻¹ =
        -(1 / 2 : ℂ) - Complex.I * (1 / 2 : ℂ) * ((Real.cos (d / 2) / Real.sin (d / 2) : ℝ) : ℂ)) ∧
    (∀ (F : ℤ → ℝ) (a b k : ℤ) (δ : ℝ),
      a ≤ b → 0 < δ → δ ≤ Real.pi / 2 →
      (MonotoneOn (fun n : ℤ => F (n + 1) - F n) (Set.Icc a b) ∨
        AntitoneOn (fun n : ℤ => F (n + 1) - F n) (Set.Icc a b)) →
      (∀ n ∈ Finset.Icc a b,
        2 * Real.pi * (k : ℝ) + δ ≤ F (n + 1) - F n ∧
        F (n + 1) - F n ≤ 2 * Real.pi * ((k + 1 : ℤ) : ℝ) - δ) →
      ‖∑ n ∈ Finset.Icc a b, Complex.exp (Complex.I * (F n : ℂ))‖ ≤
        4 / Real.sin (δ / 2)) ∧
    (∀ (N L : ℕ) (a : ℤ → ℂ), 1 ≤ L →
      (∀ m : ℤ, m < 1 ∨ (N : ℤ) < m → a m = 0) →
      ‖∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m‖ ^ 2 ≤
        (((N + L : ℕ) : ℝ) / (L : ℝ)) *
          ((∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a m‖ ^ 2) +
            2 * ∑ l ∈ Finset.Icc 1 (L - 1),
              (1 - (l : ℝ) / (L : ℝ)) *
                (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m * star (a (m + (l : ℤ)))).re)) ∧
    (∀ (k : ℕ), 2 ≤ k → ∀ (α β : Fin k → ℝ), (∀ j, 0 < α j) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (1 : ℝ) / 2 <
          ‖((X : ℂ)⁻¹) * ∑ n ∈ Finset.Ioc X (2 * X),
            ∏ j : Fin k, sharpnessWitnessFn c (X : ℝ) j
              (beattyPos (α j) (β j) (fun _ => 0) n)‖) := by
  sorry

/-! ### Target 10 — Quantitative Reduction for Theorems 1.1, 1.4, and 5.2 -/

/-- **Target 10 (Pretentious-Branch Factorization & Distance/Height Extraction Reductions for Theorems 1.1 & 1.4):**
Given `F : FrantzikinakisCellInput` (pretentious branch Eq. 5.13 + joint periodic-approximant
equidistribution Eq. 5.20) and `E : ElliottMomentInput` (Lemma 6.4/6.1 distances + closed-box
`M_1(y)` bound + separated general-slope moments):
1. **Theorem 1.1(1) pretentious-branch factorization:** There exist individual ordinary means
   `M : Fin F.k → ℝ` such that
   (a) `X⁻¹ ∑_{n=1}^X F.f j n → M j` for every `j`,
   (b) `X⁻¹ ∑_{n=1}^X ∏_j F.f j (b_j(n)) → ∏_j M j` (ordinary average), and
   (c) `(log(V/U))⁻¹ ∑_{U < n ≤ V} (∏_j F.f j (b_j(n))) / n → ∏_j M j` as `V / U → ∞`
       (logarithmic average);
2. **Theorem 1.4 distance transfer, height extraction & sharpness witness:**
   (a) Transferred pretentious distance `D(f_j, χ_j n^{it_j}; X)² ≤ 2 K₁ + 3 K₀` for all `X, j`;
   (b) Individual `O(X)` height bound `∃ C_lin ≥ 0, ∀ X ≥ 1, ∀ j, |E.t_X X j| ≤ C_lin * X`
       extracted by differencing `M_1(y)` on the closed box `∏ [lo_j, hi_j]`;
   (c) General-slope Vandermonde height bound `∃ C_gen ≥ 0, ∀ X ≥ 1, ∀ j, |E.t_gen X j| ≤ C_gen * X^{m₀ - 1}`;
   (d) Unconditional `∃ c > 0` sharpness witness `> 1/2` on `(X, 2X]` for `E.α, E.β` (`E.k ≥ 2`). -/
theorem target10_thm11_thm14_thm52_frantzikinakis_and_elliott
    (F : FrantzikinakisCellInput) (E : ElliottMomentInput) :
    (∃ M : Fin F.k → ℝ,
      (∀ j : Fin F.k,
        Filter.Tendsto (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X, F.f j n)
          Filter.atTop (nhds (M j))) ∧
      Filter.Tendsto
        (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
          ∏ j : Fin F.k, F.f j (beattyPos (F.α j) (F.β j) (fun _ => 0) n))
        Filter.atTop (nhds (∏ j : Fin F.k, M j)) ∧
      (∀ ε > 0, ∃ R₀ : ℝ, 1 < R₀ ∧
        ∀ U V : ℕ, 1 ≤ U → R₀ ≤ (V : ℝ) / (U : ℝ) →
          |((Real.log ((V : ℝ) / (U : ℝ)))⁻¹) *
            ∑ n ∈ Finset.Ioc U V,
              (∏ j : Fin F.k, F.f j (beattyPos (F.α j) (F.β j) (fun _ => 0) n)) / (n : ℝ) -
            ∏ j : Fin F.k, M j| ≤ ε)) ∧
    ((∀ X j,
      pretentiousDistSq (E.f_X X j)
        (fun n => E.χ_X X j n * Complex.exp (Complex.I * ((E.t_X X j * Real.log (n : ℝ)) : ℂ)))
        X ≤ 2 * E.K₁ + 3 * E.K₀) ∧
      (∃ C_lin : ℝ, 0 ≤ C_lin ∧ ∀ X ≥ 1, ∀ j : Fin E.k, |E.t_X X j| ≤ C_lin * (X : ℝ)) ∧
      (∃ C_gen : ℝ, 0 ≤ C_gen ∧
        ∀ X ≥ 1, ∀ j : Fin E.m₀, |E.t_gen X j| ≤ C_gen * (X : ℝ) ^ (E.m₀ - 1)) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (1 : ℝ) / 2 <
          ‖((X : ℂ)⁻¹) * ∑ n ∈ Finset.Ioc X (2 * X),
            ∏ j : Fin E.k, sharpnessWitnessFn c (X : ℝ) j
              (beattyPos (E.α j) (E.β j) (fun _ => 0) n)‖)) := by
  sorry

/-! ### Target 11 — Multidimensional Weyl Equidistribution and `hper_prod`-Free Frantzikinakis Factorization -/

/-- **Target 11 (Eq. (5.20) Unconditional Discharge & `hper_prod`-Free Theorem 1.1(1) Pretentious Branch):**
1. **Multidimensional Weyl equidistribution on `(AddCircle 1)^d`:** For any `d : ℕ`,
   `QLinearIndepOne θ`, arbitrary offsets `γ`, and continuous `g : (Fin d → AddCircle 1) → ℂ`,
   `X⁻¹ ∑_{n=1}^X g((n θ_i + γ_i mod 1)_i) → ∫ x, g x`;
2. **Unconditional joint periodic-function equidistribution along Beatty sequences (Eq. 5.20):**
   For positive slopes `α_j > 0` with `QLinearIndepOne α`, arbitrary offsets `β_j`, positive
   periods `Q_j ≥ 1`, and `U_j` periodic modulo `Q_j` on `m ≥ 1`,
   `X⁻¹ ∑_{n=1}^X ∏_j U_j(beattyPos α_j β_j 0 n) → ∏_j (Q_j⁻¹ ∑_{r=1}^{Q_j} U_j r)`;
3. **`hper_prod`-free Frantzikinakis pretentious-branch factorization (Theorem 1.1(1) pretentious branch):**
   Given `F : FrantzikinakisIndepInput` (pretentious convergence Eq. 5.13 + `QLinearIndepOne α`,
   with **no** `hper_prod` assumption), proves existence of individual ordinary means `M j`,
   ordinary product factorization `→ ∏ M j`, and identical logarithmic limit on `(U, V]`. -/
theorem target11_weyl_equidistribution_and_hper_prod_free_frantzikinakis :
    (∀ (d : ℕ) (θ γ : Fin d → ℝ),
      QLinearIndepOne θ →
      ∀ (g : (Fin d → AddCircle (1 : ℝ)) → ℂ), Continuous g →
        Filter.Tendsto
          (fun X : ℕ => ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
            g (fun i => (((n : ℝ) * θ i + γ i : ℝ) : AddCircle (1 : ℝ))))
          Filter.atTop (nhds (∫ x : Fin d → AddCircle (1 : ℝ), g x))) ∧
    (∀ (k : ℕ) (α β : Fin k → ℝ) (Q : Fin k → ℕ) (U : Fin k → ℕ → ℂ),
      (∀ j, 0 < α j) → QLinearIndepOne α → (∀ j, 1 ≤ Q j) →
      (∀ j m, 1 ≤ m → U j (m + Q j) = U j m) →
      Filter.Tendsto
        (fun X : ℕ => ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
          ∏ j : Fin k, U j (beattyPos (α j) (β j) (fun _ => 0) n))
        Filter.atTop
        (nhds (∏ j : Fin k, (((Q j : ℂ)⁻¹) * ∑ r ∈ Finset.Icc 1 (Q j), U j r)))) ∧
    (∀ F : FrantzikinakisIndepInput,
      ∃ M : Fin F.k → ℝ,
        (∀ j : Fin F.k,
          Filter.Tendsto (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X, F.f j n)
            Filter.atTop (nhds (M j))) ∧
        Filter.Tendsto
          (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
            ∏ j : Fin F.k, F.f j (beattyPos (F.α j) (F.β j) (fun _ => 0) n))
          Filter.atTop (nhds (∏ j : Fin F.k, M j)) ∧
        (∀ ε > 0, ∃ R₀ : ℝ, 1 < R₀ ∧
          ∀ U V : ℕ, 1 ≤ U → R₀ ≤ (V : ℝ) / (U : ℝ) →
            |((Real.log ((V : ℝ) / (U : ℝ)))⁻¹) *
              ∑ n ∈ Finset.Ioc U V,
                (∏ j : Fin F.k, F.f j (beattyPos (F.α j) (F.β j) (fun _ => 0) n)) / (n : ℝ) -
              ∏ j : Fin F.k, M j| ≤ ε)) := by
  sorry

/-! ### Target 12 — Full Small-`c` Sharpness Quantifier, `r`-Fold Iterated van der Corput, and Cube Wraparound -/

/-- **Target 12 (Theorem 1.4(1) Full Small-`c` Quantifier, Eq. (7.27) `r`-Fold Iterated van der Corput, Lemma 7.2(1) `r`-Cube):**
1. **Theorem 1.4(1) full small-`c` quantifier:** For every order `k ≥ 2` and positive slopes `α_j`,
   real offsets `β_j`, there exists `c₀ > 0` such that for **every** `0 < c ≤ c₀`, all sufficiently
   large `X` achieve correlation `> 1/2` on `(X, 2X]`;
2. **Exact `r`-fold iterated van der Corput differencing inequality (Eq. 7.27):** For all `r ≥ 0`,
   `N, L ≥ 1`, and `a : ℤ → ℂ` supported on `[1, N]` with `‖a m‖ ≤ 1`,
   `‖N⁻¹ ∑_{m=1}^N a m‖^(2^r) ≤ (2^r - 1)(1/L + 2L/N) + (2/L)^r ∑_{l ∈ [1, L-1]^r} ‖N⁻¹ ∑_{m=1}^N iteratedShiftProd a r l m‖`;
3. **Multi-step `r`-fold zero-wraparound cube lemma (Lemma 7.2(1)):** In a cell `C ⊆ (Fin b → ℝ)`
   of coordinate diameter `< 1/4` with step vectors `|δ_i ν| < 1/2`, cube vertices `y_T ∈ C`
   matching `y_T + δ_i mod ℤ^b` along every cube edge satisfy `y_T = y_∅ + ∑_{i ∈ T} δ_i`
   literally in `ℝ^b` for every `T ⊆ Fin r`. -/
theorem target12_full_small_c_sharpness_and_iterated_vdc :
    (∀ (k : ℕ), 2 ≤ k → ∀ (α β : Fin k → ℝ), (∀ j, 0 < α j) →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (1 : ℝ) / 2 <
          ‖((X : ℂ)⁻¹) * ∑ n ∈ Finset.Ioc X (2 * X),
            ∏ j : Fin k, sharpnessWitnessFn c (X : ℝ) j
              (beattyPos (α j) (β j) (fun _ => 0) n)‖) ∧
    (∀ (r N L : ℕ) (a : ℤ → ℂ), 1 ≤ N → 1 ≤ L →
      (∀ m : ℤ, m < 1 ∨ (N : ℤ) < m → a m = 0) →
      (∀ m : ℤ, ‖a m‖ ≤ 1) →
      ‖((N : ℂ)⁻¹) * ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m‖ ^ (2 ^ r) ≤
        (((2 ^ r : ℕ) : ℝ) - 1) * (1 / (L : ℝ) + 2 * (L : ℝ) / (N : ℝ)) +
          ((2 : ℝ) / (L : ℝ)) ^ r *
            ∑ l ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 (L - 1)),
              ‖((N : ℂ)⁻¹) *
                ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), iteratedShiftProd a r l m‖) ∧
    (∀ (r b : ℕ) (C : Set (Fin b → ℝ)) (δ : Fin r → Fin b → ℝ) (y : Finset (Fin r) → Fin b → ℝ),
      (∀ u ∈ C, ∀ v ∈ C, ∀ ν, |u ν - v ν| < 1 / 4) →
      (∀ T, y T ∈ C) →
      (∀ i ν, |δ i ν| < 1 / 2) →
      (∀ T : Finset (Fin r), ∀ i : Fin r, i ∉ T → ∀ ν,
        ∃ m : ℤ, y (insert i T) ν - y T ν - δ i ν = (m : ℝ)) →
      ∀ T : Finset (Fin r), y T = y ∅ + ∑ i ∈ T, δ i) := by
  sorry

end BeattyChowlaElliott
