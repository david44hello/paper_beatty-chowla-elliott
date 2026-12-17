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
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic

/-!
# Target 4 — Return-Window Obstructions (Proposition 1.7) and Nilrotation/Urysohn Tools

Proves `target4_return_window_obstructions_prop17` unconditionally from Mathlib:
- Proposition 1.7(1): countable measurable window `U ⊆ [0, 1)` matching `{n ≥ 1 | ℓ n = 1}` along
  `{n θ}` with correlation `→ 1 / 2`;
- Proposition 1.7(2): set `A ⊆ ℕ` containing `2ℕ` and matching `2 ∣ n ∨ ℓ n = 1` on `n ≥ 1` with
  correlation `→ 1 / 4` (given `ℓ(2m) = -ℓ(m)`);
- Proposition 1.7(3): open `U ⊆ AddCircle 1` containing `0` with `volume U ≤ 3 / 40` and
  arbitrarily large `X` achieving correlation `≥ 1 / 4` on both `[1, X]` and `[X, 2X]`;
- Corollary 1.5(2)–(3) core: nilpotent polynomial expansion `(a - 1)^d = 0 → a^h = ∑_{j<d} C(h,j)(a-1)^j`
  and metric Urysohn separator for disjoint closed sets.
-/

namespace BeattyChowlaElliott

open scoped BigOperators
open Finset

/-! ### 1. Proposition 1.7(1) — Countable Measurable Window -/

private lemma fract_mul_irrational_inj {θ : ℝ} (hθ : Irrational θ) :
    Function.Injective (fun n : ℕ => Int.fract ((n : ℝ) * θ)) := by
  intro a b hab
  by_contra hne
  dsimp only at hab
  have hsub : ((a : ℝ) - (b : ℝ)) * θ = (⌊(a : ℝ) * θ⌋ : ℝ) - (⌊(b : ℝ) * θ⌋ : ℝ) := by
    have ha : (a : ℝ) * θ = (⌊(a : ℝ) * θ⌋ : ℝ) + Int.fract ((a : ℝ) * θ) := by
      unfold Int.fract; ring
    have hb : (b : ℝ) * θ = (⌊(b : ℝ) * θ⌋ : ℝ) + Int.fract ((b : ℝ) * θ) := by
      unfold Int.fract; ring
    linarith
  have hneZ : ((a : ℝ) - (b : ℝ)) ≠ 0 := by
    have : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
    have hcast : ((a : ℤ) - (b : ℤ) : ℝ) ≠ 0 := by exact_mod_cast this
    simpa using hcast
  have hrat : θ = (((⌊(a : ℝ) * θ⌋ - ⌊(b : ℝ) * θ⌋ : ℤ) / ((a : ℤ) - (b : ℤ)) : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff hneZ, mul_comm]
    exact hsub
  exact hθ ⟨_, hrat.symm⟩

private lemma prop17_part1 (θ : ℝ) (ℓ : ℕ → ℤ) (hθ : Irrational θ)
    (hℓ : ∀ n, ℓ n = 1 ∨ ℓ n = -1)
    (hmean : Filter.Tendsto (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X, (ℓ n : ℝ))
      Filter.atTop (nhds 0)) :
    ∃ U : Set ℝ, U.Countable ∧ MeasurableSet U ∧ U ⊆ Set.Ico 0 1 ∧
      (∀ n : ℕ, 1 ≤ n → (Int.fract ((n : ℝ) * θ) ∈ U ↔ ℓ n = 1)) ∧
      Filter.Tendsto
        (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
          U.indicator (fun _ => (1 : ℝ)) (Int.fract ((n : ℝ) * θ)) * (ℓ n : ℝ))
        Filter.atTop (nhds (1 / 2)) := by
  let U : Set ℝ := (fun n : ℕ => Int.fract ((n : ℝ) * θ)) '' {n : ℕ | 1 ≤ n ∧ ℓ n = 1}
  have hU_count : U.Countable := (Set.to_countable _).image _
  have hU_meas : MeasurableSet U := hU_count.measurableSet
  have hU_sub : U ⊆ Set.Ico 0 1 := by
    rintro _ ⟨n, _, rfl⟩
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hU_iff : ∀ n : ℕ, 1 ≤ n → (Int.fract ((n : ℝ) * θ) ∈ U ↔ ℓ n = 1) := by
    intro n hn
    constructor
    · rintro ⟨m, hm, heq⟩
      have hmn : m = n := fract_mul_irrational_inj hθ heq
      subst hmn
      exact hm.2
    · intro h1
      exact ⟨n, ⟨hn, h1⟩, rfl⟩
  refine ⟨U, hU_count, hU_meas, hU_sub, hU_iff, ?_⟩
  have hterm : ∀ n : ℕ, 1 ≤ n →
      U.indicator (fun _ => (1 : ℝ)) (Int.fract ((n : ℝ) * θ)) * (ℓ n : ℝ) =
        (1 + (ℓ n : ℝ)) / 2 := by
    intro n hn
    by_cases h1 : ℓ n = 1
    · have hmem : Int.fract ((n : ℝ) * θ) ∈ U := (hU_iff n hn).mpr h1
      rw [Set.indicator_of_mem hmem, h1]
      norm_num
    · have hmem : Int.fract ((n : ℝ) * θ) ∉ U := mt (hU_iff n hn).mp h1
      have hm1 : ℓ n = -1 := (hℓ n).resolve_left h1
      rw [Set.indicator_of_notMem hmem, hm1]
      norm_num
  have hlim : Filter.Tendsto
      (fun X : ℕ => (1 / 2 : ℝ) + (1 / 2 : ℝ) * (((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X, (ℓ n : ℝ)))
      Filter.atTop (nhds (1 / 2)) := by
    have := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (hmean.const_mul (1 / 2 : ℝ))
    simpa using this
  refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, ?_⟩)
  intro X hX
  have hXne : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
  have hsum : ∑ n ∈ Finset.Icc 1 X,
      U.indicator (fun _ => (1 : ℝ)) (Int.fract ((n : ℝ) * θ)) * (ℓ n : ℝ) =
        ((X : ℝ) + ∑ n ∈ Finset.Icc 1 X, (ℓ n : ℝ)) / 2 := by
    calc _ = ∑ n ∈ Finset.Icc 1 X, ((1 + (ℓ n : ℝ)) / 2) := by
          apply Finset.sum_congr rfl
          intro n hn
          exact hterm n (Finset.mem_Icc.mp hn).1
      _ = (∑ n ∈ Finset.Icc 1 X, (1 + (ℓ n : ℝ))) / 2 := (Finset.sum_div _ _ _).symm
      _ = ((X : ℝ) + ∑ n ∈ Finset.Icc 1 X, (ℓ n : ℝ)) / 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  dsimp only
  rw [hsum]
  field_simp [hXne]

/-! ### 2. Proposition 1.7(2) — Even-Multiple Obstruction -/

private lemma prop17_part2 (ℓ : ℕ → ℤ)
    (hℓ : ∀ n, ℓ n = 1 ∨ ℓ n = -1)
    (h2 : ∀ m : ℕ, 1 ≤ m → ℓ (2 * m) = -ℓ m)
    (hmean : Filter.Tendsto (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X, (ℓ n : ℝ))
      Filter.atTop (nhds 0)) :
    ∃ A : Set ℕ, (∀ m : ℕ, 2 * m ∈ A) ∧
      (∀ n : ℕ, 1 ≤ n → (n ∈ A ↔ (2 ∣ n ∨ ℓ n = 1))) ∧
      Filter.Tendsto
        (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
          A.indicator (fun _ => (1 : ℝ)) n * (ℓ n : ℝ))
        Filter.atTop (nhds (1 / 4)) := by
  let A : Set ℕ := {n : ℕ | 2 ∣ n ∨ ℓ n = 1}
  refine ⟨A, fun m => Or.inl (dvd_mul_right 2 m), fun _ _ => Iff.rfl, ?_⟩
  have hterm : ∀ n : ℕ,
      A.indicator (fun _ => (1 : ℝ)) n * (ℓ n : ℝ) =
        (if ¬ (2 ∣ n) then (1 / 2 : ℝ) else 0) +
        (1 / 2 : ℝ) * (ℓ n : ℝ) +
        (if 2 ∣ n then (1 / 2 : ℝ) * (ℓ n : ℝ) else 0) := by
    intro n
    by_cases hev : 2 ∣ n
    · have hmem : n ∈ A := Or.inl hev
      rw [Set.indicator_of_mem hmem]
      simp only [hev, not_true_eq_false, ↓reduceIte, zero_add]
      ring
    · by_cases h1 : ℓ n = 1
      · have hmem : n ∈ A := Or.inr h1
        rw [Set.indicator_of_mem hmem]
        simp only [hev, not_false_eq_true, ↓reduceIte, h1, Int.cast_one, add_zero]
        norm_num
      · have hmem : n ∉ A := by
          intro h; rcases h with h | h <;> contradiction
        have hm1 : ℓ n = -1 := (hℓ n).resolve_left h1
        rw [Set.indicator_of_notMem hmem]
        simp only [hev, not_false_eq_true, ↓reduceIte, hm1, Int.cast_neg, Int.cast_one, add_zero]
        norm_num
  have heven_sum : ∀ X : ℕ,
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => 2 ∣ n), (ℓ n : ℝ) =
        - ∑ m ∈ Finset.Icc 1 (X / 2), (ℓ m : ℝ) := by
    intro X
    rw [← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bij (fun m _ => 2 * m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, dvd_mul_right 2 m⟩
    · intro m₁ _ m₂ _ h; omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn.2 with ⟨m, rfl⟩
      refine ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    · intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [h2 m hm1, Int.cast_neg]
  have hodd_card : ∀ X : ℕ,
      ((Finset.Icc 1 X).filter (fun n => ¬ (2 ∣ n))).card = X - X / 2 := by
    intro X
    have hcard_ev : ((Finset.Icc 1 X).filter (fun n => 2 ∣ n)).card = X / 2 := by
      have hbij : ((Finset.Icc 1 X).filter (fun n => 2 ∣ n)).card = (Finset.Icc 1 (X / 2)).card := by
        symm
        refine Finset.card_bij (fun m _ => 2 * m) ?_ ?_ ?_
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, dvd_mul_right 2 m⟩
        · intro m₁ _ m₂ _ h; omega
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Icc] at hn
          rcases hn.2 with ⟨m, rfl⟩
          exact ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
      rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 X) (p := fun n => 2 ∣ n)
    rw [Nat.card_Icc, Nat.add_sub_cancel, hcard_ev] at htot
    omega
  -- Show the three terms converge to 1/4, 0, 0
  have hlim1 : Filter.Tendsto (fun X : ℕ => ((X : ℝ)⁻¹) * ((X - X / 2 : ℕ) : ℝ) * (1 / 2 : ℝ))
      Filter.atTop (nhds (1 / 4)) := by
    have hlo : ∀ (X : ℕ), 1 ≤ X → (1 / 4 : ℝ) - (X : ℝ)⁻¹ ≤ ((X : ℝ)⁻¹) * ((X - X / 2 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
      intro X hX
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have hsub : (X : ℝ) ≤ 2 * ((X - X / 2 : ℕ) : ℝ) := by
        have : X ≤ 2 * (X - X / 2) := by omega
        exact_mod_cast this
      have h1 : (1 / 4 : ℝ) ≤ ((X : ℝ)⁻¹) * ((X - X / 2 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
        rw [inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hXpos]
        linarith
      have h2 : (0 : ℝ) ≤ (X : ℝ)⁻¹ := inv_nonneg.mpr hXpos.le
      linarith
    have hhi : ∀ (X : ℕ), 1 ≤ X → ((X : ℝ)⁻¹) * ((X - X / 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) + (X : ℝ)⁻¹ := by
      intro X hX
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have hsub : 2 * ((X - X / 2 : ℕ) : ℝ) ≤ (X : ℝ) + 1 := by
        have : 2 * (X - X / 2) ≤ X + 1 := by omega
        exact_mod_cast this
      rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hXpos]
      have hXne : (X : ℝ) ≠ 0 := hXpos.ne'
      have : ((1 / 4 : ℝ) + (X : ℝ)⁻¹) * (X : ℝ) = (X : ℝ) / 4 + 1 := by field_simp [hXne]
      rw [this]
      linarith
    have hinv0 : Filter.Tendsto (fun X : ℕ => (X : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlo_lim : Filter.Tendsto (fun X : ℕ => (1 / 4 : ℝ) - (X : ℝ)⁻¹) Filter.atTop (nhds (1 / 4)) := by
      simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub hinv0
    have hhi_lim : Filter.Tendsto (fun X : ℕ => (1 / 4 : ℝ) + (X : ℝ)⁻¹) Filter.atTop (nhds (1 / 4)) := by
      simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).add hinv0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
      (Filter.eventually_atTop.mpr ⟨1, hlo⟩) (Filter.eventually_atTop.mpr ⟨1, hhi⟩)
  have hlim2 : Filter.Tendsto
      (fun X : ℕ => (1 / 2 : ℝ) * (((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X, (ℓ n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using hmean.const_mul (1 / 2 : ℝ)
  have hdiv2_top : Filter.Tendsto (fun X : ℕ => X / 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨2 * b, fun X hX => by omega⟩
  have hlim3_abs : Filter.Tendsto
      (fun X : ℕ => |((X / 2 : ℕ) : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (X / 2), (ℓ m : ℝ)|)
      Filter.atTop (nhds 0) := by
    simpa using (hmean.comp hdiv2_top).abs
  have hlim3 : Filter.Tendsto
      (fun X : ℕ => -(1 / 2 : ℝ) * (((X : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 (X / 2), (ℓ m : ℝ)))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨2, ?_⟩) hlim3_abs
    intro X hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hX2pos : (0 : ℝ) < ((X / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < X / 2)
    have hle : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Nat.div_le_self X 2)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_inv, abs_of_pos hXpos, abs_mul, abs_inv, abs_of_pos hX2pos]
    have hinv_le : (X : ℝ)⁻¹ ≤ ((X / 2 : ℕ) : ℝ)⁻¹ := inv_anti₀ hX2pos hle
    have hsum_nn : 0 ≤ |∑ m ∈ Finset.Icc 1 (X / 2), (ℓ m : ℝ)| := abs_nonneg _
    have hprod_le : (X : ℝ)⁻¹ * |∑ m ∈ Finset.Icc 1 (X / 2), (ℓ m : ℝ)| ≤
        ((X / 2 : ℕ) : ℝ)⁻¹ * |∑ m ∈ Finset.Icc 1 (X / 2), (ℓ m : ℝ)| :=
      mul_le_mul_of_nonneg_right hinv_le hsum_nn
    have hprod_nn : 0 ≤ (X : ℝ)⁻¹ * |∑ m ∈ Finset.Icc 1 (X / 2), (ℓ m : ℝ)| :=
      mul_nonneg (inv_nonneg.mpr hXpos.le) hsum_nn
    linarith
  have htot_lim : Filter.Tendsto
      (fun X : ℕ =>
        ((X : ℝ)⁻¹) * ((X - X / 2 : ℕ) : ℝ) * (1 / 2 : ℝ) +
        (1 / 2 : ℝ) * (((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X, (ℓ n : ℝ)) +
        -(1 / 2 : ℝ) * (((X : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 (X / 2), (ℓ m : ℝ)))
      Filter.atTop (nhds (1 / 4)) := by
    simpa using (hlim1.add hlim2).add hlim3
  refine htot_lim.congr' (Filter.eventually_atTop.mpr ⟨1, ?_⟩)
  intro X _
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ n ∈ Finset.Icc 1 X, (if ¬ (2 ∣ n) then (1 / 2 : ℝ) else 0) =
      ((X - X / 2 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hodd_card]
  have h2s : ∑ n ∈ Finset.Icc 1 X, (1 / 2 : ℝ) * (ℓ n : ℝ) =
      (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 X, (ℓ n : ℝ) := (Finset.mul_sum _ _ _).symm
  have h3 : ∑ n ∈ Finset.Icc 1 X, (if 2 ∣ n then (1 / 2 : ℝ) * (ℓ n : ℝ) else 0) =
      -(1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 (X / 2), (ℓ m : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum, heven_sum]
    ring
  rw [h1, h2s, h3]
  ring

/-! ### 3. Proposition 1.7(3) — Small Open Return Window on `AddCircle 1` -/

private lemma irrational_addCircle_inj {θ : ℝ} (hθ : Irrational θ) :
    Function.Injective (fun n : ℕ => (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))) := by
  intro a b hab
  by_contra hne
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hab
  rcases hab with ⟨m, hm⟩
  have hsub : ((b : ℝ) - (a : ℝ)) * θ = (m : ℝ) := by
    have : -(a : ℝ) * θ + (b : ℝ) * θ = (m : ℝ) := by
      simpa [zsmul_eq_mul, mul_one, neg_mul] using hm.symm
    linarith
  have hneZ : ((b : ℝ) - (a : ℝ)) ≠ 0 := by
    have : (b : ℤ) - (a : ℤ) ≠ 0 := by omega
    have hcast : ((b : ℤ) - (a : ℤ) : ℝ) ≠ 0 := by exact_mod_cast this
    simpa using hcast
  have hrat : θ = (((m : ℤ) / ((b : ℤ) - (a : ℤ)) : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff hneZ, mul_comm]
    exact hsub
  exact hθ ⟨_, hrat.symm⟩

private lemma exists_min_gap_addCircle {θ : ℝ} (hθ : Irrational θ) (M : ℕ) (hM : 1 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ a b : ℕ, a < b → b - a < M →
        2 * δ ≤ dist (((a : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))
                     (((b : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) := by
  by_cases hM1 : M = 1
  · refine ⟨1, zero_lt_one, ?_⟩
    intro a b hab hlt
    omega
  · have hS_ne : (Finset.Ico 1 M).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    let f : ℕ → ℝ := fun d => dist (0 : AddCircle (1 : ℝ)) (((d : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))
    have hf_pos : ∀ d ∈ Finset.Ico 1 M, 0 < f d := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
      have hne : (((d : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
        intro h0
        have := irrational_addCircle_inj hθ (show (((d : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) =
            (((0 : ℕ) : ℝ) * θ : ℝ) by simpa using h0)
        omega
      exact dist_pos.mpr hne.symm
    let m := ((Finset.Ico 1 M).image f).min' (hS_ne.image f)
    have hm_mem : m ∈ (Finset.Ico 1 M).image f := Finset.min'_mem _ _
    obtain ⟨d₀, hd₀, hd₀_eq⟩ := Finset.mem_image.mp hm_mem
    have hm_pos : 0 < m := hd₀_eq ▸ hf_pos d₀ hd₀
    refine ⟨m / 2, by linarith, ?_⟩
    intro a b hab hlt
    have hd_mem : b - a ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨by omega, hlt⟩
    have hm_le : m ≤ f (b - a) := Finset.min'_le _ _ (Finset.mem_image_of_mem f hd_mem)
    have hdist_eq :
        dist (((a : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))
             (((b : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) = f (b - a) := by
      dsimp only [f]
      rw [← dist_add_left (-( ((a : ℝ) * θ : ℝ) : AddCircle (1 : ℝ) ))]
      rw [neg_add_cancel]
      congr 1
      have hba : ((b - a : ℕ) : ℝ) * θ = -((a : ℝ) * θ) + (b : ℝ) * θ := by
        rw [Nat.cast_sub hab.le]
        ring
      rw [hba, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg]
    rw [hdist_eq]
    linarith

open Classical in
private lemma ball_hits_le_of_gap {θ : ℝ} {r : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hgap : ∀ a b : ℕ, a < b → b - a < M →
      2 * r ≤ dist (((a : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))
                   (((b : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)))
    (x : AddCircle (1 : ℝ)) (lo hi : ℕ) :
    ((Finset.Icc lo hi).filter
      (fun n : ℕ => (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈ Metric.ball x r)).card ≤
        (hi - lo) / M + 1 := by
  let S : Finset ℕ := (Finset.Icc lo hi).filter
    (fun n : ℕ => (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈ Metric.ball x r)
  have hmaps : Set.MapsTo (fun n => (n - lo) / M) (S : Set ℕ) (Finset.range ((hi - lo) / M + 1) : Set ℕ) := by
    intro n hn
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have hinj : Set.InjOn (fun n => (n - lo) / M) (S : Set ℕ) := by
    intro a ha b hb heq
    by_contra hne
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at ha hb
    have hlt_or : a < b ∨ b < a := lt_or_gt_of_ne hne
    have hcontra : ∀ u v : ℕ, lo ≤ u → u < v → (u - lo) / M = (v - lo) / M →
        (((u : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈ Metric.ball x r →
        (((v : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈ Metric.ball x r → False := by
      intro u v hlo huv hdiv hu hv
      have hdiff : v - u < M := by
        have h1 := Nat.div_add_mod (u - lo) M
        have h2 := Nat.div_add_mod (v - lo) M
        have h3 := Nat.mod_lt (v - lo) (by omega : 0 < M)
        rw [hdiv] at h1
        omega
      have hg := hgap u v huv hdiff
      rw [Metric.mem_ball] at hu hv
      have htri := dist_triangle (((u : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) x
        (((v : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))
      rw [dist_comm] at hv
      linarith
    rcases hlt_or with hab | hba
    · exact hcontra a b ha.1.1 hab heq ha.2 hb.2
    · exact hcontra b a hb.1.1 hba heq.symm hb.2 ha.2
  calc S.card ≤ (Finset.range ((hi - lo) / M + 1)).card :=
        Finset.card_le_card_of_injOn (fun n => (n - lo) / M) hmaps hinj
    _ = (hi - lo) / M + 1 := Finset.card_range _

private lemma volume_ball_addCircle_le (x : AddCircle (1 : ℝ)) {r : ℝ} :
    MeasureTheory.volume (Metric.ball x r) ≤ ENNReal.ofReal (2 * r) := by
  have h1 : MeasureTheory.volume (Metric.ball x r) ≤ MeasureTheory.volume (Metric.closedBall x r) :=
    MeasureTheory.measure_mono Metric.ball_subset_closedBall
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [AddCircle.volume_closedBall (1 : ℝ) r] at h1
  exact h1.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))

private lemma exists_balanced_scale (ℓ : ℕ → ℤ) (hℓ : ∀ n, ℓ n = 1 ∨ ℓ n = -1)
    (hmean : Filter.Tendsto (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X, (ℓ n : ℝ))
      Filter.atTop (nhds 0)) (B : ℕ) :
    ∃ X : ℕ, max B 1000 ≤ X ∧
      (19 : ℝ) / 40 * (X : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => ℓ n = 1)).card : ℝ) ∧
      (19 : ℝ) / 40 * (X : ℝ) ≤
        (((Finset.Icc X (2 * X)).filter (fun n => ℓ n = 1)).card : ℝ) := by
  have h1 := (Metric.tendsto_atTop.mp hmean) (1 / 60) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := h1
  let X := max (max B 1000) N₀
  have hX_ge : max B 1000 ≤ X := le_max_left _ _
  have hX_N0 : N₀ ≤ X := le_max_right _ _
  have hX1000 : 1000 ≤ X := le_trans (le_max_right _ _) hX_ge
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have h2X_N0 : N₀ ≤ 2 * X := by omega
  have hX_bd : |((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X, (ℓ n : ℝ)| < 1 / 60 := by
    have := hN₀ X hX_N0
    rwa [Real.dist_eq, sub_zero] at this
  have h2X_bd : |(((2 * X : ℕ) : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 (2 * X), (ℓ n : ℝ)| < 1 / 60 := by
    have := hN₀ (2 * X) h2X_N0
    rwa [Real.dist_eq, sub_zero] at this
  have hsumX_bd : |∑ n ∈ Finset.Icc 1 X, (ℓ n : ℝ)| ≤ (X : ℝ) / 60 := by
    rw [abs_mul, abs_inv, abs_of_pos hXpos, inv_mul_eq_div, div_lt_iff₀ hXpos] at hX_bd
    linarith
  have hsum2X_bd : |∑ n ∈ Finset.Icc 1 (2 * X), (ℓ n : ℝ)| ≤ (X : ℝ) / 30 := by
    have h2Xpos : (0 : ℝ) < ((2 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * X)
    rw [abs_mul, abs_inv, abs_of_pos h2Xpos, inv_mul_eq_div, div_lt_iff₀ h2Xpos] at h2X_bd
    push_cast at h2X_bd
    linarith
  have hcount_id : ∀ s : Finset ℕ,
      2 * ((s.filter (fun n => ℓ n = 1)).card : ℝ) = (s.card : ℝ) + ∑ n ∈ s, (ℓ n : ℝ) := by
    intro s
    have h1 : ∀ n ∈ s, (if ℓ n = 1 then (2 : ℝ) else 0) = 1 + (ℓ n : ℝ) := by
      intro n _
      rcases hℓ n with h | h <;> simp [h]
      norm_num
    calc 2 * ((s.filter (fun n => ℓ n = 1)).card : ℝ)
        = ∑ n ∈ s, (if ℓ n = 1 then (2 : ℝ) else 0) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ n ∈ s, (1 + (ℓ n : ℝ)) := Finset.sum_congr rfl h1
      _ = (s.card : ℝ) + ∑ n ∈ s, (ℓ n : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine ⟨X, hX_ge, ?_, ?_⟩
  · have hcid := hcount_id (Finset.Icc 1 X)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcid
    have hlo : -((X : ℝ) / 60) ≤ ∑ n ∈ Finset.Icc 1 X, (ℓ n : ℝ) := (abs_le.mp hsumX_bd).1
    linarith
  · have hcid := hcount_id (Finset.Icc X (2 * X))
    have hcard2 : (Finset.Icc X (2 * X)).card = X + 1 := by
      rw [Nat.card_Icc]; omega
    rw [hcard2] at hcid
    have hsplit : ∑ n ∈ Finset.Icc 1 (2 * X), (ℓ n : ℝ) =
        (∑ n ∈ Finset.Icc 1 X, (ℓ n : ℝ)) + (∑ n ∈ Finset.Icc X (2 * X), (ℓ n : ℝ)) - (ℓ X : ℝ) := by
      have hu : Finset.Icc 1 (2 * X) = Finset.Icc 1 X ∪ Finset.Ioc X (2 * X) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 X) (Finset.Ioc X (2 * X)) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      have hins : Finset.Icc X (2 * X) = insert X (Finset.Ioc X (2 * X)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      have hnot : X ∉ Finset.Ioc X (2 * X) := by simp
      rw [hu, Finset.sum_union hdisj, hins, Finset.sum_insert hnot]
      ring
    have hℓX : |(ℓ X : ℝ)| ≤ 1 := by rcases hℓ X with h | h <;> simp [h]
    have hlo2 : -((X : ℝ) / 30) ≤ ∑ n ∈ Finset.Icc 1 (2 * X), (ℓ n : ℝ) := (abs_le.mp hsum2X_bd).1
    have hhi1 : ∑ n ∈ Finset.Icc 1 X, (ℓ n : ℝ) ≤ (X : ℝ) / 60 := (abs_le.mp hsumX_bd).2
    have hℓX_lo : -1 ≤ (ℓ X : ℝ) := (abs_le.mp hℓX).1
    have hX1000r : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1000
    push_cast at hcid
    linarith

private lemma prop17_part3 (θ : ℝ) (ℓ : ℕ → ℤ) (hθ : Irrational θ)
    (hℓ : ∀ n, ℓ n = 1 ∨ ℓ n = -1)
    (hmean : Filter.Tendsto (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X, (ℓ n : ℝ))
      Filter.atTop (nhds 0)) :
    ∃ U : Set (AddCircle (1 : ℝ)),
      IsOpen U ∧ (0 : AddCircle (1 : ℝ)) ∈ U ∧
      MeasureTheory.volume U ≤ ENNReal.ofReal (3 / 40) ∧
      ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ 1 ≤ X ∧
        (1 : ℝ) / 4 ≤ ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
          U.indicator (fun _ => (1 : ℝ)) (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) * (ℓ n : ℝ) ∧
        (1 : ℝ) / 4 ≤ ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc X (2 * X),
          U.indicator (fun _ => (1 : ℝ)) (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) * (ℓ n : ℝ) := by
  classical
  -- Step 1: Ball around 0 with gap M = 100 and r0 ≤ 1/100
  obtain ⟨δ₀, hδ₀_pos, hδ₀_gap⟩ := exists_min_gap_addCircle hθ 100 (by norm_num)
  let r₀ : ℝ := min (1 / 100) δ₀
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) hδ₀_pos
  have hr₀_le1 : r₀ ≤ 1 / 100 := min_le_left _ _
  have hr₀_gap : ∀ a b : ℕ, a < b → b - a < 100 →
      2 * r₀ ≤ dist (((a : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))
                    (((b : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) := fun a b hab hlt =>
    le_trans (by linarith [min_le_right (1 / 100 : ℝ) δ₀]) (hδ₀_gap a b hab hlt)
  let B₀ : Set (AddCircle (1 : ℝ)) := Metric.ball 0 r₀
  -- Step 2: Recursive sequence of balanced scales X k
  let nextScale : ℕ → ℕ := fun B => (exists_balanced_scale ℓ hℓ hmean B).choose
  have hnext : ∀ B : ℕ, max B 1000 ≤ nextScale B ∧
      (19 : ℝ) / 40 * (nextScale B : ℝ) ≤
        (((Finset.Icc 1 (nextScale B)).filter (fun n => ℓ n = 1)).card : ℝ) ∧
      (19 : ℝ) / 40 * (nextScale B : ℝ) ≤
        (((Finset.Icc (nextScale B) (2 * nextScale B)).filter (fun n => ℓ n = 1)).card : ℝ) :=
    fun B => (exists_balanced_scale ℓ hℓ hmean B).choose_spec
  obtain ⟨Xseq, hX_strict, hX_ge_id, hX_ge1000, hX_bal, hX_prev_sum⟩ :
      ∃ Xseq : ℕ → ℕ,
        StrictMono Xseq ∧
        (∀ k : ℕ, k ≤ Xseq k) ∧
        (∀ k : ℕ, 1000 ≤ Xseq k) ∧
        (∀ k : ℕ,
          (19 : ℝ) / 40 * (Xseq k : ℝ) ≤
            (((Finset.Icc 1 (Xseq k)).filter (fun n => ℓ n = 1)).card : ℝ) ∧
          (19 : ℝ) / 40 * (Xseq k : ℝ) ≤
            (((Finset.Icc (Xseq k) (2 * Xseq k)).filter (fun n => ℓ n = 1)).card : ℝ)) ∧
        (∀ k : ℕ, 200 * ∑ j ∈ Finset.range k, (2 * Xseq j + 1) ≤ Xseq k) := by
    let Xseq : ℕ → ℕ := Nat.rec (nextScale 1000)
      (fun k prev => nextScale (max (prev + 1) (200 * (k + 1) * (2 * prev + 1) + 1000)))
    have hX_mono : ∀ k : ℕ, Xseq k < Xseq (k + 1) := by
      intro k
      have h := (hnext (max (Xseq k + 1) (200 * (k + 1) * (2 * Xseq k + 1) + 1000))).1
      change max _ 1000 ≤ Xseq (k + 1) at h
      omega
    have hX_strict : StrictMono Xseq := strictMono_nat_of_lt_succ hX_mono
    have hX_ge_id : ∀ k : ℕ, k ≤ Xseq k := hX_strict.id_le
    have hX_ge1000 : ∀ k : ℕ, 1000 ≤ Xseq k := by
      intro k
      cases k with
      | zero =>
        have := (hnext 1000).1
        change max 1000 1000 ≤ Xseq 0 at this
        omega
      | succ k =>
        have := (hnext (max (Xseq k + 1) (200 * (k + 1) * (2 * Xseq k + 1) + 1000))).1
        change max _ 1000 ≤ Xseq (k + 1) at this
        omega
    have hX_bal : ∀ k : ℕ,
        (19 : ℝ) / 40 * Nat.cast (Xseq k) ≤
          (((Finset.Icc 1 (Xseq k)).filter (fun n => ℓ n = 1)).card : ℝ) ∧
        (19 : ℝ) / 40 * Nat.cast (Xseq k) ≤
          (((Finset.Icc (Xseq k) (2 * Xseq k)).filter (fun n => ℓ n = 1)).card : ℝ) := by
      intro k
      cases k with
      | zero => exact (hnext 1000).2
      | succ k => exact (hnext (max (Xseq k + 1) (200 * (k + 1) * (2 * Xseq k + 1) + 1000))).2
    have hX_prev_sum : ∀ k : ℕ, 200 * ∑ j ∈ Finset.range k, (2 * Xseq j + 1) ≤ Xseq k := by
      intro k
      cases k with
      | zero => simp
      | succ k =>
        have hstep : 200 * (k + 1) * (2 * Xseq k + 1) ≤ Xseq (k + 1) := by
          have := (hnext (max (Xseq k + 1) (200 * (k + 1) * (2 * Xseq k + 1) + 1000))).1
          change max _ 1000 ≤ Xseq (k + 1) at this
          omega
        have hsum : ∑ j ∈ Finset.range (k + 1), (2 * Xseq j + 1) ≤ (k + 1) * (2 * Xseq k + 1) := by
          calc _ ≤ ∑ _j ∈ Finset.range (k + 1), (2 * Xseq k + 1) := by
                apply Finset.sum_le_sum; intro j hj
                have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                have := hX_strict.monotone hjk
                omega
            _ = (k + 1) * (2 * Xseq k + 1) := by simp
        calc 200 * ∑ j ∈ Finset.range (k + 1), (2 * Xseq j + 1)
            ≤ 200 * ((k + 1) * (2 * Xseq k + 1)) := Nat.mul_le_mul_left 200 hsum
          _ = 200 * (k + 1) * (2 * Xseq k + 1) := by ring
          _ ≤ Xseq (k + 1) := hstep
    exact ⟨Xseq, hX_strict, hX_ge_id, hX_ge1000, hX_bal, hX_prev_sum⟩
  -- Step 3: Radii r k satisfying volume, spacing, and finite separation bounds
  let Mseq : ℕ → ℕ := fun k => 200 * 2 ^ (k + 1) * (2 * Xseq k + 1)
  have hMseq_pos : ∀ k, 1 ≤ Mseq k := by
    intro k; dsimp only [Mseq]
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    nlinarith
  let gapM : ℕ → ℝ := fun k => (exists_min_gap_addCircle hθ (Mseq k) (hMseq_pos k)).choose
  have hgapM : ∀ k, 0 < gapM k ∧ ∀ a b : ℕ, a < b → b - a < Mseq k →
      2 * gapM k ≤ dist (((a : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))
                        (((b : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) :=
    fun k => (exists_min_gap_addCircle hθ (Mseq k) (hMseq_pos k)).choose_spec
  let sepM : ℕ → ℝ := fun k =>
    (exists_min_gap_addCircle hθ (2 * Xseq k + 1) (by omega)).choose
  have hsepM : ∀ k, 0 < sepM k ∧ ∀ a b : ℕ, a < b → b - a < 2 * Xseq k + 1 →
      2 * sepM k ≤ dist (((a : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))
                        (((b : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) :=
    fun k => (exists_min_gap_addCircle hθ (2 * Xseq k + 1) (by omega)).choose_spec
  let rseq : ℕ → ℝ := fun k =>
    min (1 / (400 * (2 : ℝ) ^ (k + 1) * (2 * (Xseq k : ℝ) + 1))) (min (gapM k) (sepM k))
  have hrseq_pos : ∀ k, 0 < rseq k := by
    intro k
    exact lt_min (by positivity) (lt_min (hgapM k).1 (hsepM k).1)
  let V : ℕ → Set (AddCircle (1 : ℝ)) := fun k =>
    ⋃ n ∈ (Finset.Icc 1 (2 * Xseq k)).filter (fun n => ℓ n = 1),
      Metric.ball (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) (rseq k)
  let U : Set (AddCircle (1 : ℝ)) := B₀ ∪ ⋃ k : ℕ, V k
  -- Property 1: Open
  have hU_open : IsOpen U := by
    apply IsOpen.union Metric.isOpen_ball
    apply isOpen_iUnion
    intro k
    apply isOpen_biUnion
    intro _ _
    exact Metric.isOpen_ball
  -- Property 2: 0 ∈ U
  have h0_mem : (0 : AddCircle (1 : ℝ)) ∈ U := Or.inl (Metric.mem_ball_self hr₀_pos)
  -- Property 3: Volume ≤ 3/40
  have hU_vol : MeasureTheory.volume U ≤ ENNReal.ofReal (3 / 40) := by
    have hB0_vol : MeasureTheory.volume B₀ ≤ ENNReal.ofReal (1 / 50) :=
      (volume_ball_addCircle_le 0).trans (ENNReal.ofReal_le_ofReal (by linarith))
    have hVk_vol : ∀ k : ℕ, MeasureTheory.volume (V k) ≤ ENNReal.ofReal ((1 / 200 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) := by
      intro k
      calc MeasureTheory.volume (V k)
          ≤ ∑ n ∈ (Finset.Icc 1 (2 * Xseq k)).filter (fun n => ℓ n = 1),
              MeasureTheory.volume (Metric.ball (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) (rseq k)) :=
            MeasureTheory.measure_biUnion_finset_le _ _
        _ ≤ ∑ _n ∈ (Finset.Icc 1 (2 * Xseq k)).filter (fun n => ℓ n = 1),
              ENNReal.ofReal (2 * rseq k) :=
            Finset.sum_le_sum (fun n _ => volume_ball_addCircle_le _)
        _ = (((Finset.Icc 1 (2 * Xseq k)).filter (fun n => ℓ n = 1)).card : ENNReal) *
              ENNReal.ofReal (2 * rseq k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal (2 * (Xseq k : ℝ) + 1) *
              ENNReal.ofReal (2 * (1 / (400 * (2 : ℝ) ^ (k + 1) * (2 * (Xseq k : ℝ) + 1)))) := by
            apply mul_le_mul'
            · have hcard : ((Finset.Icc 1 (2 * Xseq k)).filter (fun n => ℓ n = 1)).card ≤ 2 * Xseq k + 1 := by
                calc _ ≤ (Finset.Icc 1 (2 * Xseq k)).card := Finset.card_filter_le _ _
                  _ = 2 * Xseq k := by rw [Nat.card_Icc]; omega
                  _ ≤ 2 * Xseq k + 1 := Nat.le_succ _
              rw [← ENNReal.ofReal_natCast]
              exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hcard)
            · have hrle : rseq k ≤ 1 / (400 * (2 : ℝ) ^ (k + 1) * (2 * (Xseq k : ℝ) + 1)) :=
                min_le_left _ _
              exact ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal ((1 / 200 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hne1 : (2 * (Xseq k : ℝ) + 1) ≠ 0 := by positivity
            have hne2 : ((2 : ℝ) ^ (k + 1)) ≠ 0 := by positivity
            rw [one_div_pow]
            field_simp [hne1, hne2]
            ring
    have hsum_V : MeasureTheory.volume (⋃ k : ℕ, V k) ≤ ENNReal.ofReal (1 / 200) := by
      have htsum_eq : ∑' k : ℕ, ENNReal.ofReal ((1 / 200 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) =
          ENNReal.ofReal (1 / 200) := by
        have hsumm : Summable (fun k : ℕ => (1 / 200 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) := by
          have h1 : Summable (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) :=
            summable_geometric_of_lt_one (by norm_num) (by norm_num)
          have h2 : (fun k : ℕ => (1 / 200 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) =
              fun k => ((1 / 400 : ℝ)) * (1 / 2 : ℝ) ^ k := by
            ext k; rw [pow_succ]; ring
          rw [h2]
          exact h1.mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm]
        congr 1
        have h2 : (fun k : ℕ => (1 / 200 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) =
            fun k => (1 / 400 : ℝ) * (1 / 2 : ℝ) ^ k := by
          ext k; rw [pow_succ]; ring
        rw [h2, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      calc MeasureTheory.volume (⋃ k : ℕ, V k)
          ≤ ∑' k : ℕ, MeasureTheory.volume (V k) := MeasureTheory.measure_iUnion_le _
        _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 200 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) :=
            ENNReal.tsum_le_tsum hVk_vol
        _ = ENNReal.ofReal (1 / 200) := htsum_eq
    calc MeasureTheory.volume U
        ≤ MeasureTheory.volume B₀ + MeasureTheory.volume (⋃ k : ℕ, V k) :=
          MeasureTheory.measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 / 50) + ENNReal.ofReal (1 / 200) := add_le_add hB0_vol hsum_V
      _ = ENNReal.ofReal (1 / 50 + 1 / 200) := (ENNReal.ofReal_add (by norm_num) (by norm_num)).symm
      _ ≤ ENNReal.ofReal (3 / 40) := ENNReal.ofReal_le_ofReal (by norm_num)
  -- Property 4: Correlation ≥ 1/4 on both [1, Xseq k] and [Xseq k, 2 * Xseq k]
  have hcorr : ∀ k : ℕ, ∀ lo hi : ℕ,
      1 ≤ lo → hi ≤ 2 * Xseq k → hi - lo ≤ Xseq k →
      (19 : ℝ) / 40 * (Xseq k : ℝ) ≤ (((Finset.Icc lo hi).filter (fun n => ℓ n = 1)).card : ℝ) →
      (1 : ℝ) / 4 ≤ ((Xseq k : ℝ)⁻¹) * ∑ n ∈ Finset.Icc lo hi,
        U.indicator (fun _ => (1 : ℝ)) (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) * (ℓ n : ℝ) := by
    intro k lo hi hlo hhi hspan hgood
    have hXk1000 : 1000 ≤ Xseq k := hX_ge1000 k
    have hXk_pos : (0 : ℝ) < (Xseq k : ℝ) := by exact_mod_cast (by omega : 0 < Xseq k)
    -- Every n ∈ Icc lo hi with ℓ n = 1 lies in V k ⊆ U
    have hpos_in : ∀ n ∈ Finset.Icc lo hi, ℓ n = 1 →
        (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈ U := by
      intro n hn h1
      right
      refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨n, ?_, Metric.mem_ball_self (hrseq_pos k)⟩⟩
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨by omega, by omega⟩, h1⟩
    -- No n ∈ Icc lo hi with ℓ n = -1 lies in V j for j ≥ k
    have hneg_not_ge : ∀ n ∈ Finset.Icc lo hi, ℓ n = -1 → ∀ j ≥ k,
        (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∉ V j := by
      intro n hn hm1 j hj hmem
      simp only [V, Set.mem_iUnion, Finset.mem_filter, Finset.mem_Icc, Metric.mem_ball] at hmem
      obtain ⟨m, ⟨⟨hm1', hm2'⟩, hm_eq⟩, hdist⟩ := hmem
      have hne : m ≠ n := by intro h; subst h; omega
      have hXj : Xseq k ≤ Xseq j := hX_strict.monotone hj
      have hn_le : n ≤ 2 * Xseq j := by
        have := (Finset.mem_Icc.mp hn).2; omega
      have hn_ge : 1 ≤ n := by
        have := (Finset.mem_Icc.mp hn).1; omega
      have hr_le : rseq j ≤ sepM j :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hsep_ge : 2 * sepM j ≤ dist (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))
                                        (((m : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) := by
        rcases lt_or_gt_of_ne hne with hmn | hnm
        · rw [dist_comm]
          exact (hsepM j).2 m n hmn (by omega)
        · exact (hsepM j).2 n m hnm (by omega)
      linarith [(hsepM j).1]
    -- Count bad hits (ℓ n = -1 and n θ ∈ U)
    let bad := (Finset.Icc lo hi).filter
      (fun n => ℓ n = -1 ∧ (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈ U)
    have hbad_sub :
        bad ⊆ ((Finset.Icc lo hi).filter (fun n => (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈ B₀)) ∪
          (Finset.range k).biUnion (fun j =>
            ((Finset.Icc 1 (2 * Xseq j)).filter (fun m => ℓ m = 1)).biUnion (fun m =>
              (Finset.Icc lo hi).filter (fun n =>
                (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈
                  Metric.ball (((m : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) (rseq j)))) := by
      intro n hn
      simp only [bad, Finset.mem_filter] at hn
      rcases hn.2.2 with hB | hV
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn.1, hB⟩)
      · obtain ⟨j, hjV⟩ := Set.mem_iUnion.mp hV
        have hjk : j < k := by
          by_contra hge
          exact hneg_not_ge n hn.1 hn.2.1 j (not_lt.mp hge) hjV
        simp only [V, Set.mem_iUnion] at hjV
        obtain ⟨m, hm, hball⟩ := hjV
        apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjk, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨hn.1, hball⟩⟩
    have hbad_card : (bad.card : ℝ) ≤ (2 / 100 : ℝ) * (Xseq k : ℝ) + 1 := by
      have hB0_hits :
          (((Finset.Icc lo hi).filter
            (fun n : ℕ => (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈ B₀)).card : ℝ) ≤
            (Xseq k : ℝ) / 100 + 1 := by
        have h1 := ball_hits_le_of_gap (by norm_num : 1 ≤ 100) hr₀_gap 0 lo hi
        have h2 : (hi - lo) / 100 ≤ Xseq k / 100 := Nat.div_le_div_right hspan
        have h3 : ((Xseq k / 100 : ℕ) : ℝ) ≤ (Xseq k : ℝ) / 100 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
          exact_mod_cast Nat.div_mul_le_self (Xseq k) 100
        have h4 : (((Finset.Icc lo hi).filter
            (fun n : ℕ => (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈ B₀)).card : ℝ) ≤
            ((Xseq k / 100 : ℕ) : ℝ) + 1 := by exact_mod_cast (h1.trans (Nat.add_le_add_right h2 1))
        linarith
      have hVj_hits : ∀ j ∈ Finset.range k,
          ((((Finset.Icc 1 (2 * Xseq j)).filter (fun m => ℓ m = 1)).biUnion (fun m =>
            (Finset.Icc lo hi).filter (fun n : ℕ =>
              (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈
                Metric.ball (((m : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) (rseq j)))).card : ℝ) ≤
            (Xseq k : ℝ) / (200 * (2 : ℝ) ^ (j + 1)) + ((2 * Xseq j + 1 : ℕ) : ℝ) := by
        intro j _
        have hrgap : ∀ a b : ℕ, a < b → b - a < Mseq j →
            2 * rseq j ≤ dist (((a : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))
                              (((b : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) := by
          intro a b hab hlt
          have hrle : rseq j ≤ gapM j := le_trans (min_le_right _ _) (min_le_left _ _)
          linarith [(hgapM j).2 a b hab hlt]
        have hbi_le :
            ((((Finset.Icc 1 (2 * Xseq j)).filter (fun m => ℓ m = 1)).biUnion (fun m =>
              (Finset.Icc lo hi).filter (fun n : ℕ =>
                (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈
                  Metric.ball (((m : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) (rseq j)))).card : ℝ) ≤
            (((Finset.Icc 1 (2 * Xseq j)).filter (fun m => ℓ m = 1)).card : ℝ) *
              (((Xseq k / Mseq j : ℕ) : ℝ) + 1) := by
          have hnat :
              (((Finset.Icc 1 (2 * Xseq j)).filter (fun m => ℓ m = 1)).biUnion (fun m =>
                (Finset.Icc lo hi).filter (fun n : ℕ =>
                  (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈
                    Metric.ball (((m : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) (rseq j)))).card ≤
              ((Finset.Icc 1 (2 * Xseq j)).filter (fun m => ℓ m = 1)).card * (Xseq k / Mseq j + 1) := by
            calc _ ≤ ∑ m ∈ (Finset.Icc 1 (2 * Xseq j)).filter (fun m => ℓ m = 1),
                  ((Finset.Icc lo hi).filter (fun n : ℕ =>
                    (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈
                      Metric.ball (((m : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) (rseq j))).card :=
                Finset.card_biUnion_le
              _ ≤ ∑ _m ∈ (Finset.Icc 1 (2 * Xseq j)).filter (fun m => ℓ m = 1),
                  (Xseq k / Mseq j + 1) := by
                apply Finset.sum_le_sum; intro m _
                exact (ball_hits_le_of_gap (hMseq_pos j) hrgap _ lo hi).trans
                  (Nat.add_le_add_right (Nat.div_le_div_right hspan) 1)
              _ = _ := by rw [Finset.sum_const, smul_eq_mul]
          exact_mod_cast hnat
        have hcard_j : (((Finset.Icc 1 (2 * Xseq j)).filter (fun m => ℓ m = 1)).card : ℝ) ≤
            ((2 * Xseq j + 1 : ℕ) : ℝ) := by
          have : ((Finset.Icc 1 (2 * Xseq j)).filter (fun m => ℓ m = 1)).card ≤ 2 * Xseq j + 1 := by
            calc _ ≤ (Finset.Icc 1 (2 * Xseq j)).card := Finset.card_filter_le _ _
              _ = 2 * Xseq j := by rw [Nat.card_Icc]; omega
              _ ≤ 2 * Xseq j + 1 := Nat.le_succ _
          exact_mod_cast this
        have hdiv_j : ((Xseq k / Mseq j : ℕ) : ℝ) ≤ (Xseq k : ℝ) / (Mseq j : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (by have := hMseq_pos j; omega : 0 < Mseq j))]
          exact_mod_cast Nat.div_mul_le_self (Xseq k) (Mseq j)
        have hmul_j :
            ((2 * Xseq j + 1 : ℕ) : ℝ) * ((Xseq k : ℝ) / (Mseq j : ℝ)) =
              (Xseq k : ℝ) / (200 * (2 : ℝ) ^ (j + 1)) := by
          dsimp only [Mseq]
          push_cast
          have hne : (2 * (Xseq j : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hne]
        have hstep1 :
            (((Finset.Icc 1 (2 * Xseq j)).filter (fun m => ℓ m = 1)).card : ℝ) *
              (((Xseq k / Mseq j : ℕ) : ℝ) + 1) ≤
            ((2 * Xseq j + 1 : ℕ) : ℝ) * ((Xseq k : ℝ) / (Mseq j : ℝ) + 1) :=
          mul_le_mul hcard_j (by linarith) (by positivity) (by positivity)
        calc _ ≤ ((2 * Xseq j + 1 : ℕ) : ℝ) * ((Xseq k : ℝ) / (Mseq j : ℝ) + 1) := hbi_le.trans hstep1
          _ = ((2 * Xseq j + 1 : ℕ) : ℝ) * ((Xseq k : ℝ) / (Mseq j : ℝ)) +
                ((2 * Xseq j + 1 : ℕ) : ℝ) := by ring
          _ = (Xseq k : ℝ) / (200 * (2 : ℝ) ^ (j + 1)) + ((2 * Xseq j + 1 : ℕ) : ℝ) := by rw [hmul_j]
      have hgeom : ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (j + 1))⁻¹ ≤ 1 := by
        have h1 : ∀ j, ((2 : ℝ) ^ (j + 1))⁻¹ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
          intro j; rw [pow_succ, one_div_pow]; ring
        simp_rw [h1, ← Finset.mul_sum]
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
        have heq : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ k := by ring
        linarith
      have hprev_r : ∑ j ∈ Finset.range k, ((2 * Xseq j + 1 : ℕ) : ℝ) ≤ (Xseq k : ℝ) / 200 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 200), mul_comm]
        have hnat := hX_prev_sum k
        exact_mod_cast hnat
      have hcard_union :
          (bad.card : ℝ) ≤
            (((Finset.Icc lo hi).filter
              (fun n : ℕ => (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈ B₀)).card : ℝ) +
            ∑ j ∈ Finset.range k,
              ((((Finset.Icc 1 (2 * Xseq j)).filter (fun m => ℓ m = 1)).biUnion (fun m =>
                (Finset.Icc lo hi).filter (fun n : ℕ =>
                  (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈
                    Metric.ball (((m : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) (rseq j)))).card : ℝ) := by
        have hnat : bad.card ≤
            ((Finset.Icc lo hi).filter
              (fun n : ℕ => (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈ B₀)).card +
            ∑ j ∈ Finset.range k,
              (((Finset.Icc 1 (2 * Xseq j)).filter (fun m => ℓ m = 1)).biUnion (fun m =>
                (Finset.Icc lo hi).filter (fun n : ℕ =>
                  (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈
                    Metric.ball (((m : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) (rseq j)))).card :=
          (Finset.card_le_card hbad_sub).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
        exact_mod_cast hnat
      have hsum_V_le :
          ∑ j ∈ Finset.range k,
            ((((Finset.Icc 1 (2 * Xseq j)).filter (fun m => ℓ m = 1)).biUnion (fun m =>
              (Finset.Icc lo hi).filter (fun n : ℕ =>
                (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈
                  Metric.ball (((m : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) (rseq j)))).card : ℝ) ≤
            (Xseq k : ℝ) / 100 := by
        calc _ ≤ ∑ j ∈ Finset.range k,
              ((Xseq k : ℝ) / (200 * (2 : ℝ) ^ (j + 1)) + ((2 * Xseq j + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hVj_hits
          _ = (Xseq k : ℝ) / 200 * (∑ j ∈ Finset.range k, ((2 : ℝ) ^ (j + 1))⁻¹) +
                ∑ j ∈ Finset.range k, ((2 * Xseq j + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl; intro j _; ring
          _ ≤ (Xseq k : ℝ) / 200 * 1 + (Xseq k : ℝ) / 200 := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left hgeom (by positivity)
            · exact hprev_r
          _ = (Xseq k : ℝ) / 100 := by ring
      linarith
    -- Now compute the exact sum of indicator * ℓ over Icc lo hi
    have hsum_eq :
        ∑ n ∈ Finset.Icc lo hi,
          U.indicator (fun _ => (1 : ℝ)) (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) * (ℓ n : ℝ) =
        (((Finset.Icc lo hi).filter (fun n => ℓ n = 1)).card : ℝ) - (bad.card : ℝ) := by
      have hpt : ∀ n ∈ Finset.Icc lo hi,
          U.indicator (fun _ => (1 : ℝ)) (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) * (ℓ n : ℝ) =
            (if ℓ n = 1 then (1 : ℝ) else 0) -
            (if ℓ n = -1 ∧ (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈ U then (1 : ℝ) else 0) := by
        intro n hn
        rcases hℓ n with h1 | hm1
        · have hmem := hpos_in n hn h1
          rw [Set.indicator_of_mem hmem, h1]
          simp
        · by_cases hmem : (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈ U
          · rw [Set.indicator_of_mem hmem, hm1]
            simp only [hmem, and_true, ↓reduceIte]
            norm_num
          · rw [Set.indicator_of_notMem hmem, hm1]
            simp only [hmem, and_false, ↓reduceIte]
            norm_num
      calc _ = ∑ n ∈ Finset.Icc lo hi,
            ((if ℓ n = 1 then (1 : ℝ) else 0) -
              (if ℓ n = -1 ∧ (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈ U then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl hpt
        _ = (∑ n ∈ Finset.Icc lo hi, if ℓ n = 1 then (1 : ℝ) else 0) -
            (∑ n ∈ Finset.Icc lo hi,
              if ℓ n = -1 ∧ (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) ∈ U then (1 : ℝ) else 0) :=
          Finset.sum_sub_distrib _ _
        _ = (((Finset.Icc lo hi).filter (fun n => ℓ n = 1)).card : ℝ) - (bad.card : ℝ) := by
          dsimp only [bad]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
            Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq, inv_mul_eq_div, le_div_iff₀ hXk_pos]
    have h1000r : (1000 : ℝ) ≤ (Xseq k : ℝ) := by exact_mod_cast hXk1000
    linarith
  refine ⟨U, hU_open, h0_mem, hU_vol, ?_⟩
  intro N
  refine ⟨Xseq N, hX_ge_id N, by have := hX_ge1000 N; omega, ?_, ?_⟩
  · exact hcorr N 1 (Xseq N) le_rfl (by omega) (by omega) (hX_bal N).1
  · exact hcorr N (Xseq N) (2 * Xseq N) (by have := hX_ge1000 N; omega) le_rfl (by omega) (hX_bal N).2

/-! ### 4. Nilpotent Polynomial Expansion and Metric Urysohn Separator -/

private lemma nilpotent_pow_expansion (R : Type*) [Ring R] (a : R) (d : ℕ) (hd : (a - 1) ^ d = 0) :
    ∀ h : ℕ, a ^ h = ∑ j ∈ Finset.range d, (Nat.choose h j : R) * (a - 1) ^ j := by
  intro h
  have ha : a = (a - 1) + 1 := by abel
  conv_lhs => rw [ha]
  rw [Commute.add_pow (Commute.one_right (a - 1)) h]
  simp only [one_pow, mul_one]
  have hzero : ∀ j : ℕ, d ≤ j → (a - 1) ^ j = 0 := by
    intro j hj
    rw [show j = d + (j - d) by omega, pow_add, hd, zero_mul]
  have hcomm : ∀ j : ℕ, (a - 1) ^ j * (Nat.choose h j : R) = (Nat.choose h j : R) * (a - 1) ^ j := by
    intro j
    exact (Nat.cast_commute (Nat.choose h j) ((a - 1) ^ j)).symm
  simp_rw [hcomm]
  by_cases hle : d ≤ h + 1
  · symm
    apply Finset.sum_subset (Finset.range_mono hle)
    intro j _ hnot
    have hdj : d ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hnot)
    rw [hzero j hdj, mul_zero]
  · apply Finset.sum_subset (Finset.range_mono (by omega : h + 1 ≤ d))
    intro j _ hnot
    have hgt : h < j := by
      have : ¬ j < h + 1 := by simpa [Finset.mem_range] using hnot
      omega
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]

private lemma metric_urysohn_separator (Y : Type*) [MetricSpace Y] (F₀ F₁ : Set Y)
    (hF₀ : IsClosed F₀) (hF₁ : IsClosed F₁) (hdisj : Disjoint F₀ F₁) :
    ∃ g : Y → ℝ, Continuous g ∧ (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧
      (∀ y ∈ F₀, g y = 0) ∧ (∀ y ∈ F₁, g y = 1) := by
  obtain ⟨f, hf0, hf1, hrange⟩ := exists_continuous_zero_one_of_isClosed hF₀ hF₁ hdisj
  exact ⟨f, f.continuous, fun y => hrange y, fun y hy => hf0 hy, fun y hy => hf1 hy⟩

/-! ### 5. Target 4 Assembly -/

/-- **Target 4 (Proposition 1.7(1)–(3) abstract mean-zero sign reductions & Corollary 1.5(2)–(3) core — Unconditional).** -/
public theorem target4_return_window_obstructions_prop17 :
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
        (∀ y ∈ F₀, g y = 0) ∧ (∀ y ∈ F₁, g y = 1)) :=
  ⟨prop17_part1, prop17_part2, prop17_part3, nilpotent_pow_expansion, metric_urysohn_separator⟩

end BeattyChowlaElliott
