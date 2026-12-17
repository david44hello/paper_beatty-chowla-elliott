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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Target 1 — Collision-Free Divisor Sampling and Entropy Deficit

Proves `target1_collision_freeness_and_entropy_deficit` unconditionally from Mathlib:
- Section 2.1 Eq. (2.2): uniform Beatty preimage multiplicity `M_{c, C}`;
- Section 3.2 Eq. (3.26): inverse-branch reduction `n = ⌊m / α₀⌋ + c_ν`;
- Lemma 3.2(1)–(2): relative offset bound (Eq. 3.10), squarefree divisibility equivalence,
  and exact collision-freeness across distinct equal-size squarefree divisors (Eq. 3.9);
- Lemma 3.4(1): fixed rational-ratio prime exclusion for `p > b(C + 1)`;
- Lemma 3.3: exact binary entropy quadratic deficit `b² / 2 ≤ log 2 - h₂((1 + b) / 2)`;
- Lemma 3.5 Eq. (3.27): finite-alphabet Gibbs entropy comparison `H(P) ≤ C H(Q)`;
- Proposition 3.1 Eqs. (3.18), (3.25): sampling ratio `[1/3, 2/3]` and exponent decay.
-/

namespace BeattyChowlaElliott

open scoped BigOperators

/-! ### 1. Preimage Multiplicity (Eq. 2.2) and Inverse-Branch Reduction (Eq. 3.26) -/

private lemma preimage_multiplicity_bound (c C α β : ℝ) (e : ℕ → ℤ) (N : ℕ) (m : ℤ)
    (hc : 0 < c) (hα : c ≤ α) (hβ : |β| ≤ C) (he : ∀ n, |(e n : ℝ)| ≤ C) :
    ((Finset.Icc 1 N).filter (fun n => perturbedBeatty α β e n = m)).card ≤
      multiplicityBound c C := by
  set S := (Finset.Icc 1 N).filter (fun n => perturbedBeatty α β e n = m)
  by_cases hne : S.Nonempty
  · set n₁ := S.min' hne
    set n₂ := S.max' hne
    have hn₁_mem : n₁ ∈ S := Finset.min'_mem S hne
    have hn₂_mem : n₂ ∈ S := Finset.max'_mem S hne
    have hsub : S ⊆ Finset.Icc n₁ n₂ := by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S n hn, Finset.le_max' S n hn⟩
    have hcard : S.card ≤ n₂ - n₁ + 1 := by
      calc S.card ≤ (Finset.Icc n₁ n₂).card := Finset.card_le_card hsub
        _ = n₂ + 1 - n₁ := Nat.card_Icc n₁ n₂
        _ = n₂ - n₁ + 1 := by
            have : n₁ ≤ n₂ := Finset.min'_le S n₂ hn₂_mem
            omega
    have hm₁ : perturbedBeatty α β e n₁ = m := (Finset.mem_filter.mp hn₁_mem).2
    have hm₂ : perturbedBeatty α β e n₂ = m := (Finset.mem_filter.mp hn₂_mem).2
    have hle : n₁ ≤ n₂ := Finset.min'_le S n₂ hn₂_mem
    have hC0 : 0 ≤ C := le_trans (abs_nonneg β) hβ
    have hfl₁ : ((⌊α * (n₁ : ℝ) + β⌋ : ℤ) : ℝ) ≤ α * (n₁ : ℝ) + β := Int.floor_le _
    have hfl₂ : α * (n₂ : ℝ) + β - 1 < ((⌊α * (n₂ : ℝ) + β⌋ : ℤ) : ℝ) := by
      linarith [Int.lt_floor_add_one (α * (n₂ : ℝ) + β)]
    have heq : ((⌊α * (n₂ : ℝ) + β⌋ : ℤ) : ℝ) - ((⌊α * (n₁ : ℝ) + β⌋ : ℤ) : ℝ) =
        (e n₁ : ℝ) - (e n₂ : ℝ) := by
      have h1 : perturbedBeatty α β e n₂ = perturbedBeatty α β e n₁ := hm₂.trans hm₁.symm
      unfold perturbedBeatty at h1
      have h2 : (⌊α * (n₂ : ℝ) + β⌋ : ℝ) + (e n₂ : ℝ) = (⌊α * (n₁ : ℝ) + β⌋ : ℝ) + (e n₁ : ℝ) := by
        exact_mod_cast h1
      linarith
    have hediff : (e n₁ : ℝ) - (e n₂ : ℝ) ≤ 2 * C := by
      have h1 := (abs_le.mp (he n₁)).2
      have h2 := (abs_le.mp (he n₂)).1
      linarith
    have hdiff_lt : α * ((n₂ - n₁ : ℕ) : ℝ) < 2 * C + 1 := by
      rw [Nat.cast_sub hle]
      linarith
    have hc_diff : c * ((n₂ - n₁ : ℕ) : ℝ) < 2 * C + 1 := by
      have hnn : (0 : ℝ) ≤ ((n₂ - n₁ : ℕ) : ℝ) := by positivity
      calc c * ((n₂ - n₁ : ℕ) : ℝ) ≤ α * ((n₂ - n₁ : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hα hnn
        _ < 2 * C + 1 := hdiff_lt
    have hnat_le : n₂ - n₁ ≤ Nat.floor ((2 * C + 1) / c) := by
      apply Nat.le_floor
      rw [le_div_iff₀ hc]
      linarith
    unfold multiplicityBound
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma inverse_branch_reduction (c C α₀ β₀ : ℝ) (e₀ : ℕ → ℤ) (n : ℕ) (m : ℤ)
    (hc : 0 < c) (hα : c ≤ α₀) (hβ : |β₀| ≤ C) (he : |(e₀ n : ℝ)| ≤ C)
    (hm : perturbedBeatty α₀ β₀ e₀ n = m) :
    ∃ cν : ℤ,
      |(cν : ℝ)| ≤ 1 + ((Nat.ceil ((2 * C + 1) / c) : ℕ) : ℝ) ∧
      (n : ℤ) = ⌊(m : ℝ) / α₀⌋ + cν := by
  refine ⟨(n : ℤ) - ⌊(m : ℝ) / α₀⌋, ?_, by ring⟩
  have hα0 : 0 < α₀ := lt_of_lt_of_le hc hα
  have hm_cast : (m : ℝ) = ((⌊α₀ * (n : ℝ) + β₀⌋ : ℤ) : ℝ) + (e₀ n : ℝ) := by
    rw [← hm]; unfold perturbedBeatty; push_cast; ring
  have hfl_le : ((⌊α₀ * (n : ℝ) + β₀⌋ : ℤ) : ℝ) ≤ α₀ * (n : ℝ) + β₀ := Int.floor_le _
  have hfl_lt : α₀ * (n : ℝ) + β₀ - 1 < ((⌊α₀ * (n : ℝ) + β₀⌋ : ℤ) : ℝ) := by
    linarith [Int.lt_floor_add_one (α₀ * (n : ℝ) + β₀)]
  have hβ_bd := abs_le.mp hβ
  have he_bd := abs_le.mp he
  have hdiff : |(n : ℝ) - (m : ℝ) / α₀| ≤ (2 * C + 1) / c := by
    have hmul : |α₀ * (n : ℝ) - (m : ℝ)| ≤ 2 * C + 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hdiv : |(n : ℝ) - (m : ℝ) / α₀| = |α₀ * (n : ℝ) - (m : ℝ)| / α₀ := by
      have h1 : (n : ℝ) - (m : ℝ) / α₀ = (α₀ * (n : ℝ) - (m : ℝ)) / α₀ := by
        field_simp [ne_of_gt hα0]
      rw [h1, abs_div, abs_of_pos hα0]
    rw [hdiv]
    calc |α₀ * (n : ℝ) - (m : ℝ)| / α₀ ≤ (2 * C + 1) / α₀ :=
          div_le_div_of_nonneg_right hmul (le_of_lt hα0)
      _ ≤ (2 * C + 1) / c := by
          have hC0 : 0 ≤ C := le_trans (abs_nonneg β₀) hβ
          exact div_le_div_of_nonneg_left (by linarith) hc hα
  have hfr_le : |(m : ℝ) / α₀ - ((⌊(m : ℝ) / α₀⌋ : ℤ) : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith [Int.floor_le ((m : ℝ) / α₀)]
    · linarith [Int.lt_floor_add_one ((m : ℝ) / α₀)]
  have htri : |(((n : ℤ) - ⌊(m : ℝ) / α₀⌋ : ℤ) : ℝ)| ≤
      |(n : ℝ) - (m : ℝ) / α₀| + |(m : ℝ) / α₀ - ((⌊(m : ℝ) / α₀⌋ : ℤ) : ℝ)| := by
    have hsplit : (((n : ℤ) - ⌊(m : ℝ) / α₀⌋ : ℤ) : ℝ) =
        ((n : ℝ) - (m : ℝ) / α₀) + ((m : ℝ) / α₀ - ((⌊(m : ℝ) / α₀⌋ : ℤ) : ℝ)) := by
      push_cast; ring
    rw [hsplit]
    exact abs_add_le _ _
  have hceil : (2 * C + 1) / c ≤ ((Nat.ceil ((2 * C + 1) / c) : ℕ) : ℝ) := Nat.le_ceil _
  linarith

/-! ### 2. Lemma 3.2(1)–(2) and Lemma 3.4(1) -/

private lemma offset_bound_lem32 (C Cρ ρ : ℝ) (H Q d i : ℕ) (x m y : ℤ)
    (hC : 0 ≤ C) (hρ0 : 0 < ρ) (hρ : ρ ≤ Cρ) (hH : 1 ≤ H) (hQ : 1 ≤ Q)
    (hd : (d : ℝ) ≤ 2 * (Q : ℝ)) (hi : (i : ℝ) ≤ (H : ℝ))
    (hdm : (d : ℤ) * m = x + (i : ℤ)) (hy : |(y : ℝ) - ρ * (m : ℝ)| ≤ C + 1) :
    |(((d : ℤ) * y - ⌊ρ * (x : ℝ)⌋ : ℤ) : ℝ)| ≤
      (2 * C + Cρ + 3) * ((H : ℝ) + (Q : ℝ)) := by
  have hdm_r : (d : ℝ) * (m : ℝ) = (x : ℝ) + (i : ℝ) := by exact_mod_cast hdm
  have hsplit : (((d : ℤ) * y - ⌊ρ * (x : ℝ)⌋ : ℤ) : ℝ) =
      (d : ℝ) * ((y : ℝ) - ρ * (m : ℝ)) + ρ * (i : ℝ) + (ρ * (x : ℝ) - ((⌊ρ * (x : ℝ)⌋ : ℤ) : ℝ)) := by
    push_cast
    linear_combination ρ * hdm_r
  have hfr : |ρ * (x : ℝ) - ((⌊ρ * (x : ℝ)⌋ : ℤ) : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith [Int.floor_le (ρ * (x : ℝ))]
    · linarith [Int.lt_floor_add_one (ρ * (x : ℝ))]
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hCρ0 : 0 ≤ Cρ := le_trans (le_of_lt hρ0) hρ
  calc |(((d : ℤ) * y - ⌊ρ * (x : ℝ)⌋ : ℤ) : ℝ)|
      ≤ |(d : ℝ) * ((y : ℝ) - ρ * (m : ℝ))| + |ρ * (i : ℝ)| +
          |ρ * (x : ℝ) - ((⌊ρ * (x : ℝ)⌋ : ℤ) : ℝ)| := by
        rw [hsplit]
        linarith [abs_add_le ((d : ℝ) * ((y : ℝ) - ρ * (m : ℝ)) + ρ * (i : ℝ))
            (ρ * (x : ℝ) - ((⌊ρ * (x : ℝ)⌋ : ℤ) : ℝ)),
          abs_add_le ((d : ℝ) * ((y : ℝ) - ρ * (m : ℝ))) (ρ * (i : ℝ))]
    _ ≤ (d : ℝ) * (C + 1) + ρ * (i : ℝ) + 1 := by
        have h1 : |(d : ℝ) * ((y : ℝ) - ρ * (m : ℝ))| = (d : ℝ) * |(y : ℝ) - ρ * (m : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
        have h2 : |ρ * (i : ℝ)| = ρ * (i : ℝ) := by
          rw [abs_mul, abs_of_pos hρ0, abs_of_nonneg (Nat.cast_nonneg i)]
        rw [h1, h2]
        gcongr
    _ ≤ (2 * (Q : ℝ)) * (C + 1) + Cρ * (H : ℝ) + 1 := by
        gcongr
    _ ≤ (2 * C + Cρ + 3) * ((H : ℝ) + (Q : ℝ)) := by
        nlinarith

private lemma squarefree_div_dvd_iff (p d v : ℕ) (hp : Nat.Prime p)
    (hd_sf : Squarefree d) (hdv : d ∣ v) :
    p ∣ (v / d) ↔ (p ∣ d ∧ p ^ 2 ∣ v) ∨ (¬ (p ∣ d) ∧ p ∣ v) := by
  have hd_ne : d ≠ 0 := by
    intro h0; subst h0; exact not_squarefree_zero hd_sf
  obtain ⟨k, rfl⟩ := hdv
  rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hd_ne)]
  by_cases hpd : p ∣ d
  · constructor
    · intro hpk
      left
      refine ⟨hpd, ?_⟩
      rw [sq]
      exact mul_dvd_mul hpd hpk
    · rintro (⟨_, hp2⟩ | ⟨hnot, _⟩)
      · obtain ⟨d', rfl⟩ := hpd
        have hnd' : ¬ (p ∣ d') := by
          intro hd'
          have : p * p ∣ p * d' := mul_dvd_mul_left p hd'
          exact hp.not_isUnit (hd_sf p this)
        have h1 : p * p ∣ p * (d' * k) := by simpa [sq, mul_assoc] using hp2
        have h2 : p ∣ d' * k := (mul_dvd_mul_iff_left hp.ne_zero).mp h1
        exact (hp.dvd_mul.mp h2).resolve_left hnd'
      · exact absurd hpd hnot
  · constructor
    · intro hpk
      right
      exact ⟨hpd, dvd_mul_of_dvd_right hpk d⟩
    · rintro (⟨h1, _⟩ | ⟨_, hdk⟩)
      · exact absurd h1 hpd
      · exact (hp.dvd_mul.mp hdk).resolve_left hpd

private lemma collision_freeness_lem32 (S P₁ P₂ : Finset ℕ) (v y₁ y₂ : ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hP₁ : P₁ ⊆ S) (hP₂ : P₂ ⊆ S)
    (hcard : P₁.card = P₂.card) (hne : P₁ ≠ P₂)
    (hd₁ : (∏ p ∈ P₁, p) ∣ v) (hd₂ : (∏ p ∈ P₂, p) ∣ v)
    (hy : (∏ p ∈ P₁, p) * y₁ = (∏ p ∈ P₂, p) * y₂) :
    ∃ p ∈ S, p ∣ (v / ∏ q ∈ P₁, q) ∧ p ∣ y₁ := by
  have hnsub : ¬ (P₂ ⊆ P₁) := by
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
  rw [Finset.not_subset] at hnsub
  obtain ⟨p, hpP₂, hpP₁⟩ := hnsub
  have hpS : p ∈ S := hP₂ hpP₂
  have hp_prime : Nat.Prime p := hS p hpS
  have hp_dvd_P₂ : p ∣ ∏ q ∈ P₂, q := Finset.dvd_prod_of_mem _ hpP₂
  have hp_ndvd_P₁ : ¬ (p ∣ ∏ q ∈ P₁, q) := by
    intro hdvd
    rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hdvd
    obtain ⟨q, hqP₁, hpq⟩ := hdvd
    have hq_prime : Nat.Prime q := hS q (hP₁ hqP₁)
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
    exact hpP₁ (heq ▸ hqP₁)
  refine ⟨p, hpS, ?_, ?_⟩
  · have hv_eq : (∏ q ∈ P₁, q) * (v / ∏ q ∈ P₁, q) = v := Nat.mul_div_cancel' hd₁
    have hpv : p ∣ v := dvd_trans hp_dvd_P₂ hd₂
    rw [← hv_eq] at hpv
    exact (hp_prime.dvd_mul.mp hpv).resolve_left hp_ndvd_P₁
  · have hpy : p ∣ (∏ q ∈ P₁, q) * y₁ := by
      rw [hy]
      exact dvd_mul_of_dvd_left hp_dvd_P₂ y₂
    exact (hp_prime.dvd_mul.mp hpy).resolve_left hp_ndvd_P₁

private lemma rational_ratio_exclusion_lem34 (a b p : ℕ) (C : ℝ) (m y : ℤ)
    (hb : 0 < b) (_hC : 0 ≤ C) (_hp : Nat.Prime p) (hp_gt : ((b : ℝ) * (C + 1)) < (p : ℝ))
    (hy : |(y : ℝ) - ((a : ℝ) / (b : ℝ)) * (m : ℝ)| ≤ C + 1)
    (hne : (b : ℤ) * y ≠ (a : ℤ) * m) :
    ¬ ((p : ℤ) ∣ m ∧ (p : ℤ) ∣ y) := by
  rintro ⟨hpm, hpy⟩
  have hpdvd : (p : ℤ) ∣ (b : ℤ) * y - (a : ℤ) * m :=
    dvd_sub (dvd_mul_of_dvd_right hpy _) (dvd_mul_of_dvd_right hpm _)
  have hnz : (b : ℤ) * y - (a : ℤ) * m ≠ 0 := sub_ne_zero.mpr hne
  have hple : (p : ℤ) ≤ |(b : ℤ) * y - (a : ℤ) * m| := by
    apply Int.le_of_dvd (abs_pos.mpr hnz)
    rcases le_or_gt 0 ((b : ℤ) * y - (a : ℤ) * m) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h]; exact dvd_neg.mpr hpdvd
  have hple_r : (p : ℝ) ≤ |(b : ℝ) * (y : ℝ) - (a : ℝ) * (m : ℝ)| := by exact_mod_cast hple
  have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
  have hrewrite : (b : ℝ) * (y : ℝ) - (a : ℝ) * (m : ℝ) =
      (b : ℝ) * ((y : ℝ) - ((a : ℝ) / (b : ℝ)) * (m : ℝ)) := by
    field_simp [ne_of_gt hb0]
  rw [hrewrite, abs_mul, abs_of_pos hb0] at hple_r
  have hbd : (b : ℝ) * |(y : ℝ) - ((a : ℝ) / (b : ℝ)) * (m : ℝ)| ≤ (b : ℝ) * (C + 1) :=
    mul_le_mul_of_nonneg_left hy (le_of_lt hb0)
  linarith

/-! ### 3. Lemma 3.3 Binary Entropy Deficit, Lemma 3.5 Gibbs Bound, and Prop. 3.1 Ratios -/

private lemma binary_entropy_deficit_lem33 (b : ℝ) (hb1 : -1 ≤ b) (hb2 : b ≤ 1) :
    b ^ 2 / 2 ≤ Real.log 2 - binaryEntropy ((1 + b) / 2) := by
  by_cases h1 : b = 1
  · subst h1
    unfold binaryEntropy entropyTerm
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    norm_num
    linarith
  by_cases hm1 : b = -1
  · subst hm1
    unfold binaryEntropy entropyTerm
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    norm_num
    linarith
  have hlt1 : -1 < b := lt_of_le_of_ne hb1 (Ne.symm hm1)
  have hlt2 : b < 1 := lt_of_le_of_ne hb2 h1
  -- On `(-1, 1)`, simplify `log 2 - binaryEntropy ((1 + b) / 2)`
  have hsimp : ∀ x : ℝ, -1 < x → x < 1 →
      Real.log 2 - binaryEntropy ((1 + x) / 2) =
        ((1 + x) / 2) * Real.log (1 + x) + ((1 - x) / 2) * Real.log (1 - x) := by
    intro x hx1 hx2
    unfold binaryEntropy entropyTerm
    have hp1 : 0 < (1 + x) / 2 := by linarith
    have hp2 : 0 < (1 - x) / 2 := by linarith
    have h1x : 0 < 1 + x := by linarith
    have h2x : 0 < 1 - x := by linarith
    have heq2 : 1 - (1 + x) / 2 = (1 - x) / 2 := by ring
    rw [heq2]
    simp only [not_le.mpr hp1, not_le.mpr hp2, ite_false]
    rw [Real.log_div (ne_of_gt h1x) (by norm_num), Real.log_div (ne_of_gt h2x) (by norm_num)]
    ring
  rw [hsimp b hlt1 hlt2]
  -- Define `g(x) = ((1+x)/2) log(1+x) + ((1-x)/2) log(1-x) - x²/2`
  let g : ℝ → ℝ := fun x =>
    ((1 + x) / 2) * Real.log (1 + x) + ((1 - x) / 2) * Real.log (1 - x) - x ^ 2 / 2
  let dg : ℝ → ℝ := fun x => (1 / 2) * Real.log (1 + x) - (1 / 2) * Real.log (1 - x) - x
  have hdg : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g (dg x) x := by
    intro x hx
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have hx2 : 1 - x ≠ 0 := by linarith [hx.2]
    have h1 : HasDerivAt (fun t => (1 + t) / 2) (1 / 2) x := by
      simpa using ((hasDerivAt_id x).const_add 1).div_const 2
    have h2 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
      have := ((hasDerivAt_id x).const_add 1).log hx1
      simpa [one_div] using this
    have h3 : HasDerivAt (fun t => (1 - t) / 2) (-1 / 2) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).div_const 2
    have h4 : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - x)) x := by
      have := ((hasDerivAt_id x).const_sub 1).log hx2
      simpa [neg_div] using this
    have h5 : HasDerivAt (fun t => t ^ 2 / 2) x x := by
      have := ((hasDerivAt_pow 2 x).div_const 2)
      convert this using 1; ring
    have hprod1 := h1.mul h2
    have hprod2 := h3.mul h4
    convert (hprod1.add hprod2).sub h5 using 1
    dsimp [dg]
    field_simp [hx1, hx2]
    ring
  have hddg : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt dg (x ^ 2 / (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have hx2 : 1 - x ≠ 0 := by linarith [hx.2]
    have hsq : 1 - x ^ 2 ≠ 0 := by
      have : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
      rw [this]; exact mul_ne_zero hx2 hx1
    have h1 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
      have := ((hasDerivAt_id x).const_add 1).log hx1
      simpa [one_div] using this
    have h2 : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - x)) x := by
      have := ((hasDerivAt_id x).const_sub 1).log hx2
      simpa [neg_div] using this
    have h3 : HasDerivAt (fun t => (1 / 2) * Real.log (1 + t) - (1 / 2) * Real.log (1 - t) - t)
        ((1 / 2) * (1 / (1 + x)) - (1 / 2) * (-1 / (1 - x)) - 1) x :=
      ((h1.const_mul (1 / 2)).sub (h2.const_mul (1 / 2))).sub (hasDerivAt_id x)
    convert h3 using 1
    field_simp [hx1, hx2, hsq]
    ring
  have hdg_mono : MonotoneOn dg (Set.Ioo (-1 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo (-1 : ℝ) 1)
    · exact fun x hx => (hddg x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hddg x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := interior_subset hx
      rw [(hddg x hx').deriv]
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      exact div_nonneg (sq_nonneg x) (le_of_lt hden)
  have hdg0 : dg 0 = 0 := by simp [dg]
  have hg0 : g 0 = 0 := by simp [g]
  suffices hge : 0 ≤ g b by dsimp [g] at hge; linarith
  rcases le_or_gt 0 b with hb0 | hb0
  · have hmono : MonotoneOn g (Set.Icc 0 b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      · intro x hx
        have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        exact (hdg x hx').continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        exact (hdg x hx').differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [(hdg x hx').deriv, ← hdg0]
        exact hdg_mono ⟨by norm_num, by norm_num⟩ hx' (le_of_lt hx.1)
    rw [← hg0]
    exact hmono ⟨le_rfl, hb0⟩ ⟨hb0, le_rfl⟩ hb0
  · have hanti : AntitoneOn g (Set.Icc b 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc b 0)
      · intro x hx
        have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        exact (hdg x hx').continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        exact (hdg x hx').differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [(hdg x hx').deriv, ← hdg0]
        exact hdg_mono hx' ⟨by norm_num, by norm_num⟩ (le_of_lt hx.2)
    rw [← hg0]
    exact hanti ⟨le_rfl, le_of_lt hb0⟩ ⟨le_of_lt hb0, le_rfl⟩ (le_of_lt hb0)

private lemma gibbs_entropy_comparison_lem35 (n : ℕ) (P Q : Fin n → ℝ) (C : ℝ)
    (hP : IsProbDist P) (hQ : IsProbDist Q) (hC : 0 ≤ C) (hle : ∀ i, P i ≤ C * Q i) :
    shannonEntropy P ≤ C * shannonEntropy Q := by
  have hQ_le1 : ∀ i, Q i ≤ 1 := by
    intro i
    calc Q i ≤ ∑ j : Fin n, Q j :=
          Finset.single_le_sum (fun j _ => hQ.1 j) (Finset.mem_univ i)
      _ = 1 := hQ.2
  -- First prove Gibbs: `shannonEntropy P ≤ ∑ i, if P i ≤ 0 then 0 else -P i * log (Q i)`
  have hterm : ∀ i : Fin n,
      entropyTerm (P i) - (if P i ≤ 0 then 0 else -P i * Real.log (Q i)) ≤ Q i - P i := by
    intro i
    by_cases hp : P i ≤ 0
    · have hp0 : P i = 0 := le_antisymm hp (hP.1 i)
      simp [entropyTerm, hp0, hQ.1 i]
    · have hp_pos : 0 < P i := lt_of_not_ge hp
      have hq_pos : 0 < Q i := by
        by_contra hq
        have hq0 : Q i = 0 := le_antisymm (le_of_not_gt hq) (hQ.1 i)
        have := hle i
        rw [hq0, mul_zero] at this
        linarith
      simp only [entropyTerm, hp, ite_false]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt hp_pos)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
      have hcancel : P i * (Q i / P i - 1) = Q i - P i := by
        field_simp [ne_of_gt hp_pos]
      linarith
  have hgibbs : shannonEntropy P ≤ ∑ i : Fin n, (if P i ≤ 0 then 0 else -P i * Real.log (Q i)) := by
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hQ.2, hP.2, sub_self] at hsum
    unfold shannonEntropy
    linarith
  -- Second compare each term using `P i ≤ C * Q i` and `-log (Q i) ≥ 0`
  have hcomp : ∀ i : Fin n,
      (if P i ≤ 0 then 0 else -P i * Real.log (Q i)) ≤ C * entropyTerm (Q i) := by
    intro i
    by_cases hp : P i ≤ 0
    · simp only [hp, ite_true]
      unfold entropyTerm
      by_cases hq : Q i ≤ 0
      · simp [hq]
      · simp only [hq, ite_false]
        have hq_pos : 0 < Q i := lt_of_not_ge hq
        have hneg : 0 ≤ -Q i * Real.log (Q i) := by
          have hlog_nonpos : Real.log (Q i) ≤ 0 := Real.log_nonpos (le_of_lt hq_pos) (hQ_le1 i)
          nlinarith
        exact mul_nonneg hC hneg
    · simp only [hp, ite_false]
      have hp_pos : 0 < P i := lt_of_not_ge hp
      have hq_pos : 0 < Q i := by
        by_contra hq
        have hq0 : Q i = 0 := le_antisymm (le_of_not_gt hq) (hQ.1 i)
        have := hle i
        rw [hq0, mul_zero] at this
        linarith
      unfold entropyTerm
      simp only [not_le.mpr hq_pos, ite_false]
      have hneg_log : 0 ≤ -Real.log (Q i) := neg_nonneg.mpr (Real.log_nonpos (le_of_lt hq_pos) (hQ_le1 i))
      have := mul_le_mul_of_nonneg_right (hle i) hneg_log
      linarith
  calc shannonEntropy P
      ≤ ∑ i : Fin n, (if P i ≤ 0 then 0 else -P i * Real.log (Q i)) := hgibbs
    _ ≤ ∑ i : Fin n, C * entropyTerm (Q i) := Finset.sum_le_sum (fun i _ => hcomp i)
    _ = C * shannonEntropy Q := by rw [← Finset.mul_sum]; rfl

private lemma sampling_ratio_prop31 (D : Finset ℕ) (Q : ℝ) (hQ : 0 < Q) (hne : D.Nonempty)
    (hD : ∀ d ∈ D, Q ≤ (d : ℝ) ∧ (d : ℝ) < 2 * Q) :
    (1 : ℝ) / 3 ≤ (D.card : ℝ) / (3 * Q * ∑ d ∈ D, ((d : ℝ)⁻¹)) ∧
    (D.card : ℝ) / (3 * Q * ∑ d ∈ D, ((d : ℝ)⁻¹)) ≤ 2 / 3 := by
  have hlow : (D.card : ℝ) / (2 * Q) ≤ ∑ d ∈ D, ((d : ℝ)⁻¹) := by
    calc (D.card : ℝ) / (2 * Q) = ∑ _d ∈ D, ((2 * Q)⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ d ∈ D, ((d : ℝ)⁻¹) := by
          apply Finset.sum_le_sum
          intro d hd
          have hd_pos : 0 < (d : ℝ) := lt_of_lt_of_le hQ (hD d hd).1
          exact (inv_le_inv₀ (by positivity) hd_pos).mpr (le_of_lt (hD d hd).2)
  have hhigh : ∑ d ∈ D, ((d : ℝ)⁻¹) ≤ (D.card : ℝ) / Q := by
    calc ∑ d ∈ D, ((d : ℝ)⁻¹) ≤ ∑ _d ∈ D, Q⁻¹ := by
          apply Finset.sum_le_sum
          intro d hd
          have hd_pos : 0 < (d : ℝ) := lt_of_lt_of_le hQ (hD d hd).1
          exact (inv_le_inv₀ hd_pos hQ).mpr (hD d hd).1
      _ = (D.card : ℝ) / Q := by rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hcard_pos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hne.card_pos
  have hμ_pos : 0 < ∑ d ∈ D, ((d : ℝ)⁻¹) := lt_of_lt_of_le (by positivity) hlow
  have hden_pos : 0 < 3 * Q * ∑ d ∈ D, ((d : ℝ)⁻¹) := by positivity
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hden_pos]
    have hmul : Q * ∑ d ∈ D, ((d : ℝ)⁻¹) ≤ (D.card : ℝ) := by
      have := mul_le_mul_of_nonneg_left hhigh (le_of_lt hQ)
      rwa [mul_div_cancel₀ _ (ne_of_gt hQ)] at this
    linarith
  · rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have hmul : (D.card : ℝ) / 2 ≤ Q * ∑ d ∈ D, ((d : ℝ)⁻¹) := by
      have := mul_le_mul_of_nonneg_left hlow (le_of_lt hQ)
      have heq : Q * ((D.card : ℝ) / (2 * Q)) = (D.card : ℝ) / 2 := by
        field_simp [ne_of_gt hQ]
      linarith
    linarith

private lemma sampling_exponent_decay_prop31 (s : ℕ) (ξ : ℝ) (hs : 1 ≤ s) (hξ0 : 0 < ξ)
    (hξ : ξ < 1 / (8 * (s : ℝ) + 1)) :
    2 * ξ < (1 - ξ) / (2 * (s : ℝ)) ∧
    Filter.Tendsto
      (fun u : ℝ => Real.exp ((2 * ξ - (1 - ξ) / (2 * (s : ℝ))) * u ^ 2))
      Filter.atTop (nhds 0) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hden : (0 : ℝ) < 8 * (s : ℝ) + 1 := by positivity
  have hmul : ξ * (8 * (s : ℝ) + 1) < 1 := (lt_div_iff₀ hden).mp hξ
  have hlt : 2 * ξ < (1 - ξ) / (2 * (s : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  refine ⟨hlt, ?_⟩
  set c : ℝ := 2 * ξ - (1 - ξ) / (2 * (s : ℝ))
  have hc_neg : c < 0 := sub_neg.mpr hlt
  have hsq_top : Filter.Tendsto (fun u : ℝ => u ^ 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨max 1 B, fun u hu => ?_⟩
    have h1 : 1 ≤ u := le_trans (le_max_left _ _) hu
    have hB : B ≤ u := le_trans (le_max_right _ _) hu
    nlinarith
  have hmul_bot : Filter.Tendsto (fun u : ℝ => c * u ^ 2) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg hc_neg hsq_top
  exact Real.tendsto_exp_atBot.comp hmul_bot

/-! ### 4. Assembly of Target 1 -/

/-- **Target 1 (Sec. 2.1 Eq. (2.2), Prop. 3.1, Lemmas 3.2–3.4(1), Sec. 3.2, Lemma 3.5 — Unconditional).** -/
public theorem target1_collision_freeness_and_entropy_deficit :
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
        Filter.atTop (nhds 0)) :=
  ⟨preimage_multiplicity_bound,
   inverse_branch_reduction,
   offset_bound_lem32,
   squarefree_div_dvd_iff,
   collision_freeness_lem32,
   rational_ratio_exclusion_lem34,
   binary_entropy_deficit_lem33,
   gibbs_entropy_comparison_lem35,
   sampling_ratio_prop31,
   sampling_exponent_decay_prop31⟩

end BeattyChowlaElliott
