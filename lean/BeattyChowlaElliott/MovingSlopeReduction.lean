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
import BeattyChowlaElliott.FareyAndWalsh
import Mathlib.Tactic

/-!
# Target 5 — Quantitative Reduction for Theorems 1.2(2) and 1.3 (Moving Slopes & Pairwise Irrational)

Proves `target5_thm12_thm13_cor16_moving_slope_and_chrst` from `MovingSlopeSamplingInput` via
Target 2 (`FareyAndWalsh`):
1. Weighted dyadic Liouville sign law along moving slopes `α_j(X) ∈ [c, C]` and `D_X → ∞`,
   `D_X = o(X)`;
2. Squarefree-mask extension retaining actual `sqfreeMask (b_j(n)) = μ²(b_j(n))` (Eq. 4.22);
3. Pairwise-irrational fixed-height zero-edge threshold (`heightRoot M b = id`) and `2^{-k}`
   dyadic sign uniformity (Theorem 1.2(2)).
-/

namespace BeattyChowlaElliott

open scoped BigOperators
open Finset

/-! ### 1. Walsh–Fourier Expansion on `{-1, 1}^k` -/

private def signVec {k : ℕ} (σ : Fin k → Bool) : Fin k → ℤ :=
  fun j => if σ j then 1 else -1

private lemma walsh_orthogonality {k : ℕ} (y z : Fin k → ℤ)
    (hy : ∀ j, y j = 1 ∨ y j = -1) (hz : ∀ j, z j = 1 ∨ z j = -1) :
    ∑ J : Finset (Fin k), walshMonomial J y * walshMonomial J z =
      if y = z then (2 : ℂ) ^ k else 0 := by
  have hprod : ∑ J : Finset (Fin k), walshMonomial J y * walshMonomial J z =
      ∏ j : Fin k, ((1 : ℂ) + (y j : ℂ) * (z j : ℂ)) := by
    have h1 : ∀ J : Finset (Fin k),
        walshMonomial J y * walshMonomial J z = ∏ j ∈ J, ((y j : ℂ) * (z j : ℂ)) := by
      intro J
      unfold walshMonomial
      rw [← Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [Finset.prod_one_add]
    change ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, ∏ j ∈ J, ((y j : ℂ) * (z j : ℂ)) =
      ∑ J : Finset (Fin k), ∏ j ∈ J, ((y j : ℂ) * (z j : ℂ))
    rfl
  rw [hprod]
  split_ifs with heq
  · subst heq
    have hterm : ∀ j : Fin k, (1 : ℂ) + (y j : ℂ) * (y j : ℂ) = 2 := by
      intro j
      rcases hy j with h | h <;> simp [h] <;> norm_num
    simp_rw [hterm]
    simp
  · have hex : ∃ j : Fin k, y j ≠ z j := by
      by_contra hall
      push Not at hall
      exact heq (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ j₀)
    rcases hy j₀ with h1 | h1 <;> rcases hz j₀ with h2 | h2
    · exact (hj₀ (h1.trans h2.symm)).elim
    · simp [h1, h2]
    · simp [h1, h2]
    · exact (hj₀ (h1.trans h2.symm)).elim

private lemma signVec_inj {k : ℕ} : Function.Injective (@signVec k) := by
  intro σ₁ σ₂ h
  funext j
  have hj := congrFun h j
  dsimp only [signVec] at hj
  cases h1 : σ₁ j <;> cases h2 : σ₂ j <;> simp_all

private lemma exists_signVec_eq {k : ℕ} (z : Fin k → ℤ) (hz : ∀ j, z j = 1 ∨ z j = -1) :
    ∃ σ : Fin k → Bool, signVec σ = z := by
  refine ⟨fun j => decide (z j = 1), ?_⟩
  funext j
  dsimp only [signVec]
  rcases hz j with h | h <;> simp [h]

private noncomputable def walshCoeff {k : ℕ} (Ψ : (Fin k → ℤ) → ℂ) (J : Finset (Fin k)) : ℂ :=
  ((2 : ℂ) ^ k)⁻¹ * ∑ σ : Fin k → Bool, Ψ (signVec σ) * walshMonomial J (signVec σ)

private lemma walsh_fourier_expansion {k : ℕ} (Ψ : (Fin k → ℤ) → ℂ)
    (z : Fin k → ℤ) (hz : ∀ j, z j = 1 ∨ z j = -1) :
    Ψ z = ∑ J : Finset (Fin k), walshCoeff Ψ J * walshMonomial J z := by
  have h1 :
      ∑ J : Finset (Fin k), walshCoeff Ψ J * walshMonomial J z =
        ((2 : ℂ) ^ k)⁻¹ * ∑ σ : Fin k → Bool,
          Ψ (signVec σ) * ∑ J : Finset (Fin k), walshMonomial J (signVec σ) * walshMonomial J z := by
    unfold walshCoeff
    simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.mul_sum]
  rw [h1]
  have hsign : ∀ σ : Fin k → Bool, ∀ j, signVec σ j = 1 ∨ signVec σ j = -1 := by
    intro σ j; dsimp only [signVec]; split_ifs <;> [exact .inl rfl; exact .inr rfl]
  simp_rw [fun σ => walsh_orthogonality (signVec σ) z (hsign σ) hz]
  obtain ⟨σ₀, hσ₀⟩ := exists_signVec_eq z hz
  have hsum : ∑ σ : Fin k → Bool, Ψ (signVec σ) * (if signVec σ = z then (2 : ℂ) ^ k else 0) =
      Ψ z * (2 : ℂ) ^ k := by
    rw [Finset.sum_eq_single σ₀]
    · simp [hσ₀]
    · intro σ _ hne
      have hne' : signVec σ ≠ z := fun h => hne (signVec_inj (h.trans hσ₀.symm))
      simp [hne']
    · intro hnot
      exact (hnot (Finset.mem_univ σ₀)).elim
  rw [hsum]
  have h2ne : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp [h2ne]

private lemma compSignVec_is_sign {k : ℕ} (root : Fin k → Fin k) {ℓ : ℕ → ℤ}
    (hℓ : IsSignCompMult ℓ) (b : Fin k → ℕ) (σ : Fin k → Bool) (j : Fin k) :
    compSignVec root ℓ b σ j = 1 ∨ compSignVec root ℓ b σ j = -1 := by
  unfold compSignVec ratSignExt
  rcases hℓ.2.1 (b j) with h1 | h1 <;> rcases hℓ.2.1 (b (root j)) with h2 | h2 <;>
    cases σ (root j) <;> simp [h1, h2]

private lemma fairSignExpect_walsh_diff {k : ℕ} (root : Fin k → Fin k) {ℓ : ℕ → ℤ}
    (hℓ : IsSignCompMult ℓ) (b : Fin k → ℕ) (Ψ : (Fin k → ℤ) → ℂ) :
    Ψ (fun j => ℓ (b j)) - fairSignExpect root Ψ ℓ b =
      ∑ J : Finset (Fin k), walshCoeff Ψ J *
        (walshMonomial J (fun j => ℓ (b j)) - fairSignExpect root (walshMonomial J) ℓ b) := by
  have hl : ∀ j, ℓ (b j) = 1 ∨ ℓ (b j) = -1 := fun j => hℓ.2.1 (b j)
  rw [walsh_fourier_expansion Ψ (fun j => ℓ (b j)) hl]
  have hexp : fairSignExpect root Ψ ℓ b =
      ∑ J : Finset (Fin k), walshCoeff Ψ J * fairSignExpect root (walshMonomial J) ℓ b := by
    unfold fairSignExpect
    simp_rw [fun σ => walsh_fourier_expansion Ψ (compSignVec root ℓ b σ) (compSignVec_is_sign root hℓ b σ)]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro J _
    rw [← Finset.mul_sum]
    ring
  rw [hexp, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro J _
  ring

private lemma walshMonomial_norm_le_one {k : ℕ} (J : Finset (Fin k)) (z : Fin k → ℤ)
    (hz : ∀ j, z j = 1 ∨ z j = -1) : ‖walshMonomial J z‖ ≤ 1 := by
  unfold walshMonomial
  rw [norm_prod]
  have hone : ∏ j ∈ J, ‖(z j : ℂ)‖ = 1 := by
    apply Finset.prod_eq_one
    intro j _
    rcases hz j with h | h <;> simp [h]
  rw [hone]

private lemma fairSignExpect_norm_le {k : ℕ} (root : Fin k → Fin k) {ℓ : ℕ → ℤ}
    (hℓ : IsSignCompMult ℓ) (b : Fin k → ℕ) (Ψ : (Fin k → ℤ) → ℂ) (B : ℝ)
    (hB : ∀ z, (∀ j, z j = 1 ∨ z j = -1) → ‖Ψ z‖ ≤ B) :
    ‖fairSignExpect root Ψ ℓ b‖ ≤ B := by
  unfold fairSignExpect
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
  calc ((2 : ℝ) ^ k)⁻¹ * ‖∑ σ : Fin k → Bool, Ψ (compSignVec root ℓ b σ)‖
      ≤ ((2 : ℝ) ^ k)⁻¹ * ∑ σ : Fin k → Bool, ‖Ψ (compSignVec root ℓ b σ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr h2pos.le)
    _ ≤ ((2 : ℝ) ^ k)⁻¹ * ∑ _σ : Fin k → Bool, B := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr h2pos.le)
        exact Finset.sum_le_sum (fun σ _ => hB _ (compSignVec_is_sign root hℓ b σ))
    _ = ((2 : ℝ) ^ k)⁻¹ * (((2 : ℕ) ^ k : ℕ) : ℝ) * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]
    _ = B := by push_cast; field_simp [h2pos.ne']

/-! ### 2. Comparing `heightRoot (D X)` and Fixed `heightRoot M` via Target 2 -/

private lemma heightRoot_ne_implies_intermediate {k M D : ℕ} (hMD : M ≤ D) (b : Fin k → ℕ)
    (hne : heightRoot D b ≠ heightRoot M b) :
    ∃ i j : Fin k, M < ratHeight (b i) (b j) ∧ ratHeight (b i) (b j) ≤ D := by
  by_contra hall
  push Not at hall
  have hiff_edge : ∀ u v : Fin k, ratHeight (b u) (b v) ≤ D ↔ ratHeight (b u) (b v) ≤ M := by
    intro u v
    constructor
    · intro hle
      by_contra hgt
      exact absurd hle (not_le.mpr (hall u v (not_le.mp hgt)))
    · intro hle
      exact hle.trans hMD
  have hiff_reach : ∀ i j : Fin k, heightReach D b i j ↔ heightReach M b i j := by
    intro i j
    constructor
    · exact fun h => Relation.ReflTransGen.mono (fun u v huv => (hiff_edge u v).mp huv) i j h
    · exact fun h => Relation.ReflTransGen.mono (fun u v huv => (hiff_edge u v).mpr huv) i j h
  apply hne
  funext i
  unfold heightRoot
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hiff_reach i j

private lemma heightRoot_mismatch_density (S : MovingSlopeSamplingInput) :
    ∃ K_f : ℝ, 0 < K_f ∧ ∃ X_f : ℕ,
      ∀ (X M : ℕ), X_f ≤ X → 1 ≤ M → M ≤ S.D X →
        (((Finset.Icc (S.I_lo X) (S.I_hi X)).filter (fun n =>
          heightRoot (S.D X) (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n) ≠
          heightRoot M (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n))).card : ℝ) / (X : ℝ) ≤
            (S.k : ℝ) ^ 2 * K_f * (1 / (M : ℝ) + (S.D X : ℝ) / (X : ℝ)) := by
  obtain ⟨K_f, hKf_pos, X_f, hFarey⟩ :=
    target2_farey_spacing_and_component_sign_algebra.2.1 S.c S.C S.hc S.hcC
  refine ⟨K_f, hKf_pos, max X_f 1, ?_⟩
  intro X M hX hM hMD
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by have := le_trans (le_max_right X_f 1) hX; omega : 0 < X)
  have hXf : X_f ≤ X := le_trans (le_max_left X_f 1) hX
  let bad := (Finset.Icc (S.I_lo X) (S.I_hi X)).filter (fun n =>
    heightRoot (S.D X) (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n) ≠
    heightRoot M (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n))
  let pairSet : Fin S.k × Fin S.k → Finset ℕ := fun p =>
    (Finset.Icc (S.I_lo X) (S.I_hi X)).filter (fun n =>
      M < ratHeight (beattyPos (S.α X p.1) (S.β X p.1) (S.e X p.1) n)
                    (beattyPos (S.α X p.2) (S.β X p.2) (S.e X p.2) n) ∧
      ratHeight (beattyPos (S.α X p.1) (S.β X p.1) (S.e X p.1) n)
                (beattyPos (S.α X p.2) (S.β X p.2) (S.e X p.2) n) ≤ S.D X)
  have hsub : bad ⊆ Finset.univ.biUnion pairSet := by
    intro n hn
    simp only [bad, Finset.mem_filter] at hn
    obtain ⟨i, j, hij⟩ := heightRoot_ne_implies_intermediate hMD _ hn.2
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hn.1, hij⟩⟩
  have hcard_le : (bad.card : ℝ) ≤ ∑ p : Fin S.k × Fin S.k, ((pairSet p).card : ℝ) := by
    have hnat : bad.card ≤ ∑ p : Fin S.k × Fin S.k, (pairSet p).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hpair_bd : ∀ p : Fin S.k × Fin S.k,
      ((pairSet p).card : ℝ) / (X : ℝ) ≤ K_f * (1 / (M : ℝ) + (S.D X : ℝ) / (X : ℝ)) := by
    intro ⟨i, j⟩
    exact hFarey X (S.I_lo X) (S.I_hi X) M (S.D X) (S.α X i) (S.α X j) (S.β X i) (S.β X j)
      (S.e X i) (S.e X j) hXf (S.hI X).1 (S.hI X).2 hM hMD
      (S.hα X i).1 (S.hα X i).2 (S.hα X j).1 (S.hα X j).2 (S.hβ X i) (S.hβ X j)
      (S.he X i) (S.he X j)
  calc (bad.card : ℝ) / (X : ℝ)
      ≤ (∑ p : Fin S.k × Fin S.k, ((pairSet p).card : ℝ)) / (X : ℝ) :=
        div_le_div_of_nonneg_right hcard_le hXpos.le
    _ = ∑ p : Fin S.k × Fin S.k, (((pairSet p).card : ℝ) / (X : ℝ)) := Finset.sum_div _ _ _
    _ ≤ ∑ _p : Fin S.k × Fin S.k, (K_f * (1 / (M : ℝ) + (S.D X : ℝ) / (X : ℝ))) :=
        Finset.sum_le_sum (fun p _ => hpair_bd p)
    _ = (S.k : ℝ) ^ 2 * K_f * (1 / (M : ℝ) + (S.D X : ℝ) / (X : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-! ### 3. Masked Fixed-`R` Walsh Monomial Limit -/

private lemma masked_walsh_tendsto_zero (S : MovingSlopeSamplingInput)
    (R : ℕ) (mask : Fin S.k → Bool) (J : Finset (Fin S.k)) :
    Filter.Tendsto
      (fun X : ℕ => ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
        (if (∀ j, (truncSqfreeMask R (beattyPos (S.α X j) (S.β X j) (S.e X j) n) = 1) ↔
              mask j = true)
          then S.w X n else 0) *
        (walshMonomial J (fun j => S.ℓ (beattyPos (S.α X j) (S.β X j) (S.e X j) n)) -
          fairSignExpect
            (heightRoot (S.D X) (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n))
            (walshMonomial J) S.ℓ (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n)))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K_f, hKf_pos, X_f, hmis⟩ := heightRoot_mismatch_density S
  let Nroot : ℕ := Fintype.card (Fin S.k → Fin S.k)
  have hNroot_pos : 0 < Nroot := by
    dsimp only [Nroot]
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pos_of_ne_zero (pow_ne_zero _ (by have := S.hk; omega))
  have hNroot_r : (0 : ℝ) < (Nroot : ℝ) := by exact_mod_cast hNroot_pos
  -- Choose M ≥ 1 large enough that (2 k² K_f + Nroot * C_samp) / M < ε / 3
  let C_M : ℝ := 2 * (S.k : ℝ) ^ 2 * K_f + (Nroot : ℝ) * S.C_samp
  have hCM_nn : 0 ≤ C_M := by
    have := S.hC_samp
    dsimp only [C_M]
    positivity
  let M : ℕ := max 1 (Nat.ceil (3 * C_M / ε) + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hCM_div : C_M / (M : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hMpos]
    have hM_gt : 3 * C_M / ε < (M : ℝ) := by
      have h1 : Nat.ceil (3 * C_M / ε) + 1 ≤ M := le_max_right _ _
      have h2 : 3 * C_M / ε ≤ (Nat.ceil (3 * C_M / ε) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (3 * C_M / ε) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h1
      linarith
    have h4 := (div_lt_iff₀ hε).mp hM_gt
    linarith
  -- Eventually M ≤ S.D X
  obtain ⟨X_D, hXD⟩ := Filter.eventually_atTop.mp (S.hD_top.eventually (Filter.eventually_ge_atTop M))
  -- Eventually 2 k² K_f * (D X / X) < ε / 3
  have hC_D_pos : 0 < 2 * (S.k : ℝ) ^ 2 * K_f := by
    have hk1 : (1 : ℝ) ≤ (S.k : ℝ) := by exact_mod_cast S.hk
    positivity
  obtain ⟨X_lit, hXlit⟩ := (Metric.tendsto_atTop.mp S.hD_little)
    (ε / (3 * (2 * (S.k : ℝ) ^ 2 * K_f))) (by positivity)
  -- For each rooted partition with oddRoots nonempty, get hsamp cutoff at tolerance ε / (3 * Nroot)
  have hroot_cut : ∃ X_s : ℕ, ∀ (root : Fin S.k → Fin S.k),
      IsRootedPartition root → (oddRoots root J).Nonempty →
      ∀ X ≥ X_s,
        ‖((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
          (if (∀ j, (truncSqfreeMask R (beattyPos (S.α X j) (S.β X j) (S.e X j) n) = 1) ↔
                mask j = true)
            then S.w X n else 0) *
          (if heightRoot M (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n) = root then
            (compRatioProd root S.ℓ (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n) J : ℂ) *
              ∏ r ∈ oddRoots root J,
                (S.ℓ (beattyPos (S.α X r) (S.β X r) (S.e X r) n) : ℂ)
          else 0)‖ ≤ S.C_samp / (M : ℝ) + ε / (3 * (Nroot : ℝ)) := by
    classical
    let cut : (Fin S.k → Fin S.k) → ℕ := fun root =>
      if h : IsRootedPartition root ∧ (oddRoots root J).Nonempty then
        (S.hsamp R mask M hM1 J root h.1 h.2 (ε / (3 * (Nroot : ℝ))) (by positivity)).choose
      else 0
    refine ⟨Finset.univ.sup cut, ?_⟩
    intro root hroot hodd X hX
    have hle : cut root ≤ X := le_trans (Finset.le_sup (Finset.mem_univ root)) hX
    dsimp only [cut] at hle
    have hpair : IsRootedPartition root ∧ (oddRoots root J).Nonempty := ⟨hroot, hodd⟩
    simp only [hpair] at hle
    exact (S.hsamp R mask M hM1 J root hroot hodd (ε / (3 * (Nroot : ℝ))) (by positivity)).choose_spec X hle
  obtain ⟨X_s, hXs⟩ := hroot_cut
  refine ⟨max (max X_f 1) (max (max X_D X_lit) X_s), ?_⟩
  intro X hX
  rw [dist_zero_right]
  have hXf : X_f ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hXD' : M ≤ S.D X := hXD X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)))
  have hXlit' : X_lit ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX))
  have hXs' : X_s ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  let b : ℕ → Fin S.k → ℕ := fun n j => beattyPos (S.α X j) (S.β X j) (S.e X j) n
  let wm : ℕ → ℂ := fun n =>
    if (∀ j, (truncSqfreeMask R (b n j) = 1) ↔ mask j = true) then S.w X n else 0
  have hwm_le : ∀ n, ‖wm n‖ ≤ 1 := by
    intro n; dsimp only [wm]; split_ifs
    · exact S.hw X n
    · simp
  -- Split into heightRoot (D X) vs heightRoot M difference + pure heightRoot M term
  have hsplit_eq :
      ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
        wm n * (walshMonomial J (fun j => S.ℓ (b n j)) -
          fairSignExpect (heightRoot (S.D X) (b n)) (walshMonomial J) S.ℓ (b n)) =
      ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
        wm n * (fairSignExpect (heightRoot M (b n)) (walshMonomial J) S.ℓ (b n) -
          fairSignExpect (heightRoot (S.D X) (b n)) (walshMonomial J) S.ℓ (b n)) +
      ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
        wm n * (walshMonomial J (fun j => S.ℓ (b n j)) -
          fairSignExpect (heightRoot M (b n)) (walshMonomial J) S.ℓ (b n)) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hsplit_eq]
  -- Term 1: mismatch between heightRoot (D X) and heightRoot M
  have hterm1 :
      ‖((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
        wm n * (fairSignExpect (heightRoot M (b n)) (walshMonomial J) S.ℓ (b n) -
          fairSignExpect (heightRoot (S.D X) (b n)) (walshMonomial J) S.ℓ (b n))‖ ≤
        2 * (S.k : ℝ) ^ 2 * K_f * (1 / (M : ℝ) + (S.D X : ℝ) / (X : ℝ)) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    let bad := (Finset.Icc (S.I_lo X) (S.I_hi X)).filter (fun n =>
      heightRoot (S.D X) (b n) ≠ heightRoot M (b n))
    have hsum_bd :
        ‖∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
          wm n * (fairSignExpect (heightRoot M (b n)) (walshMonomial J) S.ℓ (b n) -
            fairSignExpect (heightRoot (S.D X) (b n)) (walshMonomial J) S.ℓ (b n))‖ ≤
          2 * (bad.card : ℝ) := by
      calc _ ≤ ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
            ‖wm n * (fairSignExpect (heightRoot M (b n)) (walshMonomial J) S.ℓ (b n) -
              fairSignExpect (heightRoot (S.D X) (b n)) (walshMonomial J) S.ℓ (b n))‖ :=
          norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
            (if heightRoot (S.D X) (b n) ≠ heightRoot M (b n) then (2 : ℝ) else 0) := by
          apply Finset.sum_le_sum; intro n _
          split_ifs with hne
          · rw [norm_mul]
            have h1 := fairSignExpect_norm_le (heightRoot M (b n)) S.hℓ (b n) (walshMonomial J) 1
              (fun z hz => walshMonomial_norm_le_one J z hz)
            have h2 := fairSignExpect_norm_le (heightRoot (S.D X) (b n)) S.hℓ (b n) (walshMonomial J) 1
              (fun z hz => walshMonomial_norm_le_one J z hz)
            have hdiff : ‖fairSignExpect (heightRoot M (b n)) (walshMonomial J) S.ℓ (b n) -
                fairSignExpect (heightRoot (S.D X) (b n)) (walshMonomial J) S.ℓ (b n)‖ ≤ 2 := by
              linarith [norm_sub_le (fairSignExpect (heightRoot M (b n)) (walshMonomial J) S.ℓ (b n))
                (fairSignExpect (heightRoot (S.D X) (b n)) (walshMonomial J) S.ℓ (b n))]
            calc ‖wm n‖ * _ ≤ 1 * 2 := mul_le_mul (hwm_le n) hdiff (norm_nonneg _) zero_le_one
              _ = 2 := one_mul 2
          · push Not at hne
            rw [hne, sub_self, mul_zero, norm_zero]
        _ = 2 * (bad.card : ℝ) := by
          dsimp only [bad]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hmisX := hmis X M hXf hM1 hXD'
    calc (X : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X), _‖
        ≤ (X : ℝ)⁻¹ * (2 * (bad.card : ℝ)) := mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hXpos.le)
      _ = 2 * ((bad.card : ℝ) / (X : ℝ)) := by ring
      _ ≤ 2 * ((S.k : ℝ) ^ 2 * K_f * (1 / (M : ℝ) + (S.D X : ℝ) / (X : ℝ))) :=
          mul_le_mul_of_nonneg_left hmisX (by norm_num)
      _ = 2 * (S.k : ℝ) ^ 2 * K_f * (1 / (M : ℝ) + (S.D X : ℝ) / (X : ℝ)) := by ring
  -- Term 2: pure heightRoot M sum partitioned by rooted partitions
  have hterm2 :
      ‖((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
        wm n * (walshMonomial J (fun j => S.ℓ (b n j)) -
          fairSignExpect (heightRoot M (b n)) (walshMonomial J) S.ℓ (b n))‖ ≤
        (Nroot : ℝ) * (S.C_samp / (M : ℝ)) + ε / 3 := by
    have hpart_sum :
        ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
          wm n * (walshMonomial J (fun j => S.ℓ (b n j)) -
            fairSignExpect (heightRoot M (b n)) (walshMonomial J) S.ℓ (b n)) =
        ∑ root : Fin S.k → Fin S.k,
          ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
            wm n * (if heightRoot M (b n) = root then
              walshMonomial J (fun j => S.ℓ (b n j)) -
                fairSignExpect root (walshMonomial J) S.ℓ (b n)
            else 0) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_eq_single (heightRoot M (b n))]
      · simp
      · intro root _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    rw [hpart_sum]
    have hroot_bd : ∀ root : Fin S.k → Fin S.k,
        ‖((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
          wm n * (if heightRoot M (b n) = root then
            walshMonomial J (fun j => S.ℓ (b n j)) -
              fairSignExpect root (walshMonomial J) S.ℓ (b n)
          else 0)‖ ≤ S.C_samp / (M : ℝ) + ε / (3 * (Nroot : ℝ)) := by
      intro root
      by_cases hroot : IsRootedPartition root
      · by_cases hodd : (oddRoots root J).Nonempty
        · have hne_empty : oddRoots root J ≠ ∅ := hodd.ne_empty
          have hrew :
              (∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
                wm n * (if heightRoot M (b n) = root then
                  walshMonomial J (fun j => S.ℓ (b n j)) -
                    fairSignExpect root (walshMonomial J) S.ℓ (b n)
                else 0)) =
              ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
                wm n * (if heightRoot M (b n) = root then
                  (compRatioProd root S.ℓ (b n) J : ℂ) * ∏ r ∈ oddRoots root J, (S.ℓ (b n r) : ℂ)
                else 0) := by
            apply Finset.sum_congr rfl
            intro n _
            split_ifs with heq
            · have hw := (target2_farey_spacing_and_component_sign_algebra.2.2.2.2.2.1
                S.k root S.ℓ (b n) J hroot S.hℓ).2
              rw [hw]
              simp only [hne_empty, ↓reduceIte]
            · rfl
          rw [hrew]
          exact hXs root hroot hodd X hXs'
        · have hempty : oddRoots root J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hodd
          have hzero : ∀ n, (if heightRoot M (b n) = root then
              walshMonomial J (fun j => S.ℓ (b n j)) -
                fairSignExpect root (walshMonomial J) S.ℓ (b n)
            else 0) = 0 := by
            intro n
            split_ifs with heq
            · have hw := (target2_farey_spacing_and_component_sign_algebra.2.2.2.2.2.1
                S.k root S.ℓ (b n) J hroot S.hℓ).2
              rw [hw]
              simp only [hempty, ↓reduceIte]
            · rfl
          simp only [hzero, mul_zero, Finset.sum_const_zero, norm_zero]
          have := S.hC_samp
          positivity
      · have hzero : ∀ n, (if heightRoot M (b n) = root then
            walshMonomial J (fun j => S.ℓ (b n j)) -
              fairSignExpect root (walshMonomial J) S.ℓ (b n)
          else 0) = 0 := by
          intro n
          have hne : heightRoot M (b n) ≠ root := by
            intro heq
            exact hroot (heq ▸ target2_farey_spacing_and_component_sign_algebra.2.2.2.2.1 S.k M (b n))
          simp [hne]
        simp only [hzero, mul_zero, Finset.sum_const_zero, norm_zero]
        have := S.hC_samp
        positivity
    calc ‖∑ root : Fin S.k → Fin S.k, _‖
        ≤ ∑ root : Fin S.k → Fin S.k, ‖((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X), _‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _root : Fin S.k → Fin S.k, (S.C_samp / (M : ℝ) + ε / (3 * (Nroot : ℝ))) :=
          Finset.sum_le_sum (fun root _ => hroot_bd root)
      _ = (Nroot : ℝ) * (S.C_samp / (M : ℝ) + ε / (3 * (Nroot : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Nroot : ℝ) * (S.C_samp / (M : ℝ)) + ε / 3 := by
          field_simp [hNroot_r.ne']
  -- Combine Term 1 + Term 2
  have hDX_small : 2 * (S.k : ℝ) ^ 2 * K_f * ((S.D X : ℝ) / (X : ℝ)) < ε / 3 := by
    have h1 := hXlit X hXlit'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h2 : (S.D X : ℝ) / (X : ℝ) * (3 * (2 * (S.k : ℝ) ^ 2 * K_f)) < ε :=
      (lt_div_iff₀ (by positivity)).mp h1
    linarith
  have htri := norm_add_le
    (((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
      wm n * (fairSignExpect (heightRoot M (b n)) (walshMonomial J) S.ℓ (b n) -
        fairSignExpect (heightRoot (S.D X) (b n)) (walshMonomial J) S.ℓ (b n)))
    (((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
      wm n * (walshMonomial J (fun j => S.ℓ (b n j)) -
        fairSignExpect (heightRoot M (b n)) (walshMonomial J) S.ℓ (b n)))
  have hCM_split :
      2 * (S.k : ℝ) ^ 2 * K_f * (1 / (M : ℝ)) + (Nroot : ℝ) * (S.C_samp / (M : ℝ)) = C_M / (M : ℝ) := by
    dsimp only [C_M]
    ring
  linarith

private lemma masked_general_tendsto_zero (S : MovingSlopeSamplingInput)
    (R : ℕ) (mask : Fin S.k → Bool) (Ψ : (Fin S.k → ℤ) → ℂ) :
    Filter.Tendsto
      (fun X : ℕ => ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
        (if (∀ j, (truncSqfreeMask R (beattyPos (S.α X j) (S.β X j) (S.e X j) n) = 1) ↔
              mask j = true)
          then S.w X n else 0) *
        (Ψ (fun j => S.ℓ (beattyPos (S.α X j) (S.β X j) (S.e X j) n)) -
          fairSignExpect
            (heightRoot (S.D X) (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n))
            Ψ S.ℓ (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n)))
      Filter.atTop (nhds 0) := by
  have hsum_lim :
      Filter.Tendsto
        (fun X : ℕ => ∑ J : Finset (Fin S.k), walshCoeff Ψ J *
          (((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
            (if (∀ j, (truncSqfreeMask R (beattyPos (S.α X j) (S.β X j) (S.e X j) n) = 1) ↔
                  mask j = true)
              then S.w X n else 0) *
            (walshMonomial J (fun j => S.ℓ (beattyPos (S.α X j) (S.β X j) (S.e X j) n)) -
              fairSignExpect
                (heightRoot (S.D X) (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n))
                (walshMonomial J) S.ℓ (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n))))
        Filter.atTop (nhds 0) := by
    have h0 : (0 : ℂ) = ∑ _J : Finset (Fin S.k), (0 : ℂ) := by simp
    rw [h0]
    refine tendsto_finsetSum Finset.univ (fun J _ => ?_)
    have := (masked_walsh_tendsto_zero S R mask J).const_mul (walshCoeff Ψ J)
    simpa using this
  refine hsum_lim.congr (fun X => ?_)
  simp_rw [fun n => fairSignExpect_walsh_diff
    (heightRoot (S.D X) (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n)) S.hℓ
    (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n) Ψ]
  calc ∑ J : Finset (Fin S.k), walshCoeff Ψ J *
        (((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
          (if (∀ j, (truncSqfreeMask R (beattyPos (S.α X j) (S.β X j) (S.e X j) n) = 1) ↔
                mask j = true)
            then S.w X n else 0) *
          (walshMonomial J (fun j => S.ℓ (beattyPos (S.α X j) (S.β X j) (S.e X j) n)) -
            fairSignExpect
              (heightRoot (S.D X) (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n))
              (walshMonomial J) S.ℓ (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n)))
      = ∑ J : Finset (Fin S.k), ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
          ((X : ℂ)⁻¹) *
            ((if (∀ j, (truncSqfreeMask R (beattyPos (S.α X j) (S.β X j) (S.e X j) n) = 1) ↔
                  mask j = true)
              then S.w X n else 0) *
            (walshCoeff Ψ J *
              (walshMonomial J (fun j => S.ℓ (beattyPos (S.α X j) (S.β X j) (S.e X j) n)) -
                fairSignExpect
                  (heightRoot (S.D X) (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n))
                  (walshMonomial J) S.ℓ (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n)))) := by
        apply Finset.sum_congr rfl; intro J _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n _; ring
    _ = ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X), ∑ J : Finset (Fin S.k),
          ((X : ℂ)⁻¹) *
            ((if (∀ j, (truncSqfreeMask R (beattyPos (S.α X j) (S.β X j) (S.e X j) n) = 1) ↔
                  mask j = true)
              then S.w X n else 0) *
            (walshCoeff Ψ J *
              (walshMonomial J (fun j => S.ℓ (beattyPos (S.α X j) (S.β X j) (S.e X j) n)) -
                fairSignExpect
                  (heightRoot (S.D X) (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n))
                  (walshMonomial J) S.ℓ (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n)))) :=
        Finset.sum_comm
    _ = ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
          (if (∀ j, (truncSqfreeMask R (beattyPos (S.α X j) (S.β X j) (S.e X j) n) = 1) ↔
                mask j = true)
            then S.w X n else 0) *
          ∑ J : Finset (Fin S.k), walshCoeff Ψ J *
            (walshMonomial J (fun j => S.ℓ (beattyPos (S.α X j) (S.β X j) (S.e X j) n)) -
              fairSignExpect
                (heightRoot (S.D X) (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n))
                (walshMonomial J) S.ℓ (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n _
        rw [Finset.mul_sum, Finset.mul_sum]

/-! ### 4. Conjuncts 1 and 2 — Squarefree-Mask Extension & Weighted Dyadic Law -/

private lemma moving_slope_sqfree_mask_law (S : MovingSlopeSamplingInput)
    (Φ : (Fin S.k → ℤ) → (Fin S.k → ℝ) → ℂ) :
    Filter.Tendsto
      (fun X : ℕ => ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
        S.w X n *
          (Φ (fun j => S.ℓ (beattyPos (S.α X j) (S.β X j) (S.e X j) n))
              (fun j => sqfreeMask (beattyPos (S.α X j) (S.β X j) (S.e X j) n)) -
            fairSignExpect
              (heightRoot (S.D X) (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n))
              (fun z => Φ z (fun j => sqfreeMask (beattyPos (S.α X j) (S.β X j) (S.e X j) n)))
              S.ℓ (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n)))
      Filter.atTop (nhds 0) := by
  let maskVec : (Fin S.k → Bool) → (Fin S.k → ℝ) := fun m j => if m j then 1 else 0
  -- Uniform bound B_Φ ≥ 1 on {-1, 1}^k × {0, 1}^k
  let B_Φ : ℝ := 1 + ∑ σ : Fin S.k → Bool, ∑ m : Fin S.k → Bool, ‖Φ (signVec σ) (maskVec m)‖
  have hB_pos : 0 < B_Φ := by
    have hnn : 0 ≤ ∑ σ : Fin S.k → Bool, ∑ m : Fin S.k → Bool, ‖Φ (signVec σ) (maskVec m)‖ :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    dsimp only [B_Φ]; linarith
  have hΦ_bd : ∀ (z : Fin S.k → ℤ) (q : Fin S.k → ℝ),
      (∀ j, z j = 1 ∨ z j = -1) → (∀ j, q j = 1 ∨ q j = 0) → ‖Φ z q‖ ≤ B_Φ := by
    intro z q hz hq
    obtain ⟨σ, hσ⟩ := exists_signVec_eq z hz
    let m : Fin S.k → Bool := fun j => decide (q j = 1)
    have hm : maskVec m = q := by
      funext j; dsimp only [maskVec, m]
      rcases hq j with h | h <;> simp [h]
    rw [← hσ, ← hm]
    have h1 : ‖Φ (signVec σ) (maskVec m)‖ ≤
        ∑ m' : Fin S.k → Bool, ‖Φ (signVec σ) (maskVec m')‖ :=
      Finset.single_le_sum (f := fun m' => ‖Φ (signVec σ) (maskVec m')‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ m)
    have h2 : ∑ m' : Fin S.k → Bool, ‖Φ (signVec σ) (maskVec m')‖ ≤
        ∑ σ' : Fin S.k → Bool, ∑ m' : Fin S.k → Bool, ‖Φ (signVec σ') (maskVec m')‖ :=
      Finset.single_le_sum (f := fun σ' => ∑ m' : Fin S.k → Bool, ‖Φ (signVec σ') (maskVec m')‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ σ)
    dsimp only [B_Φ]
    linarith
  obtain ⟨K_sf, hKsf_pos, X_sf, hsf⟩ :=
    target2_farey_spacing_and_component_sign_algebra.2.2.2.2.2.2 S.c S.C S.hc S.hcC
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose R ≥ 1 large enough that 4 * B_Φ * k * K_sf / R < ε / 2
  let R : ℕ := max 1 (Nat.ceil (8 * B_Φ * (S.k : ℝ) * K_sf / ε) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hR_small : 4 * B_Φ * (S.k : ℝ) * K_sf / (R : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hRpos]
    have hR_gt : 8 * B_Φ * (S.k : ℝ) * K_sf / ε < (R : ℝ) := by
      have h1 : Nat.ceil (8 * B_Φ * (S.k : ℝ) * K_sf / ε) + 1 ≤ R := le_max_right _ _
      have h2 := Nat.le_ceil (8 * B_Φ * (S.k : ℝ) * K_sf / ε)
      have h3 : (Nat.ceil (8 * B_Φ * (S.k : ℝ) * K_sf / ε) : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast h1
      linarith
    have h4 := (div_lt_iff₀ hε).mp hR_gt
    linarith
  -- Truncated-mask sum tends to 0 (sum over all 2^k masks)
  have htrunc_lim :
      Filter.Tendsto
        (fun X : ℕ => ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
          S.w X n *
            (Φ (fun j => S.ℓ (beattyPos (S.α X j) (S.β X j) (S.e X j) n))
                (fun j => truncSqfreeMask R (beattyPos (S.α X j) (S.β X j) (S.e X j) n)) -
              fairSignExpect
                (heightRoot (S.D X) (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n))
                (fun z => Φ z (fun j => truncSqfreeMask R (beattyPos (S.α X j) (S.β X j) (S.e X j) n)))
                S.ℓ (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n)))
        Filter.atTop (nhds 0) := by
    have hsum_mask :
        Filter.Tendsto
          (fun X : ℕ => ∑ m : Fin S.k → Bool,
            ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
              (if (∀ j, (truncSqfreeMask R (beattyPos (S.α X j) (S.β X j) (S.e X j) n) = 1) ↔
                    m j = true)
                then S.w X n else 0) *
              (Φ (fun j => S.ℓ (beattyPos (S.α X j) (S.β X j) (S.e X j) n)) (maskVec m) -
                fairSignExpect
                  (heightRoot (S.D X) (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n))
                  (fun z => Φ z (maskVec m))
                  S.ℓ (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n)))
          Filter.atTop (nhds 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum (Finset.univ : Finset (Fin S.k → Bool))
          (fun m _ => masked_general_tendsto_zero S R m (fun z => Φ z (maskVec m)))
    refine hsum_mask.congr (fun X => ?_)
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    let b := fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n
    let m₀ : Fin S.k → Bool := fun j => decide (truncSqfreeMask R (b j) = 1)
    have hm₀_iff : ∀ j, (truncSqfreeMask R (b j) = 1) ↔ m₀ j = true := by
      intro j; simp [m₀]
    have hm₀_vec : maskVec m₀ = fun j => truncSqfreeMask R (b j) := by
      funext j
      dsimp only [maskVec, m₀, truncSqfreeMask]
      split_ifs <;> simp_all
    rw [Finset.sum_eq_single m₀]
    · have hif : (if (∀ j, (truncSqfreeMask R (b j) = 1) ↔ m₀ j = true) then S.w X n else 0) = S.w X n := by
        simp only [hm₀_iff, implies_true, ↓reduceIte]
      change (if (∀ j, (truncSqfreeMask R (b j) = 1) ↔ m₀ j = true) then S.w X n else 0) *
          (Φ (fun j => S.ℓ (b j)) (maskVec m₀) -
            fairSignExpect (heightRoot (S.D X) b) (fun z => Φ z (maskVec m₀)) S.ℓ b) =
        S.w X n *
          (Φ (fun j => S.ℓ (b j)) (fun j => truncSqfreeMask R (b j)) -
            fairSignExpect (heightRoot (S.D X) b) (fun z => Φ z (fun j => truncSqfreeMask R (b j))) S.ℓ b)
      rw [hif, hm₀_vec]
    · intro m _ hne
      have hnot : ¬ (∀ j, (truncSqfreeMask R (b j) = 1) ↔ m j = true) := by
        intro hall
        apply hne
        funext j
        have h1 := (hall j).symm.trans (hm₀_iff j)
        cases hm1 : m j <;> cases hm2 : m₀ j <;> simp_all
      change (if (∀ j, (truncSqfreeMask R (b j) = 1) ↔ m j = true) then S.w X n else 0) * _ = 0
      simp only [hnot, ↓reduceIte, zero_mul]
    · intro hnot
      exact (hnot (Finset.mem_univ m₀)).elim
  obtain ⟨X_t, hXt⟩ := (Metric.tendsto_atTop.mp htrunc_lim) (ε / 2) (by linarith)
  refine ⟨max (max X_sf 1) X_t, ?_⟩
  intro X hX
  rw [dist_zero_right]
  have hXsf : X_sf ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hXt' : X_t ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  let b : ℕ → Fin S.k → ℕ := fun n j => beattyPos (S.α X j) (S.β X j) (S.e X j) n
  let T_exact : ℕ → ℂ := fun n =>
    Φ (fun j => S.ℓ (b n j)) (fun j => sqfreeMask (b n j)) -
      fairSignExpect (heightRoot (S.D X) (b n)) (fun z => Φ z (fun j => sqfreeMask (b n j))) S.ℓ (b n)
  let T_trunc : ℕ → ℂ := fun n =>
    Φ (fun j => S.ℓ (b n j)) (fun j => truncSqfreeMask R (b n j)) -
      fairSignExpect (heightRoot (S.D X) (b n)) (fun z => Φ z (fun j => truncSqfreeMask R (b n j))) S.ℓ (b n)
  have hsplit :
      ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X), S.w X n * T_exact n =
      ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X), S.w X n * (T_exact n - T_trunc n) +
      ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X), S.w X n * T_trunc n := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro n _; ring
  rw [hsplit]
  have hdiff_bd :
      ‖((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X), S.w X n * (T_exact n - T_trunc n)‖ ≤
        4 * B_Φ * (S.k : ℝ) * K_sf / (R : ℝ) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hpt : ∀ n : ℕ, ‖S.w X n * (T_exact n - T_trunc n)‖ ≤
        4 * B_Φ * ∑ j : Fin S.k, |sqfreeMask (b n j) - truncSqfreeMask R (b n j)| := by
      intro n
      by_cases heq : (fun j => sqfreeMask (b n j)) = (fun j => truncSqfreeMask R (b n j))
      · have hTeq : T_exact n = T_trunc n := by dsimp only [T_exact, T_trunc]; rw [heq]
        rw [hTeq, sub_self, mul_zero, norm_zero]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      · have hex : ∃ j : Fin S.k, sqfreeMask (b n j) ≠ truncSqfreeMask R (b n j) := by
          by_contra hall; push Not at hall; exact heq (funext hall)
        obtain ⟨j₀, hj₀⟩ := hex
        have h1_le : (1 : ℝ) ≤ ∑ j : Fin S.k, |sqfreeMask (b n j) - truncSqfreeMask R (b n j)| := by
          have hj_val : |sqfreeMask (b n j₀) - truncSqfreeMask R (b n j₀)| = 1 := by
            unfold sqfreeMask truncSqfreeMask at hj₀ ⊢
            split_ifs at hj₀ ⊢ <;> simp_all
          calc (1 : ℝ) = |sqfreeMask (b n j₀) - truncSqfreeMask R (b n j₀)| := hj_val.symm
            _ ≤ ∑ j : Fin S.k, |sqfreeMask (b n j) - truncSqfreeMask R (b n j)| :=
              Finset.single_le_sum (f := fun j => |sqfreeMask (b n j) - truncSqfreeMask R (b n j)|)
                (fun _ _ => abs_nonneg _) (Finset.mem_univ j₀)
        have hsq_01 : ∀ j, sqfreeMask (b n j) = 1 ∨ sqfreeMask (b n j) = 0 := by
          intro j; unfold sqfreeMask; split_ifs <;> [exact .inl rfl; exact .inr rfl]
        have htr_01 : ∀ j, truncSqfreeMask R (b n j) = 1 ∨ truncSqfreeMask R (b n j) = 0 := by
          intro j; unfold truncSqfreeMask; split_ifs <;> [exact .inl rfl; exact .inr rfl]
        have hTe : ‖T_exact n‖ ≤ 2 * B_Φ := by
          have h1 := hΦ_bd _ _ (fun j => S.hℓ.2.1 (b n j)) hsq_01
          have h2 := fairSignExpect_norm_le (heightRoot (S.D X) (b n)) S.hℓ (b n)
            (fun z => Φ z (fun j => sqfreeMask (b n j))) B_Φ (fun z hz => hΦ_bd z _ hz hsq_01)
          linarith [norm_sub_le (Φ (fun j => S.ℓ (b n j)) (fun j => sqfreeMask (b n j)))
            (fairSignExpect (heightRoot (S.D X) (b n)) (fun z => Φ z (fun j => sqfreeMask (b n j))) S.ℓ (b n))]
        have hTt : ‖T_trunc n‖ ≤ 2 * B_Φ := by
          have h1 := hΦ_bd _ _ (fun j => S.hℓ.2.1 (b n j)) htr_01
          have h2 := fairSignExpect_norm_le (heightRoot (S.D X) (b n)) S.hℓ (b n)
            (fun z => Φ z (fun j => truncSqfreeMask R (b n j))) B_Φ (fun z hz => hΦ_bd z _ hz htr_01)
          linarith [norm_sub_le (Φ (fun j => S.ℓ (b n j)) (fun j => truncSqfreeMask R (b n j)))
            (fairSignExpect (heightRoot (S.D X) (b n)) (fun z => Φ z (fun j => truncSqfreeMask R (b n j))) S.ℓ (b n))]
        rw [norm_mul]
        have hdiff : ‖T_exact n - T_trunc n‖ ≤ 4 * B_Φ := by linarith [norm_sub_le (T_exact n) (T_trunc n)]
        calc ‖S.w X n‖ * ‖T_exact n - T_trunc n‖
            ≤ 1 * (4 * B_Φ) := mul_le_mul (S.hw X n) hdiff (norm_nonneg _) zero_le_one
          _ = 4 * B_Φ * 1 := by ring
          _ ≤ 4 * B_Φ * ∑ j : Fin S.k, |sqfreeMask (b n j) - truncSqfreeMask R (b n j)| :=
              mul_le_mul_of_nonneg_left h1_le (by positivity)
    calc (X : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X), S.w X n * (T_exact n - T_trunc n)‖
        ≤ (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
            (4 * B_Φ * ∑ j : Fin S.k, |sqfreeMask (b n j) - truncSqfreeMask R (b n j)|) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hXpos.le)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => hpt n))
      _ = 4 * B_Φ * ∑ j : Fin S.k,
            ((X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
              |sqfreeMask (b n j) - truncSqfreeMask R (b n j)|) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          ring
      _ ≤ 4 * B_Φ * ∑ _j : Fin S.k, (K_sf / (R : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro j _
          exact hsf X (S.I_lo X) (S.I_hi X) R (S.α X j) (S.β X j) (S.e X j)
            hXsf (S.hI X).1 (S.hI X).2 hR1 (S.hα X j).1 (S.hα X j).2 (S.hβ X j) (S.he X j)
      _ = 4 * B_Φ * (S.k : ℝ) * K_sf / (R : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have htr_bd : ‖((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X), S.w X n * T_trunc n‖ < ε / 2 := by
    have := hXt X hXt'
    rwa [dist_zero_right] at this
  have htri := norm_add_le
    (((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X), S.w X n * (T_exact n - T_trunc n))
    (((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X), S.w X n * T_trunc n)
  linarith

private lemma moving_slope_sign_law (S : MovingSlopeSamplingInput) (Ψ : (Fin S.k → ℤ) → ℂ) :
    Filter.Tendsto
      (fun X : ℕ => ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
        S.w X n *
          (Ψ (fun j => S.ℓ (beattyPos (S.α X j) (S.β X j) (S.e X j) n)) -
            fairSignExpect
              (heightRoot (S.D X) (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n))
              Ψ S.ℓ (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n)))
      Filter.atTop (nhds 0) :=
  moving_slope_sqfree_mask_law S (fun z _ => Ψ z)

/-! ### 5. Conjunct 3 — Pairwise-Irrational Zero-Edge Threshold & `2^{-k}` Sign Uniformity -/

private lemma beattyPos_approx {c C α β : ℝ} {e : ℕ → ℤ} {n : ℕ}
    (hα : c ≤ α) (hβ : |β| ≤ C) (he : |(e n : ℝ)| ≤ C)
    (hn : 2 * C + 2 ≤ c * (n : ℝ)) :
    1 ≤ beattyPos α β e n ∧ |(beattyPos α β e n : ℝ) - α * (n : ℝ)| ≤ 2 * C + 1 := by
  have hCnn : 0 ≤ C := le_trans (abs_nonneg β) hβ
  have hpb : perturbedBeatty α β e n = ⌊α * (n : ℝ) + β⌋ + e n := rfl
  have hfl1 : α * (n : ℝ) + β - 1 < (⌊α * (n : ℝ) + β⌋ : ℝ) := Int.sub_one_lt_floor _
  have hfl2 : (⌊α * (n : ℝ) + β⌋ : ℝ) ≤ α * (n : ℝ) + β := Int.floor_le _
  have hβ_lo : -C ≤ β := (abs_le.mp hβ).1
  have hβ_hi : β ≤ C := (abs_le.mp hβ).2
  have he_lo : -C ≤ (e n : ℝ) := (abs_le.mp he).1
  have he_hi : (e n : ℝ) ≤ C := (abs_le.mp he).2
  have hαn : c * (n : ℝ) ≤ α * (n : ℝ) := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg n)
  have hpos_r : (1 : ℝ) < (perturbedBeatty α β e n : ℝ) := by
    rw [hpb, Int.cast_add]; linarith
  have hpos_z : (1 : ℤ) ≤ perturbedBeatty α β e n := by
    have : (1 : ℤ) < perturbedBeatty α β e n := by exact_mod_cast hpos_r
    omega
  have hbp : (beattyPos α β e n : ℤ) = perturbedBeatty α β e n := by
    unfold beattyPos
    exact Int.toNat_of_nonneg (by omega)
  have hbp_r : (beattyPos α β e n : ℝ) = (perturbedBeatty α β e n : ℝ) := by
    exact_mod_cast hbp
  constructor
  · omega
  · rw [hbp_r, hpb, Int.cast_add, abs_le]
    constructor <;> linarith

private lemma pairwise_irrational_zero_edge (S : MovingSlopeSamplingInput)
    (hconst : ∀ X j, S.α X j = S.α 0 j)
    (hirr : ∀ i j : Fin S.k, i ≠ j → Irrational (S.α 0 i / S.α 0 j))
    (M : ℕ) (hM : 1 ≤ M) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
      heightRoot M (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n) = id := by
  have hCnn : 0 ≤ S.C := le_trans (le_of_lt S.hc) S.hcC
  -- Finite set of nonzero rational pairs (p, q) with 0 ≤ p ≤ M, 1 ≤ q ≤ M
  let QM : Finset (ℕ × ℕ) := Finset.Icc 0 M ×ˢ Finset.Icc 1 M
  have hQM_ne : QM.Nonempty := ⟨(0, 1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le M⟩,
    Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩⟩
  -- For each distinct pair (i, j), positive separation δ_{i,j} > 0 from all rationals p/q in QM
  have hpair_sep : ∀ i j : Fin S.k, i ≠ j →
      ∃ δ : ℝ, 0 < δ ∧ ∀ p q : ℕ, p ≤ M → 1 ≤ q → q ≤ M →
        δ ≤ |(p : ℝ) / (q : ℝ) - S.α 0 i / S.α 0 j| := by
    intro i j hij
    let f : ℕ × ℕ → ℝ := fun pq => |(pq.1 : ℝ) / (pq.2 : ℝ) - S.α 0 i / S.α 0 j|
    have hf_pos : ∀ pq ∈ QM, 0 < f pq := by
      intro ⟨p, q⟩ hpq
      dsimp only [f]
      apply abs_pos.mpr
      intro h0
      have heq : (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) = S.α 0 i / S.α 0 j := by
        push_cast; linarith
      exact hirr i j hij ⟨(p : ℚ) / (q : ℚ), heq⟩
    let δ := (QM.image f).min' (hQM_ne.image f)
    have hmem_min : δ ∈ QM.image f := Finset.min'_mem (QM.image f) (hQM_ne.image f)
    obtain ⟨pq₀, hpq₀, hpq₀_eq⟩ := Finset.mem_image.mp hmem_min
    have hδ_pos : 0 < δ := by rw [← hpq₀_eq]; exact hf_pos pq₀ hpq₀
    refine ⟨δ, hδ_pos, ?_⟩
    intro p q hp hq1 hqM
    have hpq_mem : (p, q) ∈ QM :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, hp⟩, Finset.mem_Icc.mpr ⟨hq1, hqM⟩⟩
    exact Finset.min'_le (QM.image f) (f (p, q)) (Finset.mem_image_of_mem f hpq_mem)
  classical
  -- Take a uniform δ > 0 across all distinct pairs (i, j)
  have hunif_sep : ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin S.k, i ≠ j →
      ∀ p q : ℕ, p ≤ M → 1 ≤ q → q ≤ M →
        δ ≤ |(p : ℝ) / (q : ℝ) - S.α 0 i / S.α 0 j| := by
    let pairs : Finset (Fin S.k × Fin S.k) :=
      (Finset.univ : Finset (Fin S.k × Fin S.k)).filter (fun p => p.1 ≠ p.2)
    by_cases hne : pairs.Nonempty
    · let δf : Fin S.k × Fin S.k → ℝ := fun p =>
        if h : p.1 ≠ p.2 then (hpair_sep p.1 p.2 h).choose else 1
      let δ := (pairs.image δf).min' (hne.image δf)
      have hmin_mem : δ ∈ pairs.image δf := Finset.min'_mem (pairs.image δf) (hne.image δf)
      obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.mem_image.mp hmin_mem
      have hp₀_ne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀).2
      have hδ_pos : 0 < δ := by
        rw [← hp₀_eq]; dsimp only [δf]
        split_ifs
        exact (hpair_sep p₀.1 p₀.2 hp₀_ne).choose_spec.1
      refine ⟨δ, hδ_pos, ?_⟩
      intro i j hij p q hp hq1 hqM
      have hmem_ij : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩
      have hle : δ ≤ δf (i, j) := Finset.min'_le (pairs.image δf) (δf (i, j))
        (Finset.mem_image_of_mem δf hmem_ij)
      dsimp only [δf] at hle
      split_ifs at hle
      exact hle.trans ((hpair_sep i j hij).choose_spec.2 p q hp hq1 hqM)
    · refine ⟨1, zero_lt_one, ?_⟩
      intro i j hij
      have hmem_ij : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hmem_ij
      exact (Finset.notMem_empty _ hmem_ij).elim
  obtain ⟨δ, hδ_pos, hδ_sep⟩ := hunif_sep
  -- Choose X₀ large enough that beattyPos approximations give |b_i/b_j - α_i/α_j| < δ
  let E := 2 * S.C + 1
  have hE_pos : 0 < E := by dsimp only [E]; linarith
  let X₀ : ℕ := max (Nat.ceil ((4 * S.C + 4) / S.c) + 1)
    (Nat.ceil (2 * E * (S.C + S.c) / (S.c ^ 2 * δ)) + 1)
  refine ⟨X₀, ?_⟩
  intro X hX n hn
  have hXlo : X ≤ n := le_trans (S.hI X).1 (Finset.mem_Icc.mp hn).1
  have hn_ge1 : (4 * S.C + 4) / S.c < (n : ℝ) := by
    have h1 : Nat.ceil ((4 * S.C + 4) / S.c) + 1 ≤ n :=
      le_trans (le_trans (le_max_left _ _) hX) hXlo
    have h2 := Nat.le_ceil ((4 * S.C + 4) / S.c)
    have h3 : (Nat.ceil ((4 * S.C + 4) / S.c) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hcn4 : 4 * S.C + 4 ≤ S.c * (n : ℝ) := by
    have := (div_lt_iff₀ S.hc).mp hn_ge1
    linarith
  have hcn : 2 * S.C + 2 ≤ S.c * (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < S.c * (n : ℝ) := by linarith
    exact (mul_pos_iff_of_pos_left S.hc).mp this
  -- No edge between distinct vertices i ≠ j
  have hno_edge : ∀ i j : Fin S.k, i ≠ j →
      ¬ (ratHeight (beattyPos (S.α X i) (S.β X i) (S.e X i) n)
                   (beattyPos (S.α X j) (S.β X j) (S.e X j) n) ≤ M) := by
    intro i j hij hle
    have hbi := beattyPos_approx (S.hα X i).1 (S.hβ X i) (S.he X i n) hcn
    have hbj := beattyPos_approx (S.hα X j).1 (S.hβ X j) (S.he X j n) hcn
    set bi := beattyPos (S.α X i) (S.β X i) (S.e X i) n
    set bj := beattyPos (S.α X j) (S.β X j) (S.e X j) n
    set g := Nat.gcd bi bj
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left bj (by omega)
    set p := bi / g
    set q := bj / g
    have hpM : p ≤ M := le_trans (Nat.div_le_div_right (le_max_left bi bj)) hle
    have hqM : q ≤ M := le_trans (Nat.div_le_div_right (le_max_right bi bj)) hle
    have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right bi bj)) hg_pos
    have hpq_eq : (p : ℝ) / (q : ℝ) = (bi : ℝ) / (bj : ℝ) := by
      have h1 : g * p = bi := Nat.mul_div_cancel' (Nat.gcd_dvd_left bi bj)
      have h2 : g * q = bj := Nat.mul_div_cancel' (Nat.gcd_dvd_right bi bj)
      have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hbj_ne : (bj : ℝ) ≠ 0 := by exact_mod_cast (by omega : bj ≠ 0)
      have h1r : (g : ℝ) * (p : ℝ) = (bi : ℝ) := by exact_mod_cast h1
      have h2r : (g : ℝ) * (q : ℝ) = (bj : ℝ) := by exact_mod_cast h2
      rw [← h1r, ← h2r]
      field_simp [hg_ne, hq_ne]
    have hsep := hδ_sep i j hij p q hpM hq1 hqM
    rw [hpq_eq] at hsep
    -- Bound |bi / bj - α_i / α_j| < δ
    have hαi_eq : S.α X i = S.α 0 i := hconst X i
    have hαj_eq : S.α X j = S.α 0 j := hconst X j
    have hαi_le : S.α 0 i ≤ S.C := hαi_eq ▸ (S.hα X i).2
    have hαj_ge : S.c ≤ S.α 0 j := hαj_eq ▸ (S.hα X j).1
    have hαj_pos : 0 < S.α 0 j := lt_of_lt_of_le S.hc hαj_ge
    have hbj_ge : S.c * (n : ℝ) / 2 ≤ (bj : ℝ) := by
      have h1 : S.α 0 j * (n : ℝ) - E ≤ (bj : ℝ) := by
        have := (abs_le.mp hbj.2).1; rw [hαj_eq] at this; dsimp only [E]; linarith
      have h2 : S.c * (n : ℝ) ≤ S.α 0 j * (n : ℝ) := mul_le_mul_of_nonneg_right hαj_ge hn_pos.le
      dsimp only [E] at h1
      linarith
    have hbj_pos : (0 : ℝ) < (bj : ℝ) := by exact_mod_cast (by omega : 0 < bj)
    have hnum_bd : |(bi : ℝ) * S.α 0 j - S.α 0 i * (bj : ℝ)| ≤ E * (S.α 0 j + S.α 0 i) := by
      have hid : (bi : ℝ) * S.α 0 j - S.α 0 i * (bj : ℝ) =
          ((bi : ℝ) - S.α 0 i * (n : ℝ)) * S.α 0 j -
          S.α 0 i * ((bj : ℝ) - S.α 0 j * (n : ℝ)) := by ring
      rw [hid]
      have h1 : |(bi : ℝ) - S.α 0 i * (n : ℝ)| ≤ E := by rw [← hαi_eq]; exact hbi.2
      have h2 : |(bj : ℝ) - S.α 0 j * (n : ℝ)| ≤ E := by rw [← hαj_eq]; exact hbj.2
      have hαi_nn : 0 ≤ S.α 0 i := le_trans S.hc.le (hαi_eq ▸ (S.hα X i).1)
      calc _ ≤ |((bi : ℝ) - S.α 0 i * (n : ℝ)) * S.α 0 j| +
              |S.α 0 i * ((bj : ℝ) - S.α 0 j * (n : ℝ))| := abs_sub _ _
        _ = |(bi : ℝ) - S.α 0 i * (n : ℝ)| * S.α 0 j +
            S.α 0 i * |(bj : ℝ) - S.α 0 j * (n : ℝ)| := by
            rw [abs_mul, abs_mul, abs_of_pos hαj_pos, abs_of_nonneg hαi_nn]
        _ ≤ E * S.α 0 j + S.α 0 i * E := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_right h1 hαj_pos.le
            · exact mul_le_mul_of_nonneg_left h2 hαi_nn
        _ = E * (S.α 0 j + S.α 0 i) := by ring
    have hratio_bd : |(bi : ℝ) / (bj : ℝ) - S.α 0 i / S.α 0 j| < δ := by
      have hfrac : (bi : ℝ) / (bj : ℝ) - S.α 0 i / S.α 0 j =
          ((bi : ℝ) * S.α 0 j - S.α 0 i * (bj : ℝ)) / ((bj : ℝ) * S.α 0 j) := by
        field_simp [hbj_pos.ne', hαj_pos.ne']
      rw [hfrac, abs_div, abs_of_pos (mul_pos hbj_pos hαj_pos), div_lt_iff₀ (mul_pos hbj_pos hαj_pos)]
      have hn_ge2 : 2 * E * (S.C + S.c) / (S.c ^ 2 * δ) < (n : ℝ) := by
        have h1 : Nat.ceil (2 * E * (S.C + S.c) / (S.c ^ 2 * δ)) + 1 ≤ n :=
          le_trans (le_trans (le_max_right _ _) hX) hXlo
        have h2 := Nat.le_ceil (2 * E * (S.C + S.c) / (S.c ^ 2 * δ))
        have h3 : (Nat.ceil (2 * E * (S.C + S.c) / (S.c ^ 2 * δ)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
        linarith
      have hden_gt : E * (S.C + S.c) < δ * (S.c * (n : ℝ) / 2 * S.c) := by
        have h1 : 2 * E * (S.C + S.c) < (n : ℝ) * (S.c ^ 2 * δ) :=
          (div_lt_iff₀ (mul_pos (sq_pos_of_pos S.hc) hδ_pos)).mp hn_ge2
        nlinarith
      have hnum_le : E * (S.α 0 j + S.α 0 i) ≤ E * (S.α 0 j + S.C) := by nlinarith
      have hmul_c : E * (S.α 0 j + S.C) * S.c ≤ E * (S.C + S.c) * S.α 0 j := by
        have hEC : 0 ≤ E * S.C := mul_nonneg hE_pos.le hCnn
        nlinarith
      have hden_ge : δ * (S.c * (n : ℝ) / 2) * S.α 0 j ≤ δ * ((bj : ℝ) * S.α 0 j) := by
        have : S.c * (n : ℝ) / 2 * S.α 0 j ≤ (bj : ℝ) * S.α 0 j :=
          mul_le_mul_of_nonneg_right hbj_ge hαj_pos.le
        nlinarith
      have : E * (S.α 0 j + S.C) < δ * (S.c * (n : ℝ) / 2) * S.α 0 j := by
        have h1 : E * (S.α 0 j + S.C) * S.c < δ * (S.c * (n : ℝ) / 2) * S.α 0 j * S.c := by
          have h2 : E * (S.C + S.c) * S.α 0 j < δ * (S.c * (n : ℝ) / 2 * S.c) * S.α 0 j :=
            mul_lt_mul_of_pos_right hden_gt hαj_pos
          linarith
        exact lt_of_mul_lt_mul_right h1 S.hc.le
      linarith
    linarith
  -- Since there are no edges between distinct vertices, heightReach M b i j ↔ i = j
  funext i
  unfold heightRoot
  have hfilt :
      Finset.univ.filter (heightReach M (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n) i) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hreach
      induction hreach with
      | refl => rfl
      | @tail b c _ hbc ih =>
        subst ih
        by_contra hne
        exact hno_edge b c (Ne.symm hne) hbc
    · rintro rfl
      exact Relation.ReflTransGen.refl
  simp [hfilt]

private lemma fairSignExpect_id_indicator {k : ℕ} {ℓ : ℕ → ℤ} (hℓ : IsSignCompMult ℓ)
    (b : Fin k → ℕ) (ε : Fin k → ℤ) (hε : ∀ j, ε j = 1 ∨ ε j = -1) :
    fairSignExpect id (fun z => if z = ε then (1 : ℂ) else 0) ℓ b = ((2 : ℂ) ^ k)⁻¹ := by
  unfold fairSignExpect
  have hcomp : ∀ σ : Fin k → Bool, compSignVec id ℓ b σ = signVec σ := by
    intro σ; funext j
    unfold compSignVec ratSignExt signVec
    dsimp only [id_eq]
    rcases hℓ.2.1 (b j) with h | h <;> simp [h]
  simp_rw [hcomp]
  obtain ⟨σ₀, hσ₀⟩ := exists_signVec_eq ε hε
  have hsum : ∑ σ : Fin k → Bool, (if signVec σ = ε then (1 : ℂ) else 0) = 1 := by
    rw [Finset.sum_eq_single σ₀]
    · simp [hσ₀]
    · intro σ _ hne
      have hne' : signVec σ ≠ ε := fun h => hne (signVec_inj (h.trans hσ₀.symm))
      simp [hne']
    · intro hnot
      exact (hnot (Finset.mem_univ σ₀)).elim
  rw [hsum, mul_one]

private lemma pairwise_irrational_sign_uniformity (S : MovingSlopeSamplingInput)
    (hconst : ∀ X j, S.α X j = S.α 0 j)
    (hirr : ∀ i j : Fin S.k, i ≠ j → Irrational (S.α 0 i / S.α 0 j))
    (ε : Fin S.k → ℤ) (hε : ∀ j, ε j = 1 ∨ ε j = -1) :
    Filter.Tendsto
      (fun X : ℕ => ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
        S.w X n *
          ((if (fun j => S.ℓ (beattyPos (S.α X j) (S.β X j) (S.e X j) n)) = ε
            then (1 : ℂ) else 0) - ((2 : ℂ) ^ S.k)⁻¹))
      Filter.atTop (nhds 0) := by
  let Ψ : (Fin S.k → ℤ) → ℂ := fun z => if z = ε then (1 : ℂ) else 0
  have hlaw := moving_slope_sign_law S Ψ
  -- Show the difference between fairSignExpect (heightRoot (D X)) and ((2 : ℂ) ^ S.k)⁻¹ tends to 0
  have hdiff_lim :
      Filter.Tendsto
        (fun X : ℕ => ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
          S.w X n *
            (fairSignExpect (heightRoot (S.D X) (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n))
              Ψ S.ℓ (fun j => beattyPos (S.α X j) (S.β X j) (S.e X j) n) - ((2 : ℂ) ^ S.k)⁻¹))
        Filter.atTop (nhds 0) := by
    obtain ⟨K_f, hKf_pos, X_f, hmis⟩ := heightRoot_mismatch_density S
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let C_k : ℝ := 2 * (S.k : ℝ) ^ 2 * K_f
    have hCk_pos : 0 < C_k := by
      have : (1 : ℝ) ≤ (S.k : ℝ) := by exact_mod_cast S.hk
      dsimp only [C_k]; positivity
    let M : ℕ := max 1 (Nat.ceil (2 * C_k / δ) + 1)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hM_small : C_k / (M : ℝ) < δ / 2 := by
      rw [div_lt_iff₀ hMpos]
      have hM_gt : 2 * C_k / δ < (M : ℝ) := by
        have h1 : Nat.ceil (2 * C_k / δ) + 1 ≤ M := le_max_right _ _
        have h2 := Nat.le_ceil (2 * C_k / δ)
        have h3 : (Nat.ceil (2 * C_k / δ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h1
        linarith
      have h4 := (div_lt_iff₀ hδ).mp hM_gt
      linarith
    obtain ⟨X_z, hXz⟩ := pairwise_irrational_zero_edge S hconst hirr M hM1
    obtain ⟨X_D, hXD⟩ := Filter.eventually_atTop.mp (S.hD_top.eventually (Filter.eventually_ge_atTop M))
    obtain ⟨X_lit, hXlit⟩ := (Metric.tendsto_atTop.mp S.hD_little) (δ / (2 * C_k)) (by positivity)
    refine ⟨max (max X_f 1) (max (max X_z X_D) X_lit), ?_⟩
    intro X hX
    rw [dist_zero_right]
    have hXf : X_f ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
    have hX1 : 1 ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
    have hXz' : X_z ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX))
    have hXD' : M ≤ S.D X := hXD X (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)))
    have hXlit' : X_lit ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    let b : ℕ → Fin S.k → ℕ := fun n j => beattyPos (S.α X j) (S.β X j) (S.e X j) n
    let bad := (Finset.Icc (S.I_lo X) (S.I_hi X)).filter (fun n => heightRoot (S.D X) (b n) ≠ heightRoot M (b n))
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_bd :
        ‖∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
          S.w X n * (fairSignExpect (heightRoot (S.D X) (b n)) Ψ S.ℓ (b n) - ((2 : ℂ) ^ S.k)⁻¹)‖ ≤
          2 * (bad.card : ℝ) := by
      calc _ ≤ ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
            ‖S.w X n * (fairSignExpect (heightRoot (S.D X) (b n)) Ψ S.ℓ (b n) - ((2 : ℂ) ^ S.k)⁻¹)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
            (if heightRoot (S.D X) (b n) ≠ heightRoot M (b n) then (2 : ℝ) else 0) := by
          apply Finset.sum_le_sum; intro n hn
          split_ifs with hne
          · rw [norm_mul]
            have h1 := fairSignExpect_norm_le (heightRoot (S.D X) (b n)) S.hℓ (b n) Ψ 1
              (fun z _ => by dsimp only [Ψ]; split_ifs <;> simp)
            have h2 : ‖((2 : ℂ) ^ S.k)⁻¹‖ ≤ 1 := by
              rw [norm_inv, norm_pow, Complex.norm_ofNat]
              exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
            have hdiff : ‖fairSignExpect (heightRoot (S.D X) (b n)) Ψ S.ℓ (b n) - ((2 : ℂ) ^ S.k)⁻¹‖ ≤ 2 := by
              linarith [norm_sub_le (fairSignExpect (heightRoot (S.D X) (b n)) Ψ S.ℓ (b n)) (((2 : ℂ) ^ S.k)⁻¹)]
            calc ‖S.w X n‖ * _ ≤ 1 * 2 := mul_le_mul (S.hw X n) hdiff (norm_nonneg _) zero_le_one
              _ = 2 := one_mul 2
          · push Not at hne
            have hid : heightRoot M (b n) = id := hXz X hXz' n hn
            rw [hne, hid, fairSignExpect_id_indicator S.hℓ (b n) ε hε, sub_self, mul_zero, norm_zero]
        _ = 2 * (bad.card : ℝ) := by
          dsimp only [bad]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hmisX := hmis X M hXf hM1 hXD'
    have hDX_small : C_k * ((S.D X : ℝ) / (X : ℝ)) < δ / 2 := by
      have h1 := hXlit X hXlit'
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      have h2 : (S.D X : ℝ) / (X : ℝ) * (2 * C_k) < δ := (lt_div_iff₀ (by positivity)).mp h1
      linarith
    have hstep :
        (X : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
          S.w X n * (fairSignExpect (heightRoot (S.D X) (b n)) Ψ S.ℓ (b n) - ((2 : ℂ) ^ S.k)⁻¹)‖ ≤
        C_k * (1 / (M : ℝ) + (S.D X : ℝ) / (X : ℝ)) := by
      calc (X : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (S.I_lo X) (S.I_hi X),
              S.w X n * (fairSignExpect (heightRoot (S.D X) (b n)) Ψ S.ℓ (b n) - ((2 : ℂ) ^ S.k)⁻¹)‖
          ≤ (X : ℝ)⁻¹ * (2 * (bad.card : ℝ)) := mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hXpos.le)
        _ = 2 * ((bad.card : ℝ) / (X : ℝ)) := by ring
        _ ≤ 2 * ((S.k : ℝ) ^ 2 * K_f * (1 / (M : ℝ) + (S.D X : ℝ) / (X : ℝ))) :=
            mul_le_mul_of_nonneg_left hmisX (by norm_num)
        _ = C_k * (1 / (M : ℝ) + (S.D X : ℝ) / (X : ℝ)) := by dsimp only [C_k]; ring
    have hsplit_C : C_k * (1 / (M : ℝ) + (S.D X : ℝ) / (X : ℝ)) =
        C_k / (M : ℝ) + C_k * ((S.D X : ℝ) / (X : ℝ)) := by ring
    linarith
  have hadd := hlaw.add hdiff_lim
  rw [add_zero] at hadd
  refine hadd.congr (fun X => ?_)
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  dsimp only [Ψ]
  ring

/-! ### 6. Target 5 Assembly -/

/-- **Target 5 (Conditional Dyadic Moving-Slope & Pairwise-Irrational Reduction for Theorems 1.2 & 1.3).** -/
public theorem target5_thm12_thm13_cor16_moving_slope_and_chrst (S : MovingSlopeSamplingInput) :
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
          Filter.atTop (nhds 0))) :=
  ⟨moving_slope_sign_law S, moving_slope_sqfree_mask_law S,
   fun hconst hirr => ⟨pairwise_irrational_zero_edge S hconst hirr,
     pairwise_irrational_sign_uniformity S hconst hirr⟩⟩

end BeattyChowlaElliott
