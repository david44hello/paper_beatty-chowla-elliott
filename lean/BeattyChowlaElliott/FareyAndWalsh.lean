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
import BeattyChowlaElliott.CollisionEntropy
import Mathlib.Tactic

/-!
# Target 2 — Universal Farey Spacing, Fair-Sign Walsh Algebra, and Squarefree Masks

Proves `target2_farey_spacing_and_component_sign_algebra` unconditionally from Mathlib:
- Farey cross-difference separation `|a₁/b₁ - a₂/b₂| ≥ 1 / (4 L²)`;
- Lemma 4.1 Eq. (4.3): uniform moving-slope intermediate-height bound `O_{c,C}(1/M + D/X)`;
- Lemma 4.1 Eq. (4.4): uniform moving-slope common-prime collision bound `O_{c,C}(1/M + 1/P)`;
- Section 4.2 Eqs. (4.8)–(4.10): rational-extension invariance, `IsRootedPartition (heightRoot M b)`,
  and exact connected-component fair-sign Walsh expectation & odd-block residual identity;
- Section 4.3 Eq. (4.21): uniform squarefree-mask truncation error `O_{c,C}(1/R)`.
-/

namespace BeattyChowlaElliott

open scoped BigOperators

/-! ### 1. Farey Cross-Difference Separation and 1D Packing Lemma -/

private lemma farey_separation (a₁ b₁ a₂ b₂ L : ℕ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (_hL : 0 < L)
    (h1 : ratHeight a₁ b₁ ≤ 2 * L) (h2 : ratHeight a₂ b₂ ≤ 2 * L)
    (hne : (a₁ : ℝ) / (b₁ : ℝ) ≠ (a₂ : ℝ) / (b₂ : ℝ)) :
    (1 : ℝ) / (4 * (L : ℝ) ^ 2) ≤ |(a₁ : ℝ) / (b₁ : ℝ) - (a₂ : ℝ) / (b₂ : ℝ)| := by
  set g₁ := Nat.gcd a₁ b₁
  set g₂ := Nat.gcd a₂ b₂
  have hg₁ : 0 < g₁ := Nat.gcd_pos_of_pos_right a₁ hb₁
  have hg₂ : 0 < g₂ := Nat.gcd_pos_of_pos_right a₂ hb₂
  set p₁ := a₁ / g₁
  set q₁ := b₁ / g₁
  set p₂ := a₂ / g₂
  set q₂ := b₂ / g₂
  have ha₁ : a₁ = p₁ * g₁ := (Nat.div_mul_cancel (Nat.gcd_dvd_left a₁ b₁)).symm
  have hb₁_eq : b₁ = q₁ * g₁ := (Nat.div_mul_cancel (Nat.gcd_dvd_right a₁ b₁)).symm
  have ha₂ : a₂ = p₂ * g₂ := (Nat.div_mul_cancel (Nat.gcd_dvd_left a₂ b₂)).symm
  have hb₂_eq : b₂ = q₂ * g₂ := (Nat.div_mul_cancel (Nat.gcd_dvd_right a₂ b₂)).symm
  have hq₁_pos : 0 < q₁ := by
    by_contra h0; push Not at h0
    have : q₁ = 0 := Nat.eq_zero_of_le_zero h0
    rw [this, zero_mul] at hb₁_eq; omega
  have hq₂_pos : 0 < q₂ := by
    by_contra h0; push Not at h0
    have : q₂ = 0 := Nat.eq_zero_of_le_zero h0
    rw [this, zero_mul] at hb₂_eq; omega
  have hq₁_le : q₁ ≤ 2 * L := by
    calc q₁ = b₁ / g₁ := rfl
      _ ≤ max a₁ b₁ / g₁ := Nat.div_le_div_right (le_max_right a₁ b₁)
      _ = ratHeight a₁ b₁ := rfl
      _ ≤ 2 * L := h1
  have hq₂_le : q₂ ≤ 2 * L := by
    calc q₂ = b₂ / g₂ := rfl
      _ ≤ max a₂ b₂ / g₂ := Nat.div_le_div_right (le_max_right a₂ b₂)
      _ = ratHeight a₂ b₂ := rfl
      _ ≤ 2 * L := h2
  have hfrac₁ : (a₁ : ℝ) / (b₁ : ℝ) = (p₁ : ℝ) / (q₁ : ℝ) := by
    rw [ha₁, hb₁_eq]; push_cast
    have : (g₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [this]
  have hfrac₂ : (a₂ : ℝ) / (b₂ : ℝ) = (p₂ : ℝ) / (q₂ : ℝ) := by
    rw [ha₂, hb₂_eq]; push_cast
    have : (g₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [this]
  rw [hfrac₁, hfrac₂] at hne ⊢
  have hq₁_r : (0 : ℝ) < (q₁ : ℝ) := by positivity
  have hq₂_r : (0 : ℝ) < (q₂ : ℝ) := by positivity
  have hcross_ne : (p₁ : ℤ) * (q₂ : ℤ) - (p₂ : ℤ) * (q₁ : ℤ) ≠ 0 := by
    intro h0
    apply hne
    rw [div_eq_div_iff (ne_of_gt hq₁_r) (ne_of_gt hq₂_r)]
    have h0r : (p₁ : ℝ) * (q₂ : ℝ) - (p₂ : ℝ) * (q₁ : ℝ) = 0 := by exact_mod_cast h0
    linarith
  have hcross_ge1 : (1 : ℝ) ≤ |(p₁ : ℝ) * (q₂ : ℝ) - (p₂ : ℝ) * (q₁ : ℝ)| := by
    have hz : (1 : ℤ) ≤ |(p₁ : ℤ) * (q₂ : ℤ) - (p₂ : ℤ) * (q₁ : ℤ)| := Int.one_le_abs hcross_ne
    exact_mod_cast hz
  have hdiff_eq : |(p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ)| =
      |(p₁ : ℝ) * (q₂ : ℝ) - (p₂ : ℝ) * (q₁ : ℝ)| / ((q₁ : ℝ) * (q₂ : ℝ)) := by
    rw [div_sub_div _ _ (ne_of_gt hq₁_r) (ne_of_gt hq₂_r), abs_div, abs_of_pos (mul_pos hq₁_r hq₂_r)]
    congr 1; ring_nf
  rw [hdiff_eq]
  have hq_prod : (q₁ : ℝ) * (q₂ : ℝ) ≤ 4 * (L : ℝ) ^ 2 := by
    have h1r : (q₁ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hq₁_le
    have h2r : (q₂ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hq₂_le
    nlinarith
  calc (1 : ℝ) / (4 * (L : ℝ) ^ 2)
      ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (mul_pos hq₁_r hq₂_r) hq_prod
    _ ≤ |(p₁ : ℝ) * (q₂ : ℝ) - (p₂ : ℝ) * (q₁ : ℝ)| / ((q₁ : ℝ) * (q₂ : ℝ)) :=
        div_le_div_of_nonneg_right hcross_ge1 (le_of_lt (mul_pos hq₁_r hq₂_r))

private lemma finset_separated_packing_bound (T : Finset ℝ) (u v δ : ℝ)
    (huv : u ≤ v) (hδ : 0 < δ)
    (hmem : ∀ x ∈ T, u ≤ x ∧ x ≤ v)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → δ ≤ |x - y|) :
    (T.card : ℝ) ≤ 1 + (v - u) / δ := by
  by_cases hne : T.Nonempty
  · set m := T.card
    have hm : 1 ≤ m := hne.card_pos
    let f : Fin m ↪o ℝ := T.orderEmbOfFin rfl
    have hf_mem : ∀ i : Fin m, f i ∈ T := fun i => Finset.orderEmbOfFin_mem T rfl i
    have hstep : ∀ i : ℕ, (hi : i < m) → f ⟨0, hm⟩ + (i : ℝ) * δ ≤ f ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hk' : k < m := Nat.lt_of_succ_lt hk
        have hlt : f ⟨k, hk'⟩ < f ⟨k + 1, hk⟩ := f.strictMono (by show k < k + 1; omega)
        have hgap : δ ≤ f ⟨k + 1, hk⟩ - f ⟨k, hk'⟩ := by
          have hs := hsep (f ⟨k + 1, hk⟩) (hf_mem _) (f ⟨k, hk'⟩) (hf_mem _) (ne_of_gt hlt)
          rwa [abs_of_pos (sub_pos.mpr hlt)] at hs
        have hih := ih hk'
        push_cast
        linarith
    have hlast := hstep (m - 1) (by omega)
    have hlow : u ≤ f ⟨0, hm⟩ := (hmem _ (hf_mem _)).1
    have hhigh : f ⟨m - 1, by omega⟩ ≤ v := (hmem _ (hf_mem _)).2
    have hsub : ((m - 1 : ℕ) : ℝ) * δ ≤ v - u := by linarith
    have hdiv : ((m - 1 : ℕ) : ℝ) ≤ (v - u) / δ := (le_div_iff₀ hδ).mpr hsub
    rw [Nat.cast_sub hm, Nat.cast_one] at hdiv
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ (v - u) / δ := div_nonneg (sub_nonneg.mpr huv) (le_of_lt hδ)
    linarith

/-! ### 2. Lemma 4.1 Uniform Moving-Slope Bounds (Eqs. 4.3–4.4) -/

private lemma beattyPos_bounds_dyadic (c C α β : ℝ) (e : ℕ → ℤ) (X n : ℕ)
    (hc : 0 < c) (hcC : c ≤ C) (hα1 : c ≤ α) (hα2 : α ≤ C) (hβ : |β| ≤ C)
    (he : |(e n : ℝ)| ≤ C) (hX : Nat.ceil ((4 * C + 4) / c) + 1 ≤ X)
    (hn1 : X ≤ n) (hn2 : n ≤ 2 * X) :
    (1 : ℕ) ≤ beattyPos α β e n ∧
    ((beattyPos α β e n : ℤ) : ℝ) = ((perturbedBeatty α β e n : ℤ) : ℝ) ∧
    (c / 2) * (X : ℝ) ≤ (beattyPos α β e n : ℝ) ∧
    (beattyPos α β e n : ℝ) ≤ 3 * C * (X : ℝ) ∧
    |(beattyPos α β e n : ℝ) - α * (n : ℝ)| ≤ 2 * C + 1 := by
  have hC0 : 0 < C := lt_of_lt_of_le hc hcC
  have hX_ge : (4 * C + 4) / c ≤ (X : ℝ) := by
    have : (Nat.ceil ((4 * C + 4) / c) : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (show Nat.ceil ((4 * C + 4) / c) ≤ X by omega)
    exact le_trans (Nat.le_ceil _) this
  have hcX : 4 * C + 4 ≤ c * (X : ℝ) := by
    have := (div_le_iff₀ hc).mp hX_ge
    linarith
  have hβb := abs_le.mp hβ
  have heb := abs_le.mp he
  have hfl_le : ((⌊α * (n : ℝ) + β⌋ : ℤ) : ℝ) ≤ α * (n : ℝ) + β := Int.floor_le _
  have hfl_gt : α * (n : ℝ) + β - 1 < ((⌊α * (n : ℝ) + β⌋ : ℤ) : ℝ) := by
    linarith [Int.lt_floor_add_one (α * (n : ℝ) + β)]
  have hpb_cast : ((perturbedBeatty α β e n : ℤ) : ℝ) =
      ((⌊α * (n : ℝ) + β⌋ : ℤ) : ℝ) + (e n : ℝ) := by
    unfold perturbedBeatty; push_cast; ring
  have hdiff : |((perturbedBeatty α β e n : ℤ) : ℝ) - α * (n : ℝ)| ≤ 2 * C + 1 := by
    rw [hpb_cast, abs_le]
    constructor <;> linarith
  have hn1r : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2r : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn2
  have hαn_lo : c * (X : ℝ) ≤ α * (n : ℝ) := by nlinarith
  have hαn_hi : α * (n : ℝ) ≤ 2 * C * (X : ℝ) := by nlinarith
  have hpb_lo : (c / 2) * (X : ℝ) ≤ ((perturbedBeatty α β e n : ℤ) : ℝ) := by
    linarith [(abs_le.mp hdiff).1]
  have hpb_ge1 : (1 : ℝ) ≤ ((perturbedBeatty α β e n : ℤ) : ℝ) := by linarith
  have hpb_pos_z : (1 : ℤ) ≤ perturbedBeatty α β e n := by exact_mod_cast hpb_ge1
  have htoNat : ((beattyPos α β e n : ℕ) : ℤ) = perturbedBeatty α β e n := by
    unfold beattyPos
    exact Int.toNat_of_nonneg (by omega)
  have htoNat_r : (beattyPos α β e n : ℝ) = ((perturbedBeatty α β e n : ℤ) : ℝ) := by
    exact_mod_cast htoNat
  have hpos1 : 1 ≤ beattyPos α β e n := by omega
  have hpb_hi : (beattyPos α β e n : ℝ) ≤ 3 * C * (X : ℝ) := by
    rw [htoNat_r]
    have hCX : 2 * C + 1 ≤ C * (X : ℝ) := by
      have : c * (X : ℝ) ≤ C * (X : ℝ) := mul_le_mul_of_nonneg_right hcC (Nat.cast_nonneg X)
      linarith
    linarith [(abs_le.mp hdiff).2]
  refine ⟨hpos1, by exact_mod_cast htoNat, ?_, hpb_hi, ?_⟩
  · rwa [htoNat_r]
  · rwa [htoNat_r]

private lemma farey_dyadic_band_bound (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (X I_lo I_hi L : ℕ) (α₁ α₂ β₁ β₂ : ℝ) (e₁ e₂ : ℕ → ℤ)
    (hX : Nat.ceil ((4 * C + 4) / c) + 1 ≤ X)
    (hI₁ : X ≤ I_lo) (hI₂ : I_hi ≤ 2 * X) (hL : 1 ≤ L)
    (hα₁ : c ≤ α₁) (hα₁' : α₁ ≤ C) (hα₂ : c ≤ α₂) (hα₂' : α₂ ≤ C)
    (hβ₁ : |β₁| ≤ C) (hβ₂ : |β₂| ≤ C)
    (he₁ : ∀ n, |(e₁ n : ℝ)| ≤ C) (he₂ : ∀ n, |(e₂ n : ℝ)| ≤ C) :
    (((Finset.Icc I_lo I_hi).filter (fun n =>
      L < ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ∧
      ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ≤ 2 * L)).card : ℝ) ≤
      ((multiplicityBound c C : ℝ) * (18 * C ^ 2 / c)) *
        ((X : ℝ) / (L : ℝ) + (32 * C * (2 * C + 1) / c ^ 2) * (L : ℝ)) := by
  have hC0 : 0 < C := lt_of_lt_of_le hc hcC
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : 1 ≤ X := by omega
    positivity
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  set S := (Finset.Icc I_lo I_hi).filter (fun n =>
    L < ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ∧
    ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ≤ 2 * L)
  let r : ℕ → ℝ := fun n =>
    (beattyPos α₁ β₁ e₁ n : ℝ) / (beattyPos α₂ β₂ e₂ n : ℝ)
  set T : Finset ℝ := S.image r
  set C_gap : ℝ := 4 * C * (2 * C + 1) / c ^ 2
  -- Step 1: Every `n ∈ S` satisfies `|r n - α₁ / α₂| ≤ C_gap / X`
  have hgap : ∀ x ∈ T, α₁ / α₂ - C_gap / (X : ℝ) ≤ x ∧ x ≤ α₁ / α₂ + C_gap / (X : ℝ) := by
    intro x hx
    obtain ⟨n, hnS, rfl⟩ := Finset.mem_image.mp hx
    have hnI := (Finset.mem_filter.mp hnS).1
    have hn1 : X ≤ n := le_trans hI₁ (Finset.mem_Icc.mp hnI).1
    have hn2 : n ≤ 2 * X := le_trans (Finset.mem_Icc.mp hnI).2 hI₂
    have hb1 := beattyPos_bounds_dyadic c C α₁ β₁ e₁ X n hc hcC hα₁ hα₁' hβ₁ (he₁ n) hX hn1 hn2
    have hb2 := beattyPos_bounds_dyadic c C α₂ β₂ e₂ X n hc hcC hα₂ hα₂' hβ₂ (he₂ n) hX hn1 hn2
    have hb2_pos : (0 : ℝ) < (beattyPos α₂ β₂ e₂ n : ℝ) := by exact_mod_cast hb2.1
    have hα₂_pos : 0 < α₂ := lt_of_lt_of_le hc hα₂
    have hdiff_eq : r n - α₁ / α₂ =
        (α₂ * ((beattyPos α₁ β₁ e₁ n : ℝ) - α₁ * (n : ℝ)) -
         α₁ * ((beattyPos α₂ β₂ e₂ n : ℝ) - α₂ * (n : ℝ))) /
          (α₂ * (beattyPos α₂ β₂ e₂ n : ℝ)) := by
      dsimp [r]
      field_simp [ne_of_gt hb2_pos, ne_of_gt hα₂_pos]
      ring
    have hnum : |α₂ * ((beattyPos α₁ β₁ e₁ n : ℝ) - α₁ * (n : ℝ)) -
        α₁ * ((beattyPos α₂ β₂ e₂ n : ℝ) - α₂ * (n : ℝ))| ≤ 2 * C * (2 * C + 1) := by
      calc |α₂ * ((beattyPos α₁ β₁ e₁ n : ℝ) - α₁ * (n : ℝ)) -
            α₁ * ((beattyPos α₂ β₂ e₂ n : ℝ) - α₂ * (n : ℝ))|
          ≤ |α₂ * ((beattyPos α₁ β₁ e₁ n : ℝ) - α₁ * (n : ℝ))| +
            |α₁ * ((beattyPos α₂ β₂ e₂ n : ℝ) - α₂ * (n : ℝ))| := abs_sub _ _
        _ = α₂ * |(beattyPos α₁ β₁ e₁ n : ℝ) - α₁ * (n : ℝ)| +
            α₁ * |(beattyPos α₂ β₂ e₂ n : ℝ) - α₂ * (n : ℝ)| := by
            rw [abs_mul, abs_of_pos hα₂_pos, abs_mul, abs_of_pos (lt_of_lt_of_le hc hα₁)]
        _ ≤ C * (2 * C + 1) + C * (2 * C + 1) := by
            gcongr; exact hb1.2.2.2.2; exact hb2.2.2.2.2
        _ = 2 * C * (2 * C + 1) := by ring
    have hden : (c ^ 2 / 2) * (X : ℝ) ≤ α₂ * (beattyPos α₂ β₂ e₂ n : ℝ) := by
      have h1 : c * ((c / 2) * (X : ℝ)) ≤ α₂ * (beattyPos α₂ β₂ e₂ n : ℝ) :=
        mul_le_mul hα₂ hb2.2.2.1 (by positivity) (le_of_lt hα₂_pos)
      linarith
    have habs : |r n - α₁ / α₂| ≤ C_gap / (X : ℝ) := by
      rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hα₂_pos hb2_pos)]
      calc |α₂ * ((beattyPos α₁ β₁ e₁ n : ℝ) - α₁ * (n : ℝ)) -
            α₁ * ((beattyPos α₂ β₂ e₂ n : ℝ) - α₂ * (n : ℝ))| /
              (α₂ * (beattyPos α₂ β₂ e₂ n : ℝ))
          ≤ (2 * C * (2 * C + 1)) / ((c ^ 2 / 2) * (X : ℝ)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = C_gap / (X : ℝ) := by
            dsimp [C_gap]
            field_simp [ne_of_gt hc, ne_of_gt hXpos]
            ring
    have habs' := abs_le.mp habs
    constructor <;> linarith
  -- Step 2: Distinct elements of `T` are separated by `1 / (4 L²)`
  have hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (1 : ℝ) / (4 * (L : ℝ) ^ 2) ≤ |x - y| := by
    intro x hx y hy hxy
    obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨n₂, hn₂, rfl⟩ := Finset.mem_image.mp hy
    have hI_1 := (Finset.mem_filter.mp hn₁).1
    have hI_2 := (Finset.mem_filter.mp hn₂).1
    have hb1 := beattyPos_bounds_dyadic c C α₂ β₂ e₂ X n₁ hc hcC hα₂ hα₂' hβ₂ (he₂ n₁) hX
      (le_trans hI₁ (Finset.mem_Icc.mp hI_1).1) (le_trans (Finset.mem_Icc.mp hI_1).2 hI₂)
    have hb2 := beattyPos_bounds_dyadic c C α₂ β₂ e₂ X n₂ hc hcC hα₂ hα₂' hβ₂ (he₂ n₂) hX
      (le_trans hI₁ (Finset.mem_Icc.mp hI_2).1) (le_trans (Finset.mem_Icc.mp hI_2).2 hI₂)
    exact farey_separation _ _ _ _ L hb1.1 hb2.1 hL
      (Finset.mem_filter.mp hn₁).2.2 (Finset.mem_filter.mp hn₂).2.2 hxy
  have hT_card : (T.card : ℝ) ≤ 1 + 8 * C_gap * (L : ℝ) ^ 2 / (X : ℝ) := by
    have hgap0 : 0 ≤ C_gap / (X : ℝ) := by positivity
    have hpk := finset_separated_packing_bound T
      (α₁ / α₂ - C_gap / (X : ℝ)) (α₁ / α₂ + C_gap / (X : ℝ))
      (1 / (4 * (L : ℝ) ^ 2)) (by linarith)
      (by positivity) hgap hsep
    have heq : (α₁ / α₂ + C_gap / (X : ℝ) - (α₁ / α₂ - C_gap / (X : ℝ))) /
        (1 / (4 * (L : ℝ) ^ 2)) = 8 * C_gap * (L : ℝ) ^ 2 / (X : ℝ) := by
      field_simp [ne_of_gt hXpos, ne_of_gt hLpos]
      ring
    linarith
  -- Step 3: Fiber bound for each `x ∈ T`
  have hfiber : ∀ x ∈ T, ((S.filter (fun n => r n = x)).card : ℝ) ≤
      (multiplicityBound c C : ℝ) * (18 * C ^ 2 / c) * ((X : ℝ) / (L : ℝ)) := by
    intro x hx
    obtain ⟨n₀, hn₀S, rfl⟩ := Finset.mem_image.mp hx
    have hn₀I := (Finset.mem_filter.mp hn₀S).1
    have hb1₀ := beattyPos_bounds_dyadic c C α₁ β₁ e₁ X n₀ hc hcC hα₁ hα₁' hβ₁ (he₁ n₀) hX
      (le_trans hI₁ (Finset.mem_Icc.mp hn₀I).1) (le_trans (Finset.mem_Icc.mp hn₀I).2 hI₂)
    have hb2₀ := beattyPos_bounds_dyadic c C α₂ β₂ e₂ X n₀ hc hcC hα₂ hα₂' hβ₂ (he₂ n₀) hX
      (le_trans hI₁ (Finset.mem_Icc.mp hn₀I).1) (le_trans (Finset.mem_Icc.mp hn₀I).2 hI₂)
    set g := Nat.gcd (beattyPos α₁ β₁ e₁ n₀) (beattyPos α₂ β₂ e₂ n₀)
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hb2₀.1
    set p := beattyPos α₁ β₁ e₁ n₀ / g
    set q := beattyPos α₂ β₂ e₂ n₀ / g
    have hp_eq : beattyPos α₁ β₁ e₁ n₀ = p * g :=
      (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    have hq_eq : beattyPos α₂ β₂ e₂ n₀ = q * g :=
      (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
    have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg
    have hq_pos : 0 < q := by
      by_contra h0; push Not at h0
      have : q = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, zero_mul] at hq_eq; have := hb2₀.1; omega
    -- Show `q ≥ (c / (6 C)) * L`
    have hmax_gt : L < max p q := by
      have hL_lt := (Finset.mem_filter.mp hn₀S).2.1
      unfold ratHeight at hL_lt
      have hmax_mul : max (p * g) (q * g) = max p q * g := by
        rcases le_total p q with hpq | hqp
        · rw [max_eq_right hpq, max_eq_right (Nat.mul_le_mul_right g hpq)]
        · rw [max_eq_left hqp, max_eq_left (Nat.mul_le_mul_right g hqp)]
      have hmax_eq : max (beattyPos α₁ β₁ e₁ n₀) (beattyPos α₂ β₂ e₂ n₀) / g = max p q := by
        rw [hp_eq, hq_eq, hmax_mul, Nat.mul_div_cancel _ hg]
      rwa [hmax_eq] at hL_lt
    have hp_le_q : (p : ℝ) ≤ (6 * C / c) * (q : ℝ) := by
      have hratio : (p : ℝ) / (q : ℝ) = (beattyPos α₁ β₁ e₁ n₀ : ℝ) / (beattyPos α₂ β₂ e₂ n₀ : ℝ) := by
        rw [hp_eq, hq_eq]; push_cast
        have : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [this]
      have hle_ratio : (beattyPos α₁ β₁ e₁ n₀ : ℝ) / (beattyPos α₂ β₂ e₂ n₀ : ℝ) ≤ 6 * C / c := by
        calc (beattyPos α₁ β₁ e₁ n₀ : ℝ) / (beattyPos α₂ β₂ e₂ n₀ : ℝ)
            ≤ (3 * C * (X : ℝ)) / ((c / 2) * (X : ℝ)) :=
              div_le_div₀ (by positivity) hb1₀.2.2.2.1 (by positivity) hb2₀.2.2.1
          _ = 6 * C / c := by field_simp [ne_of_gt hc, ne_of_gt hXpos]; ring
      rw [← hratio] at hle_ratio
      exact (div_le_iff₀ (by positivity)).mp hle_ratio
    have hq_ge : (c / (6 * C)) * (L : ℝ) ≤ (q : ℝ) := by
      have h6 : (1 : ℝ) ≤ 6 * C / c := by
        rw [le_div_iff₀ hc]; linarith
      have hmax_r : (L : ℝ) ≤ max (p : ℝ) (q : ℝ) := by
        have : (L : ℝ) ≤ ((max p q : ℕ) : ℝ) := by exact_mod_cast le_of_lt hmax_gt
        simpa [Nat.cast_max] using this
      have hmax_le : max (p : ℝ) (q : ℝ) ≤ (6 * C / c) * (q : ℝ) := by
        apply max_le hp_le_q
        nlinarith [show (0 : ℝ) ≤ (q : ℝ) by positivity]
      have : (L : ℝ) ≤ (6 * C / c) * (q : ℝ) := le_trans hmax_r hmax_le
      have h1 := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ c / (6 * C) by positivity)
      have hcancel : (c / (6 * C)) * ((6 * C / c) * (q : ℝ)) = (q : ℝ) := by
        field_simp [ne_of_gt hc, ne_of_gt hC0]
      linarith
    -- Every `n ∈ S.filter (r · = r n₀)` has `q ∣ beattyPos α₂ β₂ e₂ n` and `1 ≤ beattyPos α₂ β₂ e₂ n ≤ ⌊3 C X⌋`
    set F := S.filter (fun n => r n = r n₀)
    set M_img := F.image (fun n => beattyPos α₂ β₂ e₂ n)
    have hM_sub : M_img ⊆ (Finset.Icc 1 (Nat.floor (3 * C * (X : ℝ)))).filter (fun m => q ∣ m) := by
      intro m hm
      obtain ⟨n, hnF, rfl⟩ := Finset.mem_image.mp hm
      have hnS := (Finset.mem_filter.mp hnF).1
      have hreq := (Finset.mem_filter.mp hnF).2
      have hnI := (Finset.mem_filter.mp hnS).1
      have hb2n := beattyPos_bounds_dyadic c C α₂ β₂ e₂ X n hc hcC hα₂ hα₂' hβ₂ (he₂ n) hX
        (le_trans hI₁ (Finset.mem_Icc.mp hnI).1) (le_trans (Finset.mem_Icc.mp hnI).2 hI₂)
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hb2n.1, Nat.le_floor hb2n.2.2.2.1⟩, ?_⟩
      -- `r n = r n₀ = p / q` gives `b₁(n) * q = p * b₂(n)`, so by `Coprime p q`, `q ∣ b₂(n)`
      have hb2n_pos : (0 : ℝ) < (beattyPos α₂ β₂ e₂ n : ℝ) := by exact_mod_cast hb2n.1
      have hb2₀_pos : (0 : ℝ) < (beattyPos α₂ β₂ e₂ n₀ : ℝ) := by exact_mod_cast hb2₀.1
      have hfrac : (beattyPos α₁ β₁ e₁ n : ℝ) / (beattyPos α₂ β₂ e₂ n : ℝ) = (p : ℝ) / (q : ℝ) := by
        change r n = (p : ℝ) / (q : ℝ)
        rw [hreq]
        dsimp [r]
        rw [hp_eq, hq_eq]; push_cast
        have : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [this]
      have hmul_r : (beattyPos α₁ β₁ e₁ n : ℝ) * (q : ℝ) = (p : ℝ) * (beattyPos α₂ β₂ e₂ n : ℝ) := by
        have := (div_eq_div_iff (ne_of_gt hb2n_pos) (by positivity)).mp hfrac
        linarith
      have hmul_n : beattyPos α₁ β₁ e₁ n * q = p * beattyPos α₂ β₂ e₂ n := by exact_mod_cast hmul_r
      have hqdvd : q ∣ p * beattyPos α₂ β₂ e₂ n := ⟨beattyPos α₁ β₁ e₁ n, by linarith⟩
      exact hcop.symm.dvd_of_dvd_mul_left hqdvd
    -- Count multiples of `q` in `Icc 1 N`: at most `N / q`
    have hmult_card : ((Finset.Icc 1 (Nat.floor (3 * C * (X : ℝ)))).filter (fun m => q ∣ m)).card ≤
        Nat.floor (3 * C * (X : ℝ)) / q := by
      have hinj : ∀ m ∈ (Finset.Icc 1 (Nat.floor (3 * C * (X : ℝ)))).filter (fun m => q ∣ m),
          m / q ∈ Finset.Icc 1 (Nat.floor (3 * C * (X : ℝ)) / q) := by
        intro m hm
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        rw [Finset.mem_Icc]
        refine ⟨?_, Nat.div_le_div_right hm.1.2⟩
        obtain ⟨k, rfl⟩ := hm.2
        have hk : 1 ≤ k := by
          by_contra h0
          have : k = 0 := by omega
          rw [this, mul_zero] at hm; omega
        rwa [Nat.mul_div_cancel_left k hq_pos]
      calc ((Finset.Icc 1 (Nat.floor (3 * C * (X : ℝ)))).filter (fun m => q ∣ m)).card
          ≤ (Finset.Icc 1 (Nat.floor (3 * C * (X : ℝ)) / q)).card := by
            apply Finset.card_le_card_of_injOn (fun m => m / q) hinj
            intro m₁ hm₁ m₂ hm₂ heq
            have hd₁ := (Finset.mem_filter.mp hm₁).2
            have hd₂ := (Finset.mem_filter.mp hm₂).2
            dsimp only at heq
            calc m₁ = q * (m₁ / q) := (Nat.mul_div_cancel' hd₁).symm
              _ = q * (m₂ / q) := by rw [heq]
              _ = m₂ := Nat.mul_div_cancel' hd₂
        _ = Nat.floor (3 * C * (X : ℝ)) / q := by simp [Nat.card_Icc]
    -- Each `m ∈ M_img` has at most `multiplicityBound c C` preimages in `F`
    have hF_card : F.card ≤ M_img.card * multiplicityBound c C := by
      have hsum : F.card = ∑ m ∈ M_img, (F.filter (fun n => beattyPos α₂ β₂ e₂ n = m)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext n
          simp only [Finset.mem_biUnion, Finset.mem_filter, M_img, Finset.mem_image]
          constructor
          · intro hn; exact ⟨beattyPos α₂ β₂ e₂ n, ⟨n, hn, rfl⟩, hn, rfl⟩
          · rintro ⟨_, _, hn, _⟩; exact hn
        · intro m₁ _ m₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro n h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hsum]
      calc ∑ m ∈ M_img, (F.filter (fun n => beattyPos α₂ β₂ e₂ n = m)).card
          ≤ ∑ _m ∈ M_img, multiplicityBound c C := by
            apply Finset.sum_le_sum
            intro m _
            have hsubF : F.filter (fun n => beattyPos α₂ β₂ e₂ n = m) ⊆
                (Finset.Icc 1 (2 * X)).filter (fun n => perturbedBeatty α₂ β₂ e₂ n = (m : ℤ)) := by
              intro n hn
              have hnF := (Finset.mem_filter.mp hn).1
              have hmeq := (Finset.mem_filter.mp hn).2
              have hnS := (Finset.mem_filter.mp hnF).1
              have hnI := (Finset.mem_filter.mp hnS).1
              have hn1 : X ≤ n := le_trans hI₁ (Finset.mem_Icc.mp hnI).1
              have hn2 : n ≤ 2 * X := le_trans (Finset.mem_Icc.mp hnI).2 hI₂
              have hb2n := beattyPos_bounds_dyadic c C α₂ β₂ e₂ X n hc hcC hα₂ hα₂' hβ₂ (he₂ n) hX hn1 hn2
              rw [Finset.mem_filter, Finset.mem_Icc]
              refine ⟨⟨by omega, hn2⟩, ?_⟩
              have h1 : ((beattyPos α₂ β₂ e₂ n : ℕ) : ℤ) = perturbedBeatty α₂ β₂ e₂ n := by
                exact_mod_cast hb2n.2.1
              rw [← h1, hmeq]
            exact le_trans (Finset.card_le_card hsubF)
              (target1_collision_freeness_and_entropy_deficit.1 c C α₂ β₂ e₂ (2 * X) (m : ℤ)
                hc hα₂ hβ₂ he₂)
        _ = M_img.card * multiplicityBound c C := by rw [Finset.sum_const, smul_eq_mul]
    have hM_r : (M_img.card : ℝ) ≤ (18 * C ^ 2 / c) * ((X : ℝ) / (L : ℝ)) := by
      have h1 : M_img.card ≤ Nat.floor (3 * C * (X : ℝ)) / q :=
        le_trans (Finset.card_le_card hM_sub) hmult_card
      have h2 : (M_img.card : ℝ) ≤ (Nat.floor (3 * C * (X : ℝ)) : ℝ) / (q : ℝ) := by
        have hq_nat : (M_img.card : ℝ) * (q : ℝ) ≤ (Nat.floor (3 * C * (X : ℝ)) : ℝ) := by
          have : M_img.card * q ≤ Nat.floor (3 * C * (X : ℝ)) :=
            le_trans (Nat.mul_le_mul_right q h1) (Nat.div_mul_le_self _ q)
          exact_mod_cast this
        exact (le_div_iff₀ (by positivity)).mpr hq_nat
      calc (M_img.card : ℝ)
          ≤ (Nat.floor (3 * C * (X : ℝ)) : ℝ) / (q : ℝ) := h2
        _ ≤ (3 * C * (X : ℝ)) / ((c / (6 * C)) * (L : ℝ)) :=
            div_le_div₀ (by positivity) (Nat.floor_le (by positivity)) (by positivity) hq_ge
        _ = (18 * C ^ 2 / c) * ((X : ℝ) / (L : ℝ)) := by
            field_simp [ne_of_gt hc, ne_of_gt hC0, ne_of_gt hLpos]
            ring
    have hFr : (F.card : ℝ) ≤ (M_img.card : ℝ) * (multiplicityBound c C : ℝ) := by
      exact_mod_cast hF_card
    calc (F.card : ℝ)
        ≤ (M_img.card : ℝ) * (multiplicityBound c C : ℝ) := hFr
      _ ≤ ((18 * C ^ 2 / c) * ((X : ℝ) / (L : ℝ))) * (multiplicityBound c C : ℝ) :=
          mul_le_mul_of_nonneg_right hM_r (Nat.cast_nonneg _)
      _ = (multiplicityBound c C : ℝ) * (18 * C ^ 2 / c) * ((X : ℝ) / (L : ℝ)) := by ring
  -- Step 4: Sum over fibers `x ∈ T`
  have hS_sum : (S.card : ℝ) = ∑ x ∈ T, ((S.filter (fun n => r n = x)).card : ℝ) := by
    have hnat : S.card = ∑ x ∈ T, (S.filter (fun n => r n = x)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext n
        simp only [Finset.mem_biUnion, Finset.mem_filter, T, Finset.mem_image]
        constructor
        · intro hn; exact ⟨r n, ⟨n, hn, rfl⟩, hn, rfl⟩
        · rintro ⟨_, _, hn, _⟩; exact hn
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro n h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    exact_mod_cast hnat
  rw [hS_sum]
  calc ∑ x ∈ T, ((S.filter (fun n => r n = x)).card : ℝ)
      ≤ ∑ _x ∈ T, ((multiplicityBound c C : ℝ) * (18 * C ^ 2 / c) * ((X : ℝ) / (L : ℝ))) :=
        Finset.sum_le_sum hfiber
    _ = (T.card : ℝ) * ((multiplicityBound c C : ℝ) * (18 * C ^ 2 / c) * ((X : ℝ) / (L : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 + 8 * C_gap * (L : ℝ) ^ 2 / (X : ℝ)) *
          ((multiplicityBound c C : ℝ) * (18 * C ^ 2 / c) * ((X : ℝ) / (L : ℝ))) := by
        apply mul_le_mul_of_nonneg_right hT_card (by positivity)
    _ = ((multiplicityBound c C : ℝ) * (18 * C ^ 2 / c)) *
          ((X : ℝ) / (L : ℝ) + (32 * C * (2 * C + 1) / c ^ 2) * (L : ℝ)) := by
        dsimp [C_gap]
        field_simp [ne_of_gt hXpos, ne_of_gt hLpos, ne_of_gt hc]
        ring

private lemma geom_sum_inv_pow_two (J : ℕ) :
    ∑ j ∈ Finset.range J, ((2 : ℝ) ^ j)⁻¹ ≤ 2 := by
  induction J with
  | zero => simp
  | succ k ih =>
    have hsum : ∑ j ∈ Finset.range (k + 1), ((2 : ℝ) ^ j)⁻¹ = 2 - 2 * ((2 : ℝ) ^ (k + 1))⁻¹ := by
      clear ih
      induction k with
      | zero => norm_num
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, pow_succ]
        field_simp
        ring
    rw [hsum]
    have : 0 ≤ 2 * ((2 : ℝ) ^ (k + 1))⁻¹ := by positivity
    linarith

private lemma geom_sum_pow_two (J : ℕ) :
    ∑ j ∈ Finset.range J, (2 : ℝ) ^ j = (2 : ℝ) ^ J - 1 := by
  induction J with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma farey_intermediate_height_bound (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C) :
    ∃ K_f : ℝ, 0 < K_f ∧ ∃ X₀ : ℕ,
      ∀ (X I_lo I_hi M D : ℕ) (α₁ α₂ β₁ β₂ : ℝ) (e₁ e₂ : ℕ → ℤ),
        X₀ ≤ X → X ≤ I_lo → I_hi ≤ 2 * X → 1 ≤ M → M ≤ D →
        c ≤ α₁ → α₁ ≤ C → c ≤ α₂ → α₂ ≤ C → |β₁| ≤ C → |β₂| ≤ C →
        (∀ n, |(e₁ n : ℝ)| ≤ C) → (∀ n, |(e₂ n : ℝ)| ≤ C) →
        (((Finset.Icc I_lo I_hi).filter (fun n =>
          M < ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ∧
          ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ≤ D)).card : ℝ) / (X : ℝ) ≤
            K_f * (1 / (M : ℝ) + (D : ℝ) / (X : ℝ)) := by
  have hC0 : 0 < C := lt_of_lt_of_le hc hcC
  set A₁ : ℝ := (multiplicityBound c C : ℝ) * (18 * C ^ 2 / c)
  set A₂ : ℝ := 32 * C * (2 * C + 1) / c ^ 2
  set K_f : ℝ := 2 * A₁ * max 1 A₂ + 1
  have hA₁_pos : 0 < A₁ := by
    have : 0 < (multiplicityBound c C : ℝ) := by unfold multiplicityBound; positivity
    positivity
  have hA₂_pos : 0 < A₂ := by positivity
  refine ⟨K_f, by positivity, Nat.ceil ((4 * C + 4) / c) + 1, ?_⟩
  intro X I_lo I_hi M D α₁ α₂ β₁ β₂ e₁ e₂ hX hI₁ hI₂ hM hMD hα₁ hα₁' hα₂ hα₂' hβ₁ hβ₂ he₁ he₂
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : 1 ≤ X := by omega
    positivity
  by_cases hMeqD : M = D
  · subst hMeqD
    have hemp : (Finset.Icc I_lo I_hi).filter (fun n =>
        M < ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ∧
        ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ≤ M) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n _; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  -- Otherwise `M < D`; take `J = Nat.log 2 ((D - 1) / M) + 1`, so `2^(J-1) * M < D ≤ 2^J * M`
  have hMltD : M < D := lt_of_le_of_ne hMD hMeqD
  set J : ℕ := Nat.log 2 ((D - 1) / M) + 1
  have hcover : D ≤ 2 ^ J * M := by
    have hlt : (D - 1) / M < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) ((D - 1) / M)
    have hmul : (D - 1) / M + 1 ≤ 2 ^ J := hlt
    have hdiv : D - 1 < ((D - 1) / M + 1) * M := by
      have := Nat.div_add_mod (D - 1) M
      have hmod := Nat.mod_lt (D - 1) (by omega : 0 < M)
      nlinarith
    have hle : ((D - 1) / M + 1) * M ≤ 2 ^ J * M := Nat.mul_le_mul_right M hmul
    omega
  have hupper : 2 ^ (J - 1) * M ≤ D := by
    have hJ1 : J - 1 = Nat.log 2 ((D - 1) / M) := by omega
    rw [hJ1]
    have hpos_q : (D - 1) / M ≠ 0 := by
      have : 1 ≤ (D - 1) / M := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    have hlog : 2 ^ Nat.log 2 ((D - 1) / M) ≤ (D - 1) / M := Nat.pow_log_le_self 2 hpos_q
    have hmul : 2 ^ Nat.log 2 ((D - 1) / M) * M ≤ (D - 1) / M * M := Nat.mul_le_mul_right M hlog
    have hdiv : (D - 1) / M * M ≤ D - 1 := Nat.div_mul_le_self (D - 1) M
    omega
  -- Union cover by dyadic bands `j ∈ range J` with `L_j = 2^j * M`
  let band : ℕ → Finset ℕ := fun j =>
    (Finset.Icc I_lo I_hi).filter (fun n =>
      2 ^ j * M < ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ∧
      ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ≤ 2 * (2 ^ j * M))
  have hsub : (Finset.Icc I_lo I_hi).filter (fun n =>
      M < ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ∧
      ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ≤ D) ⊆
      (Finset.range J).biUnion band := by
    intro n hn
    rw [Finset.mem_filter] at hn
    set h := ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n)
    have hh1 : M < h := hn.2.1
    have hh2 : h ≤ D := hn.2.2
    -- Let `j = Nat.log 2 ((h - 1) / M)`
    set j := Nat.log 2 ((h - 1) / M)
    have hq_pos : (h - 1) / M ≠ 0 := by
      have : 1 ≤ (h - 1) / M := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    have hj_lt : j < J := by
      have hmono : Nat.log 2 ((h - 1) / M) ≤ Nat.log 2 ((D - 1) / M) :=
        Nat.log_mono_right (Nat.div_le_div_right (by omega))
      omega
    have hj_lo : 2 ^ j * M < h := by
      have hlog : 2 ^ j ≤ (h - 1) / M := Nat.pow_log_le_self 2 hq_pos
      have h1 : 2 ^ j * M ≤ (h - 1) / M * M := Nat.mul_le_mul_right M hlog
      have h2 : (h - 1) / M * M ≤ h - 1 := Nat.div_mul_le_self (h - 1) M
      omega
    have hj_hi : h ≤ 2 * (2 ^ j * M) := by
      have hlt : (h - 1) / M < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) ((h - 1) / M)
      have hdiv : h - 1 < ((h - 1) / M + 1) * M := by
        have := Nat.div_add_mod (h - 1) M
        have hmod := Nat.mod_lt (h - 1) (by omega : 0 < M)
        nlinarith
      have hle : ((h - 1) / M + 1) * M ≤ 2 ^ (j + 1) * M := Nat.mul_le_mul_right M hlt
      have hpow : 2 ^ (j + 1) * M = 2 * (2 ^ j * M) := by rw [pow_succ]; ring
      omega
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨hn.1, hj_lo, hj_hi⟩⟩
  have hcard_le : (((Finset.Icc I_lo I_hi).filter (fun n =>
      M < ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ∧
      ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ≤ D)).card : ℝ) ≤
      ∑ j ∈ Finset.range J, ((band j).card : ℝ) := by
    have hnat : ((Finset.Icc I_lo I_hi).filter (fun n =>
        M < ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ∧
        ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ≤ D)).card ≤
        ∑ j ∈ Finset.range J, (band j).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    exact_mod_cast hnat
  have hband_sum : ∑ j ∈ Finset.range J, ((band j).card : ℝ) ≤
      A₁ * ((X : ℝ) * (2 / (M : ℝ)) + A₂ * (2 * (D : ℝ))) := by
    have hstep : ∀ j ∈ Finset.range J,
        ((band j).card : ℝ) ≤
          A₁ * ((X : ℝ) / ((2 ^ j * M : ℕ) : ℝ) + A₂ * ((2 ^ j * M : ℕ) : ℝ)) := by
      intro j _
      have hLj : 1 ≤ 2 ^ j * M := Nat.mul_pos (pow_pos (by norm_num) j) (by omega)
      exact farey_dyadic_band_bound c C hc hcC X I_lo I_hi (2 ^ j * M) α₁ α₂ β₁ β₂ e₁ e₂
        hX hI₁ hI₂ hLj hα₁ hα₁' hα₂ hα₂' hβ₁ hβ₂ he₁ he₂
    calc ∑ j ∈ Finset.range J, ((band j).card : ℝ)
        ≤ ∑ j ∈ Finset.range J,
            A₁ * ((X : ℝ) / ((2 ^ j * M : ℕ) : ℝ) + A₂ * ((2 ^ j * M : ℕ) : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = A₁ * ((X : ℝ) / (M : ℝ) * (∑ j ∈ Finset.range J, ((2 : ℝ) ^ j)⁻¹) +
            A₂ * (M : ℝ) * (∑ j ∈ Finset.range J, (2 : ℝ) ^ j)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          congr 1
          congr 1
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            push_cast; field_simp
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            push_cast; ring
      _ ≤ A₁ * ((X : ℝ) / (M : ℝ) * 2 + A₂ * (M : ℝ) * ((2 : ℝ) ^ J)) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hA₁_pos)
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (geom_sum_inv_pow_two J) (by positivity)
          · rw [geom_sum_pow_two J]
            have : (2 : ℝ) ^ J - 1 ≤ (2 : ℝ) ^ J := by linarith
            exact mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ A₁ * ((X : ℝ) * (2 / (M : ℝ)) + A₂ * (2 * (D : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hA₁_pos)
          have h2J : (M : ℝ) * (2 : ℝ) ^ J ≤ 2 * (D : ℝ) := by
            have hpow : 2 ^ J * M = 2 * (2 ^ (J - 1) * M) := by
              have hJpos : 1 ≤ J := by omega
              calc 2 ^ J * M = 2 ^ ((J - 1) + 1) * M := by rw [Nat.sub_add_cancel hJpos]
                _ = 2 * (2 ^ (J - 1) * M) := by rw [pow_succ]; ring
            have hle : 2 ^ J * M ≤ 2 * D := by omega
            have hler : ((2 ^ J * M : ℕ) : ℝ) ≤ ((2 * D : ℕ) : ℝ) := by exact_mod_cast hle
            push_cast at hler
            linarith
          have h1 : (X : ℝ) / (M : ℝ) * 2 = (X : ℝ) * (2 / (M : ℝ)) := by ring
          have h2 : A₂ * (M : ℝ) * (2 : ℝ) ^ J = A₂ * ((M : ℝ) * (2 : ℝ) ^ J) := by ring
          rw [h1, h2]
          gcongr
  have htot := le_trans hcard_le hband_sum
  rw [div_le_iff₀ hXpos]
  have hmax1 : 1 ≤ max 1 A₂ := le_max_left _ _
  have hmax2 : A₂ ≤ max 1 A₂ := le_max_right _ _
  have hbound : A₁ * ((X : ℝ) * (2 / (M : ℝ)) + A₂ * (2 * (D : ℝ))) ≤
      (2 * A₁ * max 1 A₂) * (1 / (M : ℝ) + (D : ℝ) / (X : ℝ)) * (X : ℝ) := by
    have hrhs : (2 * A₁ * max 1 A₂) * (1 / (M : ℝ) + (D : ℝ) / (X : ℝ)) * (X : ℝ) =
        A₁ * ((X : ℝ) * (2 * max 1 A₂ / (M : ℝ)) + max 1 A₂ * (2 * (D : ℝ))) := by
      field_simp [ne_of_gt hXpos]
    rw [hrhs]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hA₁_pos)
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (le_of_lt hXpos)
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M)
    · exact mul_le_mul_of_nonneg_right hmax2 (by positivity)
  have hpos_extra : 0 ≤ (1 / (M : ℝ) + (D : ℝ) / (X : ℝ)) * (X : ℝ) := by positivity
  calc (((Finset.Icc I_lo I_hi).filter (fun n =>
        M < ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ∧
        ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ≤ D)).card : ℝ)
      ≤ (2 * A₁ * max 1 A₂) * (1 / (M : ℝ) + (D : ℝ) / (X : ℝ)) * (X : ℝ) := le_trans htot hbound
    _ ≤ K_f * (1 / (M : ℝ) + (D : ℝ) / (X : ℝ)) * (X : ℝ) := by
        dsimp [K_f]; nlinarith

private lemma farey_common_prime_bound (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C) :
    ∃ K_p : ℝ, 0 < K_p ∧ ∃ X₀ : ℕ,
      ∀ (X I_lo I_hi M P : ℕ) (α₁ α₂ β₁ β₂ : ℝ) (e₁ e₂ : ℕ → ℤ),
        X₀ ≤ X → X ≤ I_lo → I_hi ≤ 2 * X → 1 ≤ M → 2 ≤ P →
        c ≤ α₁ → α₁ ≤ C → c ≤ α₂ → α₂ ≤ C → |β₁| ≤ C → |β₂| ≤ C →
        (∀ n, |(e₁ n : ℝ)| ≤ C) → (∀ n, |(e₂ n : ℝ)| ≤ C) →
        (((Finset.Icc I_lo I_hi).filter (fun n =>
          M < ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ∧
          ∃ p ∈ (Finset.Icc P (beattyPos α₁ β₁ e₁ n)).filter Nat.Prime,
            p ∣ beattyPos α₁ β₁ e₁ n ∧ p ∣ beattyPos α₂ β₂ e₂ n)).card : ℝ) / (X : ℝ) ≤
            K_p * (1 / (M : ℝ) + 1 / (P : ℝ)) := by
  have hC0 : 0 < C := lt_of_lt_of_le hc hcC
  obtain ⟨K_f, hKf, X₀, hlem⟩ := farey_intermediate_height_bound c C hc hcC
  set X₁ := max X₀ (Nat.ceil ((4 * C + 4) / c) + 1)
  refine ⟨K_f * max 1 (3 * C), by positivity, X₁, ?_⟩
  intro X I_lo I_hi M P α₁ α₂ β₁ β₂ e₁ e₂ hX hI₁ hI₂ hM hP hα₁ hα₁' hα₂ hα₂' hβ₁ hβ₂ he₁ he₂
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX_dyad : Nat.ceil ((4 * C + 4) / c) + 1 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : 1 ≤ X := by omega
    positivity
  set D_P : ℕ := Nat.floor (3 * C * (X : ℝ) / (P : ℝ))
  -- Every `n` in the filtered set has `ratHeight ≤ D_P`
  have hle_DP : ∀ n ∈ (Finset.Icc I_lo I_hi).filter (fun n =>
      M < ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ∧
      ∃ p ∈ (Finset.Icc P (beattyPos α₁ β₁ e₁ n)).filter Nat.Prime,
        p ∣ beattyPos α₁ β₁ e₁ n ∧ p ∣ beattyPos α₂ β₂ e₂ n),
      ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ≤ D_P := by
    intro n hn
    have hnI := (Finset.mem_filter.mp hn).1
    obtain ⟨p, hp_mem, hp1, hp2⟩ := (Finset.mem_filter.mp hn).2.2
    have hpP : P ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).1
    have hn1 : X ≤ n := le_trans hI₁ (Finset.mem_Icc.mp hnI).1
    have hn2 : n ≤ 2 * X := le_trans (Finset.mem_Icc.mp hnI).2 hI₂
    have hb1 := beattyPos_bounds_dyadic c C α₁ β₁ e₁ X n hc hcC hα₁ hα₁' hβ₁ (he₁ n) hX_dyad hn1 hn2
    have hb2 := beattyPos_bounds_dyadic c C α₂ β₂ e₂ X n hc hcC hα₂ hα₂' hβ₂ (he₂ n) hX_dyad hn1 hn2
    have hgcd_ge : P ≤ Nat.gcd (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) := by
      have hp_dvd_gcd : p ∣ Nat.gcd (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) :=
        Nat.dvd_gcd hp1 hp2
      have hgcd_pos : 0 < Nat.gcd (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) :=
        Nat.gcd_pos_of_pos_left _ hb1.1
      exact le_trans hpP (Nat.le_of_dvd hgcd_pos hp_dvd_gcd)
    have hmax_le : (max (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) : ℝ) ≤ 3 * C * (X : ℝ) := by
      exact max_le hb1.2.2.2.1 hb2.2.2.2.1
    apply Nat.le_floor
    have hrat_le : (ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) : ℝ) ≤
        (max (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) : ℝ) / (P : ℝ) := by
      unfold ratHeight
      have h1 : max (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) /
          Nat.gcd (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ≤
          max (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) / P :=
        Nat.div_le_div_left hgcd_ge (by omega)
      have h2 : ((max (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) / P : ℕ) : ℝ) * (P : ℝ) ≤
          (max (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self _ P
      have h3 : ((max (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) / P : ℕ) : ℝ) ≤
          (max (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) : ℝ) / (P : ℝ) :=
        (le_div_iff₀ (by positivity)).mpr h2
      exact le_trans (by exact_mod_cast h1) h3
    exact le_trans hrat_le (div_le_div_of_nonneg_right hmax_le (by positivity))
  by_cases hMDP : M ≤ D_P
  · have hsub : (Finset.Icc I_lo I_hi).filter (fun n =>
        M < ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ∧
        ∃ p ∈ (Finset.Icc P (beattyPos α₁ β₁ e₁ n)).filter Nat.Prime,
          p ∣ beattyPos α₁ β₁ e₁ n ∧ p ∣ beattyPos α₂ β₂ e₂ n) ⊆
        (Finset.Icc I_lo I_hi).filter (fun n =>
          M < ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ∧
          ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ≤ D_P) := by
      intro n hn
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2.1, hle_DP n hn⟩
    have hcard := Finset.card_le_card hsub
    have hbd := hlem X I_lo I_hi M D_P α₁ α₂ β₁ β₂ e₁ e₂ hX0 hI₁ hI₂ hM hMDP
      hα₁ hα₁' hα₂ hα₂' hβ₁ hβ₂ he₁ he₂
    have hDP_le : (D_P : ℝ) / (X : ℝ) ≤ (3 * C) / (P : ℝ) := by
      have h1 : (D_P : ℝ) ≤ 3 * C * (X : ℝ) / (P : ℝ) := Nat.floor_le (by positivity)
      calc (D_P : ℝ) / (X : ℝ) ≤ (3 * C * (X : ℝ) / (P : ℝ)) / (X : ℝ) :=
            div_le_div_of_nonneg_right h1 (le_of_lt hXpos)
        _ = 3 * C / (P : ℝ) := by field_simp [ne_of_gt hXpos]
    calc (((Finset.Icc I_lo I_hi).filter (fun n =>
          M < ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ∧
          ∃ p ∈ (Finset.Icc P (beattyPos α₁ β₁ e₁ n)).filter Nat.Prime,
            p ∣ beattyPos α₁ β₁ e₁ n ∧ p ∣ beattyPos α₂ β₂ e₂ n)).card : ℝ) / (X : ℝ)
        ≤ (((Finset.Icc I_lo I_hi).filter (fun n =>
          M < ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ∧
          ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ≤ D_P)).card : ℝ) / (X : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard) (le_of_lt hXpos)
      _ ≤ K_f * (1 / (M : ℝ) + (D_P : ℝ) / (X : ℝ)) := hbd
      _ ≤ K_f * (1 / (M : ℝ) + 3 * C / (P : ℝ)) := by gcongr
      _ ≤ K_f * max 1 (3 * C) * (1 / (M : ℝ) + 1 / (P : ℝ)) := by
          have h1 : (1 : ℝ) ≤ max 1 (3 * C) := le_max_left _ _
          have h2 : 3 * C ≤ max 1 (3 * C) := le_max_right _ _
          have h3 : 1 / (M : ℝ) + 3 * C / (P : ℝ) ≤
              max 1 (3 * C) * (1 / (M : ℝ) + 1 / (P : ℝ)) := by
            rw [mul_add]
            apply add_le_add
            · exact le_mul_of_one_le_left (by positivity) h1
            · rw [mul_one_div]; exact div_le_div_of_nonneg_right h2 (by positivity)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h3 (le_of_lt hKf)
  · -- Empty set since every element would satisfy `M < ratHeight ≤ D_P < M`
    have hemp : (Finset.Icc I_lo I_hi).filter (fun n =>
        M < ratHeight (beattyPos α₁ β₁ e₁ n) (beattyPos α₂ β₂ e₂ n) ∧
        ∃ p ∈ (Finset.Icc P (beattyPos α₁ β₁ e₁ n)).filter Nat.Prime,
          p ∣ beattyPos α₁ β₁ e₁ n ∧ p ∣ beattyPos α₂ β₂ e₂ n) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      have h1 := (Finset.mem_filter.mp hn).2.1
      have h2 := hle_DP n hn
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

/-! ### 3. Section 4.2 Connected-Component Fair-Sign Walsh Decomposition -/

private lemma ratSignExt_mul_invariance (ℓ : ℕ → ℤ) (d a b : ℕ) (hℓ : IsSignCompMult ℓ)
    (hd : 1 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ratSignExt ℓ (d * a) (d * b) = ratSignExt ℓ a b := by
  unfold ratSignExt
  rw [hℓ.2.2 d a hd ha, hℓ.2.2 d b hd hb]
  have hsq : ℓ d * ℓ d = 1 := by
    rcases hℓ.2.1 d with h | h <;> rw [h] <;> norm_num
  calc ℓ d * ℓ a * (ℓ d * ℓ b) = (ℓ d * ℓ d) * (ℓ a * ℓ b) := by ring
    _ = ℓ a * ℓ b := by rw [hsq, one_mul]

private lemma heightReach_symm {k : ℕ} (M : ℕ) (b : Fin k → ℕ) {i j : Fin k}
    (h : heightReach M b i j) : heightReach M b j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ hstep ih =>
    have hsym : ratHeight (b v) (b u) ≤ M := by
      unfold ratHeight at hstep ⊢
      rwa [max_comm, Nat.gcd_comm]
    exact Relation.ReflTransGen.head hsym ih

private lemma heightRoot_isRootedPartition (k M : ℕ) (b : Fin k → ℕ) :
    IsRootedPartition (heightRoot M b) := by
  classical
  constructor
  · intro i
    set r := heightRoot M b i
    have hr_mem : r ∈ Finset.univ.filter (heightReach M b i) := by
      unfold r heightRoot
      exact Finset.min'_mem _ _
    have hir : heightReach M b i r := (Finset.mem_filter.mp hr_mem).2
    have hri : heightReach M b r i := heightReach_symm M b hir
    have hset : Finset.univ.filter (heightReach M b r) = Finset.univ.filter (heightReach M b i) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => Relation.ReflTransGen.trans hir h, fun h => Relation.ReflTransGen.trans hri h⟩
    unfold heightRoot
    have hmin_eq : ∀ (s t : Finset (Fin k)) (h : s = t) (hs : s.Nonempty) (ht : t.Nonempty),
        s.min' hs = t.min' ht := fun s t h hs ht => by subst h; rfl
    exact hmin_eq _ _ hset _ _
  · intro i
    unfold heightRoot
    exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Relation.ReflTransGen.refl⟩)

private lemma fairSignExpect_walsh_identity (k : ℕ) (root : Fin k → Fin k) (ℓ : ℕ → ℤ)
    (b : Fin k → ℕ) (J : Finset (Fin k)) (hroot : IsRootedPartition root) (hℓ : IsSignCompMult ℓ) :
    fairSignExpect root (walshMonomial J) ℓ b =
      (if oddRoots root J = ∅ then (compRatioProd root ℓ b J : ℂ) else 0) ∧
    walshMonomial J (fun j => ℓ (b j)) - fairSignExpect root (walshMonomial J) ℓ b =
      (if oddRoots root J = ∅ then 0
        else (compRatioProd root ℓ b J : ℂ) * ∏ r ∈ oddRoots root J, (ℓ (b r) : ℂ)) := by
  -- Helper: product of `g (root j)` over `j ∈ J` where `(g r)^2 = 1` reduces to `oddRoots`
  have hprod_reduce : ∀ (g : Fin k → ℂ), (∀ r, g r ^ 2 = 1) →
      ∏ j ∈ J, g (root j) = ∏ r ∈ oddRoots root J, g r := by
    intro g hg
    have hmaps : ∀ j ∈ J, root j ∈ partRoots root := fun j _ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot.1 j⟩
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    have hfiber_val : ∀ r ∈ partRoots root,
        ∏ j ∈ J.filter (fun i => root i = r), g (root j) =
          if Odd (J.filter (fun i => root i = r)).card then g r else 1 := by
      intro r _
      have hcongr : ∏ j ∈ J.filter (fun i => root i = r), g (root j) =
          g r ^ (J.filter (fun i => root i = r)).card := by
        calc ∏ j ∈ J.filter (fun i => root i = r), g (root j)
            = ∏ _j ∈ J.filter (fun i => root i = r), g r :=
              Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2])
          _ = g r ^ (J.filter (fun i => root i = r)).card := Finset.prod_const _
      rw [hcongr]
      rcases Nat.even_or_odd (J.filter (fun i => root i = r)).card with hev | hodd
      · simp only [Nat.not_odd_iff_even.mpr hev, ite_false]
        obtain ⟨m, hm⟩ := hev
        rw [hm, ← two_mul, pow_mul, hg r, one_pow]
      · simp only [hodd, ite_true]
        obtain ⟨m, hm⟩ := hodd
        rw [hm, pow_add, pow_mul, hg r, one_pow, one_mul, pow_one]
    rw [Finset.prod_congr rfl hfiber_val, ← Finset.prod_filter]
    rfl
  -- Part 1: Compute `fairSignExpect root (walshMonomial J) ℓ b`
  have hexp_eq : fairSignExpect root (walshMonomial J) ℓ b =
      (if oddRoots root J = ∅ then (compRatioProd root ℓ b J : ℂ) else 0) := by
    unfold fairSignExpect walshMonomial compSignVec
    have hterm : ∀ σ : Fin k → Bool,
        (∏ j ∈ J, (((if σ (root j) then (1 : ℤ) else -1) * ratSignExt ℓ (b j) (b (root j)) : ℤ) : ℂ)) =
          (compRatioProd root ℓ b J : ℂ) *
            ∏ r ∈ oddRoots root J, (if σ r then (1 : ℂ) else -1) := by
      intro σ
      have hsplit : (∏ j ∈ J, (((if σ (root j) then (1 : ℤ) else -1) *
            ratSignExt ℓ (b j) (b (root j)) : ℤ) : ℂ)) =
          (∏ j ∈ J, (if σ (root j) then (1 : ℂ) else -1)) *
            (∏ j ∈ J, (ratSignExt ℓ (b j) (b (root j)) : ℂ)) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        cases σ (root j) <;> simp
      rw [hsplit, mul_comm]
      congr 1
      · unfold compRatioProd; push_cast; rfl
      · exact hprod_reduce (fun r => if σ r then (1 : ℂ) else -1) (fun r => by cases σ r <;> norm_num)
    simp_rw [hterm, ← Finset.mul_sum]
    by_cases hemp : oddRoots root J = ∅
    · simp only [hemp, ite_true, Finset.prod_empty, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have h2k : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
      push_cast
      field_simp [h2k]
    · simp only [hemp, ite_false]
      obtain ⟨r₀, hr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      -- Involution `flip σ = Function.update σ r₀ (!σ r₀)` negates the product
      let flip : (Fin k → Bool) → (Fin k → Bool) := fun σ => Function.update σ r₀ (!σ r₀)
      have hflip_inv : ∀ σ, flip (flip σ) = σ := by
        intro σ; funext i; dsimp [flip]
        by_cases h : i = r₀
        · subst h; simp
        · simp [h]
      have hflip_neg : ∀ σ,
          (∏ r ∈ oddRoots root J, (if flip σ r then (1 : ℂ) else -1)) =
            -(∏ r ∈ oddRoots root J, (if σ r then (1 : ℂ) else -1)) := by
        intro σ
        rw [← Finset.mul_prod_erase _ _ hr₀, ← Finset.mul_prod_erase _ _ hr₀]
        have hrest : ∏ r ∈ (oddRoots root J).erase r₀, (if flip σ r then (1 : ℂ) else -1) =
            ∏ r ∈ (oddRoots root J).erase r₀, (if σ r then (1 : ℂ) else -1) := by
          apply Finset.prod_congr rfl; intro r hr
          have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
          simp [flip, hne]
        rw [hrest]
        have hhead : (if flip σ r₀ then (1 : ℂ) else -1) = -(if σ r₀ then (1 : ℂ) else -1) := by
          simp only [flip, Function.update_self]
          cases σ r₀ <;> norm_num
        rw [hhead, neg_mul]
      have hsum0 : ∑ σ : Fin k → Bool, ∏ r ∈ oddRoots root J, (if σ r then (1 : ℂ) else -1) = 0 := by
        have h1 : ∑ σ : Fin k → Bool, ∏ r ∈ oddRoots root J, (if σ r then (1 : ℂ) else -1) =
            ∑ σ : Fin k → Bool, ∏ r ∈ oddRoots root J, (if flip σ r then (1 : ℂ) else -1) := by
          symm
          apply Finset.sum_bij (fun σ _ => flip σ)
          · intro _ _; exact Finset.mem_univ _
          · intro σ₁ _ σ₂ _ h
            calc σ₁ = flip (flip σ₁) := (hflip_inv σ₁).symm
              _ = flip (flip σ₂) := by rw [h]
              _ = σ₂ := hflip_inv σ₂
          · intro σ _; exact ⟨flip σ, Finset.mem_univ _, hflip_inv σ⟩
          · intro _ _; rfl
        have h2 : ∑ σ : Fin k → Bool, ∏ r ∈ oddRoots root J, (if flip σ r then (1 : ℂ) else -1) =
            -(∑ σ : Fin k → Bool, ∏ r ∈ oddRoots root J, (if σ r then (1 : ℂ) else -1)) := by
          simp_rw [hflip_neg, Finset.sum_neg_distrib]
        have h3 : (2 : ℂ) * ∑ σ : Fin k → Bool,
            ∏ r ∈ oddRoots root J, (if σ r then (1 : ℂ) else -1) = 0 := by
          linear_combination h1 + h2
        exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
      rw [hsum0, mul_zero, mul_zero]
  -- Part 2: Compute `walshMonomial J (fun j => ℓ (b j))`
  have hactual : walshMonomial J (fun j => ℓ (b j)) =
      (compRatioProd root ℓ b J : ℂ) * ∏ r ∈ oddRoots root J, (ℓ (b r) : ℂ) := by
    unfold walshMonomial
    have hfact : ∀ j : Fin k, (ℓ (b j) : ℂ) =
        (ratSignExt ℓ (b j) (b (root j)) : ℂ) * (ℓ (b (root j)) : ℂ) := by
      intro j
      unfold ratSignExt
      push_cast
      have hsq : (ℓ (b (root j)) : ℂ) * (ℓ (b (root j)) : ℂ) = 1 := by
        rcases hℓ.2.1 (b (root j)) with h | h <;> rw [h] <;> norm_num
      linear_combination -(ℓ (b j) : ℂ) * hsq
    calc ∏ j ∈ J, (ℓ (b j) : ℂ)
        = ∏ j ∈ J, ((ratSignExt ℓ (b j) (b (root j)) : ℂ) * (ℓ (b (root j)) : ℂ)) :=
          Finset.prod_congr rfl (fun j _ => hfact j)
      _ = (∏ j ∈ J, (ratSignExt ℓ (b j) (b (root j)) : ℂ)) * (∏ j ∈ J, (ℓ (b (root j)) : ℂ)) :=
          Finset.prod_mul_distrib
      _ = (compRatioProd root ℓ b J : ℂ) * ∏ r ∈ oddRoots root J, (ℓ (b r) : ℂ) := by
          congr 1
          · unfold compRatioProd; push_cast; rfl
          · exact hprod_reduce (fun r => (ℓ (b r) : ℂ)) (fun r => by
              rcases hℓ.2.1 (b r) with h | h <;> rw [h] <;> norm_num)
  refine ⟨hexp_eq, ?_⟩
  rw [hexp_eq, hactual]
  by_cases hemp : oddRoots root J = ∅
  · simp [hemp]
  · simp [hemp]

/-! ### 4. Section 4.3 Uniform Squarefree-Mask Truncation Bound (Eq. 4.21) -/

private lemma sum_inv_sq_Ioc_le (R N : ℕ) (hR : 1 ≤ R) :
    ∑ k ∈ Finset.Ioc R N, ((k : ℝ) ^ 2)⁻¹ ≤ (R : ℝ)⁻¹ := by
  by_cases hRN : R ≤ N
  · have hstep : ∀ k ∈ Finset.Ioc R N, ((k : ℝ) ^ 2)⁻¹ ≤ ((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹ := by
      intro k hk
      have hk_gt : R < k := (Finset.mem_Ioc.mp hk).1
      have hk2 : 2 ≤ k := by omega
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hkm1]
      have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      rw [inv_sub_inv (ne_of_gt hk1) (ne_of_gt hk0)]
      have hnum : (k : ℝ) - ((k : ℝ) - 1) = 1 := by ring
      rw [hnum, one_div]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by nlinarith)
    have htele : ∑ k ∈ Finset.Ioc R N, (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) =
        (R : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
      clear hstep
      induction N, hRN using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hsplit : Finset.Ioc R (m + 1) = insert (m + 1) (Finset.Ioc R m) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnotmem : m + 1 ∉ Finset.Ioc R m := by simp
        rw [hsplit, Finset.sum_insert hnotmem, ih]
        simp only [Nat.add_sub_cancel]
        ring
    calc ∑ k ∈ Finset.Ioc R N, ((k : ℝ) ^ 2)⁻¹
        ≤ ∑ k ∈ Finset.Ioc R N, (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) := Finset.sum_le_sum hstep
      _ = (R : ℝ)⁻¹ - (N : ℝ)⁻¹ := htele
      _ ≤ (R : ℝ)⁻¹ := sub_le_self _ (by positivity)
  · have hemp : Finset.Ioc R N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

private lemma sqfreeMask_trunc_bound (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C) :
    ∃ K_sf : ℝ, 0 < K_sf ∧ ∃ X₀ : ℕ,
      ∀ (X I_lo I_hi R : ℕ) (α β : ℝ) (e : ℕ → ℤ),
        X₀ ≤ X → X ≤ I_lo → I_hi ≤ 2 * X → 1 ≤ R →
        c ≤ α → α ≤ C → |β| ≤ C → (∀ n, |(e n : ℝ)| ≤ C) →
        ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc I_lo I_hi,
          |sqfreeMask (beattyPos α β e n) - truncSqfreeMask R (beattyPos α β e n)| ≤
            K_sf / (R : ℝ) := by
  have hC0 : 0 < C := lt_of_lt_of_le hc hcC
  set K_sf : ℝ := (multiplicityBound c C : ℝ) * (3 * C)
  have hK_pos : 0 < K_sf := by
    have : 0 < (multiplicityBound c C : ℝ) := by unfold multiplicityBound; positivity
    positivity
  refine ⟨K_sf, hK_pos, Nat.ceil ((4 * C + 4) / c) + 1, ?_⟩
  intro X I_lo I_hi R α β e hX hI₁ hI₂ hR hα1 hα2 hβ he
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : 1 ≤ X := by omega
    positivity
  set Nmax : ℕ := Nat.floor (3 * C * (X : ℝ))
  -- Pointwise bound: `|sqfreeMask m - truncSqfreeMask R m| ≤ ∑_{p ∈ (Ioc R Nmax).filter Prime} 1_{p^2 ∣ m}`
  have hpt : ∀ n ∈ Finset.Icc I_lo I_hi,
      |sqfreeMask (beattyPos α β e n) - truncSqfreeMask R (beattyPos α β e n)| ≤
        ∑ p ∈ (Finset.Ioc R Nmax).filter Nat.Prime,
          (if p ^ 2 ∣ beattyPos α β e n then (1 : ℝ) else 0) := by
    intro n hn
    have hn1 : X ≤ n := le_trans hI₁ (Finset.mem_Icc.mp hn).1
    have hn2 : n ≤ 2 * X := le_trans (Finset.mem_Icc.mp hn).2 hI₂
    have hb := beattyPos_bounds_dyadic c C α β e X n hc hcC hα1 hα2 hβ (he n) hX hn1 hn2
    set m := beattyPos α β e n
    have hm_pos : 1 ≤ m := hb.1
    have hm_le : m ≤ Nmax := Nat.le_floor hb.2.2.2.1
    by_cases hsf : Squarefree m
    · have htr : truncSqfreeMask R m = 1 := by
        unfold truncSqfreeMask
        have hall : ∀ p ∈ (Finset.Icc 1 R).filter Nat.Prime, ¬ (p ^ 2 ∣ m) := by
          intro p hp hp2
          have hprime := (Finset.mem_filter.mp hp).2
          rw [sq] at hp2
          exact hprime.not_isUnit (hsf p hp2)
        exact ite_eq_left_iff.mpr (fun hn => absurd hall hn)
      simp only [sqfreeMask, hsf, ite_true, htr, sub_self, abs_zero]
      exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    · -- Not squarefree: if `truncSqfreeMask R m = 0`, diff is `0`; else `∃ p > R, p.Prime ∧ p^2 ∣ m`
      by_cases htr0 : ∀ p ∈ (Finset.Icc 1 R).filter Nat.Prime, ¬ (p ^ 2 ∣ m)
      · have hdiff1 : |sqfreeMask m - truncSqfreeMask R m| = 1 := by
          have h1 : sqfreeMask m = 0 := by unfold sqfreeMask; simp only [hsf, ite_false]
          have h2 : truncSqfreeMask R m = 1 := by
            unfold truncSqfreeMask
            exact ite_eq_left_iff.mpr (fun hn => absurd htr0 hn)
          rw [h1, h2]; norm_num
        rw [hdiff1]
        -- Since `m ≥ 1` and `¬ Squarefree m`, there is a prime `p` with `p^2 ∣ m`
        have hex_p : ∃ p : ℕ, Nat.Prime p ∧ p ^ 2 ∣ m := by
          rw [Nat.squarefree_iff_prime_squarefree] at hsf
          push Not at hsf
          obtain ⟨p, hp, hpp⟩ := hsf
          exact ⟨p, hp, by simpa [sq] using hpp⟩
        obtain ⟨p, hp_prime, hp2⟩ := hex_p
        have hp_gt_R : R < p := by
          by_contra hle; push Not at hle
          exact htr0 p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hle⟩, hp_prime⟩) hp2
        have hp_le_N : p ≤ Nmax := by
          have hp_dvd : p ∣ m := dvd_trans (dvd_pow_self p (by norm_num)) hp2
          exact le_trans (Nat.le_of_dvd hm_pos hp_dvd) hm_le
        have hp_mem : p ∈ (Finset.Ioc R Nmax).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt_R, hp_le_N⟩, hp_prime⟩
        calc (1 : ℝ) = (if p ^ 2 ∣ m then (1 : ℝ) else 0) := by simp [hp2]
          _ ≤ ∑ q ∈ (Finset.Ioc R Nmax).filter Nat.Prime, (if q ^ 2 ∣ m then (1 : ℝ) else 0) :=
            Finset.single_le_sum (f := fun q => if q ^ 2 ∣ m then (1 : ℝ) else 0)
              (fun q _ => by split_ifs <;> norm_num) hp_mem
      · have htr_eq : truncSqfreeMask R m = 0 := by
          unfold truncSqfreeMask
          exact ite_eq_right_iff.mpr (fun h => absurd h htr0)
        simp only [sqfreeMask, hsf, ite_false, htr_eq, sub_self, abs_zero]
        exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  -- Swap sums and bound each prime `p ∈ (Ioc R Nmax).filter Prime`
  have hprime_bd : ∀ p ∈ (Finset.Ioc R Nmax).filter Nat.Prime,
      (∑ n ∈ Finset.Icc I_lo I_hi, (if p ^ 2 ∣ beattyPos α β e n then (1 : ℝ) else 0)) ≤
        (multiplicityBound c C : ℝ) * (3 * C * (X : ℝ)) / (p : ℝ) ^ 2 := by
    intro p hp
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp2_pos : 0 < p ^ 2 := pow_pos hp_prime.pos 2
    set F := (Finset.Icc I_lo I_hi).filter (fun n => p ^ 2 ∣ beattyPos α β e n)
    have hsum_card : (∑ n ∈ Finset.Icc I_lo I_hi, (if p ^ 2 ∣ beattyPos α β e n then (1 : ℝ) else 0)) =
        (F.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_card]
    set M_img := F.image (fun n => beattyPos α β e n)
    have hM_sub : M_img ⊆ (Finset.Icc 1 Nmax).filter (fun m => p ^ 2 ∣ m) := by
      intro m hm
      obtain ⟨n, hnF, rfl⟩ := Finset.mem_image.mp hm
      have hnI := (Finset.mem_filter.mp hnF).1
      have hdiv := (Finset.mem_filter.mp hnF).2
      have hb := beattyPos_bounds_dyadic c C α β e X n hc hcC hα1 hα2 hβ (he n) hX
        (le_trans hI₁ (Finset.mem_Icc.mp hnI).1) (le_trans (Finset.mem_Icc.mp hnI).2 hI₂)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb.1, Nat.le_floor hb.2.2.2.1⟩, hdiv⟩
    have hmult_card : ((Finset.Icc 1 Nmax).filter (fun m => p ^ 2 ∣ m)).card ≤ Nmax / p ^ 2 := by
      calc ((Finset.Icc 1 Nmax).filter (fun m => p ^ 2 ∣ m)).card
          ≤ (Finset.Icc 1 (Nmax / p ^ 2)).card := by
            apply Finset.card_le_card_of_injOn (fun m => m / p ^ 2)
            · intro m hm
              have hm' : m ∈ (Finset.Icc 1 Nmax).filter (fun m => p ^ 2 ∣ m) := hm
              rw [Finset.mem_filter, Finset.mem_Icc] at hm'
              change m / p ^ 2 ∈ Finset.Icc 1 (Nmax / p ^ 2)
              rw [Finset.mem_Icc]
              refine ⟨?_, Nat.div_le_div_right hm'.1.2⟩
              obtain ⟨k, rfl⟩ := hm'.2
              have hk : 1 ≤ k := by
                by_contra h0
                have : k = 0 := by omega
                rw [this, mul_zero] at hm'; omega
              rwa [Nat.mul_div_cancel_left k hp2_pos]
            · intro m₁ hm₁ m₂ hm₂ heq
              have hd₁ := (Finset.mem_filter.mp hm₁).2
              have hd₂ := (Finset.mem_filter.mp hm₂).2
              dsimp only at heq
              calc m₁ = p ^ 2 * (m₁ / p ^ 2) := (Nat.mul_div_cancel' hd₁).symm
                _ = p ^ 2 * (m₂ / p ^ 2) := by rw [heq]
                _ = m₂ := Nat.mul_div_cancel' hd₂
        _ = Nmax / p ^ 2 := by simp [Nat.card_Icc]
    have hF_card : F.card ≤ M_img.card * multiplicityBound c C := by
      have hsum : F.card = ∑ m ∈ M_img, (F.filter (fun n => beattyPos α β e n = m)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext n
          simp only [Finset.mem_biUnion, Finset.mem_filter, M_img, Finset.mem_image]
          constructor
          · intro hn; exact ⟨beattyPos α β e n, ⟨n, hn, rfl⟩, hn, rfl⟩
          · rintro ⟨_, _, hn, _⟩; exact hn
        · intro m₁ _ m₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro n h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hsum]
      calc ∑ m ∈ M_img, (F.filter (fun n => beattyPos α β e n = m)).card
          ≤ ∑ _m ∈ M_img, multiplicityBound c C := by
            apply Finset.sum_le_sum; intro m _
            have hsubF : F.filter (fun n => beattyPos α β e n = m) ⊆
                (Finset.Icc 1 (2 * X)).filter (fun n => perturbedBeatty α β e n = (m : ℤ)) := by
              intro n hn
              have hnF := (Finset.mem_filter.mp hn).1
              have hmeq := (Finset.mem_filter.mp hn).2
              have hnI := (Finset.mem_filter.mp hnF).1
              have hn1 : X ≤ n := le_trans hI₁ (Finset.mem_Icc.mp hnI).1
              have hn2 : n ≤ 2 * X := le_trans (Finset.mem_Icc.mp hnI).2 hI₂
              have hb := beattyPos_bounds_dyadic c C α β e X n hc hcC hα1 hα2 hβ (he n) hX hn1 hn2
              rw [Finset.mem_filter, Finset.mem_Icc]
              refine ⟨⟨by omega, hn2⟩, ?_⟩
              have h1 : ((beattyPos α β e n : ℕ) : ℤ) = perturbedBeatty α β e n := by
                exact_mod_cast hb.2.1
              rw [← h1, hmeq]
            exact le_trans (Finset.card_le_card hsubF)
              (target1_collision_freeness_and_entropy_deficit.1 c C α β e (2 * X) (m : ℤ)
                hc hα1 hβ he)
        _ = M_img.card * multiplicityBound c C := by rw [Finset.sum_const, smul_eq_mul]
    have hM_r : (M_img.card : ℝ) ≤ (3 * C * (X : ℝ)) / (p : ℝ) ^ 2 := by
      have h1 : M_img.card * p ^ 2 ≤ Nmax :=
        le_trans (Nat.mul_le_mul_right (p ^ 2) (le_trans (Finset.card_le_card hM_sub) hmult_card))
          (Nat.div_mul_le_self Nmax (p ^ 2))
      have h2 : (M_img.card : ℝ) * (p : ℝ) ^ 2 ≤ (Nmax : ℝ) := by exact_mod_cast h1
      have h3 : (Nmax : ℝ) ≤ 3 * C * (X : ℝ) := Nat.floor_le (by positivity)
      have hp2_r : (0 : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast hp2_pos
      exact (le_div_iff₀ hp2_r).mpr (le_trans h2 h3)
    have hFr : (F.card : ℝ) ≤ (M_img.card : ℝ) * (multiplicityBound c C : ℝ) := by
      exact_mod_cast hF_card
    calc (F.card : ℝ)
        ≤ (M_img.card : ℝ) * (multiplicityBound c C : ℝ) := hFr
      _ ≤ ((3 * C * (X : ℝ)) / (p : ℝ) ^ 2) * (multiplicityBound c C : ℝ) :=
          mul_le_mul_of_nonneg_right hM_r (Nat.cast_nonneg _)
      _ = (multiplicityBound c C : ℝ) * (3 * C * (X : ℝ)) / (p : ℝ) ^ 2 := by ring
  calc ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc I_lo I_hi,
        |sqfreeMask (beattyPos α β e n) - truncSqfreeMask R (beattyPos α β e n)|
      ≤ ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc I_lo I_hi,
          ∑ p ∈ (Finset.Ioc R Nmax).filter Nat.Prime,
            (if p ^ 2 ∣ beattyPos α β e n then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = ((X : ℝ)⁻¹) * ∑ p ∈ (Finset.Ioc R Nmax).filter Nat.Prime,
          ∑ n ∈ Finset.Icc I_lo I_hi, (if p ^ 2 ∣ beattyPos α β e n then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
    _ ≤ ((X : ℝ)⁻¹) * ∑ p ∈ (Finset.Ioc R Nmax).filter Nat.Prime,
          ((multiplicityBound c C : ℝ) * (3 * C * (X : ℝ)) / (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hprime_bd) (by positivity)
    _ = K_sf * ∑ p ∈ (Finset.Ioc R Nmax).filter Nat.Prime, ((p : ℝ) ^ 2)⁻¹ := by
        dsimp [K_sf]
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _
        field_simp [ne_of_gt hXpos]
    _ ≤ K_sf * ∑ k ∈ Finset.Ioc R Nmax, ((k : ℝ) ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hK_pos)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ K_sf * (R : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le R Nmax hR) (le_of_lt hK_pos)
    _ = K_sf / (R : ℝ) := by rw [div_eq_mul_inv]

/-! ### 5. Assembly of Target 2 -/

/-- **Target 2 (Lemma 4.1 Eqs. (4.2)–(4.4), Sec. 4.2 Eqs. (4.8)–(4.10), Sec. 4.3 Eq. (4.21) — Unconditional).** -/
public theorem target2_farey_spacing_and_component_sign_algebra :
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
              K_sf / (R : ℝ)) :=
  ⟨farey_separation,
   farey_intermediate_height_bound,
   farey_common_prime_bound,
   ratSignExt_mul_invariance,
   heightRoot_isRootedPartition,
   fairSignExpect_walsh_identity,
   sqfreeMask_trunc_bound⟩

end BeattyChowlaElliott
