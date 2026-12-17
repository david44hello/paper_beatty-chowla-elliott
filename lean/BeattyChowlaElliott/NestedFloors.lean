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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Target 3 — Nested Floors, Sturmian Carry Complexity, Short-Interval Reduction, and Partial Summation

Proves `target3_nested_floors_and_short_interval_reduction` unconditionally from Mathlib:
- Section 4.4 Eq. (4.24): exact depth-`(r+1)` nested-floor error recursion `E_{r+1}(n)` and
  uniform bound `|E_r(n)| ≤ K_r`;
- 1D Beatty increment-word complexity finiteness and exact Sturmian carry bound `≤ H + 1`;
- Proposition 3.6 disjoint-class-to-overlapping short-interval reduction;
- Section 5.2 Eq. (5.11): uniform ordinary-to-logarithmic partial summation on `(U, V]` as
  `V / U → ∞`.
-/

namespace BeattyChowlaElliott

open scoped BigOperators
open Finset

/-! ### 1. Exact Nested-Floor Error Recursion and Uniform Boundedness -/

private lemma nested_error_recursion (r : ℕ) (a β : Fin (r + 1) → ℝ) (n : ℕ) :
    nestedError (r + 1) a β n =
      ⌊Int.fract (nestedEffSlope (r + 1) a * (n : ℝ)) -
        a (Fin.last r) * Int.fract (nestedEffSlope r (fun i => a i.castSucc) * (n : ℝ)) +
        a (Fin.last r) *
          (nestedError r (fun i => a i.castSucc) (fun i => β i.castSucc) n : ℝ) +
        β (Fin.last r)⌋ := by
  set A := nestedEffSlope r (fun i => a i.castSucc)
  set aL := a (Fin.last r)
  set βL := β (Fin.last r)
  set B := nestedBeatty r (fun i => a i.castSucc) (fun i => β i.castSucc) n
  have hdef : nestedError (r + 1) a β n =
      ⌊aL * (B : ℝ) + βL⌋ - ⌊aL * A * (n : ℝ)⌋ := rfl
  have hB : (B : ℝ) = (⌊A * (n : ℝ)⌋ : ℝ) +
      ((nestedError r (fun i => a i.castSucc) (fun i => β i.castSucc) n : ℤ) : ℝ) := by
    unfold nestedError
    push_cast
    ring
  have hAn : (⌊A * (n : ℝ)⌋ : ℝ) = A * (n : ℝ) - Int.fract (A * (n : ℝ)) := by
    unfold Int.fract
    ring
  have hA1 : (aL * A) * (n : ℝ) =
      (⌊aL * A * (n : ℝ)⌋ : ℝ) + Int.fract (aL * A * (n : ℝ)) := by
    unfold Int.fract
    ring
  have harg :
      aL * (B : ℝ) + βL =
        (⌊aL * A * (n : ℝ)⌋ : ℝ) +
          (Int.fract (aL * A * (n : ℝ)) - aL * Int.fract (A * (n : ℝ)) +
            aL * (nestedError r (fun i => a i.castSucc) (fun i => β i.castSucc) n : ℝ) + βL) := by
    rw [hB, hAn]
    linear_combination hA1
  rw [hdef, harg, Int.floor_intCast_add]
  have hslope : nestedEffSlope (r + 1) a = aL * A := rfl
  rw [hslope]
  ring

private lemma abs_floor_le (x : ℝ) : |(⌊x⌋ : ℝ)| ≤ |x| + 1 := by
  rw [abs_le]
  have h1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have h2 : x - 1 < (⌊x⌋ : ℝ) := Int.sub_one_lt_floor x
  have h3 : -|x| ≤ x := neg_abs_le x
  have h4 : x ≤ |x| := le_abs_self x
  constructor <;> linarith

private lemma nested_error_bounded (r : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K_r : ℝ, 0 ≤ K_r ∧
      ∀ (a β : Fin r → ℝ), (∀ i, |a i| ≤ C) → (∀ i, |β i| ≤ C) →
        ∀ n : ℕ, |(nestedError r a β n : ℝ)| ≤ K_r := by
  induction r with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro a β _ _ n
    simp [nestedError, nestedBeatty, nestedEffSlope]
  | succ r ih =>
    obtain ⟨K, hK0, hK⟩ := ih
    refine ⟨2 + 2 * C + C * K, by nlinarith, ?_⟩
    intro a β ha hβ n
    rw [nested_error_recursion]
    set x := Int.fract (nestedEffSlope (r + 1) a * (n : ℝ)) -
      a (Fin.last r) * Int.fract (nestedEffSlope r (fun i => a i.castSucc) * (n : ℝ)) +
      a (Fin.last r) *
        (nestedError r (fun i => a i.castSucc) (fun i => β i.castSucc) n : ℝ) +
      β (Fin.last r)
    have h1 : |Int.fract (nestedEffSlope (r + 1) a * (n : ℝ))| ≤ 1 := by
      rw [abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    have h2 : |Int.fract (nestedEffSlope r (fun i => a i.castSucc) * (n : ℝ))| ≤ 1 := by
      rw [abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    have hE : |(nestedError r (fun i => a i.castSucc) (fun i => β i.castSucc) n : ℝ)| ≤ K :=
      hK (fun i => a i.castSucc) (fun i => β i.castSucc) (fun i => ha _) (fun i => hβ _) n
    have haL : |a (Fin.last r)| ≤ C := ha (Fin.last r)
    have hβL : |β (Fin.last r)| ≤ C := hβ (Fin.last r)
    have hx : |x| ≤ 1 + 2 * C + C * K := by
      have htri1 := abs_add_le
        (Int.fract (nestedEffSlope (r + 1) a * (n : ℝ)) -
          a (Fin.last r) * Int.fract (nestedEffSlope r (fun i => a i.castSucc) * (n : ℝ)) +
          a (Fin.last r) *
            (nestedError r (fun i => a i.castSucc) (fun i => β i.castSucc) n : ℝ))
        (β (Fin.last r))
      have htri2 := abs_add_le
        (Int.fract (nestedEffSlope (r + 1) a * (n : ℝ)) -
          a (Fin.last r) * Int.fract (nestedEffSlope r (fun i => a i.castSucc) * (n : ℝ)))
        (a (Fin.last r) *
          (nestedError r (fun i => a i.castSucc) (fun i => β i.castSucc) n : ℝ))
      have htri3 := abs_sub
        (Int.fract (nestedEffSlope (r + 1) a * (n : ℝ)))
        (a (Fin.last r) * Int.fract (nestedEffSlope r (fun i => a i.castSucc) * (n : ℝ)))
      have hm1 : |a (Fin.last r) * Int.fract (nestedEffSlope r (fun i => a i.castSucc) * (n : ℝ))| ≤
          C * 1 := by
        rw [abs_mul]
        exact mul_le_mul haL h2 (abs_nonneg _) hC
      have hm2 : |a (Fin.last r) *
          (nestedError r (fun i => a i.castSucc) (fun i => β i.castSucc) n : ℝ)| ≤ C * K := by
        rw [abs_mul]
        exact mul_le_mul haL hE (abs_nonneg _) hC
      dsimp only [x]
      linarith
    exact (abs_floor_le x).trans (by linarith)

/-! ### 2. 1D Beatty Increment-Word Complexity `≤ H + 1` (Sturmian Carry Budget) -/

private lemma beatty_increment_word_eq (α β : ℝ) (t : ℤ) (h : ℕ) :
    ⌊α * ((t + (h : ℤ) : ℤ) : ℝ) + β⌋ - ⌊α * (t : ℝ) + β⌋ =
      ⌊α * (h : ℝ)⌋ +
        if 1 - Int.fract (α * (h : ℝ)) ≤ Int.fract (α * (t : ℝ) + β) then 1 else 0 := by
  have harg : α * ((t + (h : ℤ) : ℤ) : ℝ) + β =
      ((⌊α * (t : ℝ) + β⌋ + ⌊α * (h : ℝ)⌋ : ℤ) : ℝ) +
        (Int.fract (α * (t : ℝ) + β) + Int.fract (α * (h : ℝ))) := by
    have ht : α * (t : ℝ) + β = (⌊α * (t : ℝ) + β⌋ : ℝ) + Int.fract (α * (t : ℝ) + β) := by
      unfold Int.fract; ring
    have hh : α * (h : ℝ) = (⌊α * (h : ℝ)⌋ : ℝ) + Int.fract (α * (h : ℝ)) := by
      unfold Int.fract; ring
    push_cast
    linear_combination ht + hh
  rw [harg, Int.floor_intCast_add]
  have hfl :
      ⌊Int.fract (α * (t : ℝ) + β) + Int.fract (α * (h : ℝ))⌋ =
        if 1 - Int.fract (α * (h : ℝ)) ≤ Int.fract (α * (t : ℝ) + β) then 1 else 0 := by
    have ht0 := Int.fract_nonneg (α * (t : ℝ) + β)
    have ht1 := Int.fract_lt_one (α * (t : ℝ) + β)
    have hh0 := Int.fract_nonneg (α * (h : ℝ))
    have hh1 := Int.fract_lt_one (α * (h : ℝ))
    split_ifs with hle
    · exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    · exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [hfl]
  ring

private lemma beatty_word_complexity (α β : ℝ) (H : ℕ) :
    (Set.range (fun t : ℤ => fun h : Fin H =>
      ⌊α * ((t + (h.val : ℤ) : ℤ) : ℝ) + β⌋ - ⌊α * (t : ℝ) + β⌋)).Finite ∧
    Set.ncard (Set.range (fun t : ℤ => fun h : Fin H =>
      ⌊α * ((t + (h.val : ℤ) : ℤ) : ℝ) + β⌋ - ⌊α * (t : ℝ) + β⌋)) ≤ H + 1 := by
  let w : ℤ → Fin H → ℤ := fun t h =>
    ⌊α * ((t + (h.val : ℤ) : ℤ) : ℝ) + β⌋ - ⌊α * (t : ℝ) + β⌋
  let S : ℤ → Finset (Fin H) := fun t =>
    Finset.univ.filter (fun h : Fin H => 1 - Int.fract (α * (h.val : ℝ)) ≤ Int.fract (α * (t : ℝ) + β))
  let cnt : ℤ → Fin (H + 1) := fun t =>
    ⟨(S t).card, Nat.lt_succ_of_le (by
      calc (S t).card ≤ (Finset.univ : Finset (Fin H)).card := Finset.card_filter_le _ _
        _ = H := by simp)⟩
  have hfactor : ∀ t₁ t₂ : ℤ, cnt t₁ = cnt t₂ → w t₁ = w t₂ := by
    intro t₁ t₂ hcnt
    have hcard : (S t₁).card = (S t₂).card := congrArg Fin.val hcnt
    have hSeq : S t₁ = S t₂ := by
      rcases le_total (Int.fract (α * (t₁ : ℝ) + β)) (Int.fract (α * (t₂ : ℝ) + β)) with hle | hle
      · have hsub : S t₁ ⊆ S t₂ := by
          intro h hh
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
          linarith
        exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      · have hsub : S t₂ ⊆ S t₁ := by
          intro h hh
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
          linarith
        exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
    funext h
    dsimp only [w]
    rw [beatty_increment_word_eq, beatty_increment_word_eq]
    have hiff :
        (1 - Int.fract (α * (h.val : ℝ)) ≤ Int.fract (α * (t₁ : ℝ) + β)) ↔
        (1 - Int.fract (α * (h.val : ℝ)) ≤ Int.fract (α * (t₂ : ℝ) + β)) := by
      have := Finset.ext_iff.mp hSeq h
      simpa [S] using this
    simp [hiff]
  classical
  let g : Fin (H + 1) → (Fin H → ℤ) := fun m =>
    if h : ∃ t : ℤ, cnt t = m then w h.choose else fun _ => 0
  have hsub : Set.range w ⊆ Set.range g := by
    rintro _ ⟨t, rfl⟩
    refine ⟨cnt t, ?_⟩
    dsimp only [g]
    have hex : ∃ s : ℤ, cnt s = cnt t := ⟨t, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact hfactor hex.choose t hex.choose_spec
  have hfin_g : (Set.range g).Finite := Set.finite_range g
  have hfin : (Set.range w).Finite := hfin_g.subset hsub
  have hcard_le : Set.ncard (Set.range w) ≤ H + 1 := by
    calc Set.ncard (Set.range w)
        ≤ Set.ncard (Set.range g) := Set.ncard_le_ncard hsub hfin_g
      _ = Set.ncard (g '' Set.univ) := by rw [Set.image_univ]
      _ ≤ Set.ncard (Set.univ : Set (Fin (H + 1))) := Set.ncard_image_le Set.finite_univ
      _ = Fintype.card (Fin (H + 1)) := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      _ = H + 1 := Fintype.card_fin (H + 1)
  exact ⟨hfin, hcard_le⟩

/-! ### 3. Disjoint-Class-to-Overlapping Short-Interval Reduction (Proposition 3.6) -/

private lemma disjoint_class_to_overlapping
    (K : Type*) [Nonempty K] (A : ℕ → ℕ → ℂ) (g : K → ℕ → ℂ) (L : ℕ → ℕ)
    (hA : ∀ X n, ‖A X n‖ ≤ 1) (hg : ∀ x h, ‖g x h‖ ≤ 1)
    (hL : ∀ X ≥ 1, 1 ≤ L X ∧ L X ≤ X)
    (hdisj : ∀ r : ℕ → ℕ, (∀ X ≥ 1, 1 ≤ r X ∧ r X ≤ L X) →
      Filter.Tendsto
        (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ q ∈ Finset.range ((X - r X) / L X + 1),
          ⨆ x : K, ‖∑ h ∈ Finset.range (L X), A X (r X + q * L X + h) * g x h‖)
        Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 X,
        ⨆ x : K, ‖((L X : ℂ)⁻¹) * ∑ h ∈ Finset.range (L X), A X (m + h) * g x h‖)
      Filter.atTop (nhds 0) := by
  let S : ℕ → ℕ → ℝ := fun X m =>
    ⨆ x : K, ‖∑ h ∈ Finset.range (L X), A X (m + h) * g x h‖
  have hS_bdd : ∀ X m, BddAbove (Set.range (fun x : K =>
      ‖∑ h ∈ Finset.range (L X), A X (m + h) * g x h‖)) := by
    intro X m
    refine ⟨(L X : ℝ), ?_⟩
    rintro _ ⟨x, rfl⟩
    calc ‖∑ h ∈ Finset.range (L X), A X (m + h) * g x h‖
        ≤ ∑ h ∈ Finset.range (L X), ‖A X (m + h) * g x h‖ := norm_sum_le _ _
      _ ≤ ∑ _h ∈ Finset.range (L X), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro h _
          rw [norm_mul]
          calc ‖A X (m + h)‖ * ‖g x h‖ ≤ 1 * 1 :=
                mul_le_mul (hA X (m + h)) (hg x h) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (L X : ℝ) := by simp
  have hS_nn : ∀ X m, 0 ≤ S X m := by
    intro X m
    obtain ⟨x₀⟩ := ‹Nonempty K›
    exact le_trans (norm_nonneg _) (le_ciSup (hS_bdd X m) x₀)
  let F : ℕ → ℕ → ℝ := fun X r =>
    ((X : ℝ)⁻¹) * ∑ q ∈ Finset.range ((X - r) / L X + 1), S X (r + q * L X)
  -- For each X ≥ 1, choose r*(X) ∈ [1, L X] maximizing F X r
  classical
  let rStar : ℕ → ℕ := fun X =>
    if hX : 1 ≤ X then
      have hne : (Finset.Icc 1 (L X)).Nonempty :=
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, (hL X hX).1⟩⟩
      (Finset.exists_max_image (Finset.Icc 1 (L X)) (F X) hne).choose
    else 1
  have hrStar_mem : ∀ X ≥ 1, 1 ≤ rStar X ∧ rStar X ≤ L X := by
    intro X hX
    dsimp only [rStar]
    simp only [hX, ↓reduceDIte]
    exact Finset.mem_Icc.mp (Finset.exists_max_image (Finset.Icc 1 (L X)) (F X)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, (hL X hX).1⟩⟩).choose_spec.1
  have hrStar_max : ∀ X ≥ 1, ∀ r ∈ Finset.Icc 1 (L X), F X r ≤ F X (rStar X) := by
    intro X hX r hr
    dsimp only [rStar]
    simp only [hX, ↓reduceDIte]
    exact (Finset.exists_max_image (Finset.Icc 1 (L X)) (F X)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, (hL X hX).1⟩⟩).choose_spec.2 r hr
  have hF_tendsto : Filter.Tendsto (fun X => F X (rStar X)) Filter.atTop (nhds 0) :=
    hdisj rStar hrStar_mem
  have hbound : ∀ (X : ℕ), 1 ≤ X →
      0 ≤ ((X : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 X,
        ⨆ x : K, ‖((L X : ℂ)⁻¹) * ∑ h ∈ Finset.range (L X), A X (m + h) * g x h‖ ∧
      ((X : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 X,
        ⨆ x : K, ‖((L X : ℂ)⁻¹) * ∑ h ∈ Finset.range (L X), A X (m + h) * g x h‖ ≤
          F X (rStar X) := by
    intro X hX
    have hL1 : 1 ≤ L X := (hL X hX).1
    have hLX : L X ≤ X := (hL X hX).2
    have hLpos : (0 : ℝ) < (L X : ℝ) := by exact_mod_cast (by omega : 0 < L X)
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hscale : ∀ m : ℕ,
        (⨆ x : K, ‖((L X : ℂ)⁻¹) * ∑ h ∈ Finset.range (L X), A X (m + h) * g x h‖) =
          ((L X : ℝ)⁻¹) * S X m := by
      intro m
      have hnorm : ∀ x : K,
          ‖((L X : ℂ)⁻¹) * ∑ h ∈ Finset.range (L X), A X (m + h) * g x h‖ =
            ((L X : ℝ)⁻¹) * ‖∑ h ∈ Finset.range (L X), A X (m + h) * g x h‖ := by
        intro x
        rw [norm_mul, norm_inv, Complex.norm_natCast]
      simp_rw [hnorm]
      exact (Real.mul_iSup_of_nonneg (inv_nonneg.mpr hLpos.le) _).symm
    simp_rw [hscale, ← Finset.mul_sum]
    -- Partition Finset.Icc 1 X into residue classes r ∈ Icc 1 (L X) and q ∈ range ((X - r) / L X + 1)
    have hpart :
        ∑ m ∈ Finset.Icc 1 X, S X m =
          ∑ r ∈ Finset.Icc 1 (L X), ∑ q ∈ Finset.range ((X - r) / L X + 1), S X (r + q * L X) := by
      rw [← Finset.sum_sigma (Finset.Icc 1 (L X)) (fun r => Finset.range ((X - r) / L X + 1))
        (fun p => S X (p.1 + p.2 * L X))]
      symm
      refine Finset.sum_bij (fun p _ => p.1 + p.2 * L X) ?_ ?_ ?_ ?_
      · intro ⟨r, q⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp ⊢
        rcases hp with ⟨⟨hr1, hrL⟩, hq⟩
        have hqle : q ≤ (X - r) / L X := Nat.lt_succ_iff.mp hq
        have hmul : q * L X ≤ X - r := (Nat.le_div_iff_mul_le (by omega : 0 < L X)).mp hqle
        omega
      · intro ⟨r₁, q₁⟩ hp₁ ⟨r₂, q₂⟩ hp₂ heq
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp₁ hp₂
        dsimp only at heq
        have hmod1 : (r₁ + q₁ * L X - 1) % L X = r₁ - 1 := by
          have hmul : q₁ * L X = L X * q₁ := mul_comm q₁ (L X)
          have : r₁ + q₁ * L X - 1 = (r₁ - 1) + L X * q₁ := by omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (r₂ + q₂ * L X - 1) % L X = r₂ - 1 := by
          have hmul : q₂ * L X = L X * q₂ := mul_comm q₂ (L X)
          have : r₂ + q₂ * L X - 1 = (r₂ - 1) + L X * q₂ := by omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hr_eq : r₁ = r₂ := by
          have : r₁ - 1 = r₂ - 1 := by rw [← hmod1, ← hmod2, heq]
          omega
        subst hr_eq
        have hq_eq : q₁ = q₂ := by
          have : q₁ * L X = q₂ * L X := by omega
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < L X) this
        subst hq_eq
        rfl
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        let r := (m - 1) % L X + 1
        let q := (m - 1) / L X
        refine ⟨⟨r, q⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
          have hr1 : 1 ≤ r := by omega
          have hrL : r ≤ L X := by
            have := Nat.mod_lt (m - 1) (by omega : 0 < L X)
            omega
          have hdecomp : r + q * L X = m := by
            have := Nat.div_add_mod (m - 1) (L X)
            dsimp only [r, q]
            have hmul : L X * ((m - 1) / L X) = ((m - 1) / L X) * L X := mul_comm _ _
            omega
          have hqle : q ≤ (X - r) / L X := by
            exact (Nat.le_div_iff_mul_le (by omega : 0 < L X)).mpr (by omega)
          exact ⟨⟨hr1, hrL⟩, Nat.lt_succ_of_le hqle⟩
        · have := Nat.div_add_mod (m - 1) (L X)
          dsimp only [r, q]
          have hmul : L X * ((m - 1) / L X) = ((m - 1) / L X) * L X := mul_comm _ _
          omega
      · intro _ _
        rfl
    constructor
    · apply mul_nonneg (inv_nonneg.mpr hXpos.le)
      apply mul_nonneg (inv_nonneg.mpr hLpos.le)
      exact Finset.sum_nonneg (fun m _ => hS_nn X m)
    · rw [hpart]
      have hrearr :
          (X : ℝ)⁻¹ * ((L X : ℝ)⁻¹ *
            ∑ r ∈ Finset.Icc 1 (L X), ∑ q ∈ Finset.range ((X - r) / L X + 1), S X (r + q * L X)) =
          (L X : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 (L X), F X r := by
        dsimp only [F]
        rw [← Finset.mul_sum]
        ring
      rw [hrearr]
      have hsum_le : ∑ r ∈ Finset.Icc 1 (L X), F X r ≤ (L X : ℝ) * F X (rStar X) := by
        calc ∑ r ∈ Finset.Icc 1 (L X), F X r
            ≤ ∑ _r ∈ Finset.Icc 1 (L X), F X (rStar X) :=
              Finset.sum_le_sum (fun r hr => hrStar_max X hX r hr)
          _ = ((Finset.Icc 1 (L X)).card : ℝ) * F X (rStar X) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (L X : ℝ) * F X (rStar X) := by
              simp [Nat.card_Icc]
      calc (L X : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 (L X), F X r
          ≤ (L X : ℝ)⁻¹ * ((L X : ℝ) * F X (rStar X)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hLpos.le)
        _ = F X (rStar X) := inv_mul_cancel_left₀ hLpos.ne' _
  exact squeeze_zero'
    (Filter.eventually_atTop.mpr ⟨1, fun X hX => (hbound X hX).1⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun X hX => (hbound X hX).2⟩)
    hF_tendsto

/-! ### 4. Uniform Ordinary-to-Logarithmic Partial Summation on `(U, V]` (Section 5.2 Eq. 5.11) -/

private lemma harmonic_Ioc_le_log {U V : ℕ} (hU : 1 ≤ U) (hUV : U ≤ V) :
    ∑ n ∈ Finset.Ioc U V, ((n : ℝ)⁻¹) ≤ Real.log ((V : ℝ) / (U : ℝ)) := by
  have hterm : ∀ n ∈ Finset.Ioc U V,
      ((n : ℝ)⁻¹) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hlog : Real.log (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hlog
    have hfrac : ((n - 1 : ℕ) : ℝ) / (n : ℝ) - 1 = -(n : ℝ)⁻¹ := by
      rw [hsub]
      field_simp [hn_pos.ne']
      ring
    rw [hfrac] at hlog
    linarith
  have htele :
      ∑ n ∈ Finset.Ioc U V, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) =
        Real.log (V : ℝ) - Real.log (U : ℝ) := by
    clear hterm
    induction V, hUV using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ioc_succ_top hk, ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
  have hVpos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
  calc ∑ n ∈ Finset.Ioc U V, ((n : ℝ)⁻¹)
      ≤ ∑ n ∈ Finset.Ioc U V, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = Real.log (V : ℝ) - Real.log (U : ℝ) := htele
    _ = Real.log ((V : ℝ) / (U : ℝ)) := (Real.log_div hVpos.ne' hUpos.ne').symm

private lemma log_sub_one_le_harmonic_Ioc {U V : ℕ} (hU : 1 ≤ U) (hUV : U ≤ V) :
    Real.log ((V : ℝ) / (U : ℝ)) - 1 ≤ ∑ n ∈ Finset.Ioc U V, ((n : ℝ)⁻¹) := by
  have hterm : ∀ n ∈ Finset.Ioc U V,
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ ((n : ℝ)⁻¹) := by
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hlog
    have hfrac : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = (n : ℝ)⁻¹ := by
      push_cast
      field_simp [hn_pos.ne']
      ring
    linarith
  have htele :
      ∑ n ∈ Finset.Ioc U V, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
        Real.log ((V + 1 : ℕ) : ℝ) - Real.log ((U + 1 : ℕ) : ℝ) := by
    clear hterm
    induction V, hUV using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ioc_succ_top hk, ih]
      ring
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
  have hVpos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
  have hU1_pos : (0 : ℝ) < ((U + 1 : ℕ) : ℝ) := by positivity
  have hV1 : Real.log (V : ℝ) ≤ Real.log ((V + 1 : ℕ) : ℝ) :=
    Real.log_le_log hVpos (by push_cast; linarith)
  have hU1 : Real.log ((U + 1 : ℕ) : ℝ) - Real.log (U : ℝ) ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hU1_pos hUpos)
    rw [Real.log_div hU1_pos.ne' hUpos.ne'] at h1
    have h2 : ((U + 1 : ℕ) : ℝ) / (U : ℝ) - 1 = (U : ℝ)⁻¹ := by
      push_cast; field_simp [hUpos.ne']; ring
    have h3 : (U : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hU)
    linarith
  have hdiv : Real.log ((V : ℝ) / (U : ℝ)) = Real.log (V : ℝ) - Real.log (U : ℝ) :=
    Real.log_div hVpos.ne' hUpos.ne'
  have hsum := Finset.sum_le_sum hterm
  linarith

private lemma abel_sum_Ioc (b : ℕ → ℂ) {U V : ℕ} (hU : 1 ≤ U) (hUV : U < V) :
    let B : ℕ → ℂ := fun N => ∑ n ∈ Finset.Icc 1 N, b n
    ∑ n ∈ Finset.Ioc U V, b n / (n : ℂ) =
      B V / (V : ℂ) - B U / ((U + 1 : ℕ) : ℂ) +
        ∑ n ∈ Finset.Ioc U (V - 1), (B n / (n : ℂ)) * (((n + 1 : ℕ) : ℂ)⁻¹) := by
  intro B
  have hstep : ∀ n : ℕ, 1 ≤ n → b n = B n - B (n - 1) := by
    intro n hn
    dsimp only [B]
    cases n with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hinsert : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hinsert, Finset.sum_insert (by simp)]
      ring
  induction V, hUV using Nat.le_induction with
  | base =>
    simp only [Nat.succ_eq_add_one]
    have h1 : Finset.Ioc U (U + 1) = {U + 1} := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    have h2 : Finset.Ioc U U = ∅ := by simp
    rw [h1, Finset.sum_singleton, Nat.add_sub_cancel, h2, Finset.sum_empty, add_zero]
    rw [hstep (U + 1) (by omega), Nat.add_sub_cancel]
    ring
  | succ k hk ih =>
    rw [Finset.sum_Ioc_succ_top (by omega : U ≤ k), ih]
    rw [Nat.add_sub_cancel]
    have hIoc_k : Finset.Ioc U k = insert k (Finset.Ioc U (k - 1)) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hk_not : k ∉ Finset.Ioc U (k - 1) := by
      simp only [Finset.mem_Ioc, not_and, not_le]
      omega
    rw [hIoc_k, Finset.sum_insert hk_not]
    rw [hstep (k + 1) (by omega), Nat.add_sub_cancel]
    have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
    push_cast
    field_simp [hk_ne, hk1_ne]
    ring

private lemma uniform_ordinary_to_log
    (a : ℕ → ℂ) (M : ℝ) (A : ℂ) (ha : ∀ n, ‖a n‖ ≤ M)
    (hlim : Filter.Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, a n)
      Filter.atTop (nhds A)) :
    ∀ ε > 0, ∃ R₀ : ℝ, 1 < R₀ ∧
      ∀ U V : ℕ, 1 ≤ U → R₀ ≤ (V : ℝ) / (U : ℝ) →
        ‖((Real.log ((V : ℝ) / (U : ℝ)) : ℂ)⁻¹) *
          ∑ n ∈ Finset.Ioc U V, a n / (n : ℂ) - A‖ ≤ ε := by
  intro ε hε
  let b : ℕ → ℂ := fun n => a n - A
  let B : ℕ → ℂ := fun N => ∑ n ∈ Finset.Icc 1 N, b n
  have hB_lim : Filter.Tendsto (fun N : ℕ => B N / (N : ℂ)) Filter.atTop (nhds 0) := by
    have h1 : ∀ N ≥ 1, B N / (N : ℂ) =
        ((N : ℂ)⁻¹) * (∑ n ∈ Finset.Icc 1 N, a n) - A := by
      intro N hN
      have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      dsimp only [B, b]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp [hNne]
    have hsub : Filter.Tendsto
        (fun N : ℕ => ((N : ℂ)⁻¹) * (∑ n ∈ Finset.Icc 1 N, a n) - A)
        Filter.atTop (nhds (A - A)) := hlim.sub tendsto_const_nhds
    rw [sub_self] at hsub
    exact hsub.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => (h1 N hN).symm⟩)
  have hM' : ∃ M' : ℝ, 0 ≤ M' ∧ ∀ N : ℕ, 1 ≤ N → ‖B N / (N : ℂ)‖ ≤ M' := by
    refine ⟨max 0 M + ‖A‖, by positivity, ?_⟩
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hNpos]
    calc ‖B N‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖b n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, (max 0 M + ‖A‖) := by
          apply Finset.sum_le_sum
          intro n _
          dsimp only [b]
          calc ‖a n - A‖ ≤ ‖a n‖ + ‖A‖ := norm_sub_le _ _
            _ ≤ M + ‖A‖ := add_le_add_left (ha n) _
            _ ≤ max 0 M + ‖A‖ := add_le_add_left (le_max_right _ _) _
      _ = (max 0 M + ‖A‖) * (N : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  obtain ⟨M', hM'0, hB_bdd⟩ := hM'
  have hsmall := (Metric.tendsto_atTop.mp hB_lim) (ε / 2) (by linarith)
  obtain ⟨N₀, hN₀⟩ := hsmall
  let Ctot : ℝ := (2 + (N₀ : ℝ)) * M' + ‖A‖
  have hCtot_nn : 0 ≤ Ctot := by dsimp only [Ctot]; positivity
  refine ⟨Real.exp (max 1 (2 * Ctot / ε)), Real.one_lt_exp_iff.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), ?_⟩
  intro U V hU hVU
  have hlog_ge : max 1 (2 * Ctot / ε) ≤ Real.log ((V : ℝ) / (U : ℝ)) := by
    have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
    have hVU_pos : (0 : ℝ) < (V : ℝ) / (U : ℝ) :=
      lt_of_lt_of_le (Real.exp_pos _) hVU
    exact (Real.le_log_iff_exp_le hVU_pos).mpr hVU
  have hlog_pos : 0 < Real.log ((V : ℝ) / (U : ℝ)) := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hlog_ge)
  have hUV_lt : U < V := by
    have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
    have hgt1 : (1 : ℝ) < (V : ℝ) / (U : ℝ) :=
      lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) hVU
    have : (U : ℝ) < (V : ℝ) := (one_lt_div hUpos).mp hgt1
    exact_mod_cast this
  set L := Real.log ((V : ℝ) / (U : ℝ))
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_pos.ne'
  -- Split ∑ a n / n - A * L into ∑ b n / n + A * (∑ 1/n - L)
  have hdecomp :
      ((L : ℂ)⁻¹) * (∑ n ∈ Finset.Ioc U V, a n / (n : ℂ)) - A =
        ((L : ℂ)⁻¹) * (∑ n ∈ Finset.Ioc U V, b n / (n : ℂ)) +
          ((L : ℂ)⁻¹) * (A * (∑ n ∈ Finset.Ioc U V, ((n : ℂ)⁻¹) - (L : ℂ))) := by
    have hsum_a : ∑ n ∈ Finset.Ioc U V, a n / (n : ℂ) =
        (∑ n ∈ Finset.Ioc U V, b n / (n : ℂ)) + A * ∑ n ∈ Finset.Ioc U V, ((n : ℂ)⁻¹) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      dsimp only [b]
      ring
    rw [hsum_a]
    field_simp [hL_ne]
    ring
  rw [hdecomp]
  -- Bound the harmonic error term
  have hharm_err : ‖∑ n ∈ Finset.Ioc U V, ((n : ℂ)⁻¹) - (L : ℂ)‖ ≤ 1 := by
    have hcast : ∑ n ∈ Finset.Ioc U V, ((n : ℂ)⁻¹) - (L : ℂ) =
        (((∑ n ∈ Finset.Ioc U V, ((n : ℝ)⁻¹)) - L : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hhi := harmonic_Ioc_le_log hU hUV_lt.le
    have hlo := log_sub_one_le_harmonic_Ioc hU hUV_lt.le
    constructor <;> linarith
  -- Bound the Abel sum term
  have habel := abel_sum_Ioc b hU hUV_lt
  have hsum_b : ‖∑ n ∈ Finset.Ioc U V, b n / (n : ℂ)‖ ≤ (2 + (N₀ : ℝ)) * M' + (ε / 2) * L := by
    rw [habel]
    have hBV : ‖B V / (V : ℂ)‖ ≤ M' := hB_bdd V (by omega)
    have hBU : ‖B U / ((U + 1 : ℕ) : ℂ)‖ ≤ M' := by
      have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
      have hU1pos : (0 : ℝ) < ((U + 1 : ℕ) : ℝ) := by positivity
      calc ‖B U / ((U + 1 : ℕ) : ℂ)‖
          = ‖B U‖ / ((U + 1 : ℕ) : ℝ) := by rw [norm_div, Complex.norm_natCast]
        _ ≤ ‖B U‖ / (U : ℝ) := div_le_div_of_nonneg_left (norm_nonneg _) hUpos (by push_cast; linarith)
        _ = ‖B U / (U : ℂ)‖ := by rw [norm_div, Complex.norm_natCast]
        _ ≤ M' := hB_bdd U hU
    have hmid :
        ‖∑ n ∈ Finset.Ioc U (V - 1), (B n / (n : ℂ)) * (((n + 1 : ℕ) : ℂ)⁻¹)‖ ≤
          (N₀ : ℝ) * M' + (ε / 2) * L := by
      have htri :
          ‖∑ n ∈ Finset.Ioc U (V - 1), (B n / (n : ℂ)) * (((n + 1 : ℕ) : ℂ)⁻¹)‖ ≤
            ∑ n ∈ Finset.Ioc U (V - 1), ‖B n / (n : ℂ)‖ * (((n + 1 : ℕ) : ℝ)⁻¹) := by
        calc _ ≤ ∑ n ∈ Finset.Ioc U (V - 1), ‖(B n / (n : ℂ)) * (((n + 1 : ℕ) : ℂ)⁻¹)‖ :=
              norm_sum_le _ _
          _ = _ := by
              apply Finset.sum_congr rfl; intro n _
              rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hsplit :
          ∑ n ∈ Finset.Ioc U (V - 1), ‖B n / (n : ℂ)‖ * (((n + 1 : ℕ) : ℝ)⁻¹) =
            (∑ n ∈ (Finset.Ioc U (V - 1)).filter (fun n => n < N₀),
              ‖B n / (n : ℂ)‖ * (((n + 1 : ℕ) : ℝ)⁻¹)) +
            (∑ n ∈ (Finset.Ioc U (V - 1)).filter (fun n => ¬ n < N₀),
              ‖B n / (n : ℂ)‖ * (((n + 1 : ℕ) : ℝ)⁻¹)) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have hlo_part :
          ∑ n ∈ (Finset.Ioc U (V - 1)).filter (fun n => n < N₀),
              ‖B n / (n : ℂ)‖ * (((n + 1 : ℕ) : ℝ)⁻¹) ≤ (N₀ : ℝ) * M' := by
        have hsub : (Finset.Ioc U (V - 1)).filter (fun n => n < N₀) ⊆ Finset.range N₀ := by
          intro n hn
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
        calc _ ≤ ∑ n ∈ (Finset.Ioc U (V - 1)).filter (fun n => n < N₀), M' := by
              apply Finset.sum_le_sum; intro n hn
              have hn1 : 1 ≤ n := by
                have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
                omega
              have hinv : (((n + 1 : ℕ) : ℝ)⁻¹) ≤ 1 :=
                inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 1))
              calc ‖B n / (n : ℂ)‖ * (((n + 1 : ℕ) : ℝ)⁻¹)
                  ≤ M' * 1 := mul_le_mul (hB_bdd n hn1) hinv (by positivity) hM'0
                _ = M' := mul_one M'
          _ ≤ ∑ _n ∈ Finset.range N₀, M' :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hM'0)
          _ = (N₀ : ℝ) * M' := by simp
      have hhi_part :
          ∑ n ∈ (Finset.Ioc U (V - 1)).filter (fun n => ¬ n < N₀),
              ‖B n / (n : ℂ)‖ * (((n + 1 : ℕ) : ℝ)⁻¹) ≤ (ε / 2) * L := by
        calc _ ≤ ∑ n ∈ (Finset.Ioc U (V - 1)).filter (fun n => ¬ n < N₀),
              (ε / 2) * ((n : ℝ)⁻¹) := by
              apply Finset.sum_le_sum; intro n hn
              have hge : N₀ ≤ n := not_lt.mp (Finset.mem_filter.mp hn).2
              have hn1 : 1 ≤ n := by
                have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
                omega
              have hBn : ‖B n / (n : ℂ)‖ ≤ ε / 2 := by
                have := hN₀ n hge
                rw [dist_zero_right] at this
                exact this.le
              have hinv : (((n + 1 : ℕ) : ℝ)⁻¹) ≤ (n : ℝ)⁻¹ :=
                inv_anti₀ (by exact_mod_cast (by omega : 0 < n)) (by push_cast; linarith)
              exact mul_le_mul hBn hinv (by positivity) (by linarith)
          _ ≤ ∑ n ∈ Finset.Ioc U V, (ε / 2) * ((n : ℝ)⁻¹) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro n hn
                have hmem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
                exact Finset.mem_Ioc.mpr ⟨hmem.1, by omega⟩
              · intro n _ _
                positivity
          _ = (ε / 2) * ∑ n ∈ Finset.Ioc U V, ((n : ℝ)⁻¹) := (Finset.mul_sum _ _ _).symm
          _ ≤ (ε / 2) * L := mul_le_mul_of_nonneg_left (harmonic_Ioc_le_log hU hUV_lt.le) (by linarith)
      linarith
    have htri_top :
        ‖B V / (V : ℂ) - B U / ((U + 1 : ℕ) : ℂ) +
          ∑ n ∈ Finset.Ioc U (V - 1), (B n / (n : ℂ)) * (((n + 1 : ℕ) : ℂ)⁻¹)‖ ≤
        ‖B V / (V : ℂ)‖ + ‖B U / ((U + 1 : ℕ) : ℂ)‖ +
          ‖∑ n ∈ Finset.Ioc U (V - 1), (B n / (n : ℂ)) * (((n + 1 : ℕ) : ℂ)⁻¹)‖ := by
      calc _ ≤ ‖B V / (V : ℂ) - B U / ((U + 1 : ℕ) : ℂ)‖ + _ := norm_add_le _ _
        _ ≤ (‖B V / (V : ℂ)‖ + ‖B U / ((U + 1 : ℕ) : ℂ)‖) + _ :=
            add_le_add_left (norm_sub_le _ _) _
    linarith
  -- Combine both pieces and divide by L
  have hL_ge2 : 2 * Ctot / ε ≤ L := le_trans (le_max_right _ _) hlog_ge
  have hCdiv : Ctot / L ≤ ε / 2 := by
    rw [div_le_iff₀ hlog_pos]
    have h1 : 2 * Ctot ≤ L * ε := by
      have := (div_le_iff₀ hε).mp hL_ge2
      linarith
    linarith
  calc ‖((L : ℂ)⁻¹) * (∑ n ∈ Finset.Ioc U V, b n / (n : ℂ)) +
        ((L : ℂ)⁻¹) * (A * (∑ n ∈ Finset.Ioc U V, ((n : ℂ)⁻¹) - (L : ℂ)))‖
      ≤ ‖((L : ℂ)⁻¹) * (∑ n ∈ Finset.Ioc U V, b n / (n : ℂ))‖ +
        ‖((L : ℂ)⁻¹) * (A * (∑ n ∈ Finset.Ioc U V, ((n : ℂ)⁻¹) - (L : ℂ)))‖ := norm_add_le _ _
    _ = L⁻¹ * ‖∑ n ∈ Finset.Ioc U V, b n / (n : ℂ)‖ +
        L⁻¹ * (‖A‖ * ‖∑ n ∈ Finset.Ioc U V, ((n : ℂ)⁻¹) - (L : ℂ)‖) := by
        rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hlog_pos]
    _ ≤ L⁻¹ * ((2 + (N₀ : ℝ)) * M' + (ε / 2) * L) + L⁻¹ * (‖A‖ * 1) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hsum_b (inv_nonneg.mpr hlog_pos.le)
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hharm_err (norm_nonneg _))
            (inv_nonneg.mpr hlog_pos.le)
    _ = Ctot / L + ε / 2 := by
        dsimp only [Ctot]
        field_simp [hlog_pos.ne']
        ring
    _ ≤ ε := by linarith

/-! ### 5. Target 3 Assembly -/

/-- **Target 3 (Sec. 4.4 Eqs. (4.23)–(4.25), Prop. 3.6 disjoint-class reduction, Sec. 5.2 Eq. (5.11) — Unconditional).** -/
public theorem target3_nested_floors_and_short_interval_reduction :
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
            ∑ n ∈ Finset.Ioc U V, a n / (n : ℂ) - A‖ ≤ ε) :=
  ⟨nested_error_recursion, nested_error_bounded, beatty_word_complexity,
   disjoint_class_to_overlapping, uniform_ordinary_to_log⟩

end BeattyChowlaElliott
