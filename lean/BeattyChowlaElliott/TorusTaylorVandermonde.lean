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
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Target 8: Torus Taylor Expansion, Discrete Leibniz, Basis Independence, and Vandermonde

Proves `target8_torus_taylor_leibniz_and_vandermonde` unconditionally:
1. Uniform logarithmic Taylor expansion error bound `2 (∑ |t_j|) (C_q / X)^{D+1}` (Lemma 7.1);
2. Single-step zero-wraparound cell property for diameter `< 1/4` and `|δ| < 1/2` (Lemma 7.2(1));
3. Exact `r`-fold finite-difference expansion and discrete Leibniz product rule (Eq. 7.19);
4. Linear independence on `[1, 2]` of `{log u, u⁻¹, ..., u⁻ᴰ}` and `{u⁻ʰ, ..., u⁻⁽ʰ⁺ᴰ⁾}` (Lemma 7.3);
5. Closed-box `O(X)` height extraction from bounded `M₁(y)` (Eq. 7.28);
6. General-slope Vandermonde height inversion `max_j |t_j| ≤ C_v K X^{m₀ - 1}` (Eqs. 7.29–7.30).
-/

@[expose] public section

namespace BeattyChowlaElliott

open scoped BigOperators

/-! ### Part 1: Uniform Logarithmic Taylor Expansion -/

private theorem log_one_add_taylor_rem (D : ℕ) (x : ℝ) (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) -
      ∑ a ∈ Finset.Icc 1 D, ((-1 : ℝ) ^ (a + 1) / (a : ℝ)) * x ^ a| ≤
      2 * |x| ^ (D + 1) := by
  let g : ℝ → ℝ := fun t =>
    Real.log (1 + t) - ∑ a ∈ Finset.Icc 1 D, ((-1 : ℝ) ^ (a + 1) / (a : ℝ)) * t ^ a
  let g' : ℝ → ℝ := fun t => (-t) ^ D / (1 + t)
  have hg0 : g 0 = 0 := by
    dsimp [g]
    have hsum0 : ∑ a ∈ Finset.Icc 1 D, ((-1 : ℝ) ^ (a + 1) / (a : ℝ)) * (0 : ℝ) ^ a = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      rw [zero_pow (by omega), mul_zero]
    simp [hsum0]
  have hderiv : ∀ t : ℝ, -1 / 2 ≤ t → t ≤ 1 / 2 → HasDerivAt g (g' t) t := by
    intro t ht1 ht2
    have h1t : (0 : ℝ) < 1 + t := by linarith
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + t)⁻¹) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      simpa using h1.log h1t.ne'
    have hpoly : HasDerivAt
        (fun s : ℝ => ∑ a ∈ Finset.Icc 1 D, ((-1 : ℝ) ^ (a + 1) / (a : ℝ)) * s ^ a)
        (∑ a ∈ Finset.Icc 1 D, (-1 : ℝ) ^ (a + 1) * t ^ (a - 1)) t := by
      have hterm : ∀ a ∈ Finset.Icc 1 D,
          HasDerivAt (fun s : ℝ => ((-1 : ℝ) ^ (a + 1) / (a : ℝ)) * s ^ a)
            ((-1 : ℝ) ^ (a + 1) * t ^ (a - 1)) t := by
        intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
        have hp := (hasDerivAt_pow a t).const_mul ((-1 : ℝ) ^ (a + 1) / (a : ℝ))
        convert hp using 1
        field_simp [ha_ne]
      exact HasDerivAt.fun_sum hterm
    have hgeom : (1 + t) * ∑ a ∈ Finset.Icc 1 D, (-1 : ℝ) ^ (a + 1) * t ^ (a - 1) =
        1 - (-t) ^ D := by
      have hbij : ∑ a ∈ Finset.Icc 1 D, (-1 : ℝ) ^ (a + 1) * t ^ (a - 1) =
          ∑ j ∈ Finset.range D, (-t) ^ j := by
        refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
        · intro a ha
          have ha' := Finset.mem_Icc.mp ha
          exact Finset.mem_range.mpr (by omega)
        · intro a₁ ha₁ a₂ ha₂ h
          have h1 := (Finset.mem_Icc.mp ha₁).1
          have h2 := (Finset.mem_Icc.mp ha₂).1
          omega
        · intro j hj
          refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, ?_⟩
          omega
        · intro a ha
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have hpow : (-1 : ℝ) ^ (a + 1) = (-1 : ℝ) ^ (a - 1) := by
            have : a + 1 = (a - 1) + 2 := by omega
            rw [this, pow_add]
            norm_num
          rw [hpow, ← mul_pow]
          ring_nf
      rw [hbij]
      have hgs := geom_sum_mul_neg (-t) D
      have : (-t) - 1 = -(1 + t) := by ring
      have : 1 - (-t) = 1 + t := by ring
      linarith [geom_sum_mul_neg (-t) D]
    have hval : (1 + t)⁻¹ - ∑ a ∈ Finset.Icc 1 D, (-1 : ℝ) ^ (a + 1) * t ^ (a - 1) = g' t := by
      dsimp [g']
      rw [eq_div_iff h1t.ne']
      calc ((1 + t)⁻¹ - ∑ a ∈ Finset.Icc 1 D, (-1 : ℝ) ^ (a + 1) * t ^ (a - 1)) * (1 + t)
          = (1 + t)⁻¹ * (1 + t) -
              (1 + t) * ∑ a ∈ Finset.Icc 1 D, (-1 : ℝ) ^ (a + 1) * t ^ (a - 1) := by ring
        _ = 1 - (1 - (-t) ^ D) := by rw [inv_mul_cancel₀ h1t.ne', hgeom]
        _ = (-t) ^ D := by ring
    simpa [g, hval] using hlog.fun_sub hpoly
  have hg'_bound : ∀ t : ℝ, |t| ≤ |x| → |g' t| ≤ 2 * |x| ^ D := by
    intro t ht
    have ht_half : |t| ≤ 1 / 2 := ht.trans hx
    have h1t : (1 : ℝ) / 2 ≤ 1 + t := by linarith [(abs_le.mp ht_half).1]
    have h1t_pos : (0 : ℝ) < 1 + t := by linarith
    dsimp [g']
    rw [abs_div, abs_pow, abs_neg, abs_of_pos h1t_pos]
    have hnum : |t| ^ D ≤ |x| ^ D := pow_le_pow_left₀ (abs_nonneg t) ht D
    calc |t| ^ D / (1 + t) ≤ |x| ^ D / (1 / 2) :=
          div_le_div₀ (by positivity) hnum (by norm_num) h1t
      _ = 2 * |x| ^ D := by ring
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hcont : ContinuousOn g (Set.Icc x 0) := fun t ht =>
      (hderiv t (by linarith [(abs_le.mp hx).1, ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo x 0, HasDerivAt g (g' t) t := fun t ht =>
      hderiv t (by linarith [(abs_le.mp hx).1, ht.1]) (by linarith [ht.2])
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hx_neg hcont hdiff
    have hgx : g x = -g' c * (0 - x) := by
      rw [hg0, zero_sub] at hslope
      have hne : (0 : ℝ) - x ≠ 0 := by linarith
      have := (eq_div_iff hne).mp hslope
      linarith
    have hc_abs : |c| ≤ |x| := by
      rw [abs_of_neg hc.2, abs_of_neg hx_neg]
      linarith [hc.1]
    calc |g x| = |g' c| * |0 - x| := by rw [hgx, abs_mul, abs_neg]
      _ = |g' c| * |x| := by rw [zero_sub, abs_neg]
      _ ≤ (2 * |x| ^ D) * |x| := mul_le_mul_of_nonneg_right (hg'_bound c hc_abs) (abs_nonneg x)
      _ = 2 * |x| ^ (D + 1) := by ring
  · change |g 0| ≤ 2 * |(0 : ℝ)| ^ (D + 1)
    rw [hg0]
    simp
  · have hcont : ContinuousOn g (Set.Icc 0 x) := fun t ht =>
      (hderiv t (by linarith [ht.1]) (by linarith [(abs_le.mp hx).2, ht.2])).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo 0 x, HasDerivAt g (g' t) t := fun t ht =>
      hderiv t (by linarith [ht.1]) (by linarith [(abs_le.mp hx).2, ht.2])
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hx_pos hcont hdiff
    have hgx : g x = g' c * (x - 0) := by
      rw [hg0, sub_zero] at hslope
      have hne : x - 0 ≠ 0 := by linarith
      have := (eq_div_iff hne).mp hslope
      linarith
    have hc_abs : |c| ≤ |x| := by
      rw [abs_of_pos hc.1, abs_of_pos hx_pos]
      linarith [hc.2]
    calc |g x| = |g' c| * |x| := by rw [hgx, sub_zero, abs_mul]
      _ ≤ (2 * |x| ^ D) * |x| := mul_le_mul_of_nonneg_right (hg'_bound c hc_abs) (abs_nonneg x)
      _ = 2 * |x| ^ (D + 1) := by ring

private theorem torus_log_taylor (k D : ℕ) (α t q : Fin k → ℝ) (X u C_q : ℝ)
    (hCq : 0 ≤ C_q) (hu1 : 1 ≤ u) (_hu2 : u ≤ 2) (hX : 0 < X)
    (hα : ∀ j, 0 < α j) (hq : ∀ j, |q j| ≤ C_q) (hCqX : C_q / X ≤ 1 / 2) :
    |∑ j : Fin k, t j * Real.log (α j * X * u * (1 + q j / (X * u))) -
      (∑ j : Fin k, t j * Real.log (α j * X)) -
      (∑ j : Fin k, t j) * Real.log u -
      ∑ a ∈ Finset.Icc 1 D,
        ((-1 : ℝ) ^ (a + 1) / ((a : ℝ) * X ^ a * u ^ a)) * ∑ j : Fin k, t j * (q j) ^ a| ≤
      (∑ j : Fin k, |t j|) * 2 * (C_q / X) ^ (D + 1) := by
  have hu_pos : 0 < u := by linarith
  have hXu_pos : 0 < X * u := mul_pos hX hu_pos
  have hx_bound : ∀ j : Fin k, |q j / (X * u)| ≤ C_q / X := fun j => by
    rw [abs_div, abs_of_pos hXu_pos]
    calc |q j| / (X * u) ≤ C_q / (X * 1) :=
          div_le_div₀ hCq (hq j) (by linarith) (by nlinarith)
      _ = C_q / X := by ring
  have hsplit :
      ∑ j : Fin k, t j * Real.log (α j * X * u * (1 + q j / (X * u))) -
      (∑ j : Fin k, t j * Real.log (α j * X)) -
      (∑ j : Fin k, t j) * Real.log u -
      ∑ a ∈ Finset.Icc 1 D,
        ((-1 : ℝ) ^ (a + 1) / ((a : ℝ) * X ^ a * u ^ a)) * ∑ j : Fin k, t j * (q j) ^ a =
      ∑ j : Fin k, t j * (Real.log (1 + q j / (X * u)) -
        ∑ a ∈ Finset.Icc 1 D, ((-1 : ℝ) ^ (a + 1) / (a : ℝ)) * (q j / (X * u)) ^ a) := by
    have hlog_expand : ∀ j : Fin k,
        Real.log (α j * X * u * (1 + q j / (X * u))) =
        Real.log (α j * X) + Real.log u + Real.log (1 + q j / (X * u)) := by
      intro j
      have h1 : 0 < α j * X := mul_pos (hα j) hX
      have h2 : 0 < α j * X * u := mul_pos h1 hu_pos
      have h3 : 0 < 1 + q j / (X * u) := by
        have := (abs_le.mp ((hx_bound j).trans hCqX)).1
        linarith
      rw [Real.log_mul h2.ne' h3.ne', Real.log_mul h1.ne' hu_pos.ne']
    have hswap :
        ∑ a ∈ Finset.Icc 1 D,
          ((-1 : ℝ) ^ (a + 1) / ((a : ℝ) * X ^ a * u ^ a)) * ∑ j : Fin k, t j * (q j) ^ a =
        ∑ j : Fin k, t j *
          ∑ a ∈ Finset.Icc 1 D, ((-1 : ℝ) ^ (a + 1) / (a : ℝ)) * (q j / (X * u)) ^ a := by
      trans ∑ a ∈ Finset.Icc 1 D, ∑ j : Fin k,
          ((-1 : ℝ) ^ (a + 1) / ((a : ℝ) * X ^ a * u ^ a)) * (t j * (q j) ^ a)
      · exact Finset.sum_congr rfl (fun a _ => Finset.mul_sum _ _ _)
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [div_pow, mul_pow]
        ring
    rw [hswap, Finset.sum_mul]
    simp_rw [hlog_expand, mul_add, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  calc |∑ j : Fin k, t j * (Real.log (1 + q j / (X * u)) -
          ∑ a ∈ Finset.Icc 1 D, ((-1 : ℝ) ^ (a + 1) / (a : ℝ)) * (q j / (X * u)) ^ a)|
      ≤ ∑ j : Fin k, |t j * (Real.log (1 + q j / (X * u)) -
          ∑ a ∈ Finset.Icc 1 D, ((-1 : ℝ) ^ (a + 1) / (a : ℝ)) * (q j / (X * u)) ^ a)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, |t j| * (2 * (C_q / X) ^ (D + 1)) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hrem := log_one_add_taylor_rem D (q j / (X * u)) ((hx_bound j).trans hCqX)
        have hpow : |q j / (X * u)| ^ (D + 1) ≤ (C_q / X) ^ (D + 1) :=
          pow_le_pow_left₀ (abs_nonneg _) (hx_bound j) (D + 1)
        linarith
    _ = (∑ j : Fin k, |t j|) * 2 * (C_q / X) ^ (D + 1) := by
        rw [← Finset.sum_mul]; ring

/-! ### Part 2: Zero-Wraparound Cell Property -/

private theorem zero_wraparound_cell (b : ℕ) (C : Set (Fin b → ℝ)) (y y' δ : Fin b → ℝ)
    (hdiam : ∀ u ∈ C, ∀ v ∈ C, ∀ ν, |u ν - v ν| < 1 / 4)
    (hy : y ∈ C) (hy' : y' ∈ C) (hδ : ∀ ν, |δ ν| < 1 / 2)
    (hmod : ∀ ν, ∃ m : ℤ, y' ν - y ν - δ ν = (m : ℝ)) :
    y' = y + δ := by
  funext ν
  obtain ⟨m, hm⟩ := hmod ν
  have h1 : |y' ν - y ν| < 1 / 4 := hdiam y' hy' y hy ν
  have h2 : |δ ν| < 1 / 2 := hδ ν
  have hm_abs : |(m : ℝ)| < 1 := by
    rw [← hm]
    calc |y' ν - y ν - δ ν| ≤ |y' ν - y ν| + |δ ν| := abs_sub _ _
      _ < 1 / 4 + 1 / 2 := add_lt_add h1 h2
      _ < 1 := by norm_num
  have hm0 : m = 0 := by
    have hlt := abs_lt.mp hm_abs
    have hgt : (-1 : ℤ) < m := by exact_mod_cast hlt.1
    have hle : m < (1 : ℤ) := by exact_mod_cast hlt.2
    omega
  rw [hm0] at hm
  simp only [Int.cast_zero] at hm
  simp only [Pi.add_apply]
  linarith

/-! ### Part 3: Finite-Difference Expansion and Discrete Leibniz Rule -/

private theorem finsetDiff_insert {r : ℕ} {S : Finset (Fin r)} {x : Fin r} (hx : x ∉ S)
    (l : Fin r → ℤ) (F : ℤ → ℝ) (m : ℤ) :
    finsetDiff (insert x S) l F m =
      finsetDiff S l (fun n => F (n + l x) - F n) m := by
  unfold finsetDiff
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image (by
      intro T₁ hT₁ T₂ hT₂ hEq
      have hx1 : x ∉ T₁ := fun h => hx (Finset.mem_powerset.mp hT₁ h)
      have hx2 : x ∉ T₂ := fun h => hx (Finset.mem_powerset.mp hT₂ h)
      have := congrArg (fun U => U.erase x) hEq
      simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T hT
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
    have hxT : x ∉ T := fun h => hx (hTsub h)
    have hcard_le : T.card ≤ S.card := Finset.card_le_card hTsub
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hxT,
      Finset.sum_insert hxT]
    have hsub1 : S.card + 1 - T.card = (S.card - T.card) + 1 := by omega
    have hsub2 : S.card + 1 - (T.card + 1) = S.card - T.card := by omega
    rw [hsub1, hsub2, pow_succ]
    have harg : m + (l x + ∑ i ∈ T, l i) = m + ∑ i ∈ T, l i + l x := by ring
    rw [harg]
    ring
  · rw [Finset.disjoint_left]
    intro T hT hTim
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hTim
    exact hx (Finset.mem_powerset.mp hT (Finset.mem_insert_self x U))

private theorem finsetDiff_add {r : ℕ} (S : Finset (Fin r)) (l : Fin r → ℤ)
    (F G : ℤ → ℝ) (m : ℤ) :
    finsetDiff S l (fun n => F n + G n) m = finsetDiff S l F m + finsetDiff S l G m := by
  unfold finsetDiff
  simp_rw [mul_add, Finset.sum_add_distrib]

private theorem iteratedDiff_eq_finsetDiff :
    ∀ (r : ℕ) (l : Fin r → ℤ) (F : ℤ → ℝ) (m : ℤ),
      iteratedDiff r l F m = finsetDiff Finset.univ l F m
  | 0, l, F, m => by
      simp [iteratedDiff, finsetDiff]
  | r + 1, l, F, m => by
      simp only [iteratedDiff]
      rw [iteratedDiff_eq_finsetDiff r (fun i => l i.castSucc) (fun n => F (n + l (Fin.last r)) - F n) m]
      let S₀ : Finset (Fin (r + 1)) := Finset.univ.map Fin.castSuccEmb
      have hnot : Fin.last r ∉ S₀ := by
        simp [S₀]
      have huniv : (Finset.univ : Finset (Fin (r + 1))) = insert (Fin.last r) S₀ := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
          S₀, true_iff]
        exact Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, trivial, rfl⟩) i
      rw [huniv, finsetDiff_insert hnot]
      unfold finsetDiff
      refine Finset.sum_bij (fun T _ => T.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
      · intro T _
        rw [Finset.mem_powerset]
        intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
      · intro T₁ _ T₂ _ hEq
        ext j
        have := Finset.ext_iff.mp hEq (Fin.castSuccEmb j)
        simpa using this
      · intro U hU
        have hUsub : U ⊆ S₀ := Finset.mem_powerset.mp hU
        refine ⟨Finset.univ.filter (fun j : Fin r => j.castSucc ∈ U), Finset.mem_powerset.mpr (fun _ _ => Finset.mem_univ _), ?_⟩
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hxU
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (hUsub hxU)
          exact ⟨j, hxU, rfl⟩
      · intro T _
        simp only [S₀, Finset.card_map, Finset.sum_map, Fin.castSuccEmb_apply]

private theorem discrete_leibniz {r : ℕ} (S : Finset (Fin r)) (l : Fin r → ℤ)
    (F G : ℤ → ℝ) (m : ℤ) :
    finsetDiff S l (fun n => F n * G n) m =
      ∑ J ∈ S.powerset, finsetDiff J l F m * finsetDiff (S \ J) l G (m + ∑ i ∈ J, l i) := by
  induction S using Finset.induction_on generalizing F G m with
  | empty =>
      simp [finsetDiff]
  | @insert x S hx ih =>
      rw [finsetDiff_insert hx]
      have hstep : (fun n => F (n + l x) * G (n + l x) - F n * G n) =
          (fun n => (F (n + l x) - F n) * G (n + l x) + F n * (G (n + l x) - G n)) := by
        funext n; ring
      rw [hstep, finsetDiff_add]
      rw [ih (fun n => F (n + l x) - F n) (fun n => G (n + l x)) m]
      rw [ih F (fun n => G (n + l x) - G n) m]
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (by
          intro J₁ hJ₁ J₂ hJ₂ hEq
          have hx1 : x ∉ J₁ := fun h => hx (Finset.mem_powerset.mp hJ₁ h)
          have hx2 : x ∉ J₂ := fun h => hx (Finset.mem_powerset.mp hJ₂ h)
          have := congrArg (fun U => U.erase x) hEq
          simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this)]
        rw [add_comm]
        congr 1
        · apply Finset.sum_congr rfl
          intro J hJ
          have hxJ : x ∉ J := fun h => hx (Finset.mem_powerset.mp hJ h)
          have hxSJ : x ∉ S \ J := fun h => hx (Finset.mem_sdiff.mp h).1
          have hsdiff : insert x S \ J = insert x (S \ J) := by
            ext y
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hyS, hyJ⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hyS, hyJ⟩
            · rintro (rfl | ⟨hyS, hyJ⟩)
              · exact ⟨Or.inl rfl, hxJ⟩
              · exact ⟨Or.inr hyS, hyJ⟩
          rw [hsdiff, finsetDiff_insert hxSJ]
        · apply Finset.sum_congr rfl
          intro J hJ
          have hxJ : x ∉ J := fun h => hx (Finset.mem_powerset.mp hJ h)
          have hsdiff : insert x S \ insert x J = S \ J := by
            ext y
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hyS, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · exact ⟨hyS, fun hyJ => hnot (Or.inr hyJ)⟩
            · rintro ⟨hyS, hyJ⟩
              refine ⟨Or.inr hyS, ?_⟩
              rintro (rfl | h)
              · exact hx hyS
              · exact hyJ h
          rw [hsdiff, finsetDiff_insert hxJ, Finset.sum_insert hxJ]
          congr 1
          unfold finsetDiff
          apply Finset.sum_congr rfl
          intro T _
          have harg : m + ∑ i ∈ J, l i + ∑ i ∈ T, l i + l x =
              m + (l x + ∑ i ∈ J, l i) + ∑ i ∈ T, l i := by ring
          dsimp only
          rw [harg]
      · rw [Finset.disjoint_left]
        intro J hJ hJim
        obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hJim
        exact hx (Finset.mem_powerset.mp hJ (Finset.mem_insert_self x U))

/-! ### Part 4: Linear Independence on `[1, 2]` (Lemma 7.3) -/

private theorem zpow_basis_linindep_Ioo (h D : ℕ) (c : Fin (D + 1) → ℝ)
    (hzero : ∀ u ∈ Set.Ioo (1 : ℝ) 2,
      ∑ a : Fin (D + 1), c a * u ^ (-((h + a.val : ℕ) : ℤ)) = 0) :
    ∀ a, c a = 0 := by
  let P : Polynomial ℝ :=
    ∑ a : Fin (D + 1), Polynomial.C (c a) * Polynomial.X ^ (D - a.val)
  have hroots : ∀ u ∈ Set.Ioo (1 : ℝ) 2, Polynomial.IsRoot P u := by
    intro u hu
    have hu_pos : (0 : ℝ) < u := by linarith [hu.1]
    rw [Polynomial.IsRoot.def]
    dsimp [P]
    rw [Polynomial.eval_finsetSum]
    have hmul : ∑ a : Fin (D + 1),
        Polynomial.eval u (Polynomial.C (c a) * Polynomial.X ^ (D - a.val)) =
        u ^ (h + D) * ∑ a : Fin (D + 1), c a * u ^ (-((h + a.val : ℕ) : ℤ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hexp : ((h + D : ℕ) : ℤ) + (-((h + a.val : ℕ) : ℤ)) = ((D - a.val : ℕ) : ℤ) := by
        have ha : a.val ≤ D := Nat.lt_succ_iff.mp a.isLt
        omega
      calc c a * u ^ (D - a.val)
          = c a * u ^ ((D - a.val : ℕ) : ℤ) := by rw [zpow_natCast]
        _ = c a * (u ^ ((h + D : ℕ) : ℤ) * u ^ (-((h + a.val : ℕ) : ℤ))) := by
            rw [← zpow_add₀ hu_pos.ne', hexp]
        _ = u ^ (h + D) * (c a * u ^ (-((h + a.val : ℕ) : ℤ))) := by
            rw [zpow_natCast]; ring
    rw [hmul, hzero u hu, mul_zero]
  have hP0 : P = 0 := by
    by_contra hne
    have hsub : Set.Ioo (1 : ℝ) 2 ⊆ (P.roots.toFinset : Set ℝ) := by
      intro u hu
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hroots u hu
    exact Set.Ioo_infinite (by norm_num : (1 : ℝ) < 2) ((P.roots.toFinset.finite_toSet).subset hsub)
  intro a
  have hcoeff := congrArg (fun Q : Polynomial ℝ => Q.coeff (D - a.val)) hP0
  simp only [Polynomial.coeff_zero, P, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single a] at hcoeff
  · simpa using hcoeff
  · intro b _ hba
    have ha : a.val ≤ D := Nat.lt_succ_iff.mp a.isLt
    have hb : b.val ≤ D := Nat.lt_succ_iff.mp b.isLt
    have hne : D - a.val ≠ D - b.val := by
      intro heq
      apply hba
      ext
      omega
    simp [hne]
  · intro ha_not; exact absurd (Finset.mem_univ a) ha_not

private theorem zpow_basis_linindep (h D : ℕ) (c : Fin (D + 1) → ℝ)
    (hzero : ∀ u ∈ Set.Icc (1 : ℝ) 2,
      ∑ a : Fin (D + 1), c a * u ^ (-((h + a.val : ℕ) : ℤ)) = 0) :
    ∀ a, c a = 0 :=
  zpow_basis_linindep_Ioo h D c (fun u hu => hzero u ⟨hu.1.le, hu.2.le⟩)

private theorem archBasis_linindep (D : ℕ) (c : Fin (D + 1) → ℝ)
    (hzero : ∀ u ∈ Set.Icc (1 : ℝ) 2, ∑ a : Fin (D + 1), c a * archBasis a.val u = 0) :
    ∀ a, c a = 0 := by
  let f : ℝ → ℝ := fun u => ∑ a : Fin (D + 1), c a * archBasis a.val u
  let d : Fin (D + 1) → ℝ := fun a => if a.val = 0 then c a else (-1 : ℝ) ^ a.val * c a
  have hd_zero : ∀ u ∈ Set.Ioo (1 : ℝ) 2,
      ∑ a : Fin (D + 1), d a * u ^ (-((1 + a.val : ℕ) : ℤ)) = 0 := by
    intro u hu
    have hu_pos : (0 : ℝ) < u := by linarith [hu.1]
    have hf0 : HasDerivAt f 0 u := by
      have hev : f =ᶠ[nhds u] (fun _ => (0 : ℝ)) := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
        exact hzero v ⟨hv.1.le, hv.2.le⟩
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
    have hfd : HasDerivAt f (∑ a : Fin (D + 1), d a * u ^ (-((1 + a.val : ℕ) : ℤ))) u := by
      have hterm : ∀ a ∈ (Finset.univ : Finset (Fin (D + 1))),
          HasDerivAt (fun v : ℝ => c a * archBasis a.val v)
            (d a * u ^ (-((1 + a.val : ℕ) : ℤ))) u := by
        intro a _
        by_cases ha0 : a.val = 0
        · have heq : (fun v : ℝ => c a * archBasis a.val v) = fun v => c a * Real.log v := by
            funext v; simp [archBasis, ha0]
          rw [heq]
          have hd' := (Real.hasDerivAt_log hu_pos.ne').const_mul (c a)
          convert hd' using 1
          simp [d, ha0]
        · have heq : (fun v : ℝ => c a * archBasis a.val v) =
              fun v => (c a * ((-1 : ℝ) ^ (a.val + 1) / (a.val : ℝ))) * v ^ (-(a.val : ℤ)) := by
            funext v; simp [archBasis, ha0, mul_assoc]
          rw [heq]
          have hd' := (hasDerivAt_zpow (-(a.val : ℤ)) u (Or.inl hu_pos.ne')).const_mul
            (c a * ((-1 : ℝ) ^ (a.val + 1) / (a.val : ℝ)))
          convert hd' using 1
          have ha_ne : (a.val : ℝ) ≠ 0 := by exact_mod_cast ha0
          have hexp : -(a.val : ℤ) - 1 = -((1 + a.val : ℕ) : ℤ) := by omega
          rw [hexp]
          simp only [d, ha0, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
          field_simp [ha_ne]
          rw [pow_succ]
          ring
      exact HasDerivAt.fun_sum hterm
    exact hfd.unique hf0
  have hd_all := zpow_basis_linindep_Ioo 1 D d hd_zero
  intro a
  have hda := hd_all a
  dsimp [d] at hda
  by_cases ha0 : a.val = 0
  · simpa [ha0] using hda
  · simp only [ha0, ↓reduceIte, mul_eq_zero] at hda
    rcases hda with hpow | hc
    · exact absurd hpow (pow_ne_zero _ (by norm_num))
    · exact hc

/-! ### Part 5: Closed-Box `O(X)` Height Extraction -/

private theorem box_height_extraction (k : ℕ) (α β_tilde lo hi t : Fin k → ℝ) (D₀ : ℕ)
    (X K : ℝ) (hα : ∀ j, 0 < α j) (hbox : ∀ j, lo j < hi j) (hD₀ : 1 ≤ D₀)
    (hX : 0 < X) (_hK : 0 ≤ K)
    (hmom : ∀ y : Fin k → ℝ, (∀ j, lo j ≤ y j ∧ y j ≤ hi j) →
      |X⁻¹ * ∑ j : Fin k, t j * (β_tilde j - ((D₀ : ℝ) / α j) * y j)| ≤ K) :
    ∀ j : Fin k, |t j| ≤ (2 * K * α j / ((D₀ : ℝ) * (hi j - lo j))) * X := by
  intro j
  let y₀ : Fin k → ℝ := lo
  let y₁ : Fin k → ℝ := Function.update lo j (hi j)
  have hy₀ : ∀ i, lo i ≤ y₀ i ∧ y₀ i ≤ hi i := fun i => ⟨le_rfl, (hbox i).le⟩
  have hy₁ : ∀ i, lo i ≤ y₁ i ∧ y₁ i ≤ hi i := fun i => by
    by_cases hij : i = j
    · subst hij; simp [y₁, (hbox i).le]
    · simp [y₁, hij, (hbox i).le]
  have h0 := hmom y₀ hy₀
  have h1 := hmom y₁ hy₁
  have hdiff :
      X⁻¹ * ∑ i : Fin k, t i * (β_tilde i - ((D₀ : ℝ) / α i) * y₀ i) -
      X⁻¹ * ∑ i : Fin k, t i * (β_tilde i - ((D₀ : ℝ) / α i) * y₁ i) =
      X⁻¹ * (t j * ((D₀ : ℝ) / α j) * (hi j - lo j)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp only [y₀, y₁, Function.update_self]; ring
    · intro i _ hij
      simp only [y₀, y₁, Function.update_of_ne hij]; ring
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have habs_le : |X⁻¹ * (t j * ((D₀ : ℝ) / α j) * (hi j - lo j))| ≤ 2 * K := by
    rw [← hdiff]
    calc |X⁻¹ * ∑ i, t i * (β_tilde i - ((D₀ : ℝ) / α i) * y₀ i) -
            X⁻¹ * ∑ i, t i * (β_tilde i - ((D₀ : ℝ) / α i) * y₁ i)|
        ≤ |X⁻¹ * ∑ i, t i * (β_tilde i - ((D₀ : ℝ) / α i) * y₀ i)| +
          |X⁻¹ * ∑ i, t i * (β_tilde i - ((D₀ : ℝ) / α i) * y₁ i)| := abs_sub _ _
      _ ≤ K + K := add_le_add h0 h1
      _ = 2 * K := by ring
  have hD₀_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (show 0 < D₀ by omega)
  have hgap_pos : 0 < hi j - lo j := sub_pos.mpr (hbox j)
  have hcoeff_pos : 0 < X⁻¹ * (((D₀ : ℝ) / α j) * (hi j - lo j)) :=
    mul_pos (inv_pos.mpr hX) (mul_pos (div_pos hD₀_pos (hα j)) hgap_pos)
  have hrew : |X⁻¹ * (t j * ((D₀ : ℝ) / α j) * (hi j - lo j))| =
      |t j| * (X⁻¹ * (((D₀ : ℝ) / α j) * (hi j - lo j))) := by
    have hmul : X⁻¹ * (t j * ((D₀ : ℝ) / α j) * (hi j - lo j)) =
        t j * (X⁻¹ * (((D₀ : ℝ) / α j) * (hi j - lo j))) := by ring
    rw [hmul, abs_mul, abs_of_pos hcoeff_pos]
  rw [hrew] at habs_le
  have hdiv := (le_div_iff₀ hcoeff_pos).mpr habs_le
  have hrhs : 2 * K / (X⁻¹ * (((D₀ : ℝ) / α j) * (hi j - lo j))) =
      (2 * K * α j / ((D₀ : ℝ) * (hi j - lo j))) * X := by
    field_simp [hX.ne', (hα j).ne', hD₀_pos.ne', hgap_pos.ne']
  linarith

/-! ### Part 6: General-Slope Vandermonde Height Inversion -/

private theorem vandermonde_height_inversion (m₀ : ℕ) (q_pts : Fin m₀ → ℝ)
    (hm₀ : 1 ≤ m₀) (hq_pts : Function.Injective q_pts) :
    ∃ C_v : ℝ, 0 ≤ C_v ∧
      ∀ (X K : ℝ) (t : Fin m₀ → ℝ), 1 ≤ X → 0 ≤ K →
        (∀ a : Fin m₀, |∑ j : Fin m₀, t j * (q_pts j) ^ (a : ℕ)| ≤ K * X ^ (a : ℕ)) →
        ∀ j : Fin m₀, |t j| ≤ C_v * K * X ^ (m₀ - 1) := by
  let V : Matrix (Fin m₀) (Fin m₀) ℝ := Matrix.transpose (Matrix.vandermonde q_pts)
  have hdet_ne : V.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hlt : i < j := (Finset.mem_Ioi.mp hj)
    exact sub_ne_zero.mpr (fun h => hlt.ne (hq_pts h.symm))
  have hinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hdet_ne)
  let C_v : ℝ := ∑ j : Fin m₀, ∑ a : Fin m₀, |V⁻¹ j a|
  refine ⟨C_v, Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)), ?_⟩
  intro X K t hX hK hmom j
  have ht_eq : t j = ∑ a : Fin m₀, V⁻¹ j a * (∑ l : Fin m₀, t l * (q_pts l) ^ (a : ℕ)) := by
    have hv := congrFun (congrArg (fun M => Matrix.mulVec M t) hinv) j
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hv
    rw [← hv]
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    simp only [V, Matrix.transpose_apply, Matrix.vandermonde_apply, mul_comm]
  have hrow_le : ∑ a : Fin m₀, |V⁻¹ j a| ≤ C_v :=
    Finset.single_le_sum (f := fun i => ∑ a : Fin m₀, |V⁻¹ i a|)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ j)
  have hX_pow_nn : 0 ≤ K * X ^ (m₀ - 1) := mul_nonneg hK (pow_nonneg (by linarith) _)
  calc |t j|
      = |∑ a : Fin m₀, V⁻¹ j a * (∑ l : Fin m₀, t l * (q_pts l) ^ (a : ℕ))| := by rw [ht_eq]
    _ ≤ ∑ a : Fin m₀, |V⁻¹ j a * (∑ l : Fin m₀, t l * (q_pts l) ^ (a : ℕ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin m₀, |V⁻¹ j a| * (K * X ^ (m₀ - 1)) := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have ha_le : (a : ℕ) ≤ m₀ - 1 := by have := a.isLt; omega
        have hpow : X ^ (a : ℕ) ≤ X ^ (m₀ - 1) := pow_le_pow_right₀ hX ha_le
        calc |∑ l : Fin m₀, t l * (q_pts l) ^ (a : ℕ)| ≤ K * X ^ (a : ℕ) := hmom a
          _ ≤ K * X ^ (m₀ - 1) := mul_le_mul_of_nonneg_left hpow hK
    _ = (∑ a : Fin m₀, |V⁻¹ j a|) * (K * X ^ (m₀ - 1)) := by rw [← Finset.sum_mul]
    _ ≤ C_v * (K * X ^ (m₀ - 1)) := mul_le_mul_of_nonneg_right hrow_le hX_pow_nn
    _ = C_v * K * X ^ (m₀ - 1) := by ring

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
          ∀ j : Fin m₀, |t j| ≤ C_v * K * X ^ (m₀ - 1)) :=
  ⟨torus_log_taylor, zero_wraparound_cell, iteratedDiff_eq_finsetDiff,
    fun _ => discrete_leibniz, archBasis_linindep, zpow_basis_linindep,
    box_height_extraction, vandermonde_height_inversion⟩

end BeattyChowlaElliott
