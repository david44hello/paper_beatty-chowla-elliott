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
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Target 9: Second-Derivative Cotangent Bound, van der Corput, and `O(X)` Sharpness

Proves `target9_second_derivative_cotangent_and_sharpness_witness` unconditionally:
1. Exact cotangent reciprocal identity `(e^{id} - 1)⁻¹ = -1/2 - (i/2) cot(d/2)` (Lemma 7.4);
2. Monotone-cotangent Abel-summation exponential sum bound `4 / sin(δ/2)` (Lemma 7.4);
3. Exact one-step van der Corput differencing inequality (Eq. 7.27);
4. Unconditional Theorem 1.4(1) `∃ c > 0` sharpness witness at every order `k ≥ 2`.
-/

@[expose] public section

namespace BeattyChowlaElliott

open scoped BigOperators

/-! ### Part 1: Exact Cotangent Reciprocal Identity -/

private theorem exp_sub_one_inv_eq_cot (d : ℝ) (hsin : Real.sin (d / 2) ≠ 0) :
    (Complex.exp (Complex.I * (d : ℂ)) - 1)⁻¹ =
      -(1 / 2 : ℂ) - Complex.I * (1 / 2 : ℂ) * ((Real.cos (d / 2) / Real.sin (d / 2) : ℝ) : ℂ) := by
  apply inv_eq_of_mul_eq_one_right
  have hexp : Complex.exp (Complex.I * (d : ℂ)) =
      (Real.cos d : ℂ) + (Real.sin d : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hd : d = 2 * (d / 2) := by ring
  have hcos : Real.cos d = 1 - 2 * Real.sin (d / 2) ^ 2 := by
    conv_lhs => rw [hd]
    rw [Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (d / 2)]
  have hsin2 : Real.sin d = 2 * Real.sin (d / 2) * Real.cos (d / 2) := by
    conv_lhs => rw [hd]
    rw [Real.sin_two_mul]
  rw [hexp, hcos, hsin2]
  set s : ℝ := Real.sin (d / 2)
  set c : ℝ := Real.cos (d / 2)
  have hpyth : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (d / 2)
  have hs_ne : s ≠ 0 := hsin
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
      Complex.I_re, Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.one_im,
      Complex.ofReal_im, Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.neg_re, Complex.neg_im]
    field_simp [hs_ne]
    linear_combination 2 * s * hpyth
  · simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
      Complex.I_re, Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.one_im,
      Complex.ofReal_im, Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.neg_re, Complex.neg_im]
    field_simp [hs_ne]
    ring

/-! ### Part 2: Monotone-Cotangent Abel-Summation Bound -/

private theorem sin_ge_sin_delta {u δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi / 2)
    (hu1 : δ / 2 ≤ u) (hu2 : u ≤ Real.pi - δ / 2) :
    Real.sin (δ / 2) ≤ Real.sin u := by
  by_cases hmid : u ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hmid hu1
  · push Not at hmid
    have hsym : Real.sin u = Real.sin (Real.pi - u) := (Real.sin_pi_sub u).symm
    rw [hsym]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

private theorem cot_antitone_on_Ioo {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hypi : y < Real.pi) :
    Real.cos y / Real.sin y ≤ Real.cos x / Real.sin x := by
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (lt_of_le_of_lt hxy hypi)
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hx0 hxy) hypi
  rw [← sub_nonneg]
  have hdiff : Real.cos x / Real.sin x - Real.cos y / Real.sin y =
      Real.sin (y - x) / (Real.sin x * Real.sin y) := by
    rw [Real.sin_sub]
    field_simp [hsx.ne', hsy.ne']
  rw [hdiff]
  exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    (mul_pos hsx hsy).le

private theorem abel_sum_Icc (w E : ℤ → ℂ) (a b : ℤ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, w n * (E (n + 1) - E n) =
      w b * E (b + 1) - w a * E a +
        ∑ n ∈ Finset.Ico a b, (w n - w (n + 1)) * E (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + (m : ℤ) := ⟨(b - a).toNat, by omega⟩
  induction m with
  | zero =>
      simp
      ring
  | succ m ih =>
      have hle : a ≤ a + (m : ℤ) := by omega
      have hsucc : a + ((m + 1 : ℕ) : ℤ) = (a + (m : ℤ)) + 1 := by omega
      rw [hsucc]
      have hIcc : Finset.Icc a (a + (m : ℤ) + 1) =
          insert (a + (m : ℤ) + 1) (Finset.Icc a (a + (m : ℤ))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_Icc : a + (m : ℤ) + 1 ∉ Finset.Icc a (a + (m : ℤ)) := by
        simp only [Finset.mem_Icc]; omega
      have hIco : Finset.Ico a (a + (m : ℤ) + 1) =
          insert (a + (m : ℤ)) (Finset.Ico a (a + (m : ℤ))) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot_Ico : a + (m : ℤ) ∉ Finset.Ico a (a + (m : ℤ)) := by
        simp only [Finset.mem_Ico]; omega
      rw [hIcc, Finset.sum_insert hnot_Icc, hIco, Finset.sum_insert hnot_Ico, ih hle]
      ring

private theorem sum_abs_diff_monotone (g : ℤ → ℝ) (a b : ℤ) (hab : a ≤ b)
    (hmono : MonotoneOn g (Set.Icc a b) ∨ AntitoneOn g (Set.Icc a b)) :
    ∑ n ∈ Finset.Ico a b, |g n - g (n + 1)| = |g a - g b| := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + (m : ℤ) := ⟨(b - a).toNat, by omega⟩
  rcases hmono with hm | ha
  · have hstep : ∑ n ∈ Finset.Ico a (a + (m : ℤ)), |g n - g (n + 1)| =
        ∑ n ∈ Finset.Ico a (a + (m : ℤ)), (g (n + 1) - g n) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_Ico.mp hn
      have hle : g n ≤ g (n + 1) := hm ⟨hn'.1, by omega⟩ ⟨by omega, by omega⟩ (by omega)
      rw [abs_of_nonpos (by linarith)]
      ring
    have htele : ∑ n ∈ Finset.Ico a (a + (m : ℤ)), (g (n + 1) - g n) = g (a + (m : ℤ)) - g a := by
      clear hm hstep
      induction m with
      | zero => simp
      | succ m ih =>
          have hIco : Finset.Ico a (a + ((m + 1 : ℕ) : ℤ)) =
              insert (a + (m : ℤ)) (Finset.Ico a (a + (m : ℤ))) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot : a + (m : ℤ) ∉ Finset.Ico a (a + (m : ℤ)) := by simp [Finset.mem_Ico]
          rw [hIco, Finset.sum_insert hnot, ih (by omega)]
          have : a + ((m + 1 : ℕ) : ℤ) = a + (m : ℤ) + 1 := by omega
          rw [this]; ring
    rw [hstep, htele]
    have hle : g a ≤ g (a + (m : ℤ)) := hm ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩ (by omega)
    rw [abs_of_nonpos (by linarith)]; ring
  · have hstep : ∑ n ∈ Finset.Ico a (a + (m : ℤ)), |g n - g (n + 1)| =
        ∑ n ∈ Finset.Ico a (a + (m : ℤ)), (g n - g (n + 1)) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_Ico.mp hn
      have hge : g (n + 1) ≤ g n := ha ⟨hn'.1, by omega⟩ ⟨by omega, by omega⟩ (by omega)
      exact abs_of_nonneg (by linarith)
    have htele : ∑ n ∈ Finset.Ico a (a + (m : ℤ)), (g n - g (n + 1)) = g a - g (a + (m : ℤ)) := by
      clear ha hstep
      induction m with
      | zero => simp
      | succ m ih =>
          have hIco : Finset.Ico a (a + ((m + 1 : ℕ) : ℤ)) =
              insert (a + (m : ℤ)) (Finset.Ico a (a + (m : ℤ))) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot : a + (m : ℤ) ∉ Finset.Ico a (a + (m : ℤ)) := by simp [Finset.mem_Ico]
          rw [hIco, Finset.sum_insert hnot, ih (by omega)]
          have : a + ((m + 1 : ℕ) : ℤ) = a + (m : ℤ) + 1 := by omega
          rw [this]; ring
    rw [hstep, htele]
    have hge : g (a + (m : ℤ)) ≤ g a := ha ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩ (by omega)
    exact (abs_of_nonneg (by linarith)).symm

private theorem cotangent_abel_bound (F : ℤ → ℝ) (a b k : ℤ) (δ : ℝ)
    (hab : a ≤ b) (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi / 2)
    (hmono : MonotoneOn (fun n : ℤ => F (n + 1) - F n) (Set.Icc a b) ∨
      AntitoneOn (fun n : ℤ => F (n + 1) - F n) (Set.Icc a b))
    (hgap : ∀ n ∈ Finset.Icc a b,
      2 * Real.pi * (k : ℝ) + δ ≤ F (n + 1) - F n ∧
      F (n + 1) - F n ≤ 2 * Real.pi * ((k + 1 : ℤ) : ℝ) - δ) :
    ‖∑ n ∈ Finset.Icc a b, Complex.exp (Complex.I * (F n : ℂ))‖ ≤
      4 / Real.sin (δ / 2) := by
  let d : ℤ → ℝ := fun n => F (n + 1) - F n
  let u : ℤ → ℝ := fun n => d n / 2 - (k : ℝ) * Real.pi
  let E : ℤ → ℂ := fun n => Complex.exp (Complex.I * (F n : ℂ))
  let w : ℤ → ℂ := fun n => (Complex.exp (Complex.I * (d n : ℂ)) - 1)⁻¹
  let g : ℤ → ℝ := fun n => Real.cos (u n) / Real.sin (u n)
  have hsin_delta_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hu_bounds : ∀ n ∈ Finset.Icc a b, δ / 2 ≤ u n ∧ u n ≤ Real.pi - δ / 2 := by
    intro n hn
    have hg := hgap n hn
    have hk1 : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hk1] at hg
    dsimp [u, d]
    constructor <;> linarith
  have hsin_u_ge : ∀ n ∈ Finset.Icc a b, Real.sin (δ / 2) ≤ Real.sin (u n) := by
    intro n hn
    have hu := hu_bounds n hn
    exact sin_ge_sin_delta hδ0 hδpi hu.1 hu.2
  have hsin_u_pos : ∀ n ∈ Finset.Icc a b, 0 < Real.sin (u n) := fun n hn =>
    lt_of_lt_of_le hsin_delta_pos (hsin_u_ge n hn)
  have hcot_eq : ∀ n ∈ Finset.Icc a b,
      Real.cos (d n / 2) / Real.sin (d n / 2) = g n ∧ Real.sin (d n / 2) ≠ 0 := by
    intro n hn
    have hd_eq : d n / 2 = u n + (k : ℝ) * Real.pi := by dsimp [u]; ring
    rw [hd_eq, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi]
    have hsu_ne : Real.sin (u n) ≠ 0 := (hsin_u_pos n hn).ne'
    have hsign_ne : ((-1 : ℝ) ^ k) ≠ 0 := zpow_ne_zero k (by norm_num)
    refine ⟨?_, mul_ne_zero hsign_ne hsu_ne⟩
    dsimp [g]
    field_simp [hsign_ne, hsu_ne]
  have hw_eq : ∀ n ∈ Finset.Icc a b,
      w n = -(1 / 2 : ℂ) - Complex.I * (1 / 2 : ℂ) * (g n : ℂ) := by
    intro n hn
    have hc := hcot_eq n hn
    dsimp [w]
    rw [exp_sub_one_inv_eq_cot (d n) hc.2, hc.1]
  have hw_norm : ∀ n ∈ Finset.Icc a b, ‖w n‖ ≤ 1 / (2 * Real.sin (δ / 2)) := by
    intro n hn
    rw [hw_eq n hn]
    have hsu_pos := hsin_u_pos n hn
    have hsq : ‖-(1 / 2 : ℂ) - Complex.I * (1 / 2 : ℂ) * (g n : ℂ)‖ ^ 2 =
        1 / (4 * Real.sin (u n) ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.div_ofNat_im,
        Complex.one_im, Complex.ofReal_im, Complex.sub_im, Complex.neg_im, Complex.mul_im]
      dsimp [g]
      have hpyth := Real.sin_sq_add_cos_sq (u n)
      field_simp [hsu_pos.ne']
      nlinarith
    have hnorm_eq : ‖-(1 / 2 : ℂ) - Complex.I * (1 / 2 : ℂ) * (g n : ℂ)‖ =
        1 / (2 * Real.sin (u n)) := by
      have hrhs_pos : 0 ≤ 1 / (2 * Real.sin (u n)) := by positivity
      have hsq2 : (1 / (2 * Real.sin (u n))) ^ 2 = 1 / (4 * Real.sin (u n) ^ 2) := by ring
      nlinarith [norm_nonneg (-(1 / 2 : ℂ) - Complex.I * (1 / 2 : ℂ) * (g n : ℂ))]
    rw [hnorm_eq]
    have hge := hsin_u_ge n hn
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hE_norm : ∀ n : ℤ, ‖E n‖ = 1 := by
    intro n; dsimp [E]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (F n)
  have hterm_eq : ∀ n ∈ Finset.Icc a b, E n = w n * (E (n + 1) - E n) := by
    intro n hn
    have hne : Complex.exp (Complex.I * (d n : ℂ)) - 1 ≠ 0 := by
      intro h0
      have hw0 : w n = 0 := by dsimp [w]; rw [h0, inv_zero]
      have h1 := hw_eq n hn
      rw [hw0] at h1
      have hre := congrArg Complex.re h1
      simp at hre
    have hfactor : E (n + 1) - E n = (Complex.exp (Complex.I * (d n : ℂ)) - 1) * E n := by
      dsimp [E, d]
      have hadd : Complex.I * ((F (n + 1) : ℂ)) =
          Complex.I * ((F (n + 1) - F n : ℝ) : ℂ) + Complex.I * (F n : ℂ) := by
        push_cast; ring
      rw [hadd, Complex.exp_add]
      ring
    rw [hfactor, ← mul_assoc]
    dsimp [w]
    rw [inv_mul_cancel₀ hne, one_mul]
  have hsum_eq : ∑ n ∈ Finset.Icc a b, E n =
      w b * E (b + 1) - w a * E a + ∑ n ∈ Finset.Ico a b, (w n - w (n + 1)) * E (n + 1) := by
    rw [Finset.sum_congr rfl hterm_eq]
    exact abel_sum_Icc w E a b hab
  have hg_mono : MonotoneOn g (Set.Icc a b) ∨ AntitoneOn g (Set.Icc a b) := by
    rcases hmono with hm | ha
    · right
      intro x hx y hy hxy
      have hdx : d x ≤ d y := hm hx hy hxy
      have hux : u x ≤ u y := by dsimp [u]; linarith
      have hx_mem : x ∈ Finset.Icc a b := Finset.mem_Icc.mpr hx
      have hy_mem : y ∈ Finset.Icc a b := Finset.mem_Icc.mpr hy
      have hux0 : 0 < u x := by linarith [(hu_bounds x hx_mem).1]
      have huypi : u y < Real.pi := by linarith [(hu_bounds y hy_mem).2]
      exact cot_antitone_on_Ioo hux0 hux huypi
    · left
      intro x hx y hy hxy
      have hdy : d y ≤ d x := ha hx hy hxy
      have huy : u y ≤ u x := by dsimp [u]; linarith
      have hx_mem : x ∈ Finset.Icc a b := Finset.mem_Icc.mpr hx
      have hy_mem : y ∈ Finset.Icc a b := Finset.mem_Icc.mpr hy
      have huy0 : 0 < u y := by linarith [(hu_bounds y hy_mem).1]
      have huxpi : u x < Real.pi := by linarith [(hu_bounds x hx_mem).2]
      exact cot_antitone_on_Ioo huy0 huy huxpi
  have hdiff_sum :
      ∑ n ∈ Finset.Ico a b, ‖(w n - w (n + 1)) * E (n + 1)‖ ≤ 1 / Real.sin (δ / 2) := by
    have hrew : ∑ n ∈ Finset.Ico a b, ‖(w n - w (n + 1)) * E (n + 1)‖ =
        (1 / 2 : ℝ) * ∑ n ∈ Finset.Ico a b, |g n - g (n + 1)| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_Ico.mp hn
      have hn1 : n ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hn'.1, hn'.2.le⟩
      have hn2 : n + 1 ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [norm_mul, hE_norm, mul_one, hw_eq n hn1, hw_eq (n + 1) hn2]
      have hsub :
          (-(1 / 2 : ℂ) - Complex.I * (1 / 2 : ℂ) * (g n : ℂ)) -
          (-(1 / 2 : ℂ) - Complex.I * (1 / 2 : ℂ) * (g (n + 1) : ℂ)) =
          (-Complex.I) * (1 / 2 : ℂ) * ((g n - g (n + 1) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsub, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
      have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [hhalf, Complex.norm_real, Real.norm_eq_abs]
    rw [hrew, sum_abs_diff_monotone g a b hab hg_mono]
    have hg_abs : ∀ n ∈ Finset.Icc a b, |g n| ≤ 1 / Real.sin (δ / 2) := by
      intro n hn
      dsimp [g]
      rw [abs_div, abs_of_pos (hsin_u_pos n hn)]
      exact div_le_div₀ (by norm_num) (Real.abs_cos_le_one _) hsin_delta_pos (hsin_u_ge n hn)
    have ha_mem : a ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
    have hb_mem : b ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
    have hgab : |g a - g b| ≤ 2 / Real.sin (δ / 2) := by
      calc |g a - g b| ≤ |g a| + |g b| := abs_sub _ _
        _ ≤ 1 / Real.sin (δ / 2) + 1 / Real.sin (δ / 2) :=
            add_le_add (hg_abs a ha_mem) (hg_abs b hb_mem)
        _ = 2 / Real.sin (δ / 2) := by ring
    have hhalf : (1 / 2 : ℝ) * (2 / Real.sin (δ / 2)) = 1 / Real.sin (δ / 2) := by ring
    linarith
  have ha_mem : a ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
  change ‖∑ n ∈ Finset.Icc a b, E n‖ ≤ 4 / Real.sin (δ / 2)
  rw [hsum_eq]
  calc ‖w b * E (b + 1) - w a * E a + ∑ n ∈ Finset.Ico a b, (w n - w (n + 1)) * E (n + 1)‖
      ≤ ‖w b * E (b + 1) - w a * E a‖ +
          ‖∑ n ∈ Finset.Ico a b, (w n - w (n + 1)) * E (n + 1)‖ := norm_add_le _ _
    _ ≤ (‖w b * E (b + 1)‖ + ‖w a * E a‖) +
          ∑ n ∈ Finset.Ico a b, ‖(w n - w (n + 1)) * E (n + 1)‖ :=
        add_le_add (norm_sub_le _ _) (norm_sum_le _ _)
    _ = (‖w b‖ + ‖w a‖) + ∑ n ∈ Finset.Ico a b, ‖(w n - w (n + 1)) * E (n + 1)‖ := by
        rw [norm_mul, norm_mul, hE_norm, hE_norm, mul_one, mul_one]
    _ ≤ (1 / (2 * Real.sin (δ / 2)) + 1 / (2 * Real.sin (δ / 2))) + 1 / Real.sin (δ / 2) :=
        add_le_add (add_le_add (hw_norm b hb_mem) (hw_norm a ha_mem)) hdiff_sum
    _ = 2 / Real.sin (δ / 2) := by ring
    _ ≤ 4 / Real.sin (δ / 2) := by
        exact div_le_div_of_nonneg_right (by norm_num) hsin_delta_pos.le

/-! ### Part 3: Exact One-Step van der Corput Differencing Inequality -/

private theorem shift_sum_eq_support (N L : ℕ) (a : ℤ → ℂ)
    (hsupp : ∀ m : ℤ, m < 1 ∨ (N : ℤ) < m → a m = 0)
    (h : ℕ) (hh : h < L) :
    ∑ r ∈ Finset.Icc (1 : ℤ) ((N + L : ℕ) : ℤ), a (r - (h : ℤ)) =
      ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m := by
  have hsub : Finset.Icc (1 : ℤ) (N : ℤ) ⊆
      (Finset.Icc (1 : ℤ) ((N + L : ℕ) : ℤ)).image (fun r => r - (h : ℤ)) := by
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    refine Finset.mem_image.mpr ⟨m + (h : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
  have hinj : Set.InjOn (fun r : ℤ => r - (h : ℤ)) (Finset.Icc (1 : ℤ) ((N + L : ℕ) : ℤ)) := by
    intro r₁ _ r₂ _ heq
    dsimp only at heq
    omega
  rw [← Finset.sum_image (f := a) (fun r₁ hr₁ r₂ hr₂ heq => hinj hr₁ hr₂ heq)]
  symm
  apply Finset.sum_subset hsub
  intro m _ hmnot
  apply hsupp m
  by_contra hcon
  push Not at hcon
  exact hmnot (Finset.mem_Icc.mpr hcon)

private theorem shift_pair_sum_eq_support (N L : ℕ) (a : ℤ → ℂ)
    (hsupp : ∀ m : ℤ, m < 1 ∨ (N : ℤ) < m → a m = 0)
    (h₁ h₂ : ℕ) (hh₁ : h₁ < L) (_hh₂ : h₂ < L) (hle : h₂ ≤ h₁) :
    ∑ r ∈ Finset.Icc (1 : ℤ) ((N + L : ℕ) : ℤ),
        a (r - (h₁ : ℤ)) * star (a (r - (h₂ : ℤ))) =
      ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        a m * star (a (m + ((h₁ - h₂ : ℕ) : ℤ))) := by
  have hsub : Finset.Icc (1 : ℤ) (N : ℤ) ⊆
      (Finset.Icc (1 : ℤ) ((N + L : ℕ) : ℤ)).image (fun r => r - (h₁ : ℤ)) := by
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    refine Finset.mem_image.mpr ⟨m + (h₁ : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
  have hrew :
      ∑ r ∈ Finset.Icc (1 : ℤ) ((N + L : ℕ) : ℤ),
        a (r - (h₁ : ℤ)) * star (a (r - (h₂ : ℤ))) =
      ∑ r ∈ Finset.Icc (1 : ℤ) ((N + L : ℕ) : ℤ),
        (fun m : ℤ => a m * star (a (m + ((h₁ - h₂ : ℕ) : ℤ)))) (r - (h₁ : ℤ)) := by
    apply Finset.sum_congr rfl
    intro r _
    dsimp only
    have harg : r - (h₁ : ℤ) + ((h₁ - h₂ : ℕ) : ℤ) = r - (h₂ : ℤ) := by omega
    rw [harg]
  rw [hrew]
  rw [← Finset.sum_image (f := fun m : ℤ => a m * star (a (m + ((h₁ - h₂ : ℕ) : ℤ))))
    (fun r₁ _ r₂ _ heq => by omega)]
  symm
  apply Finset.sum_subset hsub
  intro m _ hmnot
  have hzero : a m = 0 := by
    apply hsupp m
    by_contra hcon
    push Not at hcon
    exact hmnot (Finset.mem_Icc.mpr hcon)
  simp [hzero]

private theorem sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have hsq : ∀ i j : ι, (f i - f j) ^ 2 = f i ^ 2 + f j ^ 2 - 2 * (f i * f j) := fun i j => by ring
    simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private theorem vdc_one_step (N L : ℕ) (a : ℤ → ℂ) (hL : 1 ≤ L)
    (hsupp : ∀ m : ℤ, m < 1 ∨ (N : ℤ) < m → a m = 0) :
    ‖∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m‖ ^ 2 ≤
      (((N + L : ℕ) : ℝ) / (L : ℝ)) *
        ((∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a m‖ ^ 2) +
          2 * ∑ l ∈ Finset.Icc 1 (L - 1),
            (1 - (l : ℝ) / (L : ℝ)) *
              (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m * star (a (m + (l : ℤ)))).re) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let Rset : Finset ℤ := Finset.Icc (1 : ℤ) ((N + L : ℕ) : ℤ)
  have hRcard : (Rset.card : ℝ) = ((N + L : ℕ) : ℝ) := by
    dsimp [Rset]
    rw [Int.card_Icc]
    have hsub : ((N : ℤ) + (L : ℤ) + 1 - 1).toNat = N + L := by omega
    push_cast
    rw [hsub]
    push_cast
    rfl
  have hL_mul : (L : ℂ) * ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m =
      ∑ r ∈ Rset, ∑ h ∈ Finset.range L, a (r - (h : ℤ)) := by
    rw [Finset.sum_comm]
    calc (L : ℂ) * ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m
        = ∑ _h ∈ Finset.range L, ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ h ∈ Finset.range L, ∑ r ∈ Rset, a (r - (h : ℤ)) := by
            apply Finset.sum_congr rfl
            intro h hh
            exact (shift_sum_eq_support N L a hsupp h (Finset.mem_range.mp hh)).symm
  have hCS : ((L : ℝ) * ‖∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m‖) ^ 2 ≤
      ((N + L : ℕ) : ℝ) * ∑ r ∈ Rset, ‖∑ h ∈ Finset.range L, a (r - (h : ℤ))‖ ^ 2 := by
    have hnorm : (L : ℝ) * ‖∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m‖ =
        ‖∑ r ∈ Rset, ∑ h ∈ Finset.range L, a (r - (h : ℤ))‖ := by
      rw [← hL_mul, norm_mul, Complex.norm_natCast]
    rw [hnorm]
    have htri : ‖∑ r ∈ Rset, ∑ h ∈ Finset.range L, a (r - (h : ℤ))‖ ≤
        ∑ r ∈ Rset, ‖∑ h ∈ Finset.range L, a (r - (h : ℤ))‖ := norm_sum_le _ _
    have hsq1 : ‖∑ r ∈ Rset, ∑ h ∈ Finset.range L, a (r - (h : ℤ))‖ ^ 2 ≤
        (∑ r ∈ Rset, ‖∑ h ∈ Finset.range L, a (r - (h : ℤ))‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 := sq_sum_le_card_mul_sum_sq_real Rset
      (fun r => ‖∑ h ∈ Finset.range L, a (r - (h : ℤ))‖)
    rw [hRcard] at hsq2
    exact hsq1.trans hsq2
  have hexpand :
      ∑ r ∈ Rset, ‖∑ h ∈ Finset.range L, a (r - (h : ℤ))‖ ^ 2 =
      (L : ℝ) * (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a m‖ ^ 2) +
        2 * ∑ l ∈ Finset.Icc 1 (L - 1),
          ((L - l : ℕ) : ℝ) *
            (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m * star (a (m + (l : ℤ)))).re := by
    have hterm : ∀ r : ℤ,
        ‖∑ h ∈ Finset.range L, a (r - (h : ℤ))‖ ^ 2 =
        ∑ h₁ ∈ Finset.range L, ∑ h₂ ∈ Finset.range L,
          (a (r - (h₁ : ℤ)) * star (a (r - (h₂ : ℤ)))).re := by
      intro r
      set S : ℂ := ∑ h ∈ Finset.range L, a (r - (h : ℤ))
      have h1 : ‖S‖ ^ 2 = (S * star S).re := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [h1]
      dsimp [S]
      rw [map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap2 :
        ∑ h₁ ∈ Finset.range L, ∑ r ∈ Rset, ∑ h₂ ∈ Finset.range L,
          (a (r - (h₁ : ℤ)) * star (a (r - (h₂ : ℤ)))).re =
        ∑ h₁ ∈ Finset.range L, ∑ h₂ ∈ Finset.range L,
          (∑ r ∈ Rset, a (r - (h₁ : ℤ)) * star (a (r - (h₂ : ℤ)))).re := by
      apply Finset.sum_congr rfl
      intro h₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h₂ _
      rw [Complex.re_sum]
    rw [hswap2]
    let B : ℕ → ℝ := fun l =>
      (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m * star (a (m + (l : ℤ)))).re
    have hdiag : ∀ h ∈ Finset.range L,
        (∑ r ∈ Rset, a (r - (h : ℤ)) * star (a (r - (h : ℤ)))).re =
        ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a m‖ ^ 2 := by
      intro h hh
      rw [shift_pair_sum_eq_support N L a hsupp h h (Finset.mem_range.mp hh)
        (Finset.mem_range.mp hh) le_rfl]
      simp only [Nat.sub_self, Nat.cast_zero, add_zero, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hoff_gt : ∀ h₁ ∈ Finset.range L, ∀ h₂ ∈ Finset.range L, h₂ < h₁ →
        (∑ r ∈ Rset, a (r - (h₁ : ℤ)) * star (a (r - (h₂ : ℤ)))).re = B (h₁ - h₂) := by
      intro h₁ hh₁ h₂ hh₂ hlt
      rw [shift_pair_sum_eq_support N L a hsupp h₁ h₂ (Finset.mem_range.mp hh₁)
        (Finset.mem_range.mp hh₂) hlt.le]
    have hoff_lt : ∀ h₁ ∈ Finset.range L, ∀ h₂ ∈ Finset.range L, h₁ < h₂ →
        (∑ r ∈ Rset, a (r - (h₁ : ℤ)) * star (a (r - (h₂ : ℤ)))).re = B (h₂ - h₁) := by
      intro h₁ hh₁ h₂ hh₂ hlt
      have hconj :
          (∑ r ∈ Rset, a (r - (h₁ : ℤ)) * star (a (r - (h₂ : ℤ)))).re =
          (∑ r ∈ Rset, a (r - (h₂ : ℤ)) * star (a (r - (h₁ : ℤ)))).re := by
        simp only [Complex.re_sum]
        apply Finset.sum_congr rfl
        intro r _
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      rw [hconj, hoff_gt h₂ hh₂ h₁ hh₁ hlt]
    have hsplit_pair :
        ∑ h₁ ∈ Finset.range L, ∑ h₂ ∈ Finset.range L,
          (∑ r ∈ Rset, a (r - (h₁ : ℤ)) * star (a (r - (h₂ : ℤ)))).re =
        (∑ h ∈ Finset.range L, ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a m‖ ^ 2) +
        (∑ h₁ ∈ Finset.range L, ∑ h₂ ∈ Finset.range h₁, B (h₁ - h₂)) +
        (∑ h₁ ∈ Finset.range L, ∑ h₂ ∈ Finset.Ico (h₁ + 1) L, B (h₂ - h₁)) := by
      have hinner : ∀ h₁ ∈ Finset.range L,
          ∑ h₂ ∈ Finset.range L,
            (∑ r ∈ Rset, a (r - (h₁ : ℤ)) * star (a (r - (h₂ : ℤ)))).re =
          (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a m‖ ^ 2) +
          (∑ h₂ ∈ Finset.range h₁, B (h₁ - h₂)) +
          (∑ h₂ ∈ Finset.Ico (h₁ + 1) L, B (h₂ - h₁)) := by
        intro h₁ hh₁
        have hh₁_lt : h₁ < L := Finset.mem_range.mp hh₁
        have hunion : Finset.range L =
            insert h₁ (Finset.range h₁ ∪ Finset.Ico (h₁ + 1) L) := by
          ext x
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
          omega
        have hnot : h₁ ∉ Finset.range h₁ ∪ Finset.Ico (h₁ + 1) L := by
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range h₁) (Finset.Ico (h₁ + 1) L) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
          omega
        rw [hunion, Finset.sum_insert hnot, Finset.sum_union hdisj, hdiag h₁ hh₁]
        have hs1 : ∑ h₂ ∈ Finset.range h₁,
            (∑ r ∈ Rset, a (r - (h₁ : ℤ)) * star (a (r - (h₂ : ℤ)))).re =
            ∑ h₂ ∈ Finset.range h₁, B (h₁ - h₂) := by
          apply Finset.sum_congr rfl
          intro h₂ hh₂
          have hlt : h₂ < h₁ := Finset.mem_range.mp hh₂
          exact hoff_gt h₁ hh₁ h₂ (Finset.mem_range.mpr (hlt.trans hh₁_lt)) hlt
        have hs2 : ∑ h₂ ∈ Finset.Ico (h₁ + 1) L,
            (∑ r ∈ Rset, a (r - (h₁ : ℤ)) * star (a (r - (h₂ : ℤ)))).re =
            ∑ h₂ ∈ Finset.Ico (h₁ + 1) L, B (h₂ - h₁) := by
          apply Finset.sum_congr rfl
          intro h₂ hh₂
          have h2' := Finset.mem_Ico.mp hh₂
          exact hoff_lt h₁ hh₁ h₂ (Finset.mem_range.mpr h2'.2) (by omega)
        rw [hs1, hs2]
        ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hcount_gt :
        ∑ h₁ ∈ Finset.range L, ∑ h₂ ∈ Finset.range h₁, B (h₁ - h₂) =
        ∑ l ∈ Finset.Icc 1 (L - 1), ((L - l : ℕ) : ℝ) * B l := by
      have h1 :
          ∑ h₁ ∈ Finset.range L, ∑ h₂ ∈ Finset.range h₁, B (h₁ - h₂) =
          ∑ l ∈ Finset.Icc 1 (L - 1), ∑ _h₂ ∈ Finset.range (L - l), B l := by
        rw [Finset.sum_sigma' (Finset.range L) (fun h₁ => Finset.range h₁) (fun h₁ h₂ => B (h₁ - h₂)),
          Finset.sum_sigma' (Finset.Icc 1 (L - 1)) (fun l => Finset.range (L - l)) (fun l _ => B l)]
        refine Finset.sum_bij
          (fun p _ => (⟨p.1 - p.2, p.2⟩ : (l : ℕ) × ℕ)) ?_ ?_ ?_ ?_
        · rintro ⟨h₁, h₂⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
          omega
        · rintro ⟨h₁, h₂⟩ hp₁ ⟨h₁', h₂'⟩ hp₂ hEq
          simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
          have h2 : h₂ = h₂' := by simpa using congrArg Sigma.snd hEq
          have h12 : h₁ - h₂ = h₁' - h₂' := by simpa using congrArg Sigma.fst hEq
          subst h2
          congr 1
          omega
        · rintro ⟨l, h₂⟩ hq
          simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
          refine ⟨⟨h₂ + l, h₂⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range]; omega
          · simp
        · rintro ⟨h₁, h₂⟩ _; rfl
      rw [h1]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcount_lt :
        ∑ h₁ ∈ Finset.range L, ∑ h₂ ∈ Finset.Ico (h₁ + 1) L, B (h₂ - h₁) =
        ∑ l ∈ Finset.Icc 1 (L - 1), ((L - l : ℕ) : ℝ) * B l := by
      have h1 :
          ∑ h₁ ∈ Finset.range L, ∑ h₂ ∈ Finset.Ico (h₁ + 1) L, B (h₂ - h₁) =
          ∑ l ∈ Finset.Icc 1 (L - 1), ∑ _h₁ ∈ Finset.range (L - l), B l := by
        rw [Finset.sum_sigma' (Finset.range L) (fun h₁ => Finset.Ico (h₁ + 1) L) (fun h₁ h₂ => B (h₂ - h₁)),
          Finset.sum_sigma' (Finset.Icc 1 (L - 1)) (fun l => Finset.range (L - l)) (fun l _ => B l)]
        refine Finset.sum_bij
          (fun p _ => (⟨p.2 - p.1, p.1⟩ : (l : ℕ) × ℕ)) ?_ ?_ ?_ ?_
        · rintro ⟨h₁, h₂⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico, Finset.mem_Icc] at hp ⊢
          omega
        · rintro ⟨h₁, h₂⟩ hp₁ ⟨h₁', h₂'⟩ hp₂ hEq
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp₁ hp₂
          have h1eq : h₁ = h₁' := by simpa using congrArg Sigma.snd hEq
          have h21 : h₂ - h₁ = h₂' - h₁' := by simpa using congrArg Sigma.fst hEq
          subst h1eq
          congr 1
          omega
        · rintro ⟨l, h₁⟩ hq
          simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
          refine ⟨⟨h₁, h₁ + l⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]; omega
          · simp
        · rintro ⟨h₁, h₂⟩ _; rfl
      rw [h1]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsplit_pair, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcount_gt, hcount_lt]
    ring
  rw [hexpand] at hCS
  have hdiv := div_le_div_of_nonneg_right hCS (show 0 ≤ (L : ℝ) ^ 2 by positivity)
  have hlhs : ((L : ℝ) * ‖∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m‖) ^ 2 / (L : ℝ) ^ 2 =
      ‖∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m‖ ^ 2 := by
    field_simp [hL_pos.ne']
  have hrhs :
      (((N + L : ℕ) : ℝ) *
        ((L : ℝ) * (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a m‖ ^ 2) +
          2 * ∑ l ∈ Finset.Icc 1 (L - 1),
            ((L - l : ℕ) : ℝ) *
              (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m * star (a (m + (l : ℤ)))).re)) / (L : ℝ) ^ 2 =
      (((N + L : ℕ) : ℝ) / (L : ℝ)) *
        ((∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a m‖ ^ 2) +
          2 * ∑ l ∈ Finset.Icc 1 (L - 1),
            (1 - (l : ℝ) / (L : ℝ)) *
              (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m * star (a (m + (l : ℤ)))).re) := by
    have hcoeff :
        ∑ l ∈ Finset.Icc 1 (L - 1),
          ((L - l : ℕ) : ℝ) *
            (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m * star (a (m + (l : ℤ)))).re =
        (L : ℝ) * ∑ l ∈ Finset.Icc 1 (L - 1),
          (1 - (l : ℝ) / (L : ℝ)) *
            (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m * star (a (m + (l : ℤ)))).re := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      have hl_le : l ≤ L := by have := (Finset.mem_Icc.mp hl).2; omega
      rw [Nat.cast_sub hl_le]
      field_simp [hL_pos.ne']
    rw [hcoeff]
    field_simp [hL_pos.ne']
  linarith

/-! ### Part 4: Unconditional `O(X)` Sharpness Witness at Every Order `k ≥ 2` -/

private theorem abs_log_one_add_le_two_abs {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x)| ≤ 2 * |x| := by
  have h1x : 1 / 2 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have h1x_pos : 0 < 1 + x := by linarith
  rw [abs_le]
  constructor
  · have hup := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
    rw [Real.log_inv] at hup
    have hbound : (1 + x)⁻¹ - 1 ≤ 2 * |x| := by
      have heq : (1 + x)⁻¹ - 1 = (-x) / (1 + x) := by field_simp [h1x_pos.ne']; ring
      rw [heq]
      have hnum : -x ≤ |x| := neg_le_abs x
      calc (-x) / (1 + x) ≤ |x| / (1 / 2) :=
            div_le_div₀ (abs_nonneg x) hnum (by norm_num) h1x
        _ = 2 * |x| := by ring
    linarith
  · have hup := Real.log_le_sub_one_of_pos h1x_pos
    have hx_le : x ≤ |x| := le_abs_self x
    linarith [abs_nonneg x]

private theorem sharpness_witness_unconditional (k : ℕ) (hk : 2 ≤ k)
    (α β : Fin k → ℝ) (hα : ∀ j, 0 < α j) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (1 : ℝ) / 2 <
        ‖((X : ℂ)⁻¹) * ∑ n ∈ Finset.Ioc X (2 * X),
          ∏ j : Fin k, sharpnessWitnessFn c (X : ℝ) j
            (beattyPos (α j) (β j) (fun _ => 0) n)‖ := by
  let j₀ : Fin k := ⟨0, by omega⟩
  let j₁ : Fin k := ⟨1, by omega⟩
  let M₀ : ℝ := (|β j₀| + 1) / α j₀ + (|β j₁| + 1) / α j₁ + 1
  have hM₀_pos : 0 < M₀ := by
    have h0 : 0 < (|β j₀| + 1) / α j₀ := div_pos (by linarith [abs_nonneg (β j₀)]) (hα j₀)
    have h1 : 0 < (|β j₁| + 1) / α j₁ := div_pos (by linarith [abs_nonneg (β j₁)]) (hα j₁)
    dsimp [M₀]; linarith
  let c : ℝ := 1 / (16 * M₀)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let X₀ : ℕ := Nat.ceil (4 * M₀) + Nat.ceil (2 / α j₀) + Nat.ceil (2 / α j₁) + 2
  refine ⟨c, hc_pos, X₀, ?_⟩
  intro X hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    have : 2 ≤ X := le_trans (by dsimp [X₀]; omega) hX
    exact_mod_cast (show 0 < X by omega)
  have h4M₀ : 4 * M₀ ≤ (X : ℝ) := by
    have h1 : Nat.ceil (4 * M₀) ≤ X := le_trans (by dsimp [X₀]; omega) hX
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have h2α₀ : 2 / α j₀ ≤ (X : ℝ) := by
    have h1 : Nat.ceil (2 / α j₀) ≤ X := le_trans (by dsimp [X₀]; omega) hX
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have h2α₁ : 2 / α j₁ ≤ (X : ℝ) := by
    have h1 : Nat.ceil (2 / α j₁) ≤ X := le_trans (by dsimp [X₀]; omega) hX
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  let φ : ℝ := c * (X : ℝ) * Real.log (α j₀ / α j₁)
  let rot : ℂ := Complex.exp (-Complex.I * (φ : ℂ))
  have hrot_norm : ‖rot‖ = 1 := by
    dsimp [rot]
    have hrew : -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrew]
    exact Complex.norm_exp_ofReal_mul_I (-φ)
  have hprod_term : ∀ n ∈ Finset.Ioc X (2 * X),
      (rot * ∏ j : Fin k, sharpnessWitnessFn c (X : ℝ) j
        (beattyPos (α j) (β j) (fun _ => 0) n)).re ≥ 31 / 32 := by
    intro n hn
    have hn_ge : (X : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
    have hbeatty_pos : ∀ i ∈ ({j₀, j₁} : Finset (Fin k)),
        1 ≤ beattyPos (α i) (β i) (fun _ => 0) n ∧
        |((beattyPos (α i) (β i) (fun _ => 0) n : ℝ) / (α i * (n : ℝ))) - 1| ≤ M₀ / (X : ℝ) := by
      intro i hi
      have hαi := hα i
      have hMi : (|β i| + 1) / α i ≤ M₀ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · have h1 : 0 < (|β j₁| + 1) / α j₁ := div_pos (by linarith [abs_nonneg (β j₁)]) (hα j₁)
          dsimp [M₀]; linarith
        · have h0 : 0 < (|β j₀| + 1) / α j₀ := div_pos (by linarith [abs_nonneg (β j₀)]) (hα j₀)
          dsimp [M₀]; linarith
      have h2αi : 2 / α i ≤ (X : ℝ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact h2α₀
        · exact h2α₁
      have hfloor_ge : (1 : ℝ) ≤ α i * (n : ℝ) + β i - 1 := by
        have hαX : (|β i| + 1) ≤ M₀ * α i := (div_le_iff₀ hαi).mp hMi
        have hαn : α i * (X : ℝ) < α i * (n : ℝ) := mul_lt_mul_of_pos_left hn_ge hαi
        have h2le : 2 ≤ (X : ℝ) * α i := (div_le_iff₀ hαi).mp h2αi
        have hβ_ge : -|β i| ≤ β i := neg_abs_le (β i)
        nlinarith
      have hfl_pos : (1 : ℤ) ≤ ⌊α i * (n : ℝ) + β i⌋ := by
        have hlt := Int.sub_one_lt_floor (α i * (n : ℝ) + β i)
        have h1 : (0 : ℝ) < (⌊α i * (n : ℝ) + β i⌋ : ℝ) := by linarith
        have h2 : (0 : ℤ) < ⌊α i * (n : ℝ) + β i⌋ := by exact_mod_cast h1
        omega
      have hb_eq : (beattyPos (α i) (β i) (fun _ => 0) n : ℤ) = ⌊α i * (n : ℝ) + β i⌋ := by
        unfold beattyPos perturbedBeatty
        simp only [add_zero]
        exact Int.toNat_of_nonneg (by omega)
      have hb_ge1 : 1 ≤ beattyPos (α i) (β i) (fun _ => 0) n := by omega
      have hb_real : (beattyPos (α i) (β i) (fun _ => 0) n : ℝ) = (⌊α i * (n : ℝ) + β i⌋ : ℝ) := by
        exact_mod_cast hb_eq
      refine ⟨hb_ge1, ?_⟩
      have hfl_le := Int.floor_le (α i * (n : ℝ) + β i)
      have hfl_gt := Int.sub_one_lt_floor (α i * (n : ℝ) + β i)
      have hdiff_le : |(beattyPos (α i) (β i) (fun _ => 0) n : ℝ) - α i * (n : ℝ)| ≤ |β i| + 1 := by
        rw [hb_real, abs_le]
        have hβ := abs_le.mp (le_refl |β i|)
        constructor <;> linarith
      have hαn_pos : 0 < α i * (n : ℝ) := mul_pos hαi (by linarith)
      have hrew : (beattyPos (α i) (β i) (fun _ => 0) n : ℝ) / (α i * (n : ℝ)) - 1 =
          ((beattyPos (α i) (β i) (fun _ => 0) n : ℝ) - α i * (n : ℝ)) / (α i * (n : ℝ)) := by
        field_simp [hαi.ne', (show (n : ℝ) ≠ 0 by linarith)]
      rw [hrew, abs_div, abs_of_pos hαn_pos]
      have hαX_le : α i * (X : ℝ) ≤ α i * (n : ℝ) := (mul_lt_mul_of_pos_left hn_ge hαi).le
      calc |(beattyPos (α i) (β i) (fun _ => 0) n : ℝ) - α i * (n : ℝ)| / (α i * (n : ℝ))
          ≤ (|β i| + 1) / (α i * (X : ℝ)) :=
            div_le_div₀ (by linarith [abs_nonneg (β i)]) hdiff_le (mul_pos hαi hX_pos) hαX_le
        _ = ((|β i| + 1) / α i) / (X : ℝ) := by rw [div_div]
        _ ≤ M₀ / (X : ℝ) := div_le_div_of_nonneg_right hMi hX_pos.le
    have hb0 := hbeatty_pos j₀ (by simp)
    have hb1 := hbeatty_pos j₁ (by simp)
    set b₀ : ℕ := beattyPos (α j₀) (β j₀) (fun _ => 0) n
    set b₁ : ℕ := beattyPos (α j₁) (β j₁) (fun _ => 0) n
    have hb0_ne : b₀ ≠ 0 := by omega
    have hb1_ne : b₁ ≠ 0 := by omega
    have hprod_eval :
        ∏ j : Fin k, sharpnessWitnessFn c (X : ℝ) j (beattyPos (α j) (β j) (fun _ => 0) n) =
        Complex.exp (Complex.I * ((c * (X : ℝ) * (Real.log (b₀ : ℝ) - Real.log (b₁ : ℝ))) : ℂ)) := by
      have hpair : ({j₀, j₁} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hpair]
      · have hne : j₀ ≠ j₁ := by
          intro h; have := congrArg Fin.val h; simp [j₀, j₁] at this
        rw [Finset.prod_pair hne]
        simp only [sharpnessWitnessFn, j₀, j₁, hb0_ne, hb1_ne, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by decide, b₀, b₁]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      · intro j _ hjnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
        have hj0 : j.val ≠ 0 := fun h => hjnot.1 (Fin.ext h)
        have hj1 : j.val ≠ 1 := fun h => hjnot.2 (Fin.ext h)
        simp [sharpnessWitnessFn, hj0, hj1]
    rw [hprod_eval]
    set θ : ℝ := c * (X : ℝ) * (Real.log (b₀ : ℝ) - Real.log (b₁ : ℝ) - Real.log (α j₀ / α j₁))
    have hmul_exp :
        rot * Complex.exp (Complex.I * ((c * (X : ℝ) * (Real.log (b₀ : ℝ) - Real.log (b₁ : ℝ))) : ℂ)) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      dsimp [rot, φ, θ]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hmul_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero]
    have hMX_le : M₀ / (X : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hX_pos]; linarith
    have hlog0 : |Real.log ((b₀ : ℝ) / (α j₀ * (n : ℝ)))| ≤ 2 * (M₀ / (X : ℝ)) := by
      have hx : |((b₀ : ℝ) / (α j₀ * (n : ℝ)) - 1)| ≤ 1 / 2 := hb0.2.trans (by linarith)
      have h1 := abs_log_one_add_le_two_abs hx
      have hrew : 1 + ((b₀ : ℝ) / (α j₀ * (n : ℝ)) - 1) = (b₀ : ℝ) / (α j₀ * (n : ℝ)) := by ring
      rw [hrew] at h1
      linarith [hb0.2]
    have hlog1 : |Real.log ((b₁ : ℝ) / (α j₁ * (n : ℝ)))| ≤ 2 * (M₀ / (X : ℝ)) := by
      have hx : |((b₁ : ℝ) / (α j₁ * (n : ℝ)) - 1)| ≤ 1 / 2 := hb1.2.trans (by linarith)
      have h1 := abs_log_one_add_le_two_abs hx
      have hrew : 1 + ((b₁ : ℝ) / (α j₁ * (n : ℝ)) - 1) = (b₁ : ℝ) / (α j₁ * (n : ℝ)) := by ring
      rw [hrew] at h1
      linarith [hb1.2]
    have hlog_diff :
        Real.log (b₀ : ℝ) - Real.log (b₁ : ℝ) - Real.log (α j₀ / α j₁) =
        Real.log ((b₀ : ℝ) / (α j₀ * (n : ℝ))) - Real.log ((b₁ : ℝ) / (α j₁ * (n : ℝ))) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hb0_pos : (0 : ℝ) < (b₀ : ℝ) := by exact_mod_cast hb0.1
      have hb1_pos : (0 : ℝ) < (b₁ : ℝ) := by exact_mod_cast hb1.1
      rw [Real.log_div hb0_pos.ne' (mul_pos (hα j₀) hn_pos).ne',
        Real.log_div hb1_pos.ne' (mul_pos (hα j₁) hn_pos).ne',
        Real.log_mul (hα j₀).ne' hn_pos.ne', Real.log_mul (hα j₁).ne' hn_pos.ne',
        Real.log_div (hα j₀).ne' (hα j₁).ne']
      ring
    have hθ_abs : |θ| ≤ 1 / 4 := by
      dsimp [θ]
      rw [hlog_diff, abs_mul, abs_of_pos (mul_pos hc_pos hX_pos)]
      have hsub_le :
          |Real.log ((b₀ : ℝ) / (α j₀ * (n : ℝ))) - Real.log ((b₁ : ℝ) / (α j₁ * (n : ℝ)))| ≤
          4 * (M₀ / (X : ℝ)) := by
        calc |Real.log ((b₀ : ℝ) / (α j₀ * (n : ℝ))) - Real.log ((b₁ : ℝ) / (α j₁ * (n : ℝ)))|
            ≤ |Real.log ((b₀ : ℝ) / (α j₀ * (n : ℝ)))| +
              |Real.log ((b₁ : ℝ) / (α j₁ * (n : ℝ)))| := abs_sub _ _
          _ ≤ 2 * (M₀ / (X : ℝ)) + 2 * (M₀ / (X : ℝ)) := add_le_add hlog0 hlog1
          _ = 4 * (M₀ / (X : ℝ)) := by ring
      calc c * (X : ℝ) *
            |Real.log ((b₀ : ℝ) / (α j₀ * (n : ℝ))) - Real.log ((b₁ : ℝ) / (α j₁ * (n : ℝ)))|
          ≤ c * (X : ℝ) * (4 * (M₀ / (X : ℝ))) :=
            mul_le_mul_of_nonneg_left hsub_le (mul_pos hc_pos hX_pos).le
        _ = 1 / 4 := by dsimp [c]; field_simp [hX_pos.ne', hM₀_pos.ne']; ring
    have hcos_lb : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
    have hθ_sq : θ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg θ) hθ_abs 2
    linarith
  let avg : ℂ := ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Ioc X (2 * X),
      ∏ j : Fin k, sharpnessWitnessFn c (X : ℝ) j (beattyPos (α j) (β j) (fun _ => 0) n)
  have hnorm_eq : ‖avg‖ = ‖rot * avg‖ := by
    symm
    rw [norm_mul, hrot_norm, one_mul]
  rw [hnorm_eq]
  have hre_ge : (31 : ℝ) / 32 ≤ (rot * avg).re := by
    have hrew : rot * avg = ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Ioc X (2 * X),
        rot * ∏ j : Fin k, sharpnessWitnessFn c (X : ℝ) j
          (beattyPos (α j) (β j) (fun _ => 0) n) := by
      dsimp [avg]
      rw [← mul_assoc, mul_comm rot, mul_assoc, Finset.mul_sum]
    rw [hrew]
    have hinv_real : ((X : ℂ)⁻¹) = (((X : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hinv_real, Complex.re_ofReal_mul, Complex.re_sum]
    have hsum_ge :
        ∑ _n ∈ Finset.Ioc X (2 * X), (31 : ℝ) / 32 ≤
        ∑ n ∈ Finset.Ioc X (2 * X),
          (rot * ∏ j : Fin k, sharpnessWitnessFn c (X : ℝ) j
            (beattyPos (α j) (β j) (fun _ => 0) n)).re :=
      Finset.sum_le_sum (fun n hn => hprod_term n hn)
    have hcard : ((Finset.Ioc X (2 * X)).card : ℝ) = (X : ℝ) := by
      rw [Nat.card_Ioc]
      have : 2 * X - X = X := by omega
      rw [this]
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum_ge
    calc (31 : ℝ) / 32 = (X : ℝ)⁻¹ * ((X : ℝ) * (31 / 32)) := by field_simp [hX_pos.ne']
      _ ≤ (X : ℝ)⁻¹ * ∑ n ∈ Finset.Ioc X (2 * X),
            (rot * ∏ j : Fin k, sharpnessWitnessFn c (X : ℝ) j
              (beattyPos (α j) (β j) (fun _ => 0) n)).re :=
          mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hX_pos.le)
  have hre_le : (rot * avg).re ≤ ‖rot * avg‖ := Complex.re_le_norm _
  linarith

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
              (beattyPos (α j) (β j) (fun _ => 0) n)‖) :=
  ⟨exp_sub_one_inv_eq_cot, cotangent_abel_bound, vdc_one_step, sharpness_witness_unconditional⟩

end BeattyChowlaElliott
