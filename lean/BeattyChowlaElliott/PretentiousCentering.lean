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
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Target 7: Pretentious Distance, Rademacher Randomization, and Centering Algebra

Proves `target7_pretentious_distance_randomization_and_centering` unconditionally:
1. Pretentious distance triangle inequality (Eq. 2.8) and finite-prime transfer (Eq. 6.27);
2. Rademacher unit-phase lift `ω₁, ω₂ ∈ S¹` with `(ω₁ + ω₂)/2 = z` and deterministic
   `Re(z ω̄_±) = |z|²`, plus finite-expectation deterministic realization (Lemma 6.4);
3. Local `p`-adic factor bounds `|ν_p| ≤ 1`, `|ν_p - 1| ≤ 2 / (p - 1)` (Eq. 6.9);
4. Exact fixed dilation `S_W(dn) = d S_W(n)`, `B_W(dn) = F(d) B_W(n)`, `R_W(dn) = F(d) R_W(n)`
   and unit-disk bounds (Eq. 6.11);
5. Local product expansion error, contraction product telescoping, and alternating binomial
   cancellation (Eqs. 6.19–6.20).
-/

@[expose] public section

namespace BeattyChowlaElliott

open scoped BigOperators

private theorem norm_sq_eq_re_sq_add_im_sq (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private theorem re_mul_star_eq (x y : ℂ) :
    (x * star y).re = x.re * y.re + x.im * y.im := by
  simp [Complex.mul_re, sub_eq_add_neg]

private theorem re_mul_star_le_one {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (x * star y).re ≤ 1 := by
  have h1 : (x * star y).re ≤ ‖x * star y‖ := Complex.re_le_norm _
  have h2 : ‖x * star y‖ ≤ 1 := by
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg x, norm_nonneg y]
  linarith

private theorem neg_one_le_re_mul_star {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    -1 ≤ (x * star y).re := by
  have h1 : |(x * star y).re| ≤ ‖x * star y‖ := Complex.abs_re_le_norm _
  have h2 : ‖x * star y‖ ≤ 1 := by
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg x, norm_nonneg y]
  have h3 := abs_le.mp (h1.trans h2)
  exact h3.1

private theorem pretentious_pointwise_tri (a b c : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    1 - (a * star c).re ≤ 2 * (1 - (a * star b).re) + 2 * (1 - (b * star c).re) := by
  have ha2 : a.re ^ 2 + a.im ^ 2 ≤ 1 := by
    have := norm_sq_eq_re_sq_add_im_sq a
    nlinarith [norm_nonneg a]
  have hb2 : b.re ^ 2 + b.im ^ 2 = 1 := by
    have := norm_sq_eq_re_sq_add_im_sq b
    rw [hb] at this
    linarith
  have hc2 : c.re ^ 2 + c.im ^ 2 = 1 := by
    have := norm_sq_eq_re_sq_add_im_sq c
    rw [hc] at this
    linarith
  rw [re_mul_star_eq, re_mul_star_eq, re_mul_star_eq]
  nlinarith [sq_nonneg (a.re - 2 * b.re + c.re), sq_nonneg (a.im - 2 * b.im + c.im)]

private theorem norm_exp_I_ofReal (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I x

private theorem pretentious_transfer (f ω χ : ℕ → ℂ) (t : ℝ) (q X : ℕ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hω : ∀ n, ‖ω n‖ = 1) (hχ : ∀ n, ‖χ n‖ ≤ 1)
    (hχ_unit : ∀ p, Nat.Prime p → ¬ (p ∣ q) → ‖χ p‖ = 1) :
    pretentiousDistSq f
        (fun n => χ n * Complex.exp (Complex.I * ((t * Real.log (n : ℝ)) : ℂ))) X ≤
      2 * pretentiousDistSq f ω X +
      2 * pretentiousDistSq ω
        (fun n => χ n * Complex.exp (Complex.I * ((t * Real.log (n : ℝ)) : ℂ))) X +
      ∑ p ∈ ((Finset.Icc 1 X).filter Nat.Prime).filter (fun p => p ∣ q), 2 / (p : ℝ) := by
  unfold pretentiousDistSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hfilter :
      ∑ p ∈ ((Finset.Icc 1 X).filter Nat.Prime).filter (fun p => p ∣ q), (2 : ℝ) / (p : ℝ) =
      ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, if p ∣ q then (2 : ℝ) / (p : ℝ) else 0 := by
    rw [Finset.sum_filter]
  rw [hfilter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  set c : ℂ := χ p * Complex.exp (Complex.I * ((t * Real.log (p : ℝ)) : ℂ))
  have hc_le : ‖c‖ ≤ 1 := by
    dsimp [c]
    rw [norm_mul, ← Complex.ofReal_mul, norm_exp_I_ofReal, mul_one]
    exact hχ p
  by_cases hdvd : p ∣ q
  · simp only [hdvd, ↓reduceIte]
    have h1 : 1 - (f p * star c).re ≤ 2 := by
      have := neg_one_le_re_mul_star (hf p) hc_le
      linarith
    have h2 : 0 ≤ 1 - (f p * star (ω p)).re := by
      have := re_mul_star_le_one (hf p) (le_of_eq (hω p))
      linarith
    have h3 : 0 ≤ 1 - (ω p * star c).re := by
      have := re_mul_star_le_one (le_of_eq (hω p)) hc_le
      linarith
    have hdiv1 : (1 - (f p * star c).re) / (p : ℝ) ≤ 2 / (p : ℝ) :=
      div_le_div_of_nonneg_right h1 hp_pos.le
    have hdiv2 : 0 ≤ 2 * ((1 - (f p * star (ω p)).re) / (p : ℝ)) := by positivity
    have hdiv3 : 0 ≤ 2 * ((1 - (ω p * star c).re) / (p : ℝ)) := by positivity
    change (1 - (f p * star c).re) / (p : ℝ) ≤
      2 * ((1 - (f p * star (ω p)).re) / (p : ℝ)) +
      2 * ((1 - (ω p * star c).re) / (p : ℝ)) + 2 / (p : ℝ)
    linarith
  · simp only [hdvd, ↓reduceIte, add_zero]
    have hc_eq : ‖c‖ = 1 := by
      dsimp [c]
      rw [norm_mul, hχ_unit p hp_prime hdvd, ← Complex.ofReal_mul, norm_exp_I_ofReal, mul_one]
    have htri := pretentious_pointwise_tri (f p) (ω p) c (hf p) (hω p) hc_eq
    have hdiv := div_le_div_of_nonneg_right htri hp_pos.le
    have hadd : (2 * (1 - (f p * star (ω p)).re) + 2 * (1 - (ω p * star c).re)) / (p : ℝ) =
        2 * ((1 - (f p * star (ω p)).re) / (p : ℝ)) +
        2 * ((1 - (ω p * star c).re) / (p : ℝ)) := by ring
    change (1 - (f p * star c).re) / (p : ℝ) ≤
      2 * ((1 - (f p * star (ω p)).re) / (p : ℝ)) +
      2 * ((1 - (ω p * star c).re) / (p : ℝ))
    linarith

private theorem rademacher_unit_phase_lift (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ ω₁ ω₂ : ℂ, ‖ω₁‖ = 1 ∧ ‖ω₂‖ = 1 ∧ (ω₁ + ω₂) / 2 = z ∧
      (z * star ω₁).re = ‖z‖ ^ 2 ∧ (z * star ω₂).re = ‖z‖ ^ 2 ∧
      1 - (z * star ω₁).re ≤ 2 * (1 - ‖z‖) ∧
      1 - (z * star ω₂).re ≤ 2 * (1 - ‖z‖) := by
  by_cases hz0 : z = 0
  · refine ⟨1, -1, by simp, by simp, by simp [hz0], by simp [hz0], by simp [hz0], ?_, ?_⟩ <;>
      simp [hz0]
  · set r : ℝ := ‖z‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hz0
    have hr_le : r ≤ 1 := hz
    have h1mr2 : 0 ≤ 1 - r ^ 2 := by nlinarith
    set s : ℝ := Real.sqrt (1 - r ^ 2)
    have hs2 : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1mr2
    set u : ℂ := z / (r : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
    have hu_mul : u * (r : ℂ) = z := by
      dsimp [u]
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      exact div_mul_cancel₀ z hr_ne
    have hu_star : u * star u = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
      simp
    set v₁ : ℂ := (r : ℂ) + Complex.I * (s : ℂ)
    set v₂ : ℂ := (r : ℂ) - Complex.I * (s : ℂ)
    have hv1_norm : ‖v₁‖ = 1 := by
      have hsq : ‖v₁‖ ^ 2 = 1 := by
        rw [norm_sq_eq_re_sq_add_im_sq]
        simp [v₁]
        linarith
      nlinarith [norm_nonneg v₁]
    have hv2_norm : ‖v₂‖ = 1 := by
      have hsq : ‖v₂‖ ^ 2 = 1 := by
        rw [norm_sq_eq_re_sq_add_im_sq]
        simp [v₂]
        linarith
      nlinarith [norm_nonneg v₂]
    refine ⟨u * v₁, u * v₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [norm_mul, hu_norm, hv1_norm, mul_one]
    · rw [norm_mul, hu_norm, hv2_norm, mul_one]
    · have hsum : v₁ + v₂ = 2 * (r : ℂ) := by dsimp [v₁, v₂]; ring
      calc (u * v₁ + u * v₂) / 2 = (u * (v₁ + v₂)) / 2 := by ring
        _ = (u * (2 * (r : ℂ))) / 2 := by rw [hsum]
        _ = u * (r : ℂ) := by ring
        _ = z := hu_mul
    · have hcalc : z * star (u * v₁) = (r : ℂ) * star v₁ := by
        rw [star_mul, ← hu_mul]
        calc u * (r : ℂ) * (star v₁ * star u)
            = (u * star u) * ((r : ℂ) * star v₁) := by ring
          _ = (r : ℂ) * star v₁ := by rw [hu_star, one_mul]
      rw [hcalc]
      simp [v₁, r, sq]
    · have hcalc : z * star (u * v₂) = (r : ℂ) * star v₂ := by
        rw [star_mul, ← hu_mul]
        calc u * (r : ℂ) * (star v₂ * star u)
            = (u * star u) * ((r : ℂ) * star v₂) := by ring
          _ = (r : ℂ) * star v₂ := by rw [hu_star, one_mul]
      rw [hcalc]
      simp [v₂, r, sq]
    · have hcalc : z * star (u * v₁) = (r : ℂ) * star v₁ := by
        rw [star_mul, ← hu_mul]
        calc u * (r : ℂ) * (star v₁ * star u)
            = (u * star u) * ((r : ℂ) * star v₁) := by ring
          _ = (r : ℂ) * star v₁ := by rw [hu_star, one_mul]
      rw [hcalc]
      simp [v₁]
      nlinarith [sq_nonneg (1 - r)]
    · have hcalc : z * star (u * v₂) = (r : ℂ) * star v₂ := by
        rw [star_mul, ← hu_mul]
        calc u * (r : ℂ) * (star v₂ * star u)
            = (u * star u) * ((r : ℂ) * star v₂) := by ring
          _ = (r : ℂ) * star v₂ := by rw [hu_star, one_mul]
      rw [hcalc]
      simp [v₂]
      nlinarith [sq_nonneg (1 - r)]

private theorem finite_deterministic_realization (n : ℕ) (C : (Fin n → Bool) → ℂ) :
    ∃ σ : Fin n → Bool, ‖((2 : ℂ) ^ n)⁻¹ * ∑ τ : Fin n → Bool, C τ‖ ≤ ‖C σ‖ := by
  have hne : (Finset.univ : Finset (Fin n → Bool)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨σ, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun τ => ‖C τ‖) hne
  refine ⟨σ, ?_⟩
  have hcard : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = (2 : ℝ) ^ n := by
    simp
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [norm_mul, norm_inv, norm_pow]
  have h2 : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [h2]
  have hsum : ‖∑ τ : Fin n → Bool, C τ‖ ≤ ∑ τ : Fin n → Bool, ‖C τ‖ :=
    norm_sum_le _ _
  have hsum2 : ∑ τ : Fin n → Bool, ‖C τ‖ ≤ ∑ _τ : Fin n → Bool, ‖C σ‖ :=
    Finset.sum_le_sum (fun τ hτ => hmax τ hτ)
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum2
  calc ((2 : ℝ) ^ n)⁻¹ * ‖∑ τ : Fin n → Bool, C τ‖
      ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * ‖C σ‖) :=
        mul_le_mul_of_nonneg_left (hsum.trans hsum2) (by positivity)
    _ = ‖C σ‖ := by field_simp [hpow_pos.ne']

private theorem local_padic_factor_bounds (g : ℂ) (p : ℕ) (hg : ‖g‖ = 1) (hp : 2 ≤ p) :
    ‖localPadicFactor g p‖ ≤ 1 ∧ ‖localPadicFactor g p - 1‖ ≤ 2 / ((p : ℝ) - 1) := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hnum_pos : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
    have : (p : ℝ)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      right; linarith
    linarith
  have hden_ge : 1 - (p : ℝ)⁻¹ ≤ ‖(1 : ℂ) - g / (p : ℂ)‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (g / (p : ℂ))
    have hnorm1 : ‖(1 : ℂ)‖ = 1 := norm_one
    have hnorm_gp : ‖g / (p : ℂ)‖ = (p : ℝ)⁻¹ := by
      rw [norm_div, hg, Complex.norm_natCast, one_div]
    linarith
  have hden_pos : 0 < ‖(1 : ℂ) - g / (p : ℂ)‖ := lt_of_lt_of_le hnum_pos hden_ge
  have hden_ne : (1 : ℂ) - g / (p : ℂ) ≠ 0 := norm_pos_iff.mp hden_pos
  have hnum_norm : ‖(1 : ℂ) - (p : ℂ)⁻¹‖ = 1 - (p : ℝ)⁻¹ := by
    have hcast : (1 : ℂ) - (p : ℂ)⁻¹ = ((1 - (p : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hnum_pos.le]
  constructor
  · unfold localPadicFactor
    rw [norm_div, hnum_norm]
    exact (div_le_one hden_pos).mpr hden_ge
  · unfold localPadicFactor
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    have hdiff : (1 - (p : ℂ)⁻¹) / (1 - g / (p : ℂ)) - 1 =
        ((g - 1) / (p : ℂ)) / (1 - g / (p : ℂ)) := by
      rw [sub_eq_iff_eq_add, div_eq_iff hden_ne]
      calc (1 - (p : ℂ)⁻¹)
          = (g - 1) / (p : ℂ) + (1 - g / (p : ℂ)) := by field_simp [hp_ne]; ring
        _ = ((g - 1) / (p : ℂ)) / (1 - g / (p : ℂ)) * (1 - g / (p : ℂ)) +
              (1 - g / (p : ℂ)) := by rw [div_mul_cancel₀ _ hden_ne]
        _ = (((g - 1) / (p : ℂ)) / (1 - g / (p : ℂ)) + 1) * (1 - g / (p : ℂ)) := by ring
    rw [hdiff, norm_div, norm_div, Complex.norm_natCast]
    have hgm1 : ‖g - 1‖ ≤ 2 := by
      calc ‖g - 1‖ ≤ ‖g‖ + ‖(1 : ℂ)‖ := norm_sub_le g 1
        _ = 2 := by rw [hg, norm_one]; norm_num
    have hnum_le : ‖g - 1‖ / (p : ℝ) ≤ 2 / (p : ℝ) :=
      div_le_div_of_nonneg_right hgm1 hp_pos.le
    have hden_eq : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by
      field_simp [hp_pos.ne']
    calc (‖g - 1‖ / (p : ℝ)) / ‖(1 : ℂ) - g / (p : ℂ)‖
        ≤ (2 / (p : ℝ)) / (1 - (p : ℝ)⁻¹) :=
          div_le_div₀ (by positivity) hnum_le hnum_pos hden_ge
      _ = (2 / (p : ℝ)) / (((p : ℝ) - 1) / (p : ℝ)) := by rw [hden_eq]
      _ = 2 / ((p : ℝ) - 1) := by field_simp [hp_pos.ne', hp1_pos.ne']

private theorem smoothPart_pos (W n : ℕ) : 1 ≤ smoothPart W n := by
  unfold smoothPart
  apply Finset.one_le_prod
  intro p hp
  have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
  exact Nat.one_le_pow _ _ hp_prime.pos

private theorem smoothPart_eq_self {W d : ℕ} (hd : 1 ≤ d) (hdW : d ≤ W) :
    smoothPart W d = d := by
  unfold smoothPart
  have hd0 : d ≠ 0 := by omega
  have hsub : d.primeFactors ⊆ (Finset.Icc 1 W).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    exact ⟨⟨hp_prime.one_le, (Nat.le_of_dvd (by omega) hp_dvd).trans hdW⟩, hp_prime⟩
  have hprod :
      ∏ p ∈ (Finset.Icc 1 W).filter Nat.Prime, p ^ d.factorization p =
      ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
    symm
    apply Finset.prod_subset hsub
    intro p _ hpnot
    have hzero : d.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff]
      simpa [Nat.support_factorization] using hpnot
    simp [hzero]
  rw [hprod]
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hd0

private theorem smoothPart_mul_left {W d n : ℕ} (hd : 1 ≤ d) (hdW : d ≤ W) (hn : 1 ≤ n) :
    smoothPart W (d * n) = d * smoothPart W n := by
  have hmul : smoothPart W (d * n) = smoothPart W d * smoothPart W n := by
    unfold smoothPart
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, pow_add]
  rw [hmul, smoothPart_eq_self hd hdW]

private theorem real_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have hx0 := h0 x (Finset.mem_insert_self x s)
    have hx1 := h1 x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hp0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hs0
    have hp1 : ∏ i ∈ s, f i ≤ 1 := ih hs0 hs1
    calc f x * ∏ i ∈ s, f i ≤ 1 * 1 := mul_le_mul hx1 hp1 hp0 (by norm_num)
      _ = 1 := one_mul 1

private theorem norm_centeringModel_le_one (H g : ℕ → ℂ) (mX : ℂ) (W z n : ℕ)
    (hH : ∀ m, 1 ≤ m → ‖H m‖ = 1) (hg : ∀ m, 1 ≤ m → ‖g m‖ = 1) (hmX : ‖mX‖ ≤ 1)
    (hn : 1 ≤ n) :
    ‖centeringModel mX H g W z n‖ ≤ 1 := by
  unfold centeringModel
  rw [norm_mul, norm_mul, norm_mul, norm_prod, hH n hn, hg (smoothPart W n) (smoothPart_pos W n),
    mul_one, mul_one]
  have hprod : ∏ p ∈ (Finset.Ioc W z).filter Nat.Prime, ‖localPadicFactor (g p) p‖ ≤ 1 :=
    real_prod_le_one _ _ (fun _ _ => norm_nonneg _) (fun p hp => by
      have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
      exact (local_padic_factor_bounds (g p) p (hg p hp_prime.one_le) hp_prime.two_le).1)
  have hprod_nn : 0 ≤ ∏ p ∈ (Finset.Ioc W z).filter Nat.Prime, ‖localPadicFactor (g p) p‖ :=
    Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  calc ‖mX‖ * ∏ p ∈ (Finset.Ioc W z).filter Nat.Prime, ‖localPadicFactor (g p) p‖
      ≤ 1 * 1 := mul_le_mul hmX hprod hprod_nn (by norm_num)
    _ = 1 := one_mul 1

private theorem centering_dilation (F H g : ℕ → ℂ) (mX : ℂ) (W z d n : ℕ)
    (hH_cm : IsCompMultFn H) (hg_cm : IsCompMultFn g) (hF : ∀ m, 1 ≤ m → F m = H m * g m)
    (hF_norm : ∀ m, 1 ≤ m → ‖F m‖ = 1) (hH_norm : ∀ m, 1 ≤ m → ‖H m‖ = 1)
    (hg_norm : ∀ m, 1 ≤ m → ‖g m‖ = 1) (hmX : ‖mX‖ ≤ 1)
    (hd : 1 ≤ d) (hdW : d ≤ W) (hn : 1 ≤ n) :
    ‖centeringModel mX H g W z n‖ ≤ 1 ∧
    ‖centeringResidual F mX H g W z n‖ ≤ 1 ∧
    smoothPart W (d * n) = d * smoothPart W n ∧
    centeringModel mX H g W z (d * n) = F d * centeringModel mX H g W z n ∧
    centeringResidual F mX H g W z (d * n) = F d * centeringResidual F mX H g W z n := by
  have hB : ‖centeringModel mX H g W z n‖ ≤ 1 :=
    norm_centeringModel_le_one H g mX W z n hH_norm hg_norm hmX hn
  have hR : ‖centeringResidual F mX H g W z n‖ ≤ 1 := by
    unfold centeringResidual
    rw [norm_div]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have hsub : ‖F n - centeringModel mX H g W z n‖ ≤ 2 := by
      calc ‖F n - centeringModel mX H g W z n‖
          ≤ ‖F n‖ + ‖centeringModel mX H g W z n‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [hF_norm n hn]; linarith
        _ = 2 := by norm_num
    linarith
  have hS : smoothPart W (d * n) = d * smoothPart W n := smoothPart_mul_left hd hdW hn
  have hB_dil : centeringModel mX H g W z (d * n) = F d * centeringModel mX H g W z n := by
    unfold centeringModel
    rw [hS, hH_cm.2 d n hd hn, hg_cm.2 d (smoothPart W n) hd (smoothPart_pos W n), hF d hd]
    ring
  have hR_dil : centeringResidual F mX H g W z (d * n) = F d * centeringResidual F mX H g W z n := by
    unfold centeringResidual
    rw [hB_dil, hF (d * n) (Nat.mul_pos hd hn), hH_cm.2 d n hd hn, hg_cm.2 d n hd hn,
      hF d hd, hF n hn]
    ring
  exact ⟨hB, hR, hS, hB_dil, hR_dil⟩

private theorem one_sub_prod_le (m : ℕ) (z : Fin m → ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hz : ∀ i, ‖z i - 1‖ ≤ ε) :
    ‖1 - ∏ i : Fin m, z i‖ ≤ (1 + ε) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    set P : ℂ := ∏ i : Fin m, z i.castSucc
    set w : ℂ := z (Fin.last m) - 1
    have hw : ‖w‖ ≤ ε := hz (Fin.last m)
    have hzm : z (Fin.last m) = 1 + w := by dsimp [w]; ring
    have hsplit : 1 - P * z (Fin.last m) = (1 - P) * (1 + w) - w := by
      rw [hzm]; ring
    have h1w : ‖(1 : ℂ) + w‖ ≤ 1 + ε := by
      calc ‖(1 : ℂ) + w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_add_le _ _
        _ ≤ 1 + ε := by rw [norm_one]; linarith
    have hP : ‖1 - P‖ ≤ (1 + ε) ^ m - 1 := ih (fun i => z i.castSucc) (fun i => hz i.castSucc)
    have hprod_le : ‖(1 - P) * (1 + w)‖ ≤ ((1 + ε) ^ m - 1) * (1 + ε) := by
      rw [norm_mul]
      exact mul_le_mul hP h1w (norm_nonneg _) (by
        have : (1 : ℝ) ≤ (1 + ε) ^ m := one_le_pow₀ (by linarith)
        linarith)
    calc ‖1 - P * z (Fin.last m)‖
        = ‖(1 - P) * (1 + w) - w‖ := by rw [hsplit]
      _ ≤ ‖(1 - P) * (1 + w)‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ ((1 + ε) ^ m - 1) * (1 + ε) + ε := add_le_add hprod_le hw
      _ = (1 + ε) ^ (m + 1) - 1 := by ring

private theorem local_prod_expansion_error (m : ℕ) (z : Fin m → ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hz : ∀ i, ‖z i - 1‖ ≤ ε) :
    ‖(1 + ∑ i : Fin m, (z i - 1)) - ∏ i : Fin m, z i‖ ≤
      (1 + ε) ^ m - 1 - (m : ℝ) * ε := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    set S : ℂ := ∑ i : Fin m, (z i.castSucc - 1)
    set P : ℂ := ∏ i : Fin m, z i.castSucc
    set w : ℂ := z (Fin.last m) - 1
    have hw : ‖w‖ ≤ ε := hz (Fin.last m)
    have hzm : z (Fin.last m) = 1 + w := by dsimp [w]; ring
    have hsplit : (1 + (S + w)) - P * z (Fin.last m) = ((1 + S) - P) + (1 - P) * w := by
      rw [hzm]; ring
    have hIH : ‖(1 + S) - P‖ ≤ (1 + ε) ^ m - 1 - (m : ℝ) * ε :=
      ih (fun i => z i.castSucc) (fun i => hz i.castSucc)
    have h1P : ‖1 - P‖ ≤ (1 + ε) ^ m - 1 :=
      one_sub_prod_le m (fun i => z i.castSucc) ε hε (fun i => hz i.castSucc)
    have hterm : ‖(1 - P) * w‖ ≤ ((1 + ε) ^ m - 1) * ε := by
      rw [norm_mul]
      exact mul_le_mul h1P hw (norm_nonneg _) (by
        have : (1 : ℝ) ≤ (1 + ε) ^ m := one_le_pow₀ (by linarith)
        linarith)
    calc ‖(1 + (S + w)) - P * z (Fin.last m)‖
        = ‖((1 + S) - P) + (1 - P) * w‖ := by rw [hsplit]
      _ ≤ ‖(1 + S) - P‖ + ‖(1 - P) * w‖ := norm_add_le _ _
      _ ≤ ((1 + ε) ^ m - 1 - (m : ℝ) * ε) + ((1 + ε) ^ m - 1) * ε := add_le_add hIH hterm
      _ = (1 + ε) ^ (m + 1) - 1 - ((m + 1 : ℕ) : ℝ) * ε := by push_cast; ring

private theorem contraction_prod_telescope {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (h : ∀ i ∈ s, ‖a i‖ ≤ 1 ∧ ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hx_ab := h x (Finset.mem_insert_self x s)
    have hs_ab : ∀ i ∈ s, ‖a i‖ ≤ 1 ∧ ‖b i‖ ≤ 1 :=
      fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hpa : ‖∏ i ∈ s, a i‖ ≤ 1 := by
      rw [norm_prod]
      exact real_prod_le_one s (fun i => ‖a i‖) (fun _ _ => norm_nonneg _)
        (fun i hi => (hs_ab i hi).1)
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    calc ‖a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i‖
        = ‖(a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ := by rw [hsplit]
      _ ≤ ‖(a x - b x) * ∏ i ∈ s, a i‖ + ‖b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ := norm_add_le _ _
      _ = ‖a x - b x‖ * ‖∏ i ∈ s, a i‖ + ‖b x‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖a x - b x‖ * 1 + 1 * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ := by
          gcongr
          exact hx_ab.2
      _ ≤ ‖a x - b x‖ + ∑ i ∈ s, ‖a i - b i‖ := by
          rw [mul_one, one_mul]
          linarith [ih hs_ab]

private theorem alternating_binomial_cancel (m : ℕ) (hm : 1 ≤ m) :
    ∑ I : Finset (Fin m), (-1 : ℂ) ^ (m - I.card) = 0 := by
  have h1 :
      ∑ I : Finset (Fin m), (-1 : ℂ) ^ (m - I.card) =
      ∑ I ∈ (Finset.univ : Finset (Fin m)).powerset, (-1 : ℂ) ^ (m - I.card) := by
    apply Finset.sum_congr
    · ext I; simp
    · intro _ _; rfl
  rw [h1, Finset.sum_powerset_apply_card (f := fun k => (-1 : ℂ) ^ (m - k))]
  simp only [Finset.card_univ, Fintype.card_fin]
  have hbin := add_pow (1 : ℂ) (-1 : ℂ) m
  have hlhs : ((1 : ℂ) + (-1 : ℂ)) ^ m = 0 := by
    rw [add_neg_cancel, zero_pow (by omega)]
  rw [hlhs] at hbin
  have hsum :
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * (-1 : ℂ) ^ (m - k) =
      ∑ k ∈ Finset.range (m + 1), (1 : ℂ) ^ k * (-1 : ℂ) ^ (m - k) * (m.choose k : ℂ) := by
    apply Finset.sum_congr rfl
    intro k _
    simp [mul_comm]
  simpa [nsmul_eq_mul] using hsum.trans hbin.symm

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
    (∀ m : ℕ, 1 ≤ m → ∑ I : Finset (Fin m), (-1 : ℂ) ^ (m - I.card) = 0) :=
  ⟨pretentious_pointwise_tri, pretentious_transfer, rademacher_unit_phase_lift,
    finite_deterministic_realization, local_padic_factor_bounds, centering_dilation,
    local_prod_expansion_error, fun _ => contraction_prod_telescope, alternating_binomial_cancel⟩

end BeattyChowlaElliott
