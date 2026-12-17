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
import BeattyChowlaElliott.ConsistencyWitnesses
import BeattyChowlaElliott.PeriodicMerging
import BeattyChowlaElliott.FrantzikinakisElliottAssembly
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.NumberTheory.Real.Irrational

/-!
# Target 11 — Multidimensional Weyl Equidistribution and `hper_prod`-Free Frantzikinakis Factorization

Proves `target11_weyl_equidistribution_and_hper_prod_free_frantzikinakis`:
1. Multidimensional Weyl equidistribution on `(AddCircle 1)^d` for any `QLinearIndepOne θ`
   and continuous `g : (Fin d → AddCircle 1) → ℂ`, via `UnitAddTorus.span_mFourier_closure_eq_top`
   and finite geometric character sums;
2. Unconditional joint periodic-function equidistribution along Beatty sequences (Eq. 5.20)
   for positive `QLinearIndepOne α`, arbitrary offsets `β`, and positive periods `Q_j ≥ 1`, via
   `ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto`, `Portmanteau`, and the
   open/closed circle-ball residue sandwich;
3. End-to-end `hper_prod`-free Frantzikinakis pretentious-branch factorization (Theorem 1.1(1)
   pretentious branch) from `FrantzikinakisIndepInput` via Targets 6 and 10, together with an
   irrational-slope consistency witness `nonempty_frantzikinakis_indep_input` (`α 0 = √2`).
-/

@[expose] public section

namespace BeattyChowlaElliott

open scoped BigOperators Topology ENNReal
open MeasureTheory Filter

/-! ### 1. Haar Probability Measure and Multidimensional Character Integrals -/

private lemma volume_unitAddCircle_eq_haar :
    (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

private lemma isProb_volume_unitAddCircle :
    IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
  rw [volume_unitAddCircle_eq_haar]
  infer_instance

private lemma isProb_volume_torus (d : ℕ) :
    IsProbabilityMeasure (volume : Measure (Fin d → AddCircle (1 : ℝ))) := by
  have : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
    isProb_volume_unitAddCircle
  change IsProbabilityMeasure (Measure.pi fun _ : Fin d => (volume : Measure (AddCircle (1 : ℝ))))
  infer_instance

private lemma integral_fourier_unitAddCircle (m : ℤ) :
    ∫ t : AddCircle (1 : ℝ), (fourier m t : ℂ) = if m = 0 then 1 else 0 := by
  have : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
    isProb_volume_unitAddCircle
  split_ifs with hm
  · subst hm
    simp
  · exact integral_eq_zero_of_add_right_eq_neg (μ := volume)
      (fourier_add_half_inv_index hm zero_lt_one)

private lemma integral_mFourier_torus {d : ℕ} (m : Fin d → ℤ) :
    ∫ x : Fin d → AddCircle (1 : ℝ), UnitAddTorus.mFourier m x = if m = 0 then 1 else 0 := by
  have hprod :
      ∫ x : Fin d → AddCircle (1 : ℝ), UnitAddTorus.mFourier m x =
        ∏ i : Fin d, ∫ t : AddCircle (1 : ℝ), (fourier (m i) t : ℂ) := by
    simpa [UnitAddTorus.mFourier] using
      (integral_fintype_prod_volume_eq_prod (ι := Fin d)
        (E := fun _ => AddCircle (1 : ℝ)) (𝕜 := ℂ) (fun i t => (fourier (m i) t : ℂ)))
  rw [hprod]
  split_ifs with hm
  · subst hm
    refine Finset.prod_eq_one (fun i _ => ?_)
    have h0 := integral_fourier_unitAddCircle 0
    simpa using h0
  · have hne : ∃ i : Fin d, m i ≠ 0 := by
      by_contra h
      push Not at h
      exact hm (funext h)
    rcases hne with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [integral_fourier_unitAddCircle (m i)]
    simp [hi]

/-! ### 2. Geometric Character Sums and Multidimensional Weyl Equidistribution -/

private lemma exp_two_pi_mul_ne_one_of_indep {d : ℕ} {θ : Fin d → ℝ}
    (hindep : QLinearIndepOne θ) {m : Fin d → ℤ} (hm : m ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin d, (m i : ℝ) * θ i : ℝ) : ℂ)) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hs : ((∑ i : Fin d, (m i : ℝ) * θ i : ℝ) : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc
      (2 * Real.pi * Complex.I : ℂ) * ((∑ i : Fin d, (m i : ℝ) * θ i : ℝ) : ℂ)
          = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
  have hsR : ∑ i : Fin d, (m i : ℝ) * θ i = (k : ℝ) := by
    exact_mod_cast hs
  have hlin : ((-k : ℤ) : ℝ) + ∑ i : Fin d, (m i : ℝ) * θ i = 0 := by
    push_cast
    linarith
  have hzero := (hindep (-k) m hlin).2
  exact hm (funext hzero)

private lemma mFourier_orbit_eq {d : ℕ} (θ γ : Fin d → ℝ) (m : Fin d → ℤ) (n : ℕ) :
    UnitAddTorus.mFourier m
        (fun i => (((n : ℝ) * θ i + γ i : ℝ) : AddCircle (1 : ℝ))) =
      (∏ i : Fin d, (fourier (m i) (γ i : AddCircle (1 : ℝ)) : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin d, (m i : ℝ) * θ i : ℝ) : ℂ))) ^ n := by
  have hterm : ∀ i : Fin d,
      (fourier (m i) ((((n : ℝ) * θ i + γ i : ℝ) : AddCircle (1 : ℝ))) : ℂ) =
        (fourier (m i) (γ i : AddCircle (1 : ℝ)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((m i : ℝ) * θ i : ℝ) : ℂ) * (n : ℂ)) := by
    intro i
    simp only [fourier_coe_apply]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    UnitAddTorus.mFourier m (fun i => (((n : ℝ) * θ i + γ i : ℝ) : AddCircle (1 : ℝ)))
        = ∏ i : Fin d,
            ((fourier (m i) (γ i : AddCircle (1 : ℝ)) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((m i : ℝ) * θ i : ℝ) : ℂ) * (n : ℂ))) := by
          simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
          exact Finset.prod_congr rfl (fun i _ => hterm i)
    _ = (∏ i : Fin d, (fourier (m i) (γ i : AddCircle (1 : ℝ)) : ℂ)) *
          ∏ i : Fin d, Complex.exp (2 * Real.pi * Complex.I * (((m i : ℝ) * θ i : ℝ) : ℂ) * (n : ℂ)) :=
          Finset.prod_mul_distrib
    _ = (∏ i : Fin d, (fourier (m i) (γ i : AddCircle (1 : ℝ)) : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin d, (m i : ℝ) * θ i : ℝ) : ℂ))) ^ n := by
          congr 1
          rw [← Complex.exp_sum, ← Complex.exp_nat_mul]
          congr 1
          push_cast
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by ring)

private lemma weyl_mFourier {d : ℕ} (θ γ : Fin d → ℝ) (hindep : QLinearIndepOne θ)
    (m : Fin d → ℤ) :
    Tendsto
      (fun X : ℕ => ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
        UnitAddTorus.mFourier m (fun i => (((n : ℝ) * θ i + γ i : ℝ) : AddCircle (1 : ℝ))))
      atTop (nhds (∫ x : Fin d → AddCircle (1 : ℝ), UnitAddTorus.mFourier m x)) := by
  rw [integral_mFourier_torus]
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    have hX0 : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [Finset.sum_const, Nat.card_Icc, hX0]
  · simp only [hm, ↓reduceIte]
    set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin d, (m i : ℝ) * θ i : ℝ) : ℂ))
    set c : ℂ := ∏ i : Fin d, (fourier (m i) (γ i : AddCircle (1 : ℝ)) : ℂ)
    have hz_ne : z ≠ 1 := exp_two_pi_mul_ne_one_of_indep hindep hm
    have hz_norm : ‖z‖ = 1 := by
      have harg : 2 * Real.pi * Complex.I * ((∑ i : Fin d, (m i : ℝ) * θ i : ℝ) : ℂ) =
          (((2 * Real.pi * ∑ i : Fin d, (m i : ℝ) * θ i : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [show z = Complex.exp _ from rfl, harg, Complex.norm_exp_ofReal_mul_I]
    have hc_norm : ‖c‖ = 1 := by
      simp only [c, norm_prod]
      refine Finset.prod_eq_one (fun i _ => ?_)
      rw [fourier_apply]
      exact Circle.norm_coe _
    have hbound : ∀ X : ℕ, 1 ≤ X →
        ‖((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
          UnitAddTorus.mFourier m (fun i => (((n : ℝ) * θ i + γ i : ℝ) : AddCircle (1 : ℝ)))‖ ≤
          (2 / ‖z - 1‖) / (X : ℝ) := by
      intro X hX
      have hsum : ∑ n ∈ Finset.Icc 1 X,
          UnitAddTorus.mFourier m (fun i => (((n : ℝ) * θ i + γ i : ℝ) : AddCircle (1 : ℝ))) =
          c * (z * ∑ k ∈ Finset.range X, z ^ k) := by
        calc
          ∑ n ∈ Finset.Icc 1 X,
              UnitAddTorus.mFourier m (fun i => (((n : ℝ) * θ i + γ i : ℝ) : AddCircle (1 : ℝ)))
              = ∑ n ∈ Finset.Icc 1 X, c * z ^ n := by
                refine Finset.sum_congr rfl (fun n _ => mFourier_orbit_eq θ γ m n)
          _ = c * ∑ n ∈ Finset.Icc 1 X, z ^ n := by rw [← Finset.mul_sum]
          _ = c * (z * ∑ k ∈ Finset.range X, z ^ k) := by
                congr 1
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
                · intro n hn
                  rw [Finset.mem_Icc] at hn
                  rw [Finset.mem_range]
                  omega
                · intro n₁ hn₁ n₂ hn₂ h
                  rw [Finset.mem_Icc] at hn₁ hn₂
                  omega
                · intro k hk
                  rw [Finset.mem_range] at hk
                  refine ⟨k + 1, ?_, by omega⟩
                  rw [Finset.mem_Icc]
                  omega
                · intro n hn
                  rw [Finset.mem_Icc] at hn
                  have : n = (n - 1) + 1 := by omega
                  conv_lhs => rw [this]
                  rw [pow_succ']
      rw [hsum, geom_sum_eq hz_ne]
      have hsub : ‖z ^ X - 1‖ ≤ 2 := by
        calc
          ‖z ^ X - 1‖ ≤ ‖z ^ X‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_pow, hz_norm, one_pow, norm_one]
          _ = 2 := by norm_num
      have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
      rw [norm_mul, norm_inv, Complex.norm_natCast, norm_mul, hc_norm, one_mul,
        norm_mul, hz_norm, one_mul, norm_div]
      rw [div_eq_mul_inv, inv_mul_eq_div]
      calc
        ‖z ^ X - 1‖ / ‖z - 1‖ / (X : ℝ) ≤ 2 / ‖z - 1‖ / (X : ℝ) := by
          gcongr
        _ = (2 / ‖z - 1‖) / (X : ℝ) := rfl
    have hlim : Tendsto (fun X : ℕ => (2 / ‖z - 1‖) / (X : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := 2 / ‖z - 1‖)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with X hX
    exact hbound X hX

private lemma weyl_continuous_torus {d : ℕ} (θ γ : Fin d → ℝ) (hindep : QLinearIndepOne θ)
    (g : (Fin d → AddCircle (1 : ℝ)) → ℂ) (hg : Continuous g) :
    Tendsto
      (fun X : ℕ => ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
        g (fun i => (((n : ℝ) * θ i + γ i : ℝ) : AddCircle (1 : ℝ))))
      atTop (nhds (∫ x : Fin d → AddCircle (1 : ℝ), g x)) := by
  have : IsProbabilityMeasure (volume : Measure (Fin d → AddCircle (1 : ℝ))) :=
    isProb_volume_torus d
  let orbit : ℕ → Fin d → AddCircle (1 : ℝ) :=
    fun n i => (((n : ℝ) * θ i + γ i : ℝ) : AddCircle (1 : ℝ))
  let avg : C(UnitAddTorus (Fin d), ℂ) → ℕ → ℂ :=
    fun f X => ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X, f (orbit n)
  -- First prove convergence on the linear span of `mFourier`.
  have hspan : ∀ p ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d))),
      Tendsto (avg p) atTop (nhds (∫ x : Fin d → AddCircle (1 : ℝ), p x)) := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨m, rfl⟩
      exact weyl_mFourier θ γ hindep m
    · simp only [avg, ContinuousMap.zero_apply, Finset.sum_const_zero, mul_zero, integral_zero]
      exact tendsto_const_nhds
    · intro p₁ p₂ _ _ hp₁ hp₂
      have hint₁ : Integrable (fun x : Fin d → AddCircle (1 : ℝ) => p₁ x) :=
        p₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint₂ : Integrable (fun x : Fin d → AddCircle (1 : ℝ) => p₂ x) :=
        p₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hfun : avg (p₁ + p₂) = fun X => avg p₁ X + avg p₂ X := by
        ext X
        simp [avg, Finset.sum_add_distrib, mul_add]
      rw [hfun]
      simpa [ContinuousMap.add_apply, integral_add hint₁ hint₂] using hp₁.add hp₂
    · intro a p₁ _ hp₁
      have hfun : avg (a • p₁) = fun X => a * avg p₁ X := by
        ext X
        simp [avg, smul_eq_mul, ← Finset.mul_sum]
        ring
      rw [hfun]
      simpa [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul] using
        tendsto_const_nhds.mul hp₁
  -- Extend to any continuous `g` by density of `span (range mFourier)` in `C(UnitAddTorus (Fin d), ℂ)`.
  let gC : C(UnitAddTorus (Fin d), ℂ) := ⟨g, hg⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense : gC ∈ closure
      (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d))) :
        Set C(UnitAddTorus (Fin d), ℂ)) := by
    have hmem : gC ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d)))).topologicalClosure := by
      rw [UnitAddTorus.span_mFourier_closure_eq_top]
      trivial
    exact hmem
  rw [Metric.mem_closure_iff] at hdense
  rcases hdense (ε / 3) (by linarith) with ⟨p, hp_mem, hp_dist⟩
  have hdiff_pt : ∀ x : Fin d → AddCircle (1 : ℝ), ‖g x - p x‖ ≤ ε / 3 := by
    intro x
    calc
      ‖g x - p x‖ = ‖(gC - p) x‖ := rfl
      _ ≤ ‖gC - p‖ := ContinuousMap.norm_coe_le_norm (gC - p) x
      _ = dist gC p := (dist_eq_norm gC p).symm
      _ ≤ ε / 3 := hp_dist.le
  have havg_p := (Metric.tendsto_atTop.mp (hspan p hp_mem)) (ε / 3) (by linarith)
  rcases havg_p with ⟨N, hN⟩
  refine ⟨max N 1, fun X hX => ?_⟩
  have hXN : N ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : ‖avg gC X - avg p X‖ ≤ ε / 3 := by
    have hsub : avg gC X - avg p X =
        ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X, (g (orbit n) - p (orbit n)) := by
      simp [avg, gC, ← mul_sub, Finset.sum_sub_distrib]
    rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
    calc
      (X : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 X, (g (orbit n) - p (orbit n))‖
          ≤ (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, ‖g (orbit n) - p (orbit n)‖ := by
            gcongr
            exact norm_sum_le _ _
      _ ≤ (X : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 X, (ε / 3) := by
            gcongr with n _
            exact hdiff_pt (orbit n)
      _ = ε / 3 := by
            simp [Finset.sum_const, Nat.card_Icc]
            field_simp [hXpos.ne']
  have h2 : ‖avg p X - ∫ x : Fin d → AddCircle (1 : ℝ), p x‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN X hXN
  have h3 : ‖(∫ x : Fin d → AddCircle (1 : ℝ), p x) -
      ∫ x : Fin d → AddCircle (1 : ℝ), g x‖ ≤ ε / 3 := by
    have hint_g : Integrable (fun x : Fin d → AddCircle (1 : ℝ) => g x) :=
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_p : Integrable (fun x : Fin d → AddCircle (1 : ℝ) => p x) :=
      p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hint_p hint_g]
    calc
      ‖∫ x : Fin d → AddCircle (1 : ℝ), (p x - g x)‖
          ≤ ∫ x : Fin d → AddCircle (1 : ℝ), ‖p x - g x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x : Fin d → AddCircle (1 : ℝ), (ε / 3) := by
            refine integral_mono ?_ (integrable_const _) (fun x => ?_)
            · exact (hint_p.sub hint_g).norm
            · rw [norm_sub_rev]
              exact hdiff_pt x
      _ = ε / 3 := by
            simp [integral_const]
  rw [dist_eq_norm]
  calc
    ‖avg gC X - ∫ x : Fin d → AddCircle (1 : ℝ), g x‖
        = ‖(avg gC X - avg p X) + (avg p X - ∫ x, p x) + ((∫ x, p x) - ∫ x, g x)‖ := by
          ring_nf
    _ ≤ ‖avg gC X - avg p X‖ + ‖avg p X - ∫ x, p x‖ + ‖(∫ x, p x) - ∫ x, g x‖ := by
          linarith [norm_add_le (avg gC X - avg p X) (avg p X - ∫ x : Fin d → AddCircle (1 : ℝ), p x),
            norm_add_le ((avg gC X - avg p X) + (avg p X - ∫ x : Fin d → AddCircle (1 : ℝ), p x))
              ((∫ x : Fin d → AddCircle (1 : ℝ), p x) - ∫ x : Fin d → AddCircle (1 : ℝ), g x)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ### 3. Scaled Independence, Residue Ball Sandwich, and Portmanteau Equidistribution (Eq. 5.20) -/

private lemma qLinearIndepOne_div {k : ℕ} {α : Fin k → ℝ} (hindep : QLinearIndepOne α)
    {Q : Fin k → ℕ} (hQ : ∀ j, 1 ≤ Q j) :
    QLinearIndepOne (fun j => α j / (Q j : ℝ)) := by
  intro c₀ c hlin
  set P : ℕ := ∏ i : Fin k, Q i
  have hP_pos : 0 < P := Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (by have := hQ i; omega))
  have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
  let coeff : Fin k → ℤ := fun j => c j * ((∏ i ∈ Finset.univ.erase j, Q i : ℕ) : ℤ)
  have hscaled : (((P : ℤ) * c₀ : ℤ) : ℝ) + ∑ j : Fin k, (coeff j : ℝ) * α j = 0 := by
    have hmul : (P : ℝ) * ((c₀ : ℝ) + ∑ j : Fin k, (c j : ℝ) * (α j / (Q j : ℝ))) = 0 := by
      rw [hlin, mul_zero]
    rw [mul_add, Finset.mul_sum] at hmul
    convert hmul using 2
    · push_cast; ring
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      have hQj_ne : (Q j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hQ j; omega)
      have hsplit : (P : ℝ) = (Q j : ℝ) * ((∏ i ∈ Finset.univ.erase j, Q i : ℕ) : ℝ) := by
        have hnat : P = Q j * ∏ i ∈ Finset.univ.erase j, Q i :=
          (Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ j)).symm
        exact_mod_cast hnat
      simp only [coeff, Int.cast_mul, Int.cast_natCast]
      rw [hsplit]
      field_simp [hQj_ne]
  have hres := hindep ((P : ℤ) * c₀) coeff hscaled
  constructor
  · exact (mul_eq_zero.mp hres.1).resolve_left (Int.ofNat_ne_zero.mpr hP_pos.ne')
  · intro j
    have hprod_pos : 0 < ∏ i ∈ Finset.univ.erase j, Q i :=
      Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (by have := hQ i; omega))
    exact (mul_eq_zero.mp (hres.2 j)).resolve_right (Int.ofNat_ne_zero.mpr hprod_pos.ne')

private lemma residue_of_mem_openBall {Q r : ℕ} (hQ : 1 ≤ Q) (hr : r < Q) {x : ℝ}
    (hmem : ((x / (Q : ℝ) : ℝ) : AddCircle (1 : ℝ)) ∈
      Metric.ball ((((r : ℝ) + 1 / 2) / (Q : ℝ) : ℝ) : AddCircle (1 : ℝ)) (1 / (2 * (Q : ℝ)))) :
    ⌊x⌋ % (Q : ℤ) = (r : ℤ) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Metric.mem_ball, dist_eq_norm] at hmem
  have hsub : ((x / (Q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
      ((((r : ℝ) + 1 / 2) / (Q : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
      (((x / (Q : ℝ) - ((r : ℝ) + 1 / 2) / (Q : ℝ) : ℝ) : AddCircle (1 : ℝ))) := by
    rw [QuotientAddGroup.mk_sub]
  rw [hsub, UnitAddCircle.norm_eq] at hmem
  set m : ℤ := round (x / (Q : ℝ) - ((r : ℝ) + 1 / 2) / (Q : ℝ))
  have habs := abs_lt.mp hmem
  have hmul_l : -(1 / 2 : ℝ) < x - ((r : ℝ) + 1 / 2) - (m : ℝ) * (Q : ℝ) := by
    have := mul_lt_mul_of_pos_right habs.1 hQpos
    field_simp [hQpos.ne'] at this ⊢
    linarith
  have hmul_u : x - ((r : ℝ) + 1 / 2) - (m : ℝ) * (Q : ℝ) < 1 / 2 := by
    have := mul_lt_mul_of_pos_right habs.2 hQpos
    field_simp [hQpos.ne'] at this ⊢
    linarith
  have hfloor : ⌊x⌋ = m * (Q : ℤ) + (r : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [hfloor, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg r) (by exact_mod_cast hr)]

private lemma mem_closedBall_of_residue {Q r : ℕ} (hQ : 1 ≤ Q) (hr : r < Q) {x : ℝ}
    (hres : ⌊x⌋ % (Q : ℤ) = (r : ℤ)) :
    ((x / (Q : ℝ) : ℝ) : AddCircle (1 : ℝ)) ∈
      Metric.closedBall ((((r : ℝ) + 1 / 2) / (Q : ℝ) : ℝ) : AddCircle (1 : ℝ)) (1 / (2 * (Q : ℝ))) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  set m : ℤ := ⌊x⌋ / (Q : ℤ)
  have hdiv : ⌊x⌋ = (Q : ℤ) * m + (r : ℤ) := by
    have h := Int.mul_ediv_add_emod ⌊x⌋ (Q : ℤ)
    rw [hres] at h
    exact h.symm
  have hx_lo : ((Q : ℤ) * m + (r : ℤ) : ℝ) ≤ x := by
    have := Int.floor_le x
    rw [hdiv] at this
    exact_mod_cast this
  have hx_hi : x < ((Q : ℤ) * m + (r : ℤ) : ℝ) + 1 := by
    have := Int.lt_floor_add_one x
    rw [hdiv] at this
    exact_mod_cast this
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsub : ((x / (Q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
      ((((r : ℝ) + 1 / 2) / (Q : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
      (((x / (Q : ℝ) - ((r : ℝ) + 1 / 2) / (Q : ℝ) - (m : ℝ) : ℝ) : AddCircle (1 : ℝ))) := by
    rw [← QuotientAddGroup.mk_sub]
    symm
    rw [QuotientAddGroup.eq]
    have : -(x / (Q : ℝ) - ((r : ℝ) + 1 / 2) / (Q : ℝ) - (m : ℝ)) +
        (x / (Q : ℝ) - ((r : ℝ) + 1 / 2) / (Q : ℝ)) = (m : ℝ) := by ring
    rw [this]
    exact ⟨m, by simp⟩
  rw [hsub, UnitAddCircle.norm_eq]
  set u : ℝ := x / (Q : ℝ) - ((r : ℝ) + 1 / 2) / (Q : ℝ) - (m : ℝ)
  have hu_le : |u| ≤ 1 / (2 * (Q : ℝ)) := by
    rw [abs_le]
    have h1 : -(1 / 2 : ℝ) ≤ x - ((r : ℝ) + 1 / 2) - (m : ℝ) * (Q : ℝ) := by
      push_cast at hx_lo; linarith
    have h2 : x - ((r : ℝ) + 1 / 2) - (m : ℝ) * (Q : ℝ) ≤ 1 / 2 := by
      push_cast at hx_hi; linarith
    constructor
    · have := div_le_div_of_nonneg_right h1 hQpos.le
      simp only [u]
      field_simp [hQpos.ne'] at this ⊢
      linarith
    · have := div_le_div_of_nonneg_right h2 hQpos.le
      simp only [u]
      field_simp [hQpos.ne'] at this ⊢
      linarith
  by_cases hQ1 : Q = 1
  · subst hQ1
    simpa using abs_sub_round u
  · have hQge2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 2 ≤ Q by omega)
    have hu_lt : |u| < 1 / 2 := by
      have : 1 / (2 * (Q : ℝ)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact lt_of_le_of_lt hu_le this
    have hround0 : round u = 0 := by
      have hru := abs_sub_round u
      have habs_r : |(round u : ℝ)| < 1 := by
        calc
          |(round u : ℝ)| = |u - (u - (round u : ℝ))| := by ring_nf
          _ ≤ |u| + |u - (round u : ℝ)| := abs_sub _ _
          _ < 1 / 2 + 1 / 2 := by linarith
          _ = 1 := by norm_num
      have hr_int : |round u| < 1 := by exact_mod_cast habs_r
      rw [abs_lt] at hr_int
      omega
    simpa [hround0] using hu_le

private lemma residue_box_volume {k : ℕ} (Q r : Fin k → ℕ) (hQ : ∀ j, 1 ≤ Q j) :
    let c : Fin k → AddCircle (1 : ℝ) :=
      fun j => ((((r j : ℝ) + 1 / 2) / (Q j : ℝ) : ℝ) : AddCircle (1 : ℝ))
    let ρ : Fin k → ℝ := fun j => 1 / (2 * (Q j : ℝ))
    volume (Set.univ.pi (fun j => Metric.ball (c j) (ρ j))) =
      ENNReal.ofReal (∏ j : Fin k, (Q j : ℝ)⁻¹) ∧
    volume (Set.univ.pi (fun j => Metric.closedBall (c j) (ρ j))) =
      ENNReal.ofReal (∏ j : Fin k, (Q j : ℝ)⁻¹) := by
  intro c ρ
  have hcoord : ∀ j : Fin k,
      volume (Metric.closedBall (c j) (ρ j)) = ENNReal.ofReal ((Q j : ℝ)⁻¹) ∧
      volume (Metric.ball (c j) (ρ j)) = ENNReal.ofReal ((Q j : ℝ)⁻¹) := by
    intro j
    have hQpos : (0 : ℝ) < (Q j : ℝ) := Nat.cast_pos.mpr (by have := hQ j; omega)
    have hQge1 : (1 : ℝ) ≤ (Q j : ℝ) := by exact_mod_cast hQ j
    have h2ρ : 2 * ρ j = (Q j : ℝ)⁻¹ := by
      simp only [ρ]
      field_simp [hQpos.ne']
    have hinv_le : (Q j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQge1
    have hcl : volume (Metric.closedBall (c j) (ρ j)) = ENNReal.ofReal ((Q j : ℝ)⁻¹) := by
      rw [AddCircle.volume_closedBall, h2ρ, min_eq_right hinv_le]
    have hop : volume (Metric.ball (c j) (ρ j)) = volume (Metric.closedBall (c j) (ρ j)) :=
      (measure_congr AddCircle.closedBall_ae_eq_ball).symm
    exact ⟨hcl, hop.trans hcl⟩
  have hpi_open : volume (Set.univ.pi (fun j => Metric.ball (c j) (ρ j))) =
      ∏ j : Fin k, volume (Metric.ball (c j) (ρ j)) := by
    change Measure.pi (fun _ : Fin k => (volume : Measure (AddCircle (1 : ℝ)))) _ = _
    exact Measure.pi_pi _ _
  have hpi_closed : volume (Set.univ.pi (fun j => Metric.closedBall (c j) (ρ j))) =
      ∏ j : Fin k, volume (Metric.closedBall (c j) (ρ j)) := by
    change Measure.pi (fun _ : Fin k => (volume : Measure (AddCircle (1 : ℝ)))) _ = _
    exact Measure.pi_pi _ _
  have hprod_ofReal : ∏ j : Fin k, ENNReal.ofReal ((Q j : ℝ)⁻¹) =
      ENNReal.ofReal (∏ j : Fin k, (Q j : ℝ)⁻¹) :=
    (ENNReal.ofReal_prod_of_nonneg (fun j _ => by positivity)).symm
  constructor
  · rw [hpi_open, ← hprod_ofReal]
    exact Finset.prod_congr rfl (fun j _ => (hcoord j).2)
  · rw [hpi_closed, ← hprod_ofReal]
    exact Finset.prod_congr rfl (fun j _ => (hcoord j).1)

private lemma empirical_measure_tendsto {k : ℕ} (θ γ : Fin k → ℝ) (hindep : QLinearIndepOne θ) :
    let Ω := Fin k → AddCircle (1 : ℝ)
    let orbit : ℕ → Ω := fun n j => (((n : ℝ) * θ j + γ j : ℝ) : AddCircle (1 : ℝ))
    let μs : ℕ → ProbabilityMeasure Ω := fun X =>
      if hX : 1 ≤ X then
        ⟨((X : ℝ≥0∞)⁻¹) • ∑ n ∈ Finset.Icc 1 X, Measure.dirac (orbit n), by
          constructor
          simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
            Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
            Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one,
            smul_eq_mul]
          exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top X)⟩
      else
        (⟨volume, isProb_volume_torus k⟩ : ProbabilityMeasure Ω)
    Tendsto μs atTop (nhds (⟨volume, isProb_volume_torus k⟩ : ProbabilityMeasure Ω)) := by
  intro Ω orbit μs
  have : IsProbabilityMeasure (volume : Measure Ω) := isProb_volume_torus k
  let μ₀ : ProbabilityMeasure Ω := ⟨volume, isProb_volume_torus k⟩
  change Tendsto μs atTop (nhds μ₀)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro f
  have hweyl := weyl_continuous_torus θ γ hindep (fun x => f x) f.continuous
  refine hweyl.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hμ : (μs X : Measure Ω) =
      ((X : ℝ≥0∞)⁻¹) • ∑ n ∈ Finset.Icc 1 X, Measure.dirac (orbit n) := by
    simp [μs, hX]
  rw [hμ, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun n _ => f.integrable (μ := Measure.dirac (orbit n)))]
  simp only [integral_dirac, Complex.real_smul, orbit]
  push_cast
  rfl

private lemma residue_frequency_tendsto {k : ℕ} (α β : Fin k → ℝ) (Q r : Fin k → ℕ)
    (hindep : QLinearIndepOne α) (hQ : ∀ j, 1 ≤ Q j) (hr : ∀ j, r j < Q j) :
    Tendsto
      (fun X : ℕ =>
        ((X : ℝ)⁻¹) * (((Finset.Icc 1 X).filter
          (fun n : ℕ => ∀ j : Fin k, ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) = (r j : ℤ))).card : ℝ))
      atTop (nhds (∏ j : Fin k, (Q j : ℝ)⁻¹)) := by
  let Ω := Fin k → AddCircle (1 : ℝ)
  let θ : Fin k → ℝ := fun j => α j / (Q j : ℝ)
  let γ : Fin k → ℝ := fun j => β j / (Q j : ℝ)
  let orbit : ℕ → Ω := fun n j => (((n : ℝ) * θ j + γ j : ℝ) : AddCircle (1 : ℝ))
  have hindep' : QLinearIndepOne θ := qLinearIndepOne_div hindep hQ
  have : IsProbabilityMeasure (volume : Measure Ω) := isProb_volume_torus k
  let μs : ℕ → ProbabilityMeasure Ω := fun X =>
    if hX : 1 ≤ X then
      ⟨((X : ℝ≥0∞)⁻¹) • ∑ n ∈ Finset.Icc 1 X, Measure.dirac (orbit n), by
        constructor
        simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
          Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
          Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one,
          smul_eq_mul]
        exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top X)⟩
    else
      (⟨volume, isProb_volume_torus k⟩ : ProbabilityMeasure Ω)
  have hμ_lim : Tendsto μs atTop (nhds (⟨volume, isProb_volume_torus k⟩ : ProbabilityMeasure Ω)) :=
    empirical_measure_tendsto θ γ hindep'
  let c : Fin k → AddCircle (1 : ℝ) :=
    fun j => ((((r j : ℝ) + 1 / 2) / (Q j : ℝ) : ℝ) : AddCircle (1 : ℝ))
  let ρ : Fin k → ℝ := fun j => 1 / (2 * (Q j : ℝ))
  let G : Set Ω := Set.univ.pi (fun j => Metric.ball (c j) (ρ j))
  let F : Set Ω := Set.univ.pi (fun j => Metric.closedBall (c j) (ρ j))
  have hG_open : IsOpen G := isOpen_set_pi Set.finite_univ (fun j _ => Metric.isOpen_ball)
  have hF_closed : IsClosed F := isClosed_set_pi (fun j _ => Metric.isClosed_closedBall)
  have hvol := residue_box_volume Q r hQ
  have hG_vol : (volume : Measure Ω) G = ENNReal.ofReal (∏ j : Fin k, (Q j : ℝ)⁻¹) := hvol.1
  have hF_vol : (volume : Measure Ω) F = ENNReal.ofReal (∏ j : Fin k, (Q j : ℝ)⁻¹) := hvol.2
  have horbit_eq : ∀ (n : ℕ) (j : Fin k),
      orbit n j = (((α j * (n : ℝ) + β j) / (Q j : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
    intro n j
    simp only [orbit, θ, γ]
    congr 1
    ring
  -- Compare empirical count with `μs X G` and `μs X F` for `X ≥ 1`.
  let freqENN : ℕ → ℝ≥0∞ := fun X =>
    ENNReal.ofReal
      (((X : ℝ)⁻¹) * (((Finset.Icc 1 X).filter
        (fun n : ℕ => ∀ j : Fin k, ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) = (r j : ℤ))).card : ℝ))
  have hsand_lo : ∀ X ≥ 1, (μs X : Measure Ω) G ≤ freqENN X := by
    intro X hX
    have hμ : (μs X : Measure Ω) =
        ((X : ℝ≥0∞)⁻¹) • ∑ n ∈ Finset.Icc 1 X, Measure.dirac (orbit n) := by
      simp [μs, hX]
    rw [hμ, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
    have hsum_le :
        ∑ n ∈ Finset.Icc 1 X, Measure.dirac (orbit n) G ≤
          (((Finset.Icc 1 X).filter
            (fun n : ℕ => ∀ j : Fin k, ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) = (r j : ℤ))).card : ℝ≥0∞) := by
      calc
        ∑ n ∈ Finset.Icc 1 X, Measure.dirac (orbit n) G
            = ∑ n ∈ Finset.Icc 1 X, G.indicator (fun _ => (1 : ℝ≥0∞)) (orbit n) := by
              refine Finset.sum_congr rfl (fun n _ => Measure.dirac_apply' _ hG_open.measurableSet)
        _ ≤ ∑ n ∈ Finset.Icc 1 X,
              (if ∀ j : Fin k, ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) = (r j : ℤ) then (1 : ℝ≥0∞) else 0) := by
              refine Finset.sum_le_sum (fun n _ => ?_)
              by_cases hmem : orbit n ∈ G
              · have hcond : ∀ j : Fin k, ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) = (r j : ℤ) := by
                  intro j
                  have hj : orbit n j ∈ Metric.ball (c j) (ρ j) := hmem j (Set.mem_univ j)
                  rw [horbit_eq n j] at hj
                  exact residue_of_mem_openBall (hQ j) (hr j) hj
                simp [Set.indicator_of_mem hmem, hcond]
              · simp [Set.indicator_of_notMem hmem]
        _ = (((Finset.Icc 1 X).filter
              (fun n : ℕ => ∀ j : Fin k, ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) = (r j : ℤ))).card : ℝ≥0∞) := by
              rw [Finset.sum_boole]
    calc
      (X : ℝ≥0∞)⁻¹ * ∑ n ∈ Finset.Icc 1 X, Measure.dirac (orbit n) G
          ≤ (X : ℝ≥0∞)⁻¹ *
              (((Finset.Icc 1 X).filter
                (fun n : ℕ => ∀ j : Fin k, ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) = (r j : ℤ))).card : ℝ≥0∞) := by
            gcongr
      _ = freqENN X := by
            simp only [freqENN]
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (by omega)),
              ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hsand_hi : ∀ X ≥ 1, freqENN X ≤ (μs X : Measure Ω) F := by
    intro X hX
    have hμ : (μs X : Measure Ω) =
        ((X : ℝ≥0∞)⁻¹) • ∑ n ∈ Finset.Icc 1 X, Measure.dirac (orbit n) := by
      simp [μs, hX]
    rw [hμ, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
    have hle_sum :
        (((Finset.Icc 1 X).filter
          (fun n : ℕ => ∀ j : Fin k, ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) = (r j : ℤ))).card : ℝ≥0∞) ≤
          ∑ n ∈ Finset.Icc 1 X, Measure.dirac (orbit n) F := by
      calc
        (((Finset.Icc 1 X).filter
            (fun n : ℕ => ∀ j : Fin k, ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) = (r j : ℤ))).card : ℝ≥0∞)
            = ∑ n ∈ Finset.Icc 1 X,
                (if ∀ j : Fin k, ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) = (r j : ℤ) then (1 : ℝ≥0∞) else 0) := by
              rw [Finset.sum_boole]
        _ ≤ ∑ n ∈ Finset.Icc 1 X, F.indicator (fun _ => (1 : ℝ≥0∞)) (orbit n) := by
              refine Finset.sum_le_sum (fun n _ => ?_)
              by_cases hcond : ∀ j : Fin k, ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) = (r j : ℤ)
              · have hmem : orbit n ∈ F := by
                  intro j _
                  rw [horbit_eq n j]
                  exact mem_closedBall_of_residue (hQ j) (hr j) (hcond j)
                simp [hcond, Set.indicator_of_mem hmem]
              · simp [hcond]
        _ = ∑ n ∈ Finset.Icc 1 X, Measure.dirac (orbit n) F := by
              refine Finset.sum_congr rfl (fun n _ => (Measure.dirac_apply' _ hF_closed.measurableSet).symm)
    calc
      freqENN X
          = (X : ℝ≥0∞)⁻¹ *
              (((Finset.Icc 1 X).filter
                (fun n : ℕ => ∀ j : Fin k, ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) = (r j : ℤ))).card : ℝ≥0∞) := by
            simp only [freqENN]
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (by omega)),
              ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      _ ≤ (X : ℝ≥0∞)⁻¹ * ∑ n ∈ Finset.Icc 1 X, Measure.dirac (orbit n) F := by gcongr
  have hliminf : ENNReal.ofReal (∏ j : Fin k, (Q j : ℝ)⁻¹) ≤ liminf freqENN atTop := by
    calc
      ENNReal.ofReal (∏ j : Fin k, (Q j : ℝ)⁻¹) = (volume : Measure Ω) G := hG_vol.symm
      _ ≤ liminf (fun X => (μs X : Measure Ω) G) atTop :=
            ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ_lim hG_open
      _ ≤ liminf freqENN atTop := by
            refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
            filter_upwards [eventually_ge_atTop 1] with X hX
            exact hsand_lo X hX
  have hlimsup : limsup freqENN atTop ≤ ENNReal.ofReal (∏ j : Fin k, (Q j : ℝ)⁻¹) := by
    calc
      limsup freqENN atTop
          ≤ limsup (fun X => (μs X : Measure Ω) F) atTop := by
            refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
            filter_upwards [eventually_ge_atTop 1] with X hX
            exact hsand_hi X hX
      _ ≤ (volume : Measure Ω) F :=
            ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ_lim hF_closed
      _ = ENNReal.ofReal (∏ j : Fin k, (Q j : ℝ)⁻¹) := hF_vol
  have hENN_tendsto : Tendsto freqENN atTop (nhds (ENNReal.ofReal (∏ j : Fin k, (Q j : ℝ)⁻¹))) :=
    tendsto_of_le_liminf_of_limsup_le hliminf hlimsup
  have htoReal := (ENNReal.tendsto_toReal (ENNReal.ofReal_ne_top)).comp hENN_tendsto
  have hprod_nn : 0 ≤ ∏ j : Fin k, (Q j : ℝ)⁻¹ :=
    Finset.prod_nonneg (fun j _ => by positivity)
  rw [ENNReal.toReal_ofReal hprod_nn] at htoReal
  refine htoReal.congr (fun X => ?_)
  simp only [Function.comp_apply, freqENN]
  exact ENNReal.toReal_ofReal (by positivity)

private lemma periodic_eval_eq_rep {Q : ℕ} {U : ℕ → ℂ} (hQ : 1 ≤ Q)
    (hU : ∀ m, 1 ≤ m → U (m + Q) = U m) {n : ℕ} (hn : 1 ≤ n) :
    U n = U (if n % Q = 0 then Q else n % Q) := by
  have hshift : ∀ q m, 1 ≤ m → U (m + q * Q) = U m := by
    intro q
    induction q with
    | zero => intro m _; simp
    | succ q ih =>
        intro m hm
        have h1 : m + (q + 1) * Q = (m + q * Q) + Q := by ring
        rw [h1, hU (m + q * Q) (by omega), ih m hm]
  by_cases hmod : n % Q = 0
  · simp only [hmod, ↓reduceIte]
    have hdiv : Q ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases hdiv with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by
      by_contra h
      push Not at h
      have : q = 0 := by omega
      subst this
      omega
    have hn_eq : n = Q + (q - 1) * Q := by
      rw [hq]
      calc
        Q * q = Q * (1 + (q - 1)) := by congr 1; omega
        _ = Q + (q - 1) * Q := by ring
    conv_lhs => rw [hn_eq]
    exact hshift (q - 1) Q hQ
  · simp only [hmod, ↓reduceIte]
    have hmod_pos : 1 ≤ n % Q := by omega
    have hn_eq : n = n % Q + (n / Q) * Q := by
      have := (Nat.div_add_mod n Q).symm
      linarith [mul_comm Q (n / Q)]
    conv_lhs => rw [hn_eq]
    exact hshift (n / Q) (n % Q) hmod_pos

private lemma joint_periodic_beatty_tendsto {k : ℕ} (α β : Fin k → ℝ) (Q : Fin k → ℕ)
    (U : Fin k → ℕ → ℂ) (hα : ∀ j, 0 < α j) (hindep : QLinearIndepOne α)
    (hQ : ∀ j, 1 ≤ Q j) (hU : ∀ j m, 1 ≤ m → U j (m + Q j) = U j m) :
    Tendsto
      (fun X : ℕ => ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
        ∏ j : Fin k, U j (beattyPos (α j) (β j) (fun _ => 0) n))
      atTop
      (nhds (∏ j : Fin k, (((Q j : ℂ)⁻¹) * ∑ r ∈ Finset.Icc 1 (Q j), U j r))) := by
  -- Find a threshold `N₀` above which every `⌊α j * n + β j⌋ ≥ 1`.
  have hpos_all : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ j : Fin k, 1 ≤ ⌊α j * (n : ℝ) + β j⌋ := by
    have hper : ∀ j : Fin k, ∃ N : ℕ, ∀ n ≥ N, 1 ≤ ⌊α j * (n : ℝ) + β j⌋ := by
      intro j
      refine ⟨Nat.ceil ((1 - β j) / α j) + 1, fun n hn => ?_⟩
      rw [Int.le_floor]
      have hαj : 0 < α j := hα j
      have hceil : (1 - β j) / α j ≤ (n : ℝ) := by
        calc
          (1 - β j) / α j ≤ (Nat.ceil ((1 - β j) / α j) : ℝ) := Nat.le_ceil _
          _ ≤ (n : ℝ) := by exact_mod_cast (show Nat.ceil ((1 - β j) / α j) ≤ n by omega)
      have hmul := mul_le_mul_of_nonneg_left hceil hαj.le
      rw [mul_div_cancel₀ _ hαj.ne'] at hmul
      push_cast
      linarith
    choose N hN using hper
    refine ⟨Finset.univ.sup N, fun n hn j => hN j n (le_trans (Finset.le_sup (Finset.mem_univ j)) hn)⟩
  rcases hpos_all with ⟨N₀, hN₀⟩
  let Rbox : Finset (Fin k → ℕ) := Fintype.piFinset (fun j => Finset.range (Q j))
  let rep : (j : Fin k) → ℕ → ℕ := fun j r => if r = 0 then Q j else r
  let valR : (Fin k → ℕ) → ℂ := fun r => ∏ j : Fin k, U j (rep j (r j))
  -- Exact decomposition of the residue-weighted sum.
  let mainAvg : ℕ → ℂ := fun X =>
    ∑ r ∈ Rbox,
      ((((X : ℝ)⁻¹) * (((Finset.Icc 1 X).filter
        (fun n : ℕ => ∀ j : Fin k, ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) = (r j : ℤ))).card : ℝ) : ℝ) : ℂ) *
        valR r
  have hmain_lim : Tendsto mainAvg atTop
      (nhds (∑ r ∈ Rbox, (((∏ j : Fin k, (Q j : ℝ)⁻¹) : ℝ) : ℂ) * valR r)) := by
    refine tendsto_finsetSum Rbox (fun r hr => ?_)
    have hr_lt : ∀ j : Fin k, r j < Q j := fun j =>
      Finset.mem_range.mp ((Fintype.mem_piFinset.mp hr) j)
    have hfreq := residue_frequency_tendsto α β Q r hindep hQ hr_lt
    exact ((Complex.continuous_ofReal.tendsto _).comp hfreq).mul tendsto_const_nhds
  have htarget_eq :
      ∑ r ∈ Rbox, (((∏ j : Fin k, (Q j : ℝ)⁻¹) : ℝ) : ℂ) * valR r =
        ∏ j : Fin k, (((Q j : ℂ)⁻¹) * ∑ r ∈ Finset.Icc 1 (Q j), U j r) := by
    calc
      ∑ r ∈ Rbox, (((∏ j : Fin k, (Q j : ℝ)⁻¹) : ℝ) : ℂ) * valR r
          = ∑ r ∈ Rbox, ∏ j : Fin k, (((Q j : ℂ)⁻¹) * U j (rep j (r j))) := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            simp only [valR]
            push_cast
            rw [← Finset.prod_mul_distrib]
      _ = ∏ j : Fin k, ∑ r ∈ Finset.range (Q j), (((Q j : ℂ)⁻¹) * U j (rep j r)) := by
            exact (Finset.prod_univ_sum (fun j => Finset.range (Q j))
              (fun j r => ((Q j : ℂ)⁻¹) * U j (rep j r))).symm
      _ = ∏ j : Fin k, (((Q j : ℂ)⁻¹) * ∑ r ∈ Finset.Icc 1 (Q j), U j r) := by
            refine Finset.prod_congr rfl (fun j _ => ?_)
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_bij (fun r _ => rep j r) ?_ ?_ ?_ ?_
            · intro r hr
              rw [Finset.mem_range] at hr
              rw [Finset.mem_Icc]
              have hQj := hQ j
              by_cases h0 : r = 0
              · simp [rep, h0, hQj]
              · simp [rep, h0]; omega
            · intro r₁ hr₁ r₂ hr₂ h
              rw [Finset.mem_range] at hr₁ hr₂
              by_cases h1 : r₁ = 0 <;> by_cases h2 : r₂ = 0
              · omega
              · simp [rep, h1, h2] at h; omega
              · simp [rep, h1, h2] at h; omega
              · simpa [rep, h1, h2] using h
            · intro m hm
              rw [Finset.mem_Icc] at hm
              by_cases hmQ : m = Q j
              · refine ⟨0, Finset.mem_range.mpr (by have := hQ j; omega), ?_⟩
                simp [rep, hmQ]
              · refine ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
                have hm0 : m ≠ 0 := by omega
                simp [rep, hm0]
            · intro r _; rfl
  rw [htarget_eq] at hmain_lim
  -- Show the difference between the actual Beatty average and `mainAvg` is `O(N₀ / X) → 0`.
  have hmain_rewrite : ∀ X : ℕ,
      mainAvg X = ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
        valR (fun j => (⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ)).toNat) := by
    intro X
    let res : ℕ → Fin k → ℕ := fun n j => (⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ)).toNat
    have hres_mem : ∀ n, res n ∈ Rbox := by
      intro n
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_range]
      have hQj_pos : (0 : ℤ) < (Q j : ℤ) := by exact_mod_cast (by have := hQ j; omega : 0 < Q j)
      have hlt : ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) < (Q j : ℤ) := Int.emod_lt_of_pos _ hQj_pos
      have hnn : 0 ≤ ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) := Int.emod_nonneg _ hQj_pos.ne'
      have hto : ((res n j : ℕ) : ℤ) = ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) :=
        Int.toNat_of_nonneg hnn
      omega
    have hres_eq : ∀ n (r : Fin k → ℕ), r ∈ Rbox →
        (res n = r ↔ ∀ j : Fin k, ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) = (r j : ℤ)) := by
      intro n r _
      have hQj_pos : ∀ j, (0 : ℤ) < (Q j : ℤ) := fun j =>
        by exact_mod_cast (by have := hQ j; omega : 0 < Q j)
      constructor
      · intro h j
        have hj : (⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ)).toNat = r j := congrFun h j
        have hnn : 0 ≤ ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) := Int.emod_nonneg _ (hQj_pos j).ne'
        omega
      · intro h
        ext j
        simp [res, h j]
    have hfiber : ∑ n ∈ Finset.Icc 1 X, valR (res n) =
        ∑ r ∈ Rbox,
          (((Finset.Icc 1 X).filter
            (fun n : ℕ => ∀ j : Fin k, ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) = (r j : ℤ))).card : ℂ) *
            valR r := by
      calc
        ∑ n ∈ Finset.Icc 1 X, valR (res n)
            = ∑ r ∈ Rbox, ∑ n ∈ (Finset.Icc 1 X).filter (fun n => res n = r), valR (res n) := by
              exact (Finset.sum_fiberwise_of_maps_to (fun n _ => hres_mem n) _).symm
        _ = ∑ r ∈ Rbox,
              (((Finset.Icc 1 X).filter
                (fun n : ℕ => ∀ j : Fin k, ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) = (r j : ℤ))).card : ℂ) *
                valR r := by
              refine Finset.sum_congr rfl (fun r hr => ?_)
              have hflt : (Finset.Icc 1 X).filter (fun n => res n = r) =
                  (Finset.Icc 1 X).filter
                    (fun n : ℕ => ∀ j : Fin k, ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) = (r j : ℤ)) := by
                ext n
                simp [hres_eq n r hr]
              rw [Finset.sum_congr rfl (fun n hn => by
                rw [(Finset.mem_filter.mp hn).2]), Finset.sum_const, nsmul_eq_mul, hflt]
    rw [hfiber, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    push_cast
    ring
  -- For `n ≥ N₀`, the summands agree identically.
  have hagree : ∀ n ≥ N₀,
      ∏ j : Fin k, U j (beattyPos (α j) (β j) (fun _ => 0) n) =
        valR (fun j => (⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ)).toNat) := by
    intro n hn
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have hfl : 1 ≤ ⌊α j * (n : ℝ) + β j⌋ := hN₀ n hn j
    have hb_eq : beattyPos (α j) (β j) (fun _ => 0) n = ⌊α j * (n : ℝ) + β j⌋.toNat := by
      simp [beattyPos, perturbedBeatty]
    have hb_pos : 1 ≤ beattyPos (α j) (β j) (fun _ => 0) n := by
      rw [hb_eq]; omega
    rw [periodic_eval_eq_rep (hQ j) (hU j) hb_pos]
    congr 1
    have hmod_eq : beattyPos (α j) (β j) (fun _ => 0) n % Q j =
        (⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ)).toNat := by
      rw [hb_eq]
      have hQj_pos : (0 : ℤ) < (Q j : ℤ) := by exact_mod_cast (by have := hQ j; omega : 0 < Q j)
      have h1 : (⌊α j * (n : ℝ) + β j⌋.toNat : ℤ) = ⌊α j * (n : ℝ) + β j⌋ := by omega
      have h2 : ((⌊α j * (n : ℝ) + β j⌋.toNat % Q j : ℕ) : ℤ) =
          ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) := by
        rw [← h1]
        exact_mod_cast Int.natCast_emod _ _
      have hnn : 0 ≤ ⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ) := Int.emod_nonneg _ hQj_pos.ne'
      omega
    simp [rep, hmod_eq]
  -- Bound the finite discrepancy for `n < N₀`.
  let M_disc : ℝ := ∑ n ∈ Finset.range N₀,
    ‖(∏ j : Fin k, U j (beattyPos (α j) (β j) (fun _ => 0) n)) -
      valR (fun j => (⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ)).toNat)‖
  have hdiff_zero : Tendsto
      (fun X : ℕ =>
        (((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
          ∏ j : Fin k, U j (beattyPos (α j) (β j) (fun _ => 0) n)) - mainAvg X)
      atTop (nhds 0) := by
    have hlim_M : Tendsto (fun X : ℕ => M_disc / (X : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := M_disc)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm' ?_ hlim_M
    filter_upwards [eventually_ge_atTop 1] with X hX
    rw [hmain_rewrite X, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
      Complex.norm_natCast, inv_mul_eq_div]
    have hsum_le :
        ‖∑ n ∈ Finset.Icc 1 X,
            ((∏ j : Fin k, U j (beattyPos (α j) (β j) (fun _ => 0) n)) -
              valR (fun j => (⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ)).toNat))‖ ≤ M_disc := by
      calc
        ‖∑ n ∈ Finset.Icc 1 X,
            ((∏ j : Fin k, U j (beattyPos (α j) (β j) (fun _ => 0) n)) -
              valR (fun j => (⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ)).toNat))‖
            ≤ ∑ n ∈ Finset.Icc 1 X,
                ‖(∏ j : Fin k, U j (beattyPos (α j) (β j) (fun _ => 0) n)) -
                  valR (fun j => (⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ)).toNat)‖ := norm_sum_le _ _
        _ = ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n < N₀),
                ‖(∏ j : Fin k, U j (beattyPos (α j) (β j) (fun _ => 0) n)) -
                  valR (fun j => (⌊α j * (n : ℝ) + β j⌋ % (Q j : ℤ)).toNat)‖ := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl (fun n _ => ?_)
              by_cases hn : n < N₀
              · simp [hn]
              · simp [hn, hagree n (by omega)]
        _ ≤ M_disc := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
              intro n hn
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    gcongr
  simpa using hdiff_zero.add hmain_lim

/-! ### 4. Discharge `hper_prod` for `FrantzikinakisIndepInput` and Assemble Target 11 -/

private noncomputable def frantzikinakis_indep_to_cell (F : FrantzikinakisIndepInput) :
    FrantzikinakisCellInput where
  k := F.k
  hk := F.hk
  α := F.α
  hα := F.hα
  β := F.β
  f := F.f
  hf_bound := F.hf_bound
  hf_mult := F.hf_mult
  χ := F.χ
  q := F.q
  hq := F.hq
  hχ_bound := F.hχ_bound
  hχ_mult := F.hχ_mult
  hχ_per := F.hχ_per
  hχ_val := F.hχ_val
  hpret := F.hpret
  hper_prod := by
    intro R J hqR hJ
    let Q : Fin F.k → ℕ := fun j => F.q j * ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, p ^ J
    let U : Fin F.k → ℕ → ℂ := fun j m =>
      (((periodicApprox (fun n => (F.f j n : ℂ)) (fun n => (F.χ j n : ℂ)) R J m).re : ℝ) : ℂ)
    have hQ : ∀ j, 1 ≤ Q j := by
      intro j
      have hprod_pos : 1 ≤ ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, p ^ J :=
        Finset.one_le_prod (fun p hp =>
          Nat.one_le_pow J p (Nat.Prime.pos (Finset.mem_filter.mp hp).2))
      exact Nat.mul_pos (Nat.pos_of_ne_zero (by have := F.hq j; omega)) hprod_pos
    have hU_per : ∀ j m, 1 ≤ m → U j (m + Q j) = U j m := by
      intro j m hm
      have hper6 := target6_periodic_approximation_and_resonance_merging.2.2.1
        (fun n => (F.f j n : ℂ)) (fun n => (F.χ j n : ℂ)) (F.q j) R J
        (F.hq j) (hqR j) hJ (fun n => by exact_mod_cast F.hχ_per j n) m hm
      simp only [U, Q, hper6]
    have hlimC := joint_periodic_beatty_tendsto F.α F.β Q U F.hα F.hindep hQ hU_per
    have hlimR := (Complex.continuous_re.tendsto _).comp hlimC
    refine hlimR.congr' (Eventually.of_forall fun X => ?_) |>.trans ?_
    · simp only [Function.comp_apply, U]
      have hprod_re : ∀ n : ℕ,
          (∏ j : Fin F.k,
            (((periodicApprox (fun m => (F.f j m : ℂ)) (fun m => (F.χ j m : ℂ)) R J
              (beattyPos (F.α j) (F.β j) (fun _ => 0) n)).re : ℝ) : ℂ)) =
          ((∏ j : Fin F.k,
            (periodicApprox (fun m => (F.f j m : ℂ)) (fun m => (F.χ j m : ℂ)) R J
              (beattyPos (F.α j) (F.β j) (fun _ => 0) n)).re : ℝ) : ℂ) := by
        intro n; push_cast; rfl
      simp_rw [hprod_re]
      have hsum_re :
          ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
            ((∏ j : Fin F.k,
              (periodicApprox (fun m => (F.f j m : ℂ)) (fun m => (F.χ j m : ℂ)) R J
                (beattyPos (F.α j) (F.β j) (fun _ => 0) n)).re : ℝ) : ℂ) =
          ((((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
              ∏ j : Fin F.k,
                (periodicApprox (fun m => (F.f j m : ℂ)) (fun m => (F.χ j m : ℂ)) R J
                  (beattyPos (F.α j) (F.β j) (fun _ => 0) n)).re : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hsum_re, Complex.ofReal_re]
    · have hmean_eq :
          (∏ j : Fin F.k, (((Q j : ℂ)⁻¹) * ∑ r ∈ Finset.Icc 1 (Q j), U j r)) =
            ((∏ j : Fin F.k, periodicApproxMean (F.f j) (F.χ j) (F.q j) R J : ℝ) : ℂ) := by
        push_cast
        refine Finset.prod_congr rfl (fun j _ => ?_)
        simp only [periodicApproxMean, Q, U]
        push_cast
        rfl
      rw [hmean_eq, Complex.ofReal_re]

/-- **Target 11 (Eq. (5.20) Unconditional Discharge & `hper_prod`-Free Theorem 1.1(1) Pretentious Branch):**
1. Multidimensional Weyl equidistribution on `(AddCircle 1)^d` for `QLinearIndepOne θ` and any
   continuous `g : (Fin d → AddCircle 1) → ℂ`;
2. Unconditional joint periodic-function equidistribution along Beatty sequences (Eq. 5.20) for
   positive `QLinearIndepOne α`, arbitrary offsets `β`, and positive periods `Q_j ≥ 1`;
3. `hper_prod`-free Frantzikinakis pretentious-branch factorization (Theorem 1.1(1) pretentious
   branch) from `FrantzikinakisIndepInput` via Targets 6 and 10. -/
public theorem target11_weyl_equidistribution_and_hper_prod_free_frantzikinakis :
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
  refine ⟨?_, ?_, ?_⟩
  · intro d θ γ hindep g hg
    exact weyl_continuous_torus θ γ hindep g hg
  · intro k α β Q U hα hindep hQ hU
    exact joint_periodic_beatty_tendsto α β Q U hα hindep hQ hU
  · intro F
    rcases nonempty_elliott_moment_input with ⟨E⟩
    exact (target10_thm11_thm14_thm52_frantzikinakis_and_elliott
      (frantzikinakis_indep_to_cell F) E).1

/-! ### 5. Irrational-Slope Consistency Witness for `FrantzikinakisIndepInput` -/

/-- Non-trivial irrational-slope (`α 0 = √2`) consistency witness showing that
`FrantzikinakisIndepInput` is inhabited. -/
public theorem nonempty_frantzikinakis_indep_input : Nonempty FrantzikinakisIndepInput := by
  refine ⟨{
    k := 1
    hk := le_rfl
    α := fun _ => Real.sqrt 2
    hα := fun _ => Real.sqrt_pos.mpr (by norm_num)
    hindep := by
      intro c₀ c hlin
      simp only [Fin.sum_univ_one] at hlin
      by_cases hc : c 0 = 0
      · have hc0 : (c₀ : ℝ) = 0 := by simpa [hc] using hlin
        refine ⟨by exact_mod_cast hc0, fun j => by fin_cases j; exact hc⟩
      · exfalso
        have hrat : Real.sqrt 2 = (((-c₀ : ℤ) : ℚ) / ((c 0 : ℤ) : ℚ) : ℚ) := by
          push_cast
          have hne : (c 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
          field_simp [hne]
          linarith
        exact irrational_sqrt_two ⟨((-c₀ : ℤ) : ℚ) / ((c 0 : ℤ) : ℚ), hrat.symm⟩
    β := fun _ => 0
    f := fun _ _ => 1
    hf_bound := fun _ _ => by norm_num
    hf_mult := fun _ => ⟨by simp, fun _ _ _ => by simp⟩
    χ := fun _ _ => 1
    q := fun _ => 1
    hq := fun _ => le_rfl
    hχ_bound := fun _ _ => by norm_num
    hχ_mult := fun _ => ⟨by simp, fun _ _ _ _ => by simp⟩
    hχ_per := fun _ _ => rfl
    hχ_val := fun _ _ _ _ => Or.inl rfl
    hpret := fun _ => by
      simp
  }⟩

end BeattyChowlaElliott
