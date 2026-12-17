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
public import BeattyChowlaElliott.CollisionEntropy
public import BeattyChowlaElliott.NestedFloors
public import BeattyChowlaElliott.PeriodicMerging
public import BeattyChowlaElliott.PretentiousCentering
public import BeattyChowlaElliott.TorusTaylorVandermonde
public import BeattyChowlaElliott.CotangentSharpness
public import Mathlib.Analysis.PSeries

/-!
# Target 10: Pretentious-Branch Factorization and Distance/Height Extraction Reductions

Proves `target10_thm11_thm14_thm52_frantzikinakis_and_elliott`:
1. From `F : FrantzikinakisCellInput` (pretentious branch Eq. 5.13 + joint periodic-approximant
   equidistribution Eq. 5.20), derives individual ordinary means `M(f_j)`, ordinary product
   factorization `∏ M(f_j)`, and the identical logarithmic average limit;
2. From `E : ElliottMomentInput` (Lemmas 6.1/6.4 distances + closed-box `M_1(y)` bound +
   separated general-slope moments), derives transferred pretentious distance `≤ 2 K₁ + 3 K₀`,
   closed-box `O(X)` height, Vandermonde `O(X^{m₀ - 1})` height, and the unconditional `∃ c > 0`
   sharpness witness.
-/

@[expose] public section

namespace BeattyChowlaElliott

open scoped BigOperators

/-! ### Part 1 Helpers: Periodic Average, Prime-Tail Decay, Beatty Multiplicity, and Partial Summation -/

private theorem periodic_avg_tendsto (h : ℕ → ℝ) (Q : ℕ) (hQ : 1 ≤ Q)
    (hper : ∀ m ≥ 1, h (m + Q) = h m) :
    Filter.Tendsto
      (fun Y : ℕ => ((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y, h m)
      Filter.atTop (nhds (((Q : ℝ)⁻¹) * ∑ r ∈ Finset.Icc 1 Q, h r)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hshift : ∀ q m : ℕ, 1 ≤ m → h (m + q * Q) = h m := by
    intro q
    induction q with
    | zero => intro m _; simp
    | succ q ih =>
      intro m hm
      have harg : m + (q + 1) * Q = (m + q * Q) + Q := by ring
      rw [harg, hper _ (by omega), ih m hm]
  have hsum_decomp : ∀ q r : ℕ,
      ∑ m ∈ Finset.Icc 1 (q * Q + r), h m =
        (q : ℝ) * (∑ k ∈ Finset.Icc 1 Q, h k) + ∑ k ∈ Finset.Icc 1 r, h k := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have hqQ : (q + 1) * Q = q * Q + Q := by ring
      have hsplit : Finset.Icc 1 ((q + 1) * Q + r) =
          Finset.Icc 1 (q * Q + r) ∪ Finset.Icc (q * Q + r + 1) ((q + 1) * Q + r) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc 1 (q * Q + r))
          (Finset.Icc (q * Q + r + 1) ((q + 1) * Q + r)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2
        omega
      have hblock :
          ∑ m ∈ Finset.Icc (q * Q + r + 1) ((q + 1) * Q + r), h m =
          ∑ k ∈ Finset.Icc 1 Q, h k := by
        have hblock1 :
            ∑ m ∈ Finset.Icc (q * Q + r + 1) ((q + 1) * Q + r), h m =
            ∑ m ∈ Finset.Icc (r + 1) (r + Q), h m := by
          refine Finset.sum_bij (fun m _ => m - q * Q) ?_ ?_ ?_ ?_
          · intro m hm
            have hm' := Finset.mem_Icc.mp hm
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro m₁ hm₁ m₂ hm₂ heq
            have h1 := Finset.mem_Icc.mp hm₁
            have h2 := Finset.mem_Icc.mp hm₂
            omega
          · intro k hk
            have hk' := Finset.mem_Icc.mp hk
            refine ⟨k + q * Q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m hm
            have hm' := Finset.mem_Icc.mp hm
            have hge1 : 1 ≤ m - q * Q := by omega
            have hrew : m = (m - q * Q) + q * Q := by omega
            conv_lhs => rw [hrew]
            exact hshift q (m - q * Q) hge1
        rw [hblock1]
        have hr_mod :
            ∑ m ∈ Finset.Icc (r + 1) (r + Q), h m = ∑ k ∈ Finset.Icc 1 Q, h k := by
          clear ih hsplit hdisj hblock1 hqQ
          induction r with
          | zero => simp
          | succ r' ihr =>
            have h1 : Finset.Icc (r' + 1 + 1) (r' + 1 + Q) =
                insert (r' + 1 + Q) (Finset.Icc (r' + 2) (r' + Q)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have h2 : Finset.Icc (r' + 1) (r' + Q) =
                insert (r' + 1) (Finset.Icc (r' + 2) (r' + Q)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot1 : r' + 1 + Q ∉ Finset.Icc (r' + 2) (r' + Q) := by simp [Finset.mem_Icc]
            have hnot2 : r' + 1 ∉ Finset.Icc (r' + 2) (r' + Q) := by simp [Finset.mem_Icc]
            rw [h1, Finset.sum_insert hnot1, ← ihr, h2, Finset.sum_insert hnot2, hper (r' + 1) (by omega)]
        exact hr_mod
      rw [hsplit, Finset.sum_union hdisj, ih, hblock]
      push_cast
      ring
  set S : ℝ := ∑ k ∈ Finset.Icc 1 Q, h k
  set B : ℝ := ∑ k ∈ Finset.Icc 1 Q, |h k|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hS_le : |S| ≤ B := Finset.abs_sum_le_sum_abs _ _
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (2 * (B + 1) / ε) + 1, ?_⟩
  intro Y hY
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by
    have : 1 ≤ Y := le_trans (by omega) hY
    exact_mod_cast (show 0 < Y by omega)
  rw [Real.dist_eq]
  set q : ℕ := Y / Q
  set r : ℕ := Y % Q
  have hYr : Y = q * Q + r := by
    have hdiv := Nat.div_add_mod Y Q
    dsimp [q, r]
    rw [mul_comm]
    exact hdiv.symm
  have hr_lt : r < Q := Nat.mod_lt Y (show 0 < Q by omega)
  have hsum_Y : ∑ m ∈ Finset.Icc 1 Y, h m = (q : ℝ) * S + ∑ k ∈ Finset.Icc 1 r, h k := by
    conv_lhs => rw [hYr]
    exact hsum_decomp q r
  have hr_sum_le : |∑ k ∈ Finset.Icc 1 r, h k| ≤ B := by
    calc |∑ k ∈ Finset.Icc 1 r, h k|
        ≤ ∑ k ∈ Finset.Icc 1 r, |h k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 Q, |h k| :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
              le_trans (Finset.mem_Icc.mp hk).2 hr_lt.le⟩)
            (fun _ _ _ => abs_nonneg _)
  have hdiff_eq :
      (Y : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 Y, h m - (Q : ℝ)⁻¹ * S =
      (-(r : ℝ) / ((Y : ℝ) * (Q : ℝ))) * S + (Y : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 r, h k := by
    rw [hsum_Y]
    have hYrR : (Y : ℝ) = (q : ℝ) * (Q : ℝ) + (r : ℝ) := by exact_mod_cast hYr
    have hqR : (q : ℝ) = ((Y : ℝ) - (r : ℝ)) / (Q : ℝ) := by
      rw [eq_div_iff hQ_pos.ne']; linarith
    rw [hqR]
    field_simp [hY_pos.ne', hQ_pos.ne']
    ring
  rw [hdiff_eq]
  have hr_le_Q : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hr_lt.le
  have hterm1 : |(-(r : ℝ) / ((Y : ℝ) * (Q : ℝ))) * S| ≤ B / (Y : ℝ) := by
    rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg r),
      abs_of_pos (mul_pos hY_pos hQ_pos)]
    have hfrac : (r : ℝ) / ((Y : ℝ) * (Q : ℝ)) ≤ 1 / (Y : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hY_pos hQ_pos) hY_pos]
      nlinarith
    calc (r : ℝ) / ((Y : ℝ) * (Q : ℝ)) * |S|
        ≤ (1 / (Y : ℝ)) * B := mul_le_mul hfrac hS_le (abs_nonneg S) (by positivity)
      _ = B / (Y : ℝ) := by ring
  have hterm2 : |(Y : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 r, h k| ≤ B / (Y : ℝ) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hY_pos)]
    calc (Y : ℝ)⁻¹ * |∑ k ∈ Finset.Icc 1 r, h k|
        ≤ (Y : ℝ)⁻¹ * B := mul_le_mul_of_nonneg_left hr_sum_le (inv_nonneg.mpr hY_pos.le)
      _ = B / (Y : ℝ) := by ring
  have hY_big : 2 * (B + 1) / ε < (Y : ℝ) := by
    have h1 : Nat.ceil (2 * (B + 1) / ε) < Y := by omega
    calc 2 * (B + 1) / ε ≤ (Nat.ceil (2 * (B + 1) / ε) : ℝ) := Nat.le_ceil _
      _ < (Y : ℝ) := by exact_mod_cast h1
  have hbound : 2 * (B + 1) / (Y : ℝ) < ε := by
    rw [div_lt_iff₀ hY_pos]
    have := (div_lt_iff₀ hε).mp hY_big
    linarith
  calc |(-(r : ℝ) / ((Y : ℝ) * (Q : ℝ))) * S + (Y : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 r, h k|
      ≤ |(-(r : ℝ) / ((Y : ℝ) * (Q : ℝ))) * S| + |(Y : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 r, h k| :=
        abs_add_le _ _
    _ ≤ B / (Y : ℝ) + B / (Y : ℝ) := add_le_add hterm1 hterm2
    _ < 2 * (B + 1) / (Y : ℝ) := by
        have : 0 < 2 / (Y : ℝ) := by positivity
        linarith [show B / (Y : ℝ) + B / (Y : ℝ) + 2 / (Y : ℝ) = 2 * (B + 1) / (Y : ℝ) by ring]
    _ < ε := hbound

private theorem summable_prime_tail_small (g : Nat.Primes → ℝ)
    (hg_nn : ∀ p, 0 ≤ g p) (hg_sum : Summable g) :
    ∀ ε > 0, ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ Y : ℕ,
      ∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime,
        (if hp : Nat.Prime p then g ⟨p, hp⟩ else 0) ≤ ε := by
  intro ε hε
  have hhas := hg_sum.hasSum
  rw [HasSum] at hhas
  have hev := Metric.tendsto_atTop.mp hhas ε hε
  obtain ⟨s, hs⟩ := hev
  let R₀ : ℕ := s.sup (fun p => p.val)
  refine ⟨R₀, ?_⟩
  intro R hR Y
  let u : Finset Nat.Primes :=
    ((Finset.Ioc R Y).filter Nat.Prime).attach.map
      ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, fun x y h => by
        apply Subtype.ext
        exact congrArg (fun p : Nat.Primes => p.val) h⟩
  have hdisj : Disjoint s u := by
    rw [Finset.disjoint_left]
    intro p hps hpu
    obtain ⟨x, _, hEq⟩ := Finset.mem_map.mp hpu
    have hx_gt : R < x.1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp x.2).1).1
    have hp_le : p.val ≤ R₀ := Finset.le_sup (f := fun q : Nat.Primes => q.val) hps
    have hval : x.1 = p.val := congrArg Subtype.val hEq
    omega
  have hs_dist := hs s le_rfl
  rw [Real.dist_eq] at hs_dist
  have hs_le : ∑ p ∈ s, g p ≤ ∑' p, g p := hg_sum.sum_le_tsum s (fun p _ => hg_nn p)
  have hsu_le : ∑ p ∈ s ∪ u, g p ≤ ∑' p, g p := hg_sum.sum_le_tsum (s ∪ u) (fun p _ => hg_nn p)
  rw [Finset.sum_union hdisj] at hsu_le
  have hs_ge : (∑' p, g p) - ε < ∑ p ∈ s, g p := by
    have := (abs_lt.mp hs_dist).1
    linarith
  have hu_le : ∑ p ∈ u, g p ≤ ε := by linarith
  have hu_eq : ∑ p ∈ u, g p =
      ∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime, (if hp : Nat.Prime p then g ⟨p, hp⟩ else 0) := by
    dsimp [u]
    rw [Finset.sum_map]
    trans ∑ x ∈ ((Finset.Ioc R Y).filter Nat.Prime).attach,
      (if hp : Nat.Prime x.1 then g ⟨x.1, hp⟩ else 0)
    · apply Finset.sum_congr rfl
      intro x _
      have hp : Nat.Prime x.1 := (Finset.mem_filter.mp x.2).2
      simp only [hp, ↓reduceDIte]
      rfl
    · exact Finset.sum_attach ((Finset.Ioc R Y).filter Nat.Prime)
        (fun p => if hp : Nat.Prime p then g ⟨p, hp⟩ else 0)
  linarith

private theorem summable_two_div_prime_sq :
    Summable (fun p : Nat.Primes => (2 : ℝ) / ((p.val : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => (2 : ℝ) / ((n : ℝ) ^ 2)) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa [div_eq_mul_inv, mul_assoc] using h1.mul_left 2
  exact hnat.comp_injective Subtype.val_injective

private theorem small_prime_pow_sum_small (R : ℕ) :
    ∀ ε > 0, ∃ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ J ≥ J₀,
      ∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime, ((p : ℝ) ^ J)⁻¹ ≤ ε := by
  intro ε hε
  let M : ℕ := ((Finset.Icc 1 R).filter Nat.Prime).card
  have htend : Filter.Tendsto (fun J : ℕ => (M : ℝ) * ((1 / 2 : ℝ) ^ J)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (M : ℝ)
  obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨max J₀ 1, le_max_right _ _, ?_⟩
  intro J hJ
  have hsum_le : ∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime, ((p : ℝ) ^ J)⁻¹ ≤
      (M : ℝ) * ((1 / 2 : ℝ) ^ J) := by
    calc ∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime, ((p : ℝ) ^ J)⁻¹
        ≤ ∑ _p ∈ (Finset.Icc 1 R).filter Nat.Prime, ((1 / 2 : ℝ) ^ J) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          rw [one_div, inv_pow]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hp2 J)
      _ = (M : ℝ) * ((1 / 2 : ℝ) ^ J) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hdist := hJ₀ J (le_trans (le_max_left _ _) hJ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  linarith

private theorem beatty_fiber_card_le_t1 (α β : ℝ) (hα : 0 < α) (X m : ℕ) (hm : 1 ≤ m) :
    ((Finset.Icc 1 X).filter (fun n => beattyPos α β (fun _ => 0) n = m)).card ≤
      multiplicityBound α |β| := by
  have hsub : (Finset.Icc 1 X).filter (fun n => beattyPos α β (fun _ => 0) n = m) ⊆
      (Finset.Icc 1 X).filter (fun n => perturbedBeatty α β (fun _ => 0) n = (m : ℤ)) := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hn'.1, ?_⟩
    have hpos := hn'.2
    unfold beattyPos at hpos
    omega
  have hT1 := target1_collision_freeness_and_entropy_deficit.1
    α |β| α β (fun _ => 0) X (m : ℤ) hα le_rfl le_rfl (fun _ => by simp [abs_nonneg])
  exact (Finset.card_le_card hsub).trans hT1

private theorem ord_to_log_real_via_t3 (a : ℕ → ℝ) (M A : ℝ)
    (ha : ∀ n, |a n| ≤ M)
    (htend : Filter.Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, a n)
      Filter.atTop (nhds A)) :
    ∀ ε > 0, ∃ R₀ : ℝ, 1 < R₀ ∧
      ∀ U V : ℕ, 1 ≤ U → R₀ ≤ (V : ℝ) / (U : ℝ) →
        |((Real.log ((V : ℝ) / (U : ℝ)))⁻¹) * ∑ n ∈ Finset.Ioc U V, a n / (n : ℝ) - A| ≤ ε := by
  have htendC : Filter.Tendsto
      (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, (a n : ℂ))
      Filter.atTop (nhds (A : ℂ)) := by
    have hcomp := (Complex.continuous_ofReal.tendsto A).comp htend
    refine hcomp.congr (fun N => ?_)
    simp [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum]
  have hT3 := target3_nested_floors_and_short_interval_reduction.{0}.2.2.2.2
    (fun n => (a n : ℂ)) M (A : ℂ)
    (fun n => by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha n) htendC
  intro ε hε
  obtain ⟨R₀, hR₀, hbound⟩ := hT3 ε hε
  refine ⟨R₀, hR₀, ?_⟩
  intro U V hU hVU
  have hC := hbound U V hU hVU
  have hrew :
      ((Real.log ((V : ℝ) / (U : ℝ)) : ℂ)⁻¹) *
        ∑ n ∈ Finset.Ioc U V, (a n : ℂ) / (n : ℂ) - (A : ℂ) =
      ((((Real.log ((V : ℝ) / (U : ℝ)))⁻¹) *
        ∑ n ∈ Finset.Ioc U V, a n / (n : ℝ) - A : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hrew, Complex.norm_real, Real.norm_eq_abs] at hC
  exact hC

/-! ### Part 1 Main Reduction: Frantzikinakis Pretentious-Branch Factorization -/

private theorem frantzikinakis_reduction (F : FrantzikinakisCellInput) :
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
            ∏ j : Fin F.k, M j| ≤ ε) := by
  let U_fn : Fin F.k → ℕ → ℕ → ℕ → ℝ := fun j R J m =>
    (periodicApprox (fun n => (F.f j n : ℂ)) (fun n => (F.χ j n : ℂ)) R J m).re
  have hU_bound : ∀ j R J m, |U_fn j R J m| ≤ 1 := by
    intro j R J m
    dsimp [U_fn, periodicApprox]
    have hnorm : ‖smallPrimeTrunc (fun n => (F.f j n : ℂ)) R J m *
        (F.χ j (roughPart R m) : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hs : ‖smallPrimeTrunc (fun n => (F.f j n : ℂ)) R J m‖ ≤ 1 := by
        unfold smallPrimeTrunc
        rw [norm_prod]
        have hprod_le : ∀ (s : Finset ℕ) (g : ℕ → ℝ),
            (∀ x ∈ s, 0 ≤ g x) → (∀ x ∈ s, g x ≤ 1) → ∏ x ∈ s, g x ≤ 1 := by
          intro s g h0 h1
          induction s using Finset.induction_on with
          | empty => simp
          | @insert x s hx ih =>
            rw [Finset.prod_insert hx]
            have h0s : ∀ y ∈ s, 0 ≤ g y := fun y hy => h0 y (Finset.mem_insert_of_mem hy)
            have h1s : ∀ y ∈ s, g y ≤ 1 := fun y hy => h1 y (Finset.mem_insert_of_mem hy)
            have hp0 : 0 ≤ ∏ y ∈ s, g y := Finset.prod_nonneg h0s
            calc g x * ∏ y ∈ s, g y ≤ 1 * 1 :=
                  mul_le_mul (h1 x (Finset.mem_insert_self x s)) (ih h0s h1s) hp0 (by norm_num)
              _ = 1 := one_mul 1
        apply hprod_le
        · intro _ _; exact norm_nonneg _
        · intro p _
          split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs]; exact F.hf_bound j _
          · simp
      calc ‖smallPrimeTrunc (fun n => (F.f j n : ℂ)) R J m‖ * |F.χ j (roughPart R m)|
          ≤ 1 * 1 := mul_le_mul hs (F.hχ_bound j _) (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    exact (Complex.abs_re_le_norm _).trans hnorm
  have hU_per_avg : ∀ (j : Fin F.k) (R J : ℕ), F.q j ≤ R → 1 ≤ J →
      Filter.Tendsto
        (fun Y : ℕ => ((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y, U_fn j R J m)
        Filter.atTop (nhds (periodicApproxMean (F.f j) (F.χ j) (F.q j) R J)) := by
    intro j R J hqR hJ
    set Q : ℕ := F.q j * ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, p ^ J
    have hQ_pos : 1 ≤ Q := by
      apply Nat.mul_pos (F.hq j)
      exact Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _)
    have hper : ∀ m ≥ 1, U_fn j R J (m + Q) = U_fn j R J m := by
      intro m hm
      dsimp [U_fn, Q]
      have h := target6_periodic_approximation_and_resonance_merging.2.2.1
        (fun n => (F.f j n : ℂ)) (fun n => (F.χ j n : ℂ)) (F.q j) R J
        (F.hq j) hqR hJ (fun n => by exact_mod_cast F.hχ_per j n) m hm
      exact congrArg Complex.re h
    exact periodic_avg_tendsto (U_fn j R J) Q hQ_pos hper
  have hL1_unif : ∀ η > 0, ∃ R J : ℕ, (∀ j : Fin F.k, F.q j ≤ R) ∧ 1 ≤ J ∧
      ∀ (j : Fin F.k) (Y : ℕ), 1 ≤ Y →
        ((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y, |F.f j m - U_fn j R J m| ≤ η := by
    intro η hη
    have htail_j : ∀ j : Fin F.k, ∃ R_j : ℕ, ∀ R ≥ R_j, ∀ Y : ℕ,
        ∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime,
          ((1 - F.f j p * F.χ j p) / (p : ℝ) + 2 / (p : ℝ) ^ 2) ≤ η / 2 := by
      intro j
      let g : Nat.Primes → ℝ := fun p =>
        (1 - F.f j p.val * F.χ j p.val) / (p.val : ℝ) + 2 / ((p.val : ℝ) ^ 2)
      have hg_nn : ∀ p : Nat.Primes, 0 ≤ g p := by
        intro p
        have hmul : |F.f j p.val * F.χ j p.val| ≤ 1 := by
          rw [abs_mul]
          calc |F.f j p.val| * |F.χ j p.val| ≤ 1 * 1 :=
                mul_le_mul (F.hf_bound j _) (F.hχ_bound j _) (abs_nonneg _) (by norm_num)
            _ = 1 := one_mul 1
        have h1 : 0 ≤ 1 - F.f j p.val * F.χ j p.val := by linarith [(abs_le.mp hmul).2]
        have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.prop.pos
        dsimp [g]; positivity
      have hg_sum : Summable g := (F.hpret j).add summable_two_div_prime_sq
      obtain ⟨R_j, hR_j⟩ := summable_prime_tail_small g hg_nn hg_sum (η / 2) (by positivity)
      refine ⟨R_j, fun R hR Y => ?_⟩
      have h := hR_j R hR Y
      convert h using 1
      apply Finset.sum_congr rfl
      intro p hp
      have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
      simp [hp_prime, g]
    choose R_tail hR_tail using htail_j
    let R : ℕ := max (Finset.univ.sup F.q) (Finset.univ.sup R_tail)
    have hq_le : ∀ j : Fin F.k, F.q j ≤ R := fun j =>
      le_trans (Finset.le_sup (f := F.q) (Finset.mem_univ j)) (le_max_left _ _)
    have hRt_le : ∀ j : Fin F.k, R_tail j ≤ R := fun j =>
      le_trans (Finset.le_sup (f := R_tail) (Finset.mem_univ j)) (le_max_right _ _)
    obtain ⟨J, hJ1, hJ_small⟩ := small_prime_pow_sum_small R (η / 2) (by positivity)
    refine ⟨R, J, hq_le, hJ1, ?_⟩
    intro j Y hY
    have hT6 := target6_periodic_approximation_and_resonance_merging.2.2.2.1
      (F.f j) (F.χ j) R J Y (F.hf_mult j) (F.hχ_mult j) (F.hf_bound j) (F.hχ_bound j)
      (fun p hp hpR => F.hχ_val j p hp (lt_of_le_of_lt (hq_le j) hpR)) hJ1 hY
    have hre_le :
        ((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y, |F.f j m - U_fn j R J m| ≤
        ((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y,
          ‖(F.f j m : ℂ) - periodicApprox (fun n => (F.f j n : ℂ)) (fun n => (F.χ j n : ℂ)) R J m‖ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg Y))
      apply Finset.sum_le_sum
      intro m _
      have hre : (F.f j m : ℂ).re -
          (periodicApprox (fun n => (F.f j n : ℂ)) (fun n => (F.χ j n : ℂ)) R J m).re =
          ((F.f j m : ℂ) -
            periodicApprox (fun n => (F.f j n : ℂ)) (fun n => (F.χ j n : ℂ)) R J m).re := by
        simp
      dsimp [U_fn]
      rw [show F.f j m = (F.f j m : ℂ).re from rfl, hre]
      exact Complex.abs_re_le_norm _
    have htail := hR_tail j R (hRt_le j) Y
    have hpow := hJ_small J le_rfl
    linarith
  -- Construct individual limits M j via Cauchy completeness
  have hexists_M : ∀ j : Fin F.k,
      ∃ Mj : ℝ, Filter.Tendsto (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X, F.f j n)
        Filter.atTop (nhds Mj) := by
    intro j
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨R, J, hqR, hJ1, hL1⟩ := hL1_unif (ε / 4) (by positivity)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hU_per_avg j R J (hqR j) hJ1) (ε / 4) (by positivity)
    refine ⟨max N₁ 1, ?_⟩
    intro m hm n hn
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hm_diff :
        |((m : ℝ)⁻¹) * ∑ k ∈ Finset.Icc 1 m, F.f j k -
          ((m : ℝ)⁻¹) * ∑ k ∈ Finset.Icc 1 m, U_fn j R J k| ≤ ε / 4 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_pos (inv_pos.mpr (show (0 : ℝ) < (m : ℝ) by exact_mod_cast (show 0 < m by omega)))]
      calc (m : ℝ)⁻¹ * |∑ k ∈ Finset.Icc 1 m, (F.f j k - U_fn j R J k)|
          ≤ (m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, |F.f j k - U_fn j R J k| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ ε / 4 := hL1 j m hm1
    have hn_diff :
        |((n : ℝ)⁻¹) * ∑ k ∈ Finset.Icc 1 n, F.f j k -
          ((n : ℝ)⁻¹) * ∑ k ∈ Finset.Icc 1 n, U_fn j R J k| ≤ ε / 4 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_pos (inv_pos.mpr (show (0 : ℝ) < (n : ℝ) by exact_mod_cast (show 0 < n by omega)))]
      calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.Icc 1 n, (F.f j k - U_fn j R J k)|
          ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |F.f j k - U_fn j R J k| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ ε / 4 := hL1 j n hn1
    have hm_per := hN₁ m (le_trans (le_max_left _ _) hm)
    have hn_per := hN₁ n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq] at hm_per hn_per ⊢
    set A_m : ℝ := ((m : ℝ)⁻¹) * ∑ k ∈ Finset.Icc 1 m, F.f j k
    set A_n : ℝ := ((n : ℝ)⁻¹) * ∑ k ∈ Finset.Icc 1 n, F.f j k
    set B_m : ℝ := ((m : ℝ)⁻¹) * ∑ k ∈ Finset.Icc 1 m, U_fn j R J k
    set B_n : ℝ := ((n : ℝ)⁻¹) * ∑ k ∈ Finset.Icc 1 n, U_fn j R J k
    set L : ℝ := periodicApproxMean (F.f j) (F.χ j) (F.q j) R J
    have hsplit : A_m - A_n = (A_m - B_m) + (B_m - L) - (B_n - L) - (A_n - B_n) := by ring
    calc |A_m - A_n|
        ≤ |A_m - B_m| + |B_m - L| + |B_n - L| + |A_n - B_n| := by
          rw [hsplit]
          linarith [abs_sub ((A_m - B_m) + (B_m - L) - (B_n - L)) (A_n - B_n),
            abs_sub ((A_m - B_m) + (B_m - L)) (B_n - L),
            abs_add_le (A_m - B_m) (B_m - L)]
      _ < ε := by linarith
  choose M hM using hexists_M
  have hM_bound : ∀ j : Fin F.k, |M j| ≤ 1 := by
    intro j
    have hle : ∀ X : ℕ, 1 ≤ X → |((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X, F.f j n| ≤ 1 := by
      intro X hX
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
      rw [abs_mul, abs_of_pos (inv_pos.mpr hX_pos)]
      calc (X : ℝ)⁻¹ * |∑ n ∈ Finset.Icc 1 X, F.f j n|
          ≤ (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, |F.f j n| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hX_pos.le)
        _ ≤ (X : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 X, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun n _ => F.hf_bound j n))
              (inv_nonneg.mpr hX_pos.le)
        _ = 1 := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
            have : X + 1 - 1 = X := by omega
            rw [this, inv_mul_cancel₀ hX_pos.ne']
    have habs_tend : Filter.Tendsto (fun X : ℕ => |((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X, F.f j n|)
        Filter.atTop (nhds |M j|) := (hM j).abs
    exact le_of_tendsto habs_tend (Filter.eventually_atTop.mpr ⟨1, hle⟩)
  have hperMean_bound : ∀ (j : Fin F.k) (R J : ℕ), F.q j ≤ R → 1 ≤ J →
      |periodicApproxMean (F.f j) (F.χ j) (F.q j) R J| ≤ 1 := by
    intro j R J hqR hJ1
    have hle : ∀ Y : ℕ, 1 ≤ Y → |((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y, U_fn j R J m| ≤ 1 := by
      intro Y hY
      have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
      rw [abs_mul, abs_of_pos (inv_pos.mpr hY_pos)]
      calc (Y : ℝ)⁻¹ * |∑ m ∈ Finset.Icc 1 Y, U_fn j R J m|
          ≤ (Y : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 Y, |U_fn j R J m| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hY_pos.le)
        _ ≤ (Y : ℝ)⁻¹ * ∑ _m ∈ Finset.Icc 1 Y, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m _ => hU_bound j R J m))
              (inv_nonneg.mpr hY_pos.le)
        _ = 1 := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
            have : Y + 1 - 1 = Y := by omega
            rw [this, inv_mul_cancel₀ hY_pos.ne']
    exact le_of_tendsto (hU_per_avg j R J hqR hJ1).abs (Filter.eventually_atTop.mpr ⟨1, hle⟩)
  -- Real contraction product telescoping
  have hreal_tele : ∀ (a b : Fin F.k → ℝ),
      (∀ j, |a j| ≤ 1 ∧ |b j| ≤ 1) →
      |∏ j : Fin F.k, a j - ∏ j : Fin F.k, b j| ≤ ∑ j : Fin F.k, |a j - b j| := by
    intro a b hab
    have hC := target7_pretentious_distance_randomization_and_centering.2.2.2.2.2.2.2.1
      (Fin F.k) Finset.univ (fun j => (a j : ℂ)) (fun j => (b j : ℂ))
      (fun j _ => by
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact hab j)
    have hlhs : ‖∏ j : Fin F.k, (a j : ℂ) - ∏ j : Fin F.k, (b j : ℂ)‖ =
        |∏ j : Fin F.k, a j - ∏ j : Fin F.k, b j| := by
      rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    have hrhs : ∑ j : Fin F.k, ‖(a j : ℂ) - (b j : ℂ)‖ = ∑ j : Fin F.k, |a j - b j| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  -- Ordinary product factorization
  have hprod_tend :
      Filter.Tendsto
        (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
          ∏ j : Fin F.k, F.f j (beattyPos (F.α j) (F.β j) (fun _ => 0) n))
        Filter.atTop (nhds (∏ j : Fin F.k, M j)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let B : Fin F.k → ℝ := fun j =>
      ((multiplicityBound (F.α j) |F.β j| : ℕ) : ℝ) * (F.α j + |F.β j| + 2) + 1
    let Bsum : ℝ := ∑ j : Fin F.k, (B j + 1)
    have hB_pos : ∀ j, 0 < B j := fun j => by
      dsimp [B]
      have : 0 ≤ ((multiplicityBound (F.α j) |F.β j| : ℕ) : ℝ) * (F.α j + |F.β j| + 2) :=
        mul_nonneg (by positivity) (by linarith [F.hα j, abs_nonneg (F.β j)])
      linarith
    have hBsum_pos : 0 < Bsum := by
      have h0 : (⟨0, by have := F.hk; omega⟩ : Fin F.k) ∈ Finset.univ := Finset.mem_univ _
      have hsingle := Finset.single_le_sum (f := fun j : Fin F.k => B j + 1)
        (fun j _ => by linarith [hB_pos j]) h0
      linarith [hB_pos ⟨0, by have := F.hk; omega⟩]
    let η : ℝ := ε / (4 * Bsum)
    have hη_pos : 0 < η := by positivity
    obtain ⟨R, J, hqR, hJ1, hL1⟩ := hL1_unif η hη_pos
    have hM_per_close : ∀ j : Fin F.k,
        |M j - periodicApproxMean (F.f j) (F.χ j) (F.q j) R J| ≤ η := by
      intro j
      have hdiff_tend : Filter.Tendsto
          (fun Y : ℕ => |((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y, F.f j m -
            ((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y, U_fn j R J m|)
          Filter.atTop (nhds |M j - periodicApproxMean (F.f j) (F.χ j) (F.q j) R J|) :=
        ((hM j).sub (hU_per_avg j R J (hqR j) hJ1)).abs
      apply le_of_tendsto hdiff_tend
      refine Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩
      have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hY_pos)]
      calc (Y : ℝ)⁻¹ * |∑ m ∈ Finset.Icc 1 Y, (F.f j m - U_fn j R J m)|
          ≤ (Y : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 Y, |F.f j m - U_fn j R J m| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hY_pos.le)
        _ ≤ η := hL1 j Y hY
    have hprod_mean_close :
        |∏ j : Fin F.k, M j - ∏ j : Fin F.k, periodicApproxMean (F.f j) (F.χ j) (F.q j) R J| ≤
        ε / 4 := by
      have h1 := hreal_tele M (fun j => periodicApproxMean (F.f j) (F.χ j) (F.q j) R J)
        (fun j => ⟨hM_bound j, hperMean_bound j R J (hqR j) hJ1⟩)
      have h2 : ∑ j : Fin F.k, |M j - periodicApproxMean (F.f j) (F.χ j) (F.q j) R J| ≤
          ∑ j : Fin F.k, (B j + 1) * η := by
        apply Finset.sum_le_sum
        intro j _
        have hBj : (1 : ℝ) ≤ B j + 1 := by linarith [hB_pos j]
        nlinarith [hM_per_close j]
      rw [← Finset.sum_mul] at h2
      have h3 : Bsum * η = ε / 4 := by
        dsimp [η]; field_simp [hBsum_pos.ne']
      linarith
    obtain ⟨N_per, hN_per⟩ := Metric.tendsto_atTop.mp (F.hper_prod R J hqR hJ1) (ε / 4) (by positivity)
    let N_zero : ℕ := ∑ j : Fin F.k, (Nat.ceil ((|F.β j| + 1) / F.α j) + 1)
    let X₀ : ℕ := max (max N_per 1) (Nat.ceil (8 * ((N_zero : ℝ) + 1) / ε) + 1)
    refine ⟨X₀, ?_⟩
    intro X hX
    have hX1 : 1 ≤ X := le_trans (le_trans (le_max_right N_per 1) (le_max_left _ _)) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    rw [Real.dist_eq]
    have hper_close := hN_per X (le_trans (le_trans (le_max_left N_per 1) (le_max_left _ _)) hX)
    rw [Real.dist_eq] at hper_close
    have hbeatty_diff :
        |((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
            ∏ j : Fin F.k, F.f j (beattyPos (F.α j) (F.β j) (fun _ => 0) n) -
          ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
            ∏ j : Fin F.k, U_fn j R J (beattyPos (F.α j) (F.β j) (fun _ => 0) n)| ≤
        ∑ j : Fin F.k, ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
          |F.f j (beattyPos (F.α j) (F.β j) (fun _ => 0) n) -
            U_fn j R J (beattyPos (F.α j) (F.β j) (fun _ => 0) n)| := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hX_pos)]
      calc (X : ℝ)⁻¹ * |∑ n ∈ Finset.Icc 1 X,
              (∏ j : Fin F.k, F.f j (beattyPos (F.α j) (F.β j) (fun _ => 0) n) -
                ∏ j : Fin F.k, U_fn j R J (beattyPos (F.α j) (F.β j) (fun _ => 0) n))|
          ≤ (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
              |∏ j : Fin F.k, F.f j (beattyPos (F.α j) (F.β j) (fun _ => 0) n) -
                ∏ j : Fin F.k, U_fn j R J (beattyPos (F.α j) (F.β j) (fun _ => 0) n)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hX_pos.le)
        _ ≤ (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, ∑ j : Fin F.k,
              |F.f j (beattyPos (F.α j) (F.β j) (fun _ => 0) n) -
                U_fn j R J (beattyPos (F.α j) (F.β j) (fun _ => 0) n)| := by
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hX_pos.le)
            apply Finset.sum_le_sum
            intro n _
            exact hreal_tele _ _ (fun j => ⟨F.hf_bound j _, hU_bound j R J _⟩)
        _ = ∑ j : Fin F.k, ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
              |F.f j (beattyPos (F.α j) (F.β j) (fun _ => 0) n) -
                U_fn j R J (beattyPos (F.α j) (F.β j) (fun _ => 0) n)| := by
            rw [Finset.sum_comm, Finset.mul_sum]
    have hj_bound : ∀ j : Fin F.k,
        ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
          |F.f j (beattyPos (F.α j) (F.β j) (fun _ => 0) n) -
            U_fn j R J (beattyPos (F.α j) (F.β j) (fun _ => 0) n)| ≤
        2 * ((Nat.ceil ((|F.β j| + 1) / F.α j) + 1 : ℕ) : ℝ) / (X : ℝ) + B j * η := by
      intro j
      let b : ℕ → ℕ := fun n => beattyPos (F.α j) (F.β j) (fun _ => 0) n
      let Yj : ℕ := Nat.ceil (F.α j * (X : ℝ) + |F.β j|) + 1
      have hYj_pos : 1 ≤ Yj := by dsimp [Yj]; omega
      have hYj_posR : (0 : ℝ) < (Yj : ℝ) := by exact_mod_cast (show 0 < Yj by omega)
      have hYj_le : (Yj : ℝ) / (X : ℝ) ≤ F.α j + |F.β j| + 2 := by
        have hceil : (Nat.ceil (F.α j * (X : ℝ) + |F.β j|) : ℝ) ≤
            F.α j * (X : ℝ) + |F.β j| + 1 :=
          (Nat.ceil_lt_add_one (by linarith [mul_pos (F.hα j) hX_pos, abs_nonneg (F.β j)])).le
        have h1 : (Yj : ℝ) ≤ F.α j * (X : ℝ) + |F.β j| + 2 := by
          dsimp [Yj]; push_cast; linarith
        have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
        rw [div_le_iff₀ hX_pos]
        nlinarith [abs_nonneg (F.β j)]
      let S0 : Finset ℕ := (Finset.Icc 1 X).filter (fun n => b n = 0)
      let Spos : Finset ℕ := (Finset.Icc 1 X).filter (fun n => b n ≠ 0)
      have hpart : ∑ n ∈ Finset.Icc 1 X, |F.f j (b n) - U_fn j R J (b n)| =
          (∑ n ∈ S0, |F.f j (b n) - U_fn j R J (b n)|) +
          (∑ n ∈ Spos, |F.f j (b n) - U_fn j R J (b n)|) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun n => b n = 0)]
      rw [hpart, mul_add]
      have hS0_card : S0.card ≤ Nat.ceil ((|F.β j| + 1) / F.α j) + 1 := by
        have hsub : S0 ⊆ Finset.Icc 1 (Nat.ceil ((|F.β j| + 1) / F.α j) + 1) := by
          intro n hn
          have hn' := Finset.mem_filter.mp hn
          have hn1 := (Finset.mem_Icc.mp hn'.1).1
          have hb0 : b n = 0 := hn'.2
          have hfl_le0 : ⌊F.α j * (n : ℝ) + F.β j⌋ ≤ 0 := by
            dsimp [b, beattyPos, perturbedBeatty] at hb0
            simp only [add_zero] at hb0
            omega
          have hlt1 : F.α j * (n : ℝ) + F.β j < 1 := by
            have := Int.lt_floor_add_one (F.α j * (n : ℝ) + F.β j)
            have h0 : (⌊F.α j * (n : ℝ) + F.β j⌋ : ℝ) ≤ 0 := by exact_mod_cast hfl_le0
            linarith
          have hn_le : (n : ℝ) ≤ (|F.β j| + 1) / F.α j := by
            rw [le_div_iff₀ (F.hα j)]
            linarith [neg_abs_le (F.β j)]
          have hceil := Nat.le_ceil ((|F.β j| + 1) / F.α j)
          have hn_nat : n ≤ Nat.ceil ((|F.β j| + 1) / F.α j) := by
            exact_mod_cast (hn_le.trans hceil)
          exact Finset.mem_Icc.mpr ⟨hn1, by omega⟩
        calc S0.card ≤ (Finset.Icc 1 (Nat.ceil ((|F.β j| + 1) / F.α j) + 1)).card :=
              Finset.card_le_card hsub
          _ = Nat.ceil ((|F.β j| + 1) / F.α j) + 1 := by rw [Nat.card_Icc]; omega
      have hS0_sum : (X : ℝ)⁻¹ * ∑ n ∈ S0, |F.f j (b n) - U_fn j R J (b n)| ≤
          2 * ((Nat.ceil ((|F.β j| + 1) / F.α j) + 1 : ℕ) : ℝ) / (X : ℝ) := by
        have h1 : ∑ n ∈ S0, |F.f j (b n) - U_fn j R J (b n)| ≤ (S0.card : ℝ) * 2 := by
          calc ∑ n ∈ S0, |F.f j (b n) - U_fn j R J (b n)|
              ≤ ∑ _n ∈ S0, (2 : ℝ) := Finset.sum_le_sum (fun n _ => by
                  linarith [abs_sub (F.f j (b n)) (U_fn j R J (b n)),
                    F.hf_bound j (b n), hU_bound j R J (b n)])
            _ = (S0.card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        have hcardR : (S0.card : ℝ) ≤ ((Nat.ceil ((|F.β j| + 1) / F.α j) + 1 : ℕ) : ℝ) := by
          exact_mod_cast hS0_card
        calc (X : ℝ)⁻¹ * ∑ n ∈ S0, |F.f j (b n) - U_fn j R J (b n)|
            ≤ (X : ℝ)⁻¹ * ((S0.card : ℝ) * 2) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hX_pos.le)
          _ ≤ (X : ℝ)⁻¹ * (((Nat.ceil ((|F.β j| + 1) / F.α j) + 1 : ℕ) : ℝ) * 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hX_pos.le)
          _ = 2 * ((Nat.ceil ((|F.β j| + 1) / F.α j) + 1 : ℕ) : ℝ) / (X : ℝ) := by ring
      have hmaps : ∀ n ∈ Spos, b n ∈ Finset.Icc 1 Yj := by
        intro n hn
        have hn' := Finset.mem_filter.mp hn
        have hnX : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn'.1).2
        have hb_ge1 : 1 ≤ b n := by have := hn'.2; omega
        have hb_le : b n ≤ Yj := by
          have hb_real : (b n : ℝ) ≤ F.α j * (X : ℝ) + |F.β j| := by
            have hfl : (b n : ℤ) = ⌊F.α j * (n : ℝ) + F.β j⌋ := by
              dsimp [b, beattyPos, perturbedBeatty] at hb_ge1 ⊢
              simp only [add_zero] at hb_ge1 ⊢
              exact Int.toNat_of_nonneg (by omega)
            have h1 := Int.floor_le (F.α j * (n : ℝ) + F.β j)
            have h2 : (b n : ℝ) = (⌊F.α j * (n : ℝ) + F.β j⌋ : ℝ) := by exact_mod_cast hfl
            have h3 : F.α j * (n : ℝ) ≤ F.α j * (X : ℝ) := mul_le_mul_of_nonneg_left hnX (F.hα j).le
            linarith [le_abs_self (F.β j)]
          have hceil := Nat.le_ceil (F.α j * (X : ℝ) + |F.β j|)
          have hb_nat : b n ≤ Nat.ceil (F.α j * (X : ℝ) + |F.β j|) := by
            exact_mod_cast (hb_real.trans hceil)
          dsimp [Yj]; omega
        exact Finset.mem_Icc.mpr ⟨hb_ge1, hb_le⟩
      have hSpos_sum : (X : ℝ)⁻¹ * ∑ n ∈ Spos, |F.f j (b n) - U_fn j R J (b n)| ≤ B j * η := by
        have hfib := (Finset.sum_fiberwise_of_maps_to hmaps
          (fun n => |F.f j (b n) - U_fn j R J (b n)|)).symm
        rw [hfib]
        have hstep :
            ∑ m ∈ Finset.Icc 1 Yj, ∑ n ∈ Spos.filter (fun n => b n = m),
              |F.f j (b n) - U_fn j R J (b n)| ≤
            ((multiplicityBound (F.α j) |F.β j| : ℕ) : ℝ) *
              ∑ m ∈ Finset.Icc 1 Yj, |F.f j m - U_fn j R J m| := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro m hm
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hcongr : ∑ n ∈ Spos.filter (fun n => b n = m), |F.f j (b n) - U_fn j R J (b n)| =
              ((Spos.filter (fun n => b n = m)).card : ℝ) * |F.f j m - U_fn j R J m| := by
            rw [Finset.sum_congr rfl (fun n hn => by rw [(Finset.mem_filter.mp hn).2]),
              Finset.sum_const, nsmul_eq_mul]
          rw [hcongr]
          have hcard_le : (Spos.filter (fun n => b n = m)).card ≤ multiplicityBound (F.α j) |F.β j| := by
            have hsub : Spos.filter (fun n => b n = m) ⊆
                (Finset.Icc 1 X).filter (fun n => b n = m) := by
              intro n hn
              have hn' := Finset.mem_filter.mp hn
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn'.1).1, hn'.2⟩
            exact (Finset.card_le_card hsub).trans (beatty_fiber_card_le_t1 (F.α j) (F.β j) (F.hα j) X m hm1)
          have hcardR : ((Spos.filter (fun n => b n = m)).card : ℝ) ≤
              ((multiplicityBound (F.α j) |F.β j| : ℕ) : ℝ) := by exact_mod_cast hcard_le
          exact mul_le_mul_of_nonneg_right hcardR (abs_nonneg _)
        have hL1_Yj := hL1 j Yj hYj_pos
        have hsum_Yj : ∑ m ∈ Finset.Icc 1 Yj, |F.f j m - U_fn j R J m| ≤ (Yj : ℝ) * η := by
          have := mul_le_mul_of_nonneg_left hL1_Yj hYj_posR.le
          rwa [← mul_assoc, mul_inv_cancel₀ hYj_posR.ne', one_mul] at this
        calc (X : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 Yj, ∑ n ∈ Spos.filter (fun n => b n = m),
              |F.f j (b n) - U_fn j R J (b n)|
            ≤ (X : ℝ)⁻¹ * (((multiplicityBound (F.α j) |F.β j| : ℕ) : ℝ) * ((Yj : ℝ) * η)) :=
              mul_le_mul_of_nonneg_left
                (hstep.trans (mul_le_mul_of_nonneg_left hsum_Yj (by positivity)))
                (inv_nonneg.mpr hX_pos.le)
          _ = (((multiplicityBound (F.α j) |F.β j| : ℕ) : ℝ) * ((Yj : ℝ) / (X : ℝ))) * η := by ring
          _ ≤ (((multiplicityBound (F.α j) |F.β j| : ℕ) : ℝ) * (F.α j + |F.β j| + 2)) * η :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hYj_le (by positivity)) hη_pos.le
          _ ≤ B j * η := by
              dsimp [B]; nlinarith
      linarith
    have hsum_j :
        ∑ j : Fin F.k, ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
          |F.f j (beattyPos (F.α j) (F.β j) (fun _ => 0) n) -
            U_fn j R J (beattyPos (F.α j) (F.β j) (fun _ => 0) n)| < ε / 2 := by
      have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hj_bound j)
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul] at h1
      have h2_sum : (∑ j : Fin F.k, 2 * ((Nat.ceil ((|F.β j| + 1) / F.α j) + 1 : ℕ) : ℝ)) =
          2 * (N_zero : ℝ) := by
        rw [← Finset.mul_sum]
        congr 1
        dsimp [N_zero]; push_cast; rfl
      rw [h2_sum] at h1
      have hB_le : (∑ j : Fin F.k, B j) * η ≤ ε / 4 := by
        have hle : ∑ j : Fin F.k, B j ≤ Bsum := by
          dsimp [Bsum]
          exact Finset.sum_le_sum (fun j _ => by linarith)
        have hmul : Bsum * η = ε / 4 := by dsimp [η]; field_simp [hBsum_pos.ne']
        nlinarith
      have hX_big : 8 * ((N_zero : ℝ) + 1) / ε < (X : ℝ) := by
        have hlt : Nat.ceil (8 * ((N_zero : ℝ) + 1) / ε) < X := by
          have : Nat.ceil (8 * ((N_zero : ℝ) + 1) / ε) + 1 ≤ X := le_trans (le_max_right _ _) hX
          omega
        calc 8 * ((N_zero : ℝ) + 1) / ε
            ≤ (Nat.ceil (8 * ((N_zero : ℝ) + 1) / ε) : ℝ) := Nat.le_ceil _
          _ < (X : ℝ) := by exact_mod_cast hlt
      have hzero_small : 2 * (N_zero : ℝ) / (X : ℝ) < ε / 4 := by
        rw [div_lt_iff₀ hX_pos]
        have := (div_lt_iff₀ hε).mp hX_big
        linarith
      linarith
    set A_X : ℝ := ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
        ∏ j : Fin F.k, F.f j (beattyPos (F.α j) (F.β j) (fun _ => 0) n)
    set U_X : ℝ := ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
        ∏ j : Fin F.k, U_fn j R J (beattyPos (F.α j) (F.β j) (fun _ => 0) n)
    set P_per : ℝ := ∏ j : Fin F.k, periodicApproxMean (F.f j) (F.χ j) (F.q j) R J
    set P_M : ℝ := ∏ j : Fin F.k, M j
    have hsplit : A_X - P_M = (A_X - U_X) + (U_X - P_per) + (P_per - P_M) := by ring
    have hpm : |P_per - P_M| = |P_M - P_per| := abs_sub_comm _ _
    calc |A_X - P_M|
        ≤ |A_X - U_X| + |U_X - P_per| + |P_per - P_M| := by
          rw [hsplit]
          linarith [abs_add_le ((A_X - U_X) + (U_X - P_per)) (P_per - P_M),
            abs_add_le (A_X - U_X) (U_X - P_per)]
      _ < ε := by linarith
  -- Logarithmic average via ordinary-to-logarithmic partial summation
  have hlog_tend :
      ∀ ε > 0, ∃ R₀ : ℝ, 1 < R₀ ∧
        ∀ U V : ℕ, 1 ≤ U → R₀ ≤ (V : ℝ) / (U : ℝ) →
          |((Real.log ((V : ℝ) / (U : ℝ)))⁻¹) *
            ∑ n ∈ Finset.Ioc U V,
              (∏ j : Fin F.k, F.f j (beattyPos (F.α j) (F.β j) (fun _ => 0) n)) / (n : ℝ) -
            ∏ j : Fin F.k, M j| ≤ ε := by
    apply ord_to_log_real_via_t3
      (fun n => ∏ j : Fin F.k, F.f j (beattyPos (F.α j) (F.β j) (fun _ => 0) n))
      1 (∏ j : Fin F.k, M j)
    · intro n
      rw [Finset.abs_prod]
      have hprod_le : ∀ (s : Finset (Fin F.k)) (g : Fin F.k → ℝ),
          (∀ x ∈ s, 0 ≤ g x) → (∀ x ∈ s, g x ≤ 1) → ∏ x ∈ s, g x ≤ 1 := by
        intro s g h0 h1
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.prod_insert hx]
          have h0s : ∀ y ∈ s, 0 ≤ g y := fun y hy => h0 y (Finset.mem_insert_of_mem hy)
          have h1s : ∀ y ∈ s, g y ≤ 1 := fun y hy => h1 y (Finset.mem_insert_of_mem hy)
          have hp0 : 0 ≤ ∏ y ∈ s, g y := Finset.prod_nonneg h0s
          calc g x * ∏ y ∈ s, g y ≤ 1 * 1 :=
                mul_le_mul (h1 x (Finset.mem_insert_self x s)) (ih h0s h1s) hp0 (by norm_num)
            _ = 1 := one_mul 1
      exact hprod_le Finset.univ _ (fun _ _ => abs_nonneg _) (fun j _ => F.hf_bound j _)
    · exact hprod_tend
  exact ⟨M, hM, hprod_tend, hlog_tend⟩

/-! ### Part 2 Main Reduction: Elliott Distance Transfer, Height Bounds, and Sharpness -/

private theorem prime_dvd_two_div_le (q X : ℕ) (hq : 1 ≤ q) :
    ∑ p ∈ ((Finset.Icc 1 X).filter Nat.Prime).filter (fun p => p ∣ q), (2 : ℝ) / (p : ℝ) ≤
      (q : ℝ) := by
  have hsub : ((Finset.Icc 1 X).filter Nat.Prime).filter (fun p => p ∣ q) ⊆ q.primeFactors := by
    intro p hp
    have hp1 := Finset.mem_filter.mp hp
    have hp_prime := (Finset.mem_filter.mp hp1.1).2
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp1.2, by omega⟩
  have hterm : ∀ p ∈ ((Finset.Icc 1 X).filter Nat.Prime).filter (fun p => p ∣ q),
      (2 : ℝ) / (p : ℝ) ≤ 1 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
    exact (div_le_one (by linarith)).mpr hp2
  have hsum_le : ∑ p ∈ ((Finset.Icc 1 X).filter Nat.Prime).filter (fun p => p ∣ q),
      (2 : ℝ) / (p : ℝ) ≤ (q.primeFactors.card : ℝ) := by
    calc ∑ p ∈ ((Finset.Icc 1 X).filter Nat.Prime).filter (fun p => p ∣ q), (2 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ ((Finset.Icc 1 X).filter Nat.Prime).filter (fun p => p ∣ q), (1 : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (((((Finset.Icc 1 X).filter Nat.Prime).filter (fun p => p ∣ q)).card : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (q.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have hcard_le_q : q.primeFactors.card ≤ q := by
    have hpow : 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p := by
      calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ q.primeFactors, p :=
            Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    have hprod_le : ∏ p ∈ q.primeFactors, p ≤ q :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
    have hlt_pow : q.primeFactors.card ≤ 2 ^ q.primeFactors.card :=
      Nat.le_of_lt (Nat.lt_two_pow_self)
    omega
  have hcardR : (q.primeFactors.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcard_le_q
  linarith

private theorem elliott_reduction (E : ElliottMomentInput) :
    (∀ X j,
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
            (beattyPos (E.α j) (E.β j) (fun _ => 0) n)‖) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X j
    have hT7 := target7_pretentious_distance_randomization_and_centering.{0}.2.1
      (E.f_X X j) (E.ω_X X j) (E.χ_X X j) (E.t_X X j) (E.q_X X j) X
      (E.hf_X X j) (E.hω_X X j) (E.hχ_X_bound X j) (E.hχ_X_unit X j)
    have hq_sum := prime_dvd_two_div_le (E.q_X X j) X (E.hq_X X j).1
    have hq_K₀ := (E.hq_X X j).2
    have hd1 := E.hdist_fω X j
    have hd2 := E.hdist_ωχ X j
    linarith
  · let C_lin : ℝ := ∑ j : Fin E.k,
        (2 * E.K_mom * E.α j / ((E.D₀ : ℝ) * (E.hi j - E.lo j)))
    have hterm_nn : ∀ j : Fin E.k,
        0 ≤ 2 * E.K_mom * E.α j / ((E.D₀ : ℝ) * (E.hi j - E.lo j)) := by
      intro j
      have hD₀_pos : (0 : ℝ) < (E.D₀ : ℝ) := by exact_mod_cast (show 0 < E.D₀ by have := E.hD₀; omega)
      have hgap_pos : 0 < E.hi j - E.lo j := sub_pos.mpr (E.hbox j)
      have hnum_nn : 0 ≤ 2 * E.K_mom * E.α j := mul_nonneg (mul_nonneg (by norm_num) E.hK_mom) (E.hα j).le
      exact div_nonneg hnum_nn (mul_pos hD₀_pos hgap_pos).le
    refine ⟨C_lin, Finset.sum_nonneg (fun j _ => hterm_nn j), ?_⟩
    intro X hX j
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hT8 := target8_torus_taylor_leibniz_and_vandermonde.2.2.2.2.2.2.1
      E.k E.α E.β_tilde E.lo E.hi (E.t_X X) E.D₀ (X : ℝ) E.K_mom
      E.hα E.hbox E.hD₀ hX_pos E.hK_mom (E.hmom_1 X hX) j
    have hsingle : 2 * E.K_mom * E.α j / ((E.D₀ : ℝ) * (E.hi j - E.lo j)) ≤ C_lin :=
      Finset.single_le_sum (f := fun i : Fin E.k =>
        2 * E.K_mom * E.α i / ((E.D₀ : ℝ) * (E.hi i - E.lo i)))
        (fun i _ => hterm_nn i) (Finset.mem_univ j)
    nlinarith
  · obtain ⟨C_v, hCv_nn, hCv⟩ :=
      target8_torus_taylor_leibniz_and_vandermonde.2.2.2.2.2.2.2 E.m₀ E.q_pts E.hm₀ E.hq_pts
    refine ⟨C_v * E.K_mom, mul_nonneg hCv_nn E.hK_mom, ?_⟩
    intro X hX j
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    exact hCv (X : ℝ) E.K_mom (E.t_gen X) hX1 E.hK_mom (E.hmom_gen X hX) j
  · exact target9_second_derivative_cotangent_and_sharpness_witness.2.2.2 E.k E.hk E.α E.β E.hα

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
              (beattyPos (E.α j) (E.β j) (fun _ => 0) n)‖)) :=
  ⟨frantzikinakis_reduction F, elliott_reduction E⟩

end BeattyChowlaElliott
