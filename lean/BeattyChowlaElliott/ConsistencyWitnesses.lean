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
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Consistency Witnesses for Quantitative Interfaces

Proves mechanical, nontrivial joint inhabitance of all three quantitative reduction interfaces
(`MovingSlopeSamplingInput`, `FrantzikinakisCellInput`, and `ElliottMomentInput`) used in
Targets 5 and 10, demonstrating that the interfaces are mutually consistent and non-vacuous
(with unit-modulus oscillating weights, `k = 2` nontrivial slopes, and `±X` frequencies).
-/

namespace BeattyChowlaElliott

open scoped BigOperators

/-! ### Helper: Geometric-Sum Bound for Irrational-Phase Periodic Sums -/

private lemma exp_two_pi_I_sqrt2_mul_ne_one (Q : ℕ) (hQ : 1 ≤ Q) :
    Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (Q : ℝ)) : ℝ) : ℂ)) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hre : Real.sqrt 2 * (Q : ℝ) = (k : ℝ) := by
    have hmul : (2 * Real.pi * Complex.I) * (((Real.sqrt 2 * (Q : ℝ)) : ℝ) : ℂ) =
        (2 * Real.pi * Complex.I) * (k : ℂ) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hk
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hcast := mul_left_cancel₀ hpi hmul
    exact_mod_cast hcast
  have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat : (((k : ℚ) / (Q : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
    push_cast
    rw [div_eq_iff hQ0]
    exact hre.symm
  exact irrational_sqrt_two ⟨(k : ℚ) / (Q : ℚ), hrat⟩

private lemma norm_sum_geom_Ico (z : ℂ) (hz : z ≠ 1) (hz_norm : ‖z‖ = 1) (a b : ℕ) :
    ‖∑ m ∈ Finset.Ico a b, z ^ m‖ ≤ 2 / ‖z - 1‖ := by
  by_cases hab : a ≤ b
  · have hmul : (z - 1) * ∑ m ∈ Finset.Ico a b, z ^ m = z ^ b - z ^ a := by
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ k hak ih =>
        rw [Finset.sum_Ico_succ_top hak, mul_add, ih]
        ring
    have hne : ‖z - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
    have h1 : ‖z - 1‖ * ‖∑ m ∈ Finset.Ico a b, z ^ m‖ = ‖z ^ b - z ^ a‖ := by
      rw [← norm_mul, hmul]
    have h2 : ‖z ^ b - z ^ a‖ ≤ 2 := by
      calc ‖z ^ b - z ^ a‖ ≤ ‖z ^ b‖ + ‖z ^ a‖ := norm_sub_le _ _
        _ = ‖z‖ ^ b + ‖z‖ ^ a := by rw [norm_pow, norm_pow]
        _ = 2 := by rw [hz_norm]; norm_num
    rw [le_div_iff₀ (lt_of_le_of_ne (norm_nonneg _) hne.symm)]
    linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]
    exact div_nonneg (by norm_num) (norm_nonneg _)

private lemma norm_exp_two_pi_I_real (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  have h : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma truncSqfreeMask_periodic (R : ℕ) :
    ∀ m : ℕ, truncSqfreeMask R (m + ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, p ^ 2) =
      truncSqfreeMask R m := by
  intro m
  unfold truncSqfreeMask
  congr 1
  apply propext
  constructor <;> intro h p hp hd
  · apply h p hp
    have hpQ : p ^ 2 ∣ ∏ q ∈ (Finset.Icc 1 R).filter Nat.Prime, q ^ 2 :=
      Finset.dvd_prod_of_mem _ hp
    exact dvd_add hd hpQ
  · apply h p hp
    have hpQ : p ^ 2 ∣ ∏ q ∈ (Finset.Icc 1 R).filter Nat.Prime, q ^ 2 :=
      Finset.dvd_prod_of_mem _ hp
    exact (Nat.dvd_add_left hpQ).mp hd

private lemma beattyPos_one_zero (n : ℕ) : beattyPos 1 0 (fun _ => 0) n = n := by
  unfold beattyPos perturbedBeatty
  simp

private lemma beattyPos_two_zero (n : ℕ) : beattyPos 2 0 (fun _ => 0) n = 2 * n := by
  unfold beattyPos perturbedBeatty
  have h : (2 : ℝ) * (n : ℝ) + 0 = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  rw [h, Int.floor_natCast, add_zero, Int.toNat_natCast]

private lemma ratHeight_self (n : ℕ) (hn : 1 ≤ n) : ratHeight n n = 1 := by
  unfold ratHeight
  rw [max_self, Nat.gcd_self, Nat.div_self (by omega)]

private lemma ratHeight_one_two (n : ℕ) (hn : 1 ≤ n) : ratHeight n (2 * n) = 2 := by
  unfold ratHeight
  have hmax : max n (2 * n) = 2 * n := max_eq_right (by omega)
  have hgcd : Nat.gcd n (2 * n) = n := Nat.gcd_eq_left ⟨2, by ring⟩
  rw [hmax, hgcd, Nat.mul_div_cancel _ (by omega)]

private lemma ratHeight_two_one (n : ℕ) (hn : 1 ≤ n) : ratHeight (2 * n) n = 2 := by
  unfold ratHeight
  rw [max_comm, Nat.gcd_comm]
  exact ratHeight_one_two n hn

private lemma min'_eq_of_eq {α : Type*} [LinearOrder α] {s t : Finset α}
    (h : s = t) (hs : s.Nonempty) (ht : t.Nonempty) : s.min' hs = t.min' ht := by
  subst h; rfl

private lemma heightRoot_one_two_const (M n : ℕ) (hn : 1 ≤ n) :
    heightRoot M (fun j : Fin 2 => if j = 0 then n else 2 * n) =
      heightRoot M (fun j : Fin 2 => if j = 0 then 1 else 2) := by
  funext i
  unfold heightRoot
  have hrel : ∀ u v : Fin 2,
      ratHeight (if u = 0 then n else 2 * n) (if v = 0 then n else 2 * n) =
      ratHeight (if u = 0 then 1 else 2) (if v = 0 then 1 else 2) := by
    intro u v
    fin_cases u <;> fin_cases v
    · simp [ratHeight_self, hn]
    · change ratHeight n (2 * n) = ratHeight 1 2
      rw [ratHeight_one_two n hn, ratHeight_one_two 1 le_rfl]
    · change ratHeight (2 * n) n = ratHeight 2 1
      rw [ratHeight_two_one n hn, ratHeight_two_one 1 le_rfl]
    · change ratHeight (2 * n) (2 * n) = ratHeight 2 2
      rw [ratHeight_self (2 * n) (by omega), ratHeight_self 2 (by omega)]
  have hreach : heightReach M (fun j : Fin 2 => if j = 0 then n else 2 * n) =
      heightReach M (fun j : Fin 2 => if j = 0 then 1 else 2) := by
    funext u v
    unfold heightReach
    simp only [hrel]
  apply min'_eq_of_eq
  ext x
  simp [hreach]

private lemma periodic_sum_irrational_phase_bound (Q : ℕ) (hQ : 1 ≤ Q)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ m, P (m + Q) ↔ P m) (a b : ℕ) :
    ‖∑ n ∈ Finset.Icc a b,
      (if P n then Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (n : ℝ)) : ℝ) : ℂ))
        else 0)‖ ≤
      (2 * (Q : ℝ)) /
        ‖Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (Q : ℝ)) : ℝ) : ℂ)) - 1‖ := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (Q : ℝ)) : ℝ) : ℂ))
  have hz_ne : z ≠ 1 := exp_two_pi_I_sqrt2_mul_ne_one Q hQ
  have hz_norm : ‖z‖ = 1 := norm_exp_two_pi_I_real (Real.sqrt 2 * (Q : ℝ))
  have hP_mod : ∀ n, P n ↔ P (n % Q) := by
    intro n
    have hdiv : n = n % Q + Q * (n / Q) := by linarith [Nat.div_add_mod n Q]
    conv_lhs => rw [hdiv]
    induction (n / Q) with
    | zero => simp
    | succ k ih =>
      have : n % Q + Q * (k + 1) = (n % Q + Q * k) + Q := by ring
      rw [this, hP, ih]
  have hpart : ∑ n ∈ Finset.Icc a b,
      (if P n then Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (n : ℝ)) : ℝ) : ℂ))
        else 0) =
      ∑ r ∈ Finset.range Q,
        ∑ n ∈ (Finset.Icc a b).filter (fun n => n % Q = r),
          (if P n then Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (n : ℝ)) : ℝ) : ℂ))
            else 0) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n % Q)
      (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n (by omega)))]
  rw [hpart]
  have hterm : ∀ r ∈ Finset.range Q,
      ‖∑ n ∈ (Finset.Icc a b).filter (fun n => n % Q = r),
        (if P n then Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (n : ℝ)) : ℝ) : ℂ))
          else 0)‖ ≤
      2 / ‖z - 1‖ := by
    intro r hr
    have hrQ : r < Q := Finset.mem_range.mp hr
    by_cases hPr : P r
    · have hfilt : ∀ n ∈ (Finset.Icc a b).filter (fun n => n % Q = r), P n := by
        intro n hn
        rw [hP_mod, (Finset.mem_filter.mp hn).2]
        exact hPr
      have heq1 : ∑ n ∈ (Finset.Icc a b).filter (fun n => n % Q = r),
          (if P n then Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (n : ℝ)) : ℝ) : ℂ))
            else 0) =
          ∑ n ∈ (Finset.Icc a b).filter (fun n => n % Q = r),
            Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (n : ℝ)) : ℝ) : ℂ)) := by
        apply Finset.sum_congr rfl
        intro n hn
        simp [hfilt n hn]
      rw [heq1]
      set lo : ℕ := if a ≤ r then 0 else (a - r + Q - 1) / Q
      set hi : ℕ := if b < r then 0 else (b - r) / Q + 1
      have hbij : ∑ n ∈ (Finset.Icc a b).filter (fun n => n % Q = r),
          Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (n : ℝ)) : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (r : ℝ)) : ℝ) : ℂ)) *
            ∑ m ∈ Finset.Ico lo hi, z ^ m := by
        rw [Finset.mul_sum]
        symm
        apply Finset.sum_bij (fun m _ => m * Q + r)
        · intro m hm
          rw [Finset.mem_Ico] at hm
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · by_cases har : a ≤ r
            · omega
            · simp only [lo, har, ite_false] at hm
              have h1 : (a - r + Q - 1) / Q * Q + (a - r + Q - 1) % Q = a - r + Q - 1 := by
                rw [mul_comm]; exact Nat.div_add_mod _ _
              have h2 : (a - r + Q - 1) % Q < Q := Nat.mod_lt _ (by omega)
              have h3 : (a - r + Q - 1) / Q * Q ≤ m * Q := Nat.mul_le_mul_right Q hm.1
              omega
          · by_cases hbr : b < r
            · simp only [hi, hbr, ite_true] at hm; omega
            · simp only [hi, hbr, ite_false] at hm
              have h1 : m ≤ (b - r) / Q := by omega
              have h2 : m * Q ≤ (b - r) / Q * Q := Nat.mul_le_mul_right Q h1
              have h3 : (b - r) / Q * Q ≤ b - r := by
                rw [mul_comm]; exact Nat.mul_div_le (b - r) Q
              omega
          · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrQ]
        · intro m₁ _ m₂ _ h
          have : m₁ * Q = m₂ * Q := by omega
          exact Nat.eq_of_mul_eq_mul_right (by omega) this
        · intro n hn
          rw [Finset.mem_filter, Finset.mem_Icc] at hn
          have hdiv : n / Q * Q + r = n := by
            rw [← hn.2, mul_comm]; exact Nat.div_add_mod n Q
          refine ⟨n / Q, Finset.mem_Ico.mpr ⟨?_, ?_⟩, hdiv⟩
          · by_cases har : a ≤ r
            · simp [lo, har]
            · simp only [lo, har, ite_false]
              have hge : a - r ≤ Q * (n / Q) := by rw [mul_comm]; omega
              exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
          · by_cases hbr : b < r
            · exfalso; omega
            · simp only [hi, hbr, ite_false]
              have hle : n / Q ≤ (b - r) / Q := by
                have : n / Q * Q ≤ b - r := by omega
                exact (Nat.le_div_iff_mul_le (by omega)).mpr this
              omega
        · intro m _
          rw [← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1
          push_cast
          ring
      rw [hbij, norm_mul, norm_exp_two_pi_I_real (Real.sqrt 2 * (r : ℝ)), one_mul]
      exact norm_sum_geom_Ico z hz_ne hz_norm lo hi
    · have heq0 : ∑ n ∈ (Finset.Icc a b).filter (fun n => n % Q = r),
          (if P n then Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (n : ℝ)) : ℝ) : ℂ))
            else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        have hnot : ¬ P n := by
          rw [hP_mod, (Finset.mem_filter.mp hn).2]
          exact hPr
        simp [hnot]
      rw [heq0, norm_zero]
      exact div_nonneg (by norm_num) (norm_nonneg _)
  calc ‖∑ r ∈ Finset.range Q,
        ∑ n ∈ (Finset.Icc a b).filter (fun n => n % Q = r),
          (if P n then Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (n : ℝ)) : ℝ) : ℂ))
            else 0)‖
      ≤ ∑ r ∈ Finset.range Q,
          ‖∑ n ∈ (Finset.Icc a b).filter (fun n => n % Q = r),
            (if P n then Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (n : ℝ)) : ℝ) : ℂ))
              else 0)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.range Q, (2 / ‖z - 1‖) := Finset.sum_le_sum hterm
    _ = (2 * (Q : ℝ)) / ‖z - 1‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-! ### 1. Nontrivial Joint Witness for `MovingSlopeSamplingInput` (`k = 2`, unit-modulus `w`) -/

/-- Concrete nontrivial witness for `MovingSlopeSamplingInput` with `k = 2`, slopes `(1, 2)`,
unit-modulus oscillating weight `w(n) = e(√2 n)`, `ℓ ≡ 1`, `D(X) = ⌊√X⌋`, and `C_samp = 0`. -/
public theorem nonempty_moving_slope_sampling_input : Nonempty MovingSlopeSamplingInput := by
  refine ⟨{
    k := 2
    hk := by norm_num
    c := 1
    C := 2
    hc := by norm_num
    hcC := by norm_num
    α := fun _ j => if j = 0 then 1 else 2
    hα := fun _ j => by fin_cases j <;> norm_num
    β := fun _ _ => 0
    hβ := fun _ _ => by norm_num
    e := fun _ _ _ => 0
    he := fun _ _ _ => by norm_num
    I_lo := fun X => X
    I_hi := fun X => 2 * X
    hI := fun X => ⟨le_rfl, le_rfl⟩
    w := fun _ n => Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (n : ℝ)) : ℝ) : ℂ))
    hw := fun _ n => le_of_eq (norm_exp_two_pi_I_real (Real.sqrt 2 * (n : ℝ)))
    ℓ := fun _ => 1
    hℓ := ⟨rfl, fun _ => Or.inl rfl, fun _ _ _ _ => by ring⟩
    D := Nat.sqrt
    hD_top := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨b * b, fun n hn => ?_⟩
      exact Nat.le_sqrt.mpr hn
    hD_little := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨Nat.ceil (1 / ε ^ 2) + 1, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      have hn1 : 1 ≤ n := by omega
      have hsq : ((Nat.sqrt n : ℝ)) ^ 2 ≤ (n : ℝ) := by
        rw [sq]; exact_mod_cast Nat.sqrt_le n
      have hsq_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        exact hsq
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hdiv : (Nat.sqrt n : ℝ) / (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by
        calc (Nat.sqrt n : ℝ) / (n : ℝ) ≤ Real.sqrt (n : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_right hsq_le (le_of_lt hn_pos)
          _ = 1 / Real.sqrt (n : ℝ) := by
              have hrt : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
                Real.mul_self_sqrt (le_of_lt hn_pos)
              have hrt0 : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
              field_simp [hrt0]
              linarith
      have hgt : 1 / ε ^ 2 < (n : ℝ) := by
        have : (Nat.ceil (1 / ε ^ 2) : ℝ) < (n : ℝ) := by
          exact_mod_cast (show Nat.ceil (1 / ε ^ 2) < n by omega)
        exact lt_of_le_of_lt (Nat.le_ceil _) this
      have hrt_gt : 1 / ε < Real.sqrt (n : ℝ) := by
        rw [Real.lt_sqrt (by positivity)]
        simpa [div_pow, one_pow] using hgt
      have hlt : 1 / Real.sqrt (n : ℝ) < ε := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr hn_pos)]
        have := (div_lt_iff₀ hε).mp hrt_gt
        linarith
      exact lt_of_le_of_lt hdiv hlt
    C_samp := 0
    hC_samp := le_rfl
    hsamp := ?_
  }⟩
  intro R mask M _hM J root _hroot _hodd ε hε
  set Q : ℕ := ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, p ^ 2
  have hQ : 1 ≤ Q := by
    apply Nat.one_le_iff_ne_zero.mpr
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero 2 (Nat.Prime.ne_zero (Finset.mem_filter.mp hp).2)
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (Q : ℝ)) : ℝ) : ℂ))
  have hz_ne : z ≠ 1 := exp_two_pi_I_sqrt2_mul_ne_one Q hQ
  have hden_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
  set B : ℝ := (2 * (Q : ℝ)) / ‖z - 1‖
  refine ⟨Nat.ceil (B / ε) + 1, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hprod_one : ∀ n : ℕ,
      (compRatioProd root (fun _ => 1)
          (fun j : Fin 2 => beattyPos (if j = 0 then 1 else 2) 0 (fun _ => 0) n) J : ℂ) *
        ∏ _r ∈ oddRoots root J, ((1 : ℤ) : ℂ) = 1 := by
    intro n
    simp [compRatioProd, ratSignExt]
  have hb_eq : ∀ n : ℕ, (fun j : Fin 2 => beattyPos (if j = 0 then 1 else 2) 0 (fun _ => 0) n) =
      (fun j : Fin 2 => if j = 0 then n else 2 * n) := by
    intro n; funext j; fin_cases j <;> simp [beattyPos_one_zero, beattyPos_two_zero]
  by_cases hrt : heightRoot M (fun j : Fin 2 => if j = 0 then 1 else 2) = root
  · let P : ℕ → Prop := fun n =>
      ∀ j : Fin 2, (truncSqfreeMask R (if j = 0 then n else 2 * n) = 1) ↔ mask j = true
    have hP_per : ∀ m, P (m + Q) ↔ P m := by
      intro m
      constructor <;> intro h j <;> have hj := h j <;> fin_cases j
      · simpa [Q, truncSqfreeMask_periodic] using hj
      · have h2 : 2 * (m + Q) = 2 * m + Q + Q := by ring
        simpa [h2, Q, truncSqfreeMask_periodic] using hj
      · simpa [Q, truncSqfreeMask_periodic] using hj
      · have h2 : 2 * (m + Q) = 2 * m + Q + Q := by ring
        simpa [h2, Q, truncSqfreeMask_periodic] using hj
    have hsum_eq : ∑ n ∈ Finset.Icc X (2 * X),
        (if (∀ j : Fin 2, (truncSqfreeMask R (beattyPos (if j = 0 then 1 else 2) 0 (fun _ => 0) n) = 1) ↔
              mask j = true)
          then Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (n : ℝ)) : ℝ) : ℂ)) else 0) *
        (if heightRoot M (fun j : Fin 2 => beattyPos (if j = 0 then 1 else 2) 0 (fun _ => 0) n) = root then
          (compRatioProd root (fun _ => 1)
              (fun j : Fin 2 => beattyPos (if j = 0 then 1 else 2) 0 (fun _ => 0) n) J : ℂ) *
            ∏ _r ∈ oddRoots root J, ((1 : ℤ) : ℂ)
        else 0) =
        ∑ n ∈ Finset.Icc X (2 * X),
          (if P n then Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (n : ℝ)) : ℝ) : ℂ))
            else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn1 : 1 ≤ n := le_trans hX1 (Finset.mem_Icc.mp hn).1
      rw [hprod_one n]
      have hbi : ∀ j : Fin 2, beattyPos (if j = 0 then 1 else 2) 0 (fun _ => 0) n =
          (if j = 0 then n else 2 * n) := fun j => congrFun (hb_eq n) j
      simp only [hbi, heightRoot_one_two_const M n hn1, hrt, ite_true, mul_one, P]
    rw [hsum_eq, norm_mul, norm_inv, Complex.norm_natCast]
    have hbd := periodic_sum_irrational_phase_bound Q hQ P hP_per X (2 * X)
    have hB_le : (X : ℝ)⁻¹ * B ≤ ε := by
      rw [inv_mul_le_iff₀ hXpos]
      have hceil : B / ε ≤ (X : ℝ) := by
        have : (Nat.ceil (B / ε) : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast (show Nat.ceil (B / ε) ≤ X by omega)
        exact le_trans (Nat.le_ceil _) this
      have := (div_le_iff₀ hε).mp hceil
      linarith
    calc (X : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc X (2 * X),
          (if P n then Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (n : ℝ)) : ℝ) : ℂ))
            else 0)‖
        ≤ (X : ℝ)⁻¹ * B := mul_le_mul_of_nonneg_left hbd (by positivity)
      _ ≤ ε := hB_le
      _ = 0 / (M : ℝ) + ε := by simp
  · have hsum0 : ∑ n ∈ Finset.Icc X (2 * X),
        (if (∀ j : Fin 2, (truncSqfreeMask R (beattyPos (if j = 0 then 1 else 2) 0 (fun _ => 0) n) = 1) ↔
              mask j = true)
          then Complex.exp (2 * Real.pi * Complex.I * (((Real.sqrt 2 * (n : ℝ)) : ℝ) : ℂ)) else 0) *
        (if heightRoot M (fun j : Fin 2 => beattyPos (if j = 0 then 1 else 2) 0 (fun _ => 0) n) = root then
          (compRatioProd root (fun _ => 1)
              (fun j : Fin 2 => beattyPos (if j = 0 then 1 else 2) 0 (fun _ => 0) n) J : ℂ) *
            ∏ _r ∈ oddRoots root J, ((1 : ℤ) : ℂ)
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hn1 : 1 ≤ n := le_trans hX1 (Finset.mem_Icc.mp hn).1
      simp only [hb_eq n, heightRoot_one_two_const M n hn1, hrt, ite_false, mul_zero]
    rw [hsum0, mul_zero, norm_zero]
    simp [le_of_lt hε]

/-! ### 2. Nontrivial Joint Witness for `FrantzikinakisCellInput` -/

private lemma periodic_real_cesaro_mean (g : ℕ → ℝ) (Q : ℕ) (hQ : 1 ≤ Q)
    (hg_per : ∀ m ≥ 1, g (m + Q) = g m) (hg_bd : ∀ m, |g m| ≤ 1) :
    Filter.Tendsto (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X, g n)
      Filter.atTop (nhds (((Q : ℝ)⁻¹) * ∑ r ∈ Finset.Icc 1 Q, g r)) := by
  set S : ℝ := ∑ r ∈ Finset.Icc 1 Q, g r
  have hblock : ∀ k : ℕ, ∑ n ∈ Finset.Icc 1 (k * Q), g n = (k : ℝ) * S := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hkQ : (k + 1) * Q = k * Q + Q := by ring
      have hsplit : Finset.Icc 1 ((k + 1) * Q) =
          Finset.Icc 1 (k * Q) ∪ Finset.Icc (k * Q + 1) ((k + 1) * Q) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, hkQ]; omega
      have hdisj : Disjoint (Finset.Icc 1 (k * Q)) (Finset.Icc (k * Q + 1) ((k + 1) * Q)) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        rw [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj, ih]
      have hshift : ∑ n ∈ Finset.Icc (k * Q + 1) ((k + 1) * Q), g n = S := by
        symm
        apply Finset.sum_bij (fun r _ => r + k * Q)
        · intro r hr; rw [Finset.mem_Icc] at hr ⊢; rw [hkQ]; omega
        · intro r₁ _ r₂ _ h; omega
        · intro n hn; rw [Finset.mem_Icc] at hn; rw [hkQ] at hn
          refine ⟨n - k * Q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r hr
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have hiter : ∀ t : ℕ, g (r + t * Q) = g r := by
            intro t
            induction t with
            | zero => simp
            | succ t iht =>
              have : r + (t + 1) * Q = (r + t * Q) + Q := by ring
              rw [this, hg_per _ (by omega), iht]
          exact (hiter k).symm
      rw [hshift]
      push_cast; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (2 * (Q : ℝ) / ε) + 1, fun X hX => ?_⟩
  rw [Real.dist_eq]
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : 1 ≤ X := by omega
    positivity
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  set k : ℕ := X / Q
  set rem : ℕ := X % Q
  have hXeq : X = k * Q + rem := by rw [mul_comm]; exact (Nat.div_add_mod X Q).symm
  have hrem_lt : rem < Q := Nat.mod_lt X (by omega)
  have hsplit : Finset.Icc 1 X = Finset.Icc 1 (k * Q) ∪ Finset.Icc (k * Q + 1) X := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (k * Q)) (Finset.Icc (k * Q + 1) X) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    rw [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj, hblock k]
  have hS_bd : |S| ≤ (Q : ℝ) := by
    calc |S| ≤ ∑ r ∈ Finset.Icc 1 Q, |g r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.Icc 1 Q, (1 : ℝ) := Finset.sum_le_sum (fun r _ => hg_bd r)
      _ = (Q : ℝ) := by simp
  have hrem_bd : |∑ n ∈ Finset.Icc (k * Q + 1) X, g n| ≤ (Q : ℝ) := by
    calc |∑ n ∈ Finset.Icc (k * Q + 1) X, g n|
        ≤ ∑ n ∈ Finset.Icc (k * Q + 1) X, |g n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc (k * Q + 1) X, (1 : ℝ) := Finset.sum_le_sum (fun n _ => hg_bd n)
      _ = ((Finset.Icc (k * Q + 1) X).card : ℝ) := by simp
      _ ≤ (Q : ℝ) := by
          rw [Nat.card_Icc]
          have : X + 1 - (k * Q + 1) ≤ Q := by omega
          exact_mod_cast this
  have hdiff : (X : ℝ)⁻¹ * ((k : ℝ) * S + ∑ n ∈ Finset.Icc (k * Q + 1) X, g n) - (Q : ℝ)⁻¹ * S =
      (X : ℝ)⁻¹ * (∑ n ∈ Finset.Icc (k * Q + 1) X, g n - (rem : ℝ) * ((Q : ℝ)⁻¹ * S)) := by
    have hXr : (X : ℝ) = (k : ℝ) * (Q : ℝ) + (rem : ℝ) := by exact_mod_cast hXeq
    have hX0 : (X : ℝ) ≠ 0 := ne_of_gt hXpos
    have hQ0 : (Q : ℝ) ≠ 0 := ne_of_gt hQpos
    apply mul_left_cancel₀ hX0
    apply mul_left_cancel₀ hQ0
    calc (Q : ℝ) * ((X : ℝ) * ((X : ℝ)⁻¹ * ((k : ℝ) * S + ∑ n ∈ Finset.Icc (k * Q + 1) X, g n) - (Q : ℝ)⁻¹ * S))
        = (Q : ℝ) * ((k : ℝ) * S + ∑ n ∈ Finset.Icc (k * Q + 1) X, g n) - (X : ℝ) * S := by
            field_simp [hX0, hQ0]
      _ = (Q : ℝ) * (∑ n ∈ Finset.Icc (k * Q + 1) X, g n) - (rem : ℝ) * S := by
            rw [hXr]; ring
      _ = (Q : ℝ) * ((X : ℝ) * ((X : ℝ)⁻¹ * (∑ n ∈ Finset.Icc (k * Q + 1) X, g n - (rem : ℝ) * ((Q : ℝ)⁻¹ * S)))) := by
            field_simp [hX0, hQ0]
  rw [hdiff, abs_mul, abs_inv, abs_of_pos hXpos]
  have hnum : |∑ n ∈ Finset.Icc (k * Q + 1) X, g n - (rem : ℝ) * ((Q : ℝ)⁻¹ * S)| ≤ 2 * (Q : ℝ) := by
    calc |∑ n ∈ Finset.Icc (k * Q + 1) X, g n - (rem : ℝ) * ((Q : ℝ)⁻¹ * S)|
        ≤ |∑ n ∈ Finset.Icc (k * Q + 1) X, g n| + |(rem : ℝ) * ((Q : ℝ)⁻¹ * S)| := abs_sub _ _
      _ ≤ (Q : ℝ) + (rem : ℝ) * ((Q : ℝ)⁻¹ * (Q : ℝ)) := by
          gcongr
          rw [abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_inv, abs_of_pos hQpos]
          gcongr
      _ ≤ (Q : ℝ) + (Q : ℝ) * 1 := by
          rw [inv_mul_cancel₀ (ne_of_gt hQpos)]
          gcongr
      _ = 2 * (Q : ℝ) := by ring
  calc (X : ℝ)⁻¹ * |∑ n ∈ Finset.Icc (k * Q + 1) X, g n - (rem : ℝ) * ((Q : ℝ)⁻¹ * S)|
      ≤ (X : ℝ)⁻¹ * (2 * (Q : ℝ)) := mul_le_mul_of_nonneg_left hnum (by positivity)
    _ < ε := by
        rw [inv_mul_lt_iff₀ hXpos]
        have hgt : 2 * (Q : ℝ) / ε < (X : ℝ) := by
          have : (Nat.ceil (2 * (Q : ℝ) / ε) : ℝ) < (X : ℝ) := by
            exact_mod_cast (show Nat.ceil (2 * (Q : ℝ) / ε) < X by omega)
          exact lt_of_le_of_lt (Nat.le_ceil _) this
        have := (div_lt_iff₀ hε).mp hgt
        linarith

private lemma smallPrimeTrunc_one_periodic (R J : ℕ) :
    ∀ m ≥ 1,
      (smallPrimeTrunc (fun _ => (1 : ℂ)) R J (m + ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, p ^ J)).re =
      (smallPrimeTrunc (fun _ => (1 : ℂ)) R J m).re := by
  intro m hm
  set Q : ℕ := ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, p ^ J
  congr 1
  unfold smallPrimeTrunc
  apply Finset.prod_congr rfl
  intro p hp
  have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hpQ : p ^ J ∣ Q := Finset.dvd_prod_of_mem _ hp
  have hmQ : m + Q ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have hiff : (m + Q).factorization p < J ↔ m.factorization p < J := by
    have hge : J ≤ (m + Q).factorization p ↔ J ≤ m.factorization p := by
      rw [← hp_prime.pow_dvd_iff_le_factorization hmQ, ← hp_prime.pow_dvd_iff_le_factorization hm0]
      exact Nat.dvd_add_left hpQ
    omega
  by_cases h : m.factorization p < J
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

/-- Concrete witness for `FrantzikinakisCellInput` (`k = 1`, `α = 1`, `f = 1`, `χ = 1`, `q = 1`). -/
public theorem nonempty_frantzikinakis_cell_input : Nonempty FrantzikinakisCellInput := by
  let perMeanFun : Fin 1 → ℕ → ℕ → ℝ := fun _ R J =>
    let Q := ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, p ^ J
    ((Q : ℝ)⁻¹) * ∑ r ∈ Finset.Icc 1 Q, (smallPrimeTrunc (fun _ => (1 : ℂ)) R J r).re
  have hmean : ∀ R J,
      Filter.Tendsto
        (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
          (periodicApprox (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) R J n).re)
        Filter.atTop (nhds (perMeanFun 0 R J)) := by
    intro R J
    set Q : ℕ := ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, p ^ J
    have hQ : 1 ≤ Q := by
      apply Nat.one_le_iff_ne_zero.mpr
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      exact pow_ne_zero J (Nat.Prime.ne_zero (Finset.mem_filter.mp hp).2)
    have hsimp : ∀ n, (periodicApprox (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) R J n).re =
        (smallPrimeTrunc (fun _ => (1 : ℂ)) R J n).re := by
      intro n; simp [periodicApprox]
    simp_rw [hsimp]
    refine periodic_real_cesaro_mean _ Q hQ (smallPrimeTrunc_one_periodic R J) ?_
    intro m
    calc |(smallPrimeTrunc (fun _ => (1 : ℂ)) R J m).re|
        ≤ ‖smallPrimeTrunc (fun _ => (1 : ℂ)) R J m‖ := Complex.abs_re_le_norm _
      _ ≤ 1 := by
          unfold smallPrimeTrunc
          rw [norm_prod]
          exact (Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
            (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1,
              le_trans (mul_le_mul_of_nonneg_right ha.2 hb.1) (by linarith)⟩)
            ⟨zero_le_one, le_rfl⟩
            (fun p _ => by split_ifs <;> simp)).2
  refine ⟨{
    k := 1
    hk := le_rfl
    α := fun _ => 1
    hα := fun _ => by norm_num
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
    hpret := fun _ => by simp [summable_zero]
    hper_prod := fun R J _ _ => by
      have h1 : ∀ n, (∏ _j : Fin 1,
          (periodicApprox (fun _ => ((1 : ℝ) : ℂ)) (fun _ => ((1 : ℝ) : ℂ)) R J
            (beattyPos 1 0 (fun _ => 0) n)).re) =
          (periodicApprox (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) R J n).re := by
        intro n
        simp only [Fin.prod_univ_one, beattyPos_one_zero, Complex.ofReal_one]
      simp_rw [h1]
      rw [Fin.prod_univ_one]
      have hmean_eq : periodicApproxMean (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 1 R J = perMeanFun 0 R J := by
        unfold periodicApproxMean
        simp only [perMeanFun, one_mul, periodicApprox, Complex.ofReal_one, mul_one]
      rw [hmean_eq]
      exact hmean R J
  }⟩

/-! ### 3. Nontrivial Joint Witness for `ElliottMomentInput` (`k = 2`, `m₀ = 2`, `t = ±X`) -/

/-- Concrete nontrivial witness for `ElliottMomentInput` with `k = 2`, `m₀ = 2`, slopes `(1, 2)`,
oscillating opposite-twist phases `n^{±iX}`, `q_pts = (0, 1)`, and `K₀ = 1, K₁ = 0, K_mom = 2`. -/
public theorem nonempty_elliott_moment_input : Nonempty ElliottMomentInput := by
  let tFun : ℕ → Fin 2 → ℝ := fun X j => if j = 0 then (X : ℝ) else -(X : ℝ)
  let phaseFun : ℕ → Fin 2 → ℕ → ℂ := fun X j n =>
    Complex.exp (Complex.I * (((tFun X j * Real.log (n : ℝ)) : ℝ) : ℂ))
  have hnorm_phase : ∀ X j n, ‖phaseFun X j n‖ = 1 := by
    intro X j n
    dsimp [phaseFun]
    rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
  have hdist_zero : ∀ X j, pretentiousDistSq (phaseFun X j) (phaseFun X j) X = 0 := by
    intro X j
    unfold pretentiousDistSq
    apply Finset.sum_eq_zero
    intro p _
    have h1 : (phaseFun X j p * star (phaseFun X j p)).re = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_phase]
      norm_num
    rw [h1]; simp
  refine ⟨{
    k := 2
    hk := le_rfl
    m₀ := 2
    hm₀ := by norm_num
    α := fun j => if j = 0 then 1 else 2
    hα := fun j => by fin_cases j <;> norm_num
    β := fun _ => 0
    D₀ := 1
    hD₀ := le_rfl
    β_tilde := fun _ => 0
    lo := fun _ => 0
    hi := fun _ => 1
    hbox := fun _ => by norm_num
    K₀ := 1
    K₁ := 0
    K_mom := 2
    hK₀ := by norm_num
    hK₁ := le_rfl
    hK_mom := by norm_num
    f_X := phaseFun
    hf_X := fun X j n => le_of_eq (hnorm_phase X j n)
    ω_X := phaseFun
    hω_X := hnorm_phase
    χ_X := fun _ _ _ => 1
    q_X := fun _ _ => 1
    hq_X := fun _ _ => ⟨le_rfl, by norm_num⟩
    hχ_X_bound := fun _ _ _ => by norm_num
    hχ_X_unit := fun _ _ _ _ _ => by norm_num
    t_X := tFun
    hdist_fω := fun X j => by rw [hdist_zero]
    hdist_ωχ := fun X j => by
      have : (fun n : ℕ =>
          (1 : ℂ) * Complex.exp (Complex.I * ((tFun X j : ℂ) * (Real.log (n : ℝ) : ℂ)))) =
          phaseFun X j := by
        funext n; simp only [one_mul, phaseFun, Complex.ofReal_mul]
      rw [this, hdist_zero]; norm_num
    hmom_1 := fun X hX y hy => by
      have hX0 : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsum : ((X : ℝ)⁻¹) * ∑ j : Fin 2, tFun X j * (0 - ((1 : ℕ) : ℝ) / (if j = 0 then (1 : ℝ) else 2) * y j) =
          -y 0 + y 1 / 2 := by
        rw [Fin.sum_univ_two]
        dsimp [tFun]
        field_simp [hX0]
        ring
      rw [hsum]
      have h0 := hy 0
      have h1 := hy 1
      rw [abs_le]
      constructor <;> linarith
    q_pts := fun j => if j = 0 then 0 else 1
    hq_pts := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    t_gen := tFun
    hmom_gen := fun X hX a => by
      have hX0 : (0 : ℝ) ≤ (X : ℝ) := by positivity
      fin_cases a
      · simp [tFun, Fin.sum_univ_two]
      · simp only [Fin.sum_univ_two, tFun, pow_one, ite_true, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one, ite_false, mul_zero, zero_add, mul_one, abs_neg,
          abs_of_nonneg hX0]
        linarith
  }⟩

end BeattyChowlaElliott
