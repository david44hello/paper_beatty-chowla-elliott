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

public import BeattyChowlaElliott.Phase2Core
public import BeattyChowlaElliott.TorusTaylorVandermonde
public import BeattyChowlaElliott.CotangentSharpness

/-!
# Target 12: Full Small-`c` Sharpness Quantifier, `r`-Fold Iterated van der Corput, and Cube Wraparound

Proves `target12_full_small_c_sharpness_and_iterated_vdc` unconditionally:
1. Full small-`c` quantifier for the Theorem 1.4(1) sharpness witness at every order `k ≥ 2`:
   `∃ c₀ > 0, ∀ c, 0 < c ≤ c₀ → ∃ X₀, ∀ X ≥ X₀, 1/2 < ‖X⁻¹ ∑_{n ∈ (X, 2X]} ...‖`;
2. Exact `r`-fold iterated van der Corput differencing inequality (Eq. 7.27) for all `r ≥ 0`
   and `N, L ≥ 1`, with error `(2^r - 1)(1/L + 2L/N)` and exact shift factor `(2/L)^r`;
3. Multi-step `r`-fold zero-wraparound cube lemma (Lemma 7.2(1)).
-/

@[expose] public section

namespace BeattyChowlaElliott

open scoped BigOperators

/-! ### Part 1: Full Small-`c` Quantifier for Theorem 1.4(1) Sharpness Witness -/

private theorem abs_log_one_add_le_two_abs_p2 {x : ℝ} (hx : |x| ≤ 1 / 2) :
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

private theorem sharpness_witness_full_small_c (k : ℕ) (hk : 2 ≤ k)
    (α β : Fin k → ℝ) (hα : ∀ j, 0 < α j) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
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
  let c₀ : ℝ := 1 / (16 * M₀)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let X₀ : ℕ := Nat.ceil (4 * M₀) + Nat.ceil (2 / α j₀) + Nat.ceil (2 / α j₁) + 2
  refine ⟨c₀, hc₀_pos, ?_⟩
  intro c hc_pos hc_le
  refine ⟨X₀, ?_⟩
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
      have h1 := abs_log_one_add_le_two_abs_p2 hx
      have hrew : 1 + ((b₀ : ℝ) / (α j₀ * (n : ℝ)) - 1) = (b₀ : ℝ) / (α j₀ * (n : ℝ)) := by ring
      rw [hrew] at h1
      linarith [hb0.2]
    have hlog1 : |Real.log ((b₁ : ℝ) / (α j₁ * (n : ℝ)))| ≤ 2 * (M₀ / (X : ℝ)) := by
      have hx : |((b₁ : ℝ) / (α j₁ * (n : ℝ)) - 1)| ≤ 1 / 2 := hb1.2.trans (by linarith)
      have h1 := abs_log_one_add_le_two_abs_p2 hx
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
        _ = 4 * c * M₀ := by field_simp [hX_pos.ne']
        _ ≤ 4 * c₀ * M₀ := by nlinarith
        _ = 1 / 4 := by dsimp [c₀]; field_simp [hM₀_pos.ne']; ring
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

/-! ### Part 2: Exact `r`-Fold Iterated van der Corput Differencing Inequality (Eq. 7.27) -/

private noncomputable def vdcAvg (N : ℕ) (a : ℤ → ℂ) : ℝ :=
  ‖((N : ℂ)⁻¹) * ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m‖

private noncomputable def vdcWeight (L l : ℕ) : ℝ :=
  (2 / (L : ℝ)) * (1 - (l : ℝ) / (L : ℝ))

private theorem vdcAvg_nonneg (N : ℕ) (a : ℤ → ℂ) : 0 ≤ vdcAvg N a :=
  norm_nonneg _

private theorem vdcAvg_le_one {N : ℕ} (hN : 1 ≤ N) {a : ℤ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) :
    vdcAvg N a ≤ 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold vdcAvg
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hcard : ((Finset.Icc (1 : ℤ) (N : ℤ)).card : ℝ) = (N : ℝ) := by
    rw [Int.card_Icc]
    have hsub : ((N : ℤ) + 1 - 1).toNat = N := by omega
    rw [hsub]
  calc (N : ℝ)⁻¹ * ‖∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m‖
      ≤ (N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a m‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _m ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m _ => ha m)) (inv_nonneg.mpr hN_pos.le)
    _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard, inv_mul_cancel₀ hN_pos.ne']

private theorem sum_Icc_nat_cast (n : ℕ) :
    2 * ∑ l ∈ Finset.Icc 1 n, (l : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    push_cast
    ring

private theorem vdcWeight_nonneg {L l : ℕ} (hL : 1 ≤ L) (hl : l ∈ Finset.Icc 1 (L - 1)) :
    0 ≤ vdcWeight L l := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hl_le : (l : ℝ) ≤ (L : ℝ) := by
    have := (Finset.mem_Icc.mp hl).2
    exact_mod_cast (show l ≤ L by omega)
  have h1 : (l : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr hl_le
  unfold vdcWeight
  exact mul_nonneg (by positivity) (by linarith)

private theorem vdcWeight_le {L l : ℕ} (hL : 1 ≤ L) :
    vdcWeight L l ≤ 2 / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hdiv_nn : 0 ≤ (l : ℝ) / (L : ℝ) := by positivity
  unfold vdcWeight
  nlinarith [show (0 : ℝ) ≤ 2 / (L : ℝ) by positivity]

private theorem sum_vdcWeight_eq {L : ℕ} (hL : 1 ≤ L) :
    ∑ l ∈ Finset.Icc 1 (L - 1), vdcWeight L l = 1 - 1 / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  unfold vdcWeight
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    mul_one, ← Finset.sum_div]
  have hcard : L - 1 + 1 - 1 = L - 1 := by omega
  rw [hcard]
  have hsum := sum_Icc_nat_cast (L - 1)
  have hsum_div : ∑ l ∈ Finset.Icc 1 (L - 1), (l : ℝ) =
      ((L - 1 : ℕ) : ℝ) * (((L - 1 : ℕ) : ℝ) + 1) / 2 := by linarith
  rw [hsum_div, Nat.cast_sub hL]
  push_cast
  field_simp [hL_pos.ne']
  ring

private theorem sq_le_two_mul_add_sq {u v c : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hc0 : 0 ≤ c) (huv : u ≤ c + v) :
    u ^ 2 ≤ 2 * c + v ^ 2 := by
  by_cases h : u ≤ v <;> nlinarith

private theorem weighted_sq_le {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i ≤ 1) :
    (∑ i ∈ s, w i * x i) ^ 2 ≤ ∑ i ∈ s, w i * x i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i - x j) ^ 2 :=
    Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (fun j hj =>
      mul_nonneg (mul_nonneg (hw0 i hi) (hw0 j hj)) (sq_nonneg _)))
  have hexp : ∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i - x j) ^ 2 =
      2 * ((∑ i ∈ s, w i) * (∑ j ∈ s, w j * x j ^ 2) - (∑ i ∈ s, w i * x i) ^ 2) := by
    have hterm : ∀ i j : ι,
        w i * w j * (x i - x j) ^ 2 =
        (w i * x i ^ 2) * w j + w i * (w j * x j ^ 2) - 2 * ((w i * x i) * (w j * x j)) :=
      fun i j => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  have h1 : (∑ i ∈ s, w i * x i) ^ 2 ≤ (∑ i ∈ s, w i) * (∑ j ∈ s, w j * x j ^ 2) := by linarith
  have h2 : 0 ≤ ∑ j ∈ s, w j * x j ^ 2 :=
    Finset.sum_nonneg (fun j hj => mul_nonneg (hw0 j hj) (sq_nonneg _))
  nlinarith

private theorem vdc_one_step_normalized (N L : ℕ) (a : ℤ → ℂ) (hN : 1 ≤ N) (hL : 1 ≤ L)
    (hsupp : ∀ m : ℤ, m < 1 ∨ (N : ℤ) < m → a m = 0) (ha : ∀ m, ‖a m‖ ≤ 1) :
    vdcAvg N a ^ 2 ≤
      (1 / (L : ℝ) + 2 * (L : ℝ) / (N : ℝ)) +
        ∑ l ∈ Finset.Icc 1 (L - 1),
          vdcWeight L l * vdcAvg N (fun m => a m * star (a (m + (l : ℤ)))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hT9 := target9_second_derivative_cotangent_and_sharpness_witness.2.2.1 N L a hL hsupp
  have hsum_sq : ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a m‖ ^ 2 ≤ (N : ℝ) := by
    calc ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a m‖ ^ 2
        ≤ ∑ _m ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro m _
          have := ha m
          nlinarith [norm_nonneg (a m)]
      _ = (N : ℝ) := by
          rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
          have hsub : ((N : ℤ) + 1 - 1).toNat = N := by omega
          rw [hsub]
  have hcorr_le : ∀ l ∈ Finset.Icc 1 (L - 1),
      (1 - (l : ℝ) / (L : ℝ)) *
        (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m * star (a (m + (l : ℤ)))).re ≤
      (1 - (l : ℝ) / (L : ℝ)) *
        ((N : ℝ) * vdcAvg N (fun m => a m * star (a (m + (l : ℤ))))) := by
    intro l hl
    have hl_le : (l : ℝ) ≤ (L : ℝ) := by
      have := (Finset.mem_Icc.mp hl).2; exact_mod_cast (show l ≤ L by omega)
    have hcoeff_nn : 0 ≤ 1 - (l : ℝ) / (L : ℝ) := by
      have : (l : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr hl_le
      linarith
    apply mul_le_mul_of_nonneg_left _ hcoeff_nn
    have hre := Complex.re_le_norm (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m * star (a (m + (l : ℤ))))
    have havg : (N : ℝ) * vdcAvg N (fun m => a m * star (a (m + (l : ℤ)))) =
        ‖∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m * star (a (m + (l : ℤ)))‖ := by
      unfold vdcAvg
      rw [norm_mul, norm_inv, Complex.norm_natCast, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
    linarith
  have h1 :
      ‖∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m‖ ^ 2 ≤
      (((N + L : ℕ) : ℝ) / (L : ℝ)) *
        ((N : ℝ) + 2 * ∑ l ∈ Finset.Icc 1 (L - 1),
          (1 - (l : ℝ) / (L : ℝ)) *
            ((N : ℝ) * vdcAvg N (fun m => a m * star (a (m + (l : ℤ)))))) := by
    have hsum_corr := Finset.sum_le_sum hcorr_le
    have hfac_nn : 0 ≤ (((N + L : ℕ) : ℝ) / (L : ℝ)) := by positivity
    calc ‖∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m‖ ^ 2
        ≤ (((N + L : ℕ) : ℝ) / (L : ℝ)) *
            ((∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a m‖ ^ 2) +
              2 * ∑ l ∈ Finset.Icc 1 (L - 1),
                (1 - (l : ℝ) / (L : ℝ)) *
                  (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m * star (a (m + (l : ℤ)))).re) := hT9
      _ ≤ (((N + L : ℕ) : ℝ) / (L : ℝ)) *
            ((N : ℝ) + 2 * ∑ l ∈ Finset.Icc 1 (L - 1),
              (1 - (l : ℝ) / (L : ℝ)) *
                ((N : ℝ) * vdcAvg N (fun m => a m * star (a (m + (l : ℤ)))))) :=
          mul_le_mul_of_nonneg_left (by linarith) hfac_nn
  have hdiv := div_le_div_of_nonneg_right h1 (show 0 ≤ (N : ℝ) ^ 2 by positivity)
  have hlhs : ‖∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m‖ ^ 2 / (N : ℝ) ^ 2 = vdcAvg N a ^ 2 := by
    unfold vdcAvg
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    field_simp [hN_pos.ne']
  have hrhs_eq :
      ((((N + L : ℕ) : ℝ) / (L : ℝ)) *
        ((N : ℝ) + 2 * ∑ l ∈ Finset.Icc 1 (L - 1),
          (1 - (l : ℝ) / (L : ℝ)) *
            ((N : ℝ) * vdcAvg N (fun m => a m * star (a (m + (l : ℤ))))))) / (N : ℝ) ^ 2 =
      (1 + (L : ℝ) / (N : ℝ)) *
        (1 / (L : ℝ) + ∑ l ∈ Finset.Icc 1 (L - 1),
          vdcWeight L l * vdcAvg N (fun m => a m * star (a (m + (l : ℤ))))) := by
    have hinner :
        (2 / (L : ℝ)) * ∑ l ∈ Finset.Icc 1 (L - 1),
          (1 - (l : ℝ) / (L : ℝ)) * vdcAvg N (fun m => a m * star (a (m + (l : ℤ)))) =
        ∑ l ∈ Finset.Icc 1 (L - 1),
          vdcWeight L l * vdcAvg N (fun m => a m * star (a (m + (l : ℤ)))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      unfold vdcWeight; ring
    have hpullN :
        ∑ l ∈ Finset.Icc 1 (L - 1),
          (1 - (l : ℝ) / (L : ℝ)) *
            ((N : ℝ) * vdcAvg N (fun m => a m * star (a (m + (l : ℤ))))) =
        (N : ℝ) * ∑ l ∈ Finset.Icc 1 (L - 1),
          (1 - (l : ℝ) / (L : ℝ)) * vdcAvg N (fun m => a m * star (a (m + (l : ℤ)))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _; ring
    rw [hpullN, ← hinner]
    push_cast
    field_simp [hN_pos.ne', hL_pos.ne']
  have hsum_le_one :
      1 / (L : ℝ) + ∑ l ∈ Finset.Icc 1 (L - 1),
        vdcWeight L l * vdcAvg N (fun m => a m * star (a (m + (l : ℤ)))) ≤ 1 := by
    have hterm : ∑ l ∈ Finset.Icc 1 (L - 1),
        vdcWeight L l * vdcAvg N (fun m => a m * star (a (m + (l : ℤ)))) ≤
        ∑ l ∈ Finset.Icc 1 (L - 1), vdcWeight L l := by
      apply Finset.sum_le_sum
      intro l hl
      have hb_le : ∀ m, ‖a m * star (a (m + (l : ℤ)))‖ ≤ 1 := fun m => by
        rw [norm_mul, norm_star]
        calc ‖a m‖ * ‖a (m + (l : ℤ))‖ ≤ 1 * 1 :=
              mul_le_mul (ha m) (ha _) (norm_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
      have havg1 := vdcAvg_le_one hN hb_le
      have hw0 := vdcWeight_nonneg hL hl
      nlinarith
    rw [sum_vdcWeight_eq hL] at hterm
    linarith
  have hLN_nn : 0 ≤ (L : ℝ) / (N : ℝ) := by positivity
  have h2LN : 2 * (L : ℝ) / (N : ℝ) = 2 * ((L : ℝ) / (N : ℝ)) := by ring
  nlinarith

private theorem vdc_pow_step (N L k : ℕ) (a : ℤ → ℂ) (hN : 1 ≤ N) (hL : 1 ≤ L)
    (hsupp : ∀ m : ℤ, m < 1 ∨ (N : ℤ) < m → a m = 0) (ha : ∀ m, ‖a m‖ ≤ 1) :
    vdcAvg N a ^ (2 ^ (k + 1)) ≤
      ((2 ^ k : ℕ) : ℝ) * (1 / (L : ℝ) + 2 * (L : ℝ) / (N : ℝ)) +
        ∑ l ∈ Finset.Icc 1 (L - 1),
          vdcWeight L l * vdcAvg N (fun m => a m * star (a (m + (l : ℤ)))) ^ (2 ^ k) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hw_sum_le : ∑ l ∈ Finset.Icc 1 (L - 1), vdcWeight L l ≤ 1 := by
    rw [sum_vdcWeight_eq hL]; linarith [show 0 ≤ 1 / (L : ℝ) by positivity]
  induction k with
  | zero =>
    simpa using vdc_one_step_normalized N L a hN hL hsupp ha
  | succ k ih =>
    have hu0 : 0 ≤ vdcAvg N a ^ (2 ^ (k + 1)) := pow_nonneg (vdcAvg_nonneg N a) _
    have hu1 : vdcAvg N a ^ (2 ^ (k + 1)) ≤ 1 :=
      pow_le_one₀ (vdcAvg_nonneg N a) (vdcAvg_le_one hN ha)
    let S : ℝ := ∑ l ∈ Finset.Icc 1 (L - 1),
        vdcWeight L l * vdcAvg N (fun m => a m * star (a (m + (l : ℤ)))) ^ (2 ^ k)
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun l hl =>
      mul_nonneg (vdcWeight_nonneg hL hl) (pow_nonneg (vdcAvg_nonneg _ _) _))
    have hS1 : S ≤ 1 := by
      calc S ≤ ∑ l ∈ Finset.Icc 1 (L - 1), vdcWeight L l := by
            apply Finset.sum_le_sum
            intro l hl
            have hb_le : ∀ m, ‖a m * star (a (m + (l : ℤ)))‖ ≤ 1 := fun m => by
              rw [norm_mul, norm_star]
              calc ‖a m‖ * ‖a (m + (l : ℤ))‖ ≤ 1 * 1 :=
                    mul_le_mul (ha m) (ha _) (norm_nonneg _) (by norm_num)
                _ = 1 := one_mul 1
            have hp1 : vdcAvg N (fun m => a m * star (a (m + (l : ℤ)))) ^ (2 ^ k) ≤ 1 :=
              pow_le_one₀ (vdcAvg_nonneg _ _) (vdcAvg_le_one hN hb_le)
            nlinarith [vdcWeight_nonneg hL hl]
        _ ≤ 1 := hw_sum_le
    have hc0 : 0 ≤ ((2 ^ k : ℕ) : ℝ) * (1 / (L : ℝ) + 2 * (L : ℝ) / (N : ℝ)) := by positivity
    have hsq := sq_le_two_mul_add_sq hu0 hu1 hS0 hS1 hc0 ih
    have hcs := weighted_sq_le (Finset.Icc 1 (L - 1)) (vdcWeight L)
      (fun l => vdcAvg N (fun m => a m * star (a (m + (l : ℤ)))) ^ (2 ^ k))
      (fun l hl => vdcWeight_nonneg hL hl) hw_sum_le
    have hlhs_pow : (vdcAvg N a ^ (2 ^ (k + 1))) ^ 2 = vdcAvg N a ^ (2 ^ (k + 1 + 1)) := by
      rw [← pow_mul]
      have hexp : 2 ^ (k + 1) * 2 = 2 ^ (k + 1 + 1) := by ring
      rw [hexp]
    have hrhs_pow :
        ∑ l ∈ Finset.Icc 1 (L - 1),
          vdcWeight L l * (vdcAvg N (fun m => a m * star (a (m + (l : ℤ)))) ^ (2 ^ k)) ^ 2 =
        ∑ l ∈ Finset.Icc 1 (L - 1),
          vdcWeight L l * vdcAvg N (fun m => a m * star (a (m + (l : ℤ)))) ^ (2 ^ (k + 1)) := by
      apply Finset.sum_congr rfl
      intro l _
      congr 1
      rw [← pow_mul]
      have hexp : 2 ^ k * 2 = 2 ^ (k + 1) := by ring
      rw [hexp]
    have hcoeff : 2 * (((2 ^ k : ℕ) : ℝ) * (1 / (L : ℝ) + 2 * (L : ℝ) / (N : ℝ))) =
        ((2 ^ (k + 1) : ℕ) : ℝ) * (1 / (L : ℝ) + 2 * (L : ℝ) / (N : ℝ)) := by
      push_cast; ring
    linarith

private theorem vdc_iterated_weighted (r N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) :
    ∀ (a : ℤ → ℂ),
      (∀ m : ℤ, m < 1 ∨ (N : ℤ) < m → a m = 0) →
      (∀ m : ℤ, ‖a m‖ ≤ 1) →
      vdcAvg N a ^ (2 ^ r) ≤
        (((2 ^ r : ℕ) : ℝ) - 1) * (1 / (L : ℝ) + 2 * (L : ℝ) / (N : ℝ)) +
          ∑ l ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 (L - 1)),
            (∏ i : Fin r, vdcWeight L (l i)) * vdcAvg N (iteratedShiftProd a r l) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have he_nn : 0 ≤ 1 / (L : ℝ) + 2 * (L : ℝ) / (N : ℝ) := by positivity
  have hw_sum_le : ∑ l ∈ Finset.Icc 1 (L - 1), vdcWeight L l ≤ 1 := by
    rw [sum_vdcWeight_eq hL]; linarith [show 0 ≤ 1 / (L : ℝ) by positivity]
  induction r with
  | zero =>
    intro a _ _
    have hpi : Fintype.piFinset (fun _ : Fin 0 => Finset.Icc 1 (L - 1)) = {Fin.elim0} := by
      ext f
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; funext i; exact Fin.elim0 i
      · rintro rfl i; exact Fin.elim0 i
    rw [hpi, Finset.sum_singleton]
    simp [iteratedShiftProd]
  | succ r ih =>
    intro a hsupp ha
    have hstep := vdc_pow_step N L r a hN hL hsupp ha
    have hinner :
        ∑ llast ∈ Finset.Icc 1 (L - 1),
          vdcWeight L llast * vdcAvg N (fun m => a m * star (a (m + (llast : ℤ)))) ^ (2 ^ r) ≤
        ∑ llast ∈ Finset.Icc 1 (L - 1),
          vdcWeight L llast *
            ((((2 ^ r : ℕ) : ℝ) - 1) * (1 / (L : ℝ) + 2 * (L : ℝ) / (N : ℝ)) +
              ∑ l' ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 (L - 1)),
                (∏ i : Fin r, vdcWeight L (l' i)) *
                  vdcAvg N (iteratedShiftProd (fun k => a k * star (a (k + (llast : ℤ)))) r l')) := by
      apply Finset.sum_le_sum
      intro llast hllast
      apply mul_le_mul_of_nonneg_left _ (vdcWeight_nonneg hL hllast)
      apply ih
      · intro m hm; simp [hsupp m hm]
      · intro m
        rw [norm_mul, norm_star]
        calc ‖a m‖ * ‖a (m + (llast : ℤ))‖ ≤ 1 * 1 :=
              mul_le_mul (ha m) (ha _) (norm_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
    have hsplit_inner :
        ∑ llast ∈ Finset.Icc 1 (L - 1),
          vdcWeight L llast *
            ((((2 ^ r : ℕ) : ℝ) - 1) * (1 / (L : ℝ) + 2 * (L : ℝ) / (N : ℝ)) +
              ∑ l' ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 (L - 1)),
                (∏ i : Fin r, vdcWeight L (l' i)) *
                  vdcAvg N (iteratedShiftProd (fun k => a k * star (a (k + (llast : ℤ)))) r l')) =
        (∑ llast ∈ Finset.Icc 1 (L - 1), vdcWeight L llast) *
          ((((2 ^ r : ℕ) : ℝ) - 1) * (1 / (L : ℝ) + 2 * (L : ℝ) / (N : ℝ))) +
        ∑ l ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Finset.Icc 1 (L - 1)),
          (∏ i : Fin (r + 1), vdcWeight L (l i)) * vdcAvg N (iteratedShiftProd a (r + 1) l) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [← Finset.sum_product']
      refine Finset.sum_bij
        (fun p _ => Fin.snoc p.2 p.1) ?_ ?_ ?_ ?_
      · rintro ⟨llast, l'⟩ hp
        rw [Finset.mem_product] at hp
        rw [Fintype.mem_piFinset]
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using hp.1
        · simpa using (Fintype.mem_piFinset.mp hp.2) j
      · rintro ⟨llast₁, l'₁⟩ _ ⟨llast₂, l'₂⟩ _ hEq
        have hlast : llast₁ = llast₂ := by
          have := congrFun hEq (Fin.last r)
          simpa using this
        have hinit : l'₁ = l'₂ := by
          funext j
          have := congrFun hEq j.castSucc
          simpa using this
        ext <;> [exact hlast; exact congrFun hinit _]
      · intro l hl
        rw [Fintype.mem_piFinset] at hl
        refine ⟨(l (Fin.last r), fun j => l j.castSucc),
          Finset.mem_product.mpr ⟨hl (Fin.last r), Fintype.mem_piFinset.mpr (fun j => hl j.castSucc)⟩,
          ?_⟩
        funext i
        exact Fin.lastCases (by simp) (fun j => by simp) i
      · rintro ⟨llast, l'⟩ _
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, iteratedShiftProd]
        ring
    have h2r_ge1 : (1 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow r 2 (by norm_num)
    have herr_nn : 0 ≤ (((2 ^ r : ℕ) : ℝ) - 1) * (1 / (L : ℝ) + 2 * (L : ℝ) / (N : ℝ)) :=
      mul_nonneg (by linarith) he_nn
    have herr_le :
        (∑ llast ∈ Finset.Icc 1 (L - 1), vdcWeight L llast) *
          ((((2 ^ r : ℕ) : ℝ) - 1) * (1 / (L : ℝ) + 2 * (L : ℝ) / (N : ℝ))) ≤
        (((2 ^ r : ℕ) : ℝ) - 1) * (1 / (L : ℝ) + 2 * (L : ℝ) / (N : ℝ)) := by
      nlinarith
    have h2pow : ((2 ^ (r + 1) : ℕ) : ℝ) - 1 = ((2 ^ r : ℕ) : ℝ) + (((2 ^ r : ℕ) : ℝ) - 1) := by
      push_cast; ring
    rw [h2pow, add_mul]
    linarith

private theorem real_prod_le_prod_p2 {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hfx0 := hf0 x (Finset.mem_insert_self x s)
    have hfgx := hfg x (Finset.mem_insert_self x s)
    have hfs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfgx (ih hfs0 hfgs) (Finset.prod_nonneg hfs0) (hfx0.trans hfgx)

private theorem iterated_vdc_bound (r N L : ℕ) (a : ℤ → ℂ) (hN : 1 ≤ N) (hL : 1 ≤ L)
    (hsupp : ∀ m : ℤ, m < 1 ∨ (N : ℤ) < m → a m = 0) (ha : ∀ m, ‖a m‖ ≤ 1) :
    ‖((N : ℂ)⁻¹) * ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m‖ ^ (2 ^ r) ≤
      (((2 ^ r : ℕ) : ℝ) - 1) * (1 / (L : ℝ) + 2 * (L : ℝ) / (N : ℝ)) +
        ((2 : ℝ) / (L : ℝ)) ^ r *
          ∑ l ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 (L - 1)),
            ‖((N : ℂ)⁻¹) *
              ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), iteratedShiftProd a r l m‖ := by
  have hw := vdc_iterated_weighted r N L hN hL a hsupp ha
  change vdcAvg N a ^ (2 ^ r) ≤
    (((2 ^ r : ℕ) : ℝ) - 1) * (1 / (L : ℝ) + 2 * (L : ℝ) / (N : ℝ)) +
      ((2 : ℝ) / (L : ℝ)) ^ r *
        ∑ l ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 (L - 1)),
          vdcAvg N (iteratedShiftProd a r l)
  have hsum_bound :
      ∑ l ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 (L - 1)),
        (∏ i : Fin r, vdcWeight L (l i)) * vdcAvg N (iteratedShiftProd a r l) ≤
      ((2 : ℝ) / (L : ℝ)) ^ r *
        ∑ l ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 (L - 1)),
          vdcAvg N (iteratedShiftProd a r l) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    apply mul_le_mul_of_nonneg_right _ (vdcAvg_nonneg N _)
    have hprod_le : ∏ i : Fin r, vdcWeight L (l i) ≤ ∏ _i : Fin r, ((2 : ℝ) / (L : ℝ)) :=
      real_prod_le_prod_p2 Finset.univ (fun i => vdcWeight L (l i)) (fun _ => (2 : ℝ) / (L : ℝ))
        (fun i _ => vdcWeight_nonneg hL ((Fintype.mem_piFinset.mp hl) i))
        (fun _ _ => vdcWeight_le hL)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_le
    exact hprod_le
  linarith

/-! ### Part 3: Multi-Step `r`-Fold Zero-Wraparound Cube Lemma (Lemma 7.2(1)) -/

private theorem cube_zero_wraparound (r b : ℕ) (C : Set (Fin b → ℝ))
    (δ : Fin r → Fin b → ℝ) (y : Finset (Fin r) → Fin b → ℝ)
    (hdiam : ∀ u ∈ C, ∀ v ∈ C, ∀ ν, |u ν - v ν| < 1 / 4)
    (hyC : ∀ T, y T ∈ C)
    (hδ : ∀ i ν, |δ i ν| < 1 / 2)
    (hedge : ∀ T : Finset (Fin r), ∀ i : Fin r, i ∉ T → ∀ ν,
      ∃ m : ℤ, y (insert i T) ν - y T ν - δ i ν = (m : ℝ)) :
    ∀ T : Finset (Fin r), y T = y ∅ + ∑ i ∈ T, δ i := by
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have hstep : y (insert i T) = y T + δ i :=
      target8_torus_taylor_leibniz_and_vandermonde.2.1 b C (y T) (y (insert i T)) (δ i)
        hdiam (hyC T) (hyC (insert i T)) (hδ i) (hedge T i hi)
    rw [hstep, ih, Finset.sum_insert hi]
    funext ν
    simp only [Pi.add_apply]
    ring

/-- **Target 12 (Theorem 1.4(1) Full Small-`c` Quantifier, Eq. (7.27) `r`-Fold Iterated van der Corput, Lemma 7.2(1) `r`-Cube):**
1. **Theorem 1.4(1) full small-`c` quantifier:** For every order `k ≥ 2` and positive slopes `α_j`,
   real offsets `β_j`, there exists `c₀ > 0` such that for **every** `0 < c ≤ c₀`, all sufficiently
   large `X` achieve correlation `> 1/2` on `(X, 2X]`;
2. **Exact `r`-fold iterated van der Corput differencing inequality (Eq. 7.27):** For all `r ≥ 0`,
   `N, L ≥ 1`, and `a : ℤ → ℂ` supported on `[1, N]` with `‖a m‖ ≤ 1`,
   `‖N⁻¹ ∑_{m=1}^N a m‖^(2^r) ≤ (2^r - 1)(1/L + 2L/N) + (2/L)^r ∑_{l ∈ [1, L-1]^r} ‖N⁻¹ ∑_{m=1}^N iteratedShiftProd a r l m‖`;
3. **Multi-step `r`-fold zero-wraparound cube lemma (Lemma 7.2(1)):** In a cell `C ⊆ (Fin b → ℝ)`
   of coordinate diameter `< 1/4` with step vectors `|δ_i ν| < 1/2`, cube vertices `y_T ∈ C`
   matching `y_T + δ_i mod ℤ^b` along every cube edge satisfy `y_T = y_∅ + ∑_{i ∈ T} δ_i`
   literally in `ℝ^b` for every `T ⊆ Fin r`. -/
theorem target12_full_small_c_sharpness_and_iterated_vdc :
    (∀ (k : ℕ), 2 ≤ k → ∀ (α β : Fin k → ℝ), (∀ j, 0 < α j) →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (1 : ℝ) / 2 <
          ‖((X : ℂ)⁻¹) * ∑ n ∈ Finset.Ioc X (2 * X),
            ∏ j : Fin k, sharpnessWitnessFn c (X : ℝ) j
              (beattyPos (α j) (β j) (fun _ => 0) n)‖) ∧
    (∀ (r N L : ℕ) (a : ℤ → ℂ), 1 ≤ N → 1 ≤ L →
      (∀ m : ℤ, m < 1 ∨ (N : ℤ) < m → a m = 0) →
      (∀ m : ℤ, ‖a m‖ ≤ 1) →
      ‖((N : ℂ)⁻¹) * ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m‖ ^ (2 ^ r) ≤
        (((2 ^ r : ℕ) : ℝ) - 1) * (1 / (L : ℝ) + 2 * (L : ℝ) / (N : ℝ)) +
          ((2 : ℝ) / (L : ℝ)) ^ r *
            ∑ l ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 (L - 1)),
              ‖((N : ℂ)⁻¹) *
                ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), iteratedShiftProd a r l m‖) ∧
    (∀ (r b : ℕ) (C : Set (Fin b → ℝ)) (δ : Fin r → Fin b → ℝ) (y : Finset (Fin r) → Fin b → ℝ),
      (∀ u ∈ C, ∀ v ∈ C, ∀ ν, |u ν - v ν| < 1 / 4) →
      (∀ T, y T ∈ C) →
      (∀ i ν, |δ i ν| < 1 / 2) →
      (∀ T : Finset (Fin r), ∀ i : Fin r, i ∉ T → ∀ ν,
        ∃ m : ℤ, y (insert i T) ν - y T ν - δ i ν = (m : ℝ)) →
      ∀ T : Finset (Fin r), y T = y ∅ + ∑ i ∈ T, δ i) :=
  ⟨sharpness_witness_full_small_c, iterated_vdc_bound, cube_zero_wraparound⟩

end BeattyChowlaElliott
