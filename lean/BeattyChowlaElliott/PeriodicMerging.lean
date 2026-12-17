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
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Target 6: Periodic Approximation and Resonance Merging

Proves `target6_periodic_approximation_and_resonance_merging` unconditionally:
1. Divergent-loss finite-prime upper bound `|f(m)| ≤ ∏_{p ∈ P} ...` and exact limiting mean
   `∏_{p ∈ P} (1 - (1 - |f(p)|)(1/p - 1/p²))` (Lemma 5.1, Eq. 5.4);
2. Small-prime truncation `L¹` approximation `Y⁻¹ ∑_{m ≤ Y} |f(m) - P_{R,J}(m) u_R(m)|` (Eq. 5.6);
3. Real-character periodic approximation `U_{f,R,J}`: exact periodicity modulo `q ∏_{p ≤ R} p^J`
   and exact `L¹` error bound with numerator `1 - f(p) χ(p)` (Sec. 5.3, Eq. 5.14);
4. Exact resonance merging factorization `∏_{j ∈ G} f_j(A_j m) = V_G(m) F_G(m)`, multiplicativity
   of `F_G`, and exact periodicity of `V_{G,J}` modulo `∏_{p ∈ P_G} p^J` (Theorem 5.2, Eq. 5.17).
-/

@[expose] public section

namespace BeattyChowlaElliott

open scoped BigOperators

/-! ### Shared Arithmetic and Divisibility Helpers -/

private theorem real_prod_le_one_pa {ι : Type*} (s : Finset ι) (f : ι → ℝ)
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

private theorem contraction_prod_sub {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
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
      exact real_prod_le_one_pa s (fun i => ‖a i‖) (fun _ _ => norm_nonneg _)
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

private theorem mult_prod_prime_powers {f : ℕ → ℂ} (hf : IsMultFn f)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (e : ℕ → ℕ) :
    f (∏ p ∈ s, p ^ e p) = ∏ p ∈ s, f (p ^ e p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf.1
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hp_prime : Nat.Prime p := hs p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hq_prime := hs_prime q hq
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact ((hp_prime.coprime_iff_not_dvd).mpr (fun hdvd =>
        hne ((hq_prime.eq_one_or_self_of_dvd p hdvd).resolve_left hp_prime.ne_one))).pow _ _
    rw [hf.2 _ _ hcop, ih hs_prime]

private theorem mult_eq_prod_primeFactors {f : ℕ → ℂ} (hf : IsMultFn f) {m : ℕ} (hm : 1 ≤ m) :
    f m = ∏ p ∈ m.primeFactors, f (p ^ m.factorization p) := by
  have hfac : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self (show m ≠ 0 by omega)
  conv_lhs => rw [← hfac]
  exact mult_prod_prime_powers hf m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) _

private theorem compMult_eq_prod_primeFactors {g : ℕ → ℂ} (hg : IsCompMultFn g) {m : ℕ} (hm : 1 ≤ m) :
    g m = ∏ p ∈ m.primeFactors, (g p) ^ m.factorization p := by
  have hg_mult : IsMultFn g := ⟨hg.1, fun a b hcop => by
    by_cases ha : a = 0
    · subst ha
      have hb : b = 1 := by simpa using hcop
      subst hb; simp [hg.1]
    · by_cases hb : b = 0
      · subst hb
        have ha1 : a = 1 := by simpa using hcop
        subst ha1; simp [hg.1]
      · exact hg.2 a b (by omega) (by omega)⟩
  rw [mult_eq_prod_primeFactors hg_mult hm]
  apply Finset.prod_congr rfl
  intro p hp
  have hp_pos : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
  clear hp
  induction m.factorization p with
  | zero => simpa using hg.1
  | succ k ih =>
    rw [pow_succ, pow_succ, hg.2 _ _ (Nat.one_le_pow k p hp_pos) hp_pos, ih]

private theorem card_Icc_filter_dvd (Y d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 Y).filter (fun m => d ∣ m)).card = Y / d := by
  have heq : (Finset.Icc 1 Y).filter (fun m => d ∣ m) =
      (Finset.Icc 1 (Y / d)).image (fun k => d * k) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmY⟩, ⟨k, rfl⟩⟩
      have hk1 : 1 ≤ k := by nlinarith
      have hkY : k ≤ Y / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      exact ⟨k, ⟨hk1, hkY⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hkY⟩, rfl⟩
      have hmul : d * k ≤ Y := by
        have := (Nat.le_div_iff_mul_le (by omega)).mp hkY
        linarith
      exact ⟨⟨Nat.mul_pos (by omega) (by omega), hmul⟩, ⟨k, rfl⟩⟩
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega))]
  simp

private theorem sum_Icc_dvd_le (Y d : ℕ) (hd : 1 ≤ d) (hY : 1 ≤ Y) :
    ((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y, (if d ∣ m then (1 : ℝ) else 0) ≤ (d : ℝ)⁻¹ := by
  rw [Finset.sum_boole, card_Icc_filter_dvd Y d hd]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hdiv : ((Y / d : ℕ) : ℝ) ≤ (Y : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    exact_mod_cast Nat.div_mul_le_self Y d
  calc (Y : ℝ)⁻¹ * ((Y / d : ℕ) : ℝ)
      ≤ (Y : ℝ)⁻¹ * ((Y : ℝ) / (d : ℝ)) := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hY_pos.le)
    _ = (d : ℝ)⁻¹ := by field_simp [hY_pos.ne', hd_pos.ne']

private theorem tendsto_Icc_dvd_avg (d : ℕ) (hd : 1 ≤ d) :
    Filter.Tendsto
      (fun Y : ℕ => ((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y, (if d ∣ m then (1 : ℝ) else 0))
      Filter.atTop (nhds ((d : ℝ)⁻¹)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (1 / ε) + 1, ?_⟩
  intro Y hY
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by
    have : 1 ≤ Y := le_trans (by omega) hY
    exact_mod_cast (show 0 < Y by omega)
  rw [Finset.sum_boole, card_Icc_filter_dvd Y d hd, Real.dist_eq]
  have hup : ((Y / d : ℕ) : ℝ) * (d : ℝ) ≤ (Y : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self Y d
  have hlo : (Y : ℝ) - (d : ℝ) < ((Y / d : ℕ) : ℝ) * (d : ℝ) := by
    have hlt : Y < (Y / d) * d + d := by
      have hmod := Nat.div_add_mod Y d
      have hlt' := Nat.mod_lt Y (show 0 < d by omega)
      nlinarith
    have hltR : (Y : ℝ) < ((Y / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast hlt
    linarith
  have hle_inv : (Y : ℝ)⁻¹ * ((Y / d : ℕ) : ℝ) ≤ (d : ℝ)⁻¹ := by
    have h1 : ((Y / d : ℕ) : ℝ) ≤ (Y : ℝ) / (d : ℝ) := (le_div_iff₀ hd_pos).mpr hup
    calc (Y : ℝ)⁻¹ * ((Y / d : ℕ) : ℝ)
        ≤ (Y : ℝ)⁻¹ * ((Y : ℝ) / (d : ℝ)) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hY_pos.le)
      _ = (d : ℝ)⁻¹ := by field_simp [hY_pos.ne', hd_pos.ne']
  have hge_inv : (d : ℝ)⁻¹ - (Y : ℝ)⁻¹ < (Y : ℝ)⁻¹ * ((Y / d : ℕ) : ℝ) := by
    have h1 : ((Y : ℝ) - (d : ℝ)) / (d : ℝ) < ((Y / d : ℕ) : ℝ) := (div_lt_iff₀ hd_pos).mpr hlo
    have h2 : (Y : ℝ)⁻¹ * (((Y : ℝ) - (d : ℝ)) / (d : ℝ)) < (Y : ℝ)⁻¹ * ((Y / d : ℕ) : ℝ) :=
      mul_lt_mul_of_pos_left h1 (inv_pos.mpr hY_pos)
    have hrew : (Y : ℝ)⁻¹ * (((Y : ℝ) - (d : ℝ)) / (d : ℝ)) = (d : ℝ)⁻¹ - (Y : ℝ)⁻¹ := by
      field_simp [hY_pos.ne', hd_pos.ne']
    linarith
  rw [abs_of_nonpos (by linarith)]
  have hY_big : 1 / ε < (Y : ℝ) := by
    have h1 : Nat.ceil (1 / ε) < Y := by omega
    calc 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      _ < (Y : ℝ) := by exact_mod_cast h1
  have hinv_lt : (Y : ℝ)⁻¹ < ε := by
    rw [inv_lt_comm₀ hY_pos hε]
    simpa [one_div] using hY_big
  linarith

private theorem factorization_add_mul_primePow {p J m k : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m) :
    (m.factorization p < J → (m + k * p ^ J).factorization p = m.factorization p) ∧
    (J ≤ m.factorization p → J ≤ (m + k * p ^ J).factorization p) := by
  have hm0 : m ≠ 0 := by omega
  have hmk0 : m + k * p ^ J ≠ 0 := by omega
  constructor
  · intro hlt
    have hv_dvd : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
    have hv_dvd2 : p ^ m.factorization p ∣ k * p ^ J :=
      dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hlt.le) k
    have hge : m.factorization p ≤ (m + k * p ^ J).factorization p :=
      (hp.pow_dvd_iff_le_factorization hmk0).mp (dvd_add hv_dvd hv_dvd2)
    have hnot : ¬ (p ^ (m.factorization p + 1) ∣ m + k * p ^ J) := by
      intro hdvd
      have hdvd2 : p ^ (m.factorization p + 1) ∣ k * p ^ J :=
        dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hlt) k
      have hdvd_m : p ^ (m.factorization p + 1) ∣ m :=
        (Nat.dvd_add_left hdvd2).mp hdvd
      have hle := (hp.pow_dvd_iff_le_factorization hm0).mp hdvd_m
      omega
    have hlt' : (m + k * p ^ J).factorization p < m.factorization p + 1 := by
      by_contra hcon
      push Not at hcon
      exact hnot ((hp.pow_dvd_iff_le_factorization hmk0).mpr hcon)
    omega
  · intro hge
    have h1 : p ^ J ∣ m := (hp.pow_dvd_iff_le_factorization hm0).mpr hge
    have h2 : p ^ J ∣ k * p ^ J := dvd_mul_left (p ^ J) k
    exact (hp.pow_dvd_iff_le_factorization hmk0).mp (dvd_add h1 h2)

/-! ### Part 1: Divergent-Loss Finite-Prime Bound and Exact Limiting Mean -/

private theorem nat_prod_dvd_of_coprime {ι : Type*} (s : Finset ι) (g : ι → ℕ) {m : ℕ}
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (g i) (g j))
    (hdvd : ∀ i ∈ s, g i ∣ m) :
    (∏ i ∈ s, g i) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have hx_cop : Nat.Coprime (g x) (∏ i ∈ s, g i) :=
      Nat.Coprime.prod_right (fun i hi =>
        hcop x (Finset.mem_insert_self x s) i (Finset.mem_insert_of_mem hi)
          (fun h => hx (h ▸ hi)))
    exact hx_cop.mul_dvd_of_dvd_of_dvd (hdvd x (Finset.mem_insert_self x s))
      (ih (fun i hi j hj hne => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne)
        (fun i hi => hdvd i (Finset.mem_insert_of_mem hi)))

private theorem divergent_loss_bound_and_mean (f : ℕ → ℂ) (P : Finset ℕ)
    (hf : IsMultFn f) (hf_le : ∀ m, ‖f m‖ ≤ 1) (hP : ∀ p ∈ P, Nat.Prime p) :
    (∀ m ≥ 1, ‖f m‖ ≤ ∏ p ∈ P, (if p ∣ m ∧ ¬ (p ^ 2 ∣ m) then ‖f p‖ else 1)) ∧
    Filter.Tendsto
      (fun Y : ℕ => ((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y,
        ∏ p ∈ P, (if p ∣ m ∧ ¬ (p ^ 2 ∣ m) then ‖f p‖ else 1))
      Filter.atTop
      (nhds (∏ p ∈ P, (1 - (1 - ‖f p‖) * ((p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹)))) := by
  constructor
  · intro m hm
    let P1 : Finset ℕ := P.filter (fun p => p ∣ m ∧ ¬ (p ^ 2 ∣ m))
    have hP1_sub : P1 ⊆ m.primeFactors := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hP p hp'.1, hp'.2.1, by omega⟩
    have hP1_val : ∀ p ∈ P1, m.factorization p = 1 := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp_prime := hP p hp'.1
      have hge1 : 1 ≤ m.factorization p :=
        (hp_prime.pow_dvd_iff_le_factorization (show m ≠ 0 by omega)).mp (by rw [pow_one]; exact hp'.2.1)
      have hlt2 : m.factorization p < 2 := by
        by_contra hcon; push Not at hcon
        exact hp'.2.2 ((hp_prime.pow_dvd_iff_le_factorization (show m ≠ 0 by omega)).mpr hcon)
      omega
    rw [mult_eq_prod_primeFactors hf hm, norm_prod]
    rw [← Finset.prod_sdiff hP1_sub]
    have hrest : ∏ p ∈ m.primeFactors \ P1, ‖f (p ^ m.factorization p)‖ ≤ 1 :=
      real_prod_le_one_pa _ _ (fun _ _ => norm_nonneg _) (fun _ _ => hf_le _)
    have hP1_nn : 0 ≤ ∏ p ∈ P1, ‖f (p ^ m.factorization p)‖ :=
      Finset.prod_nonneg (fun _ _ => norm_nonneg _)
    have hprod_eq : ∏ p ∈ P1, ‖f (p ^ m.factorization p)‖ =
        ∏ p ∈ P, (if p ∣ m ∧ ¬ (p ^ 2 ∣ m) then ‖f p‖ else 1) := by
      rw [← Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro p hp
      rw [hP1_val p hp, pow_one]
    calc (∏ p ∈ m.primeFactors \ P1, ‖f (p ^ m.factorization p)‖) *
            ∏ p ∈ P1, ‖f (p ^ m.factorization p)‖
        ≤ 1 * ∏ p ∈ P1, ‖f (p ^ m.factorization p)‖ := mul_le_mul_of_nonneg_right hrest hP1_nn
      _ = ∏ p ∈ P, (if p ∣ m ∧ ¬ (p ^ 2 ∣ m) then ‖f p‖ else 1) := by rw [one_mul, hprod_eq]
  · let c1 : ℕ → ℝ := fun p => -(1 - ‖f p‖)
    let c2 : ℕ → ℝ := fun p => 1 - ‖f p‖
    have hpoint : ∀ m : ℕ,
        ∏ p ∈ P, (if p ∣ m ∧ ¬ (p ^ 2 ∣ m) then ‖f p‖ else 1) =
        ∑ S ∈ P.powerset, ∑ T ∈ S.powerset,
          ((∏ p ∈ T, c1 p) * (∏ p ∈ S \ T, c2 p)) *
            (if (∏ p ∈ T, p) * (∏ p ∈ S \ T, p ^ 2) ∣ m then (1 : ℝ) else 0) := by
      intro m
      have hfactor : ∀ p ∈ P,
          (if p ∣ m ∧ ¬ (p ^ 2 ∣ m) then ‖f p‖ else 1) =
          1 + ((if p ∣ m then c1 p else 0) + (if p ^ 2 ∣ m then c2 p else 0)) := by
        intro p _
        by_cases h1 : p ∣ m
        · by_cases h2 : p ^ 2 ∣ m
          · simp [h1, h2, c1, c2]
          · simp [h1, h2, c1, c2]
        · have h2 : ¬ (p ^ 2 ∣ m) := fun hd => h1 (dvd_trans (dvd_pow_self p (by norm_num)) hd)
          simp [h1, h2, c1, c2]
      rw [Finset.prod_congr rfl hfactor]
      have hprod_one_add :
          ∏ p ∈ P, (1 + ((if p ∣ m then c1 p else 0) + (if p ^ 2 ∣ m then c2 p else 0))) =
          ∑ S ∈ P.powerset, ∏ p ∈ S,
            ((if p ∣ m then c1 p else 0) + (if p ^ 2 ∣ m then c2 p else 0)) := by
        have h1 := Finset.prod_add
          (fun p => (if p ∣ m then c1 p else 0) + (if p ^ 2 ∣ m then c2 p else 0))
          (fun _ => (1 : ℝ)) P
        simpa [add_comm] using h1
      rw [hprod_one_add]
      apply Finset.sum_congr rfl
      intro S hS
      have hSsub : S ⊆ P := Finset.mem_powerset.mp hS
      rw [Finset.prod_add]
      apply Finset.sum_congr rfl
      intro T hT
      have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
      have hdvd_iff : (∏ p ∈ T, p) * (∏ p ∈ S \ T, p ^ 2) ∣ m ↔
          (∀ p ∈ T, p ∣ m) ∧ (∀ p ∈ S \ T, p ^ 2 ∣ m) := by
        have hcop_T : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Nat.Coprime p q := fun p hp q hq hne =>
          ((hP p (hSsub (hTsub hp))).coprime_iff_not_dvd).mpr (fun hd =>
            hne (((hP q (hSsub (hTsub hq))).eq_one_or_self_of_dvd p hd).resolve_left
              (hP p (hSsub (hTsub hp))).ne_one))
        have hcop_ST : ∀ p ∈ S \ T, ∀ q ∈ S \ T, p ≠ q → Nat.Coprime (p ^ 2) (q ^ 2) :=
          fun p hp q hq hne =>
          (((hP p (hSsub (Finset.mem_sdiff.mp hp).1)).coprime_iff_not_dvd).mpr (fun hd =>
            hne (((hP q (hSsub (Finset.mem_sdiff.mp hq).1)).eq_one_or_self_of_dvd p hd).resolve_left
              (hP p (hSsub (Finset.mem_sdiff.mp hp).1)).ne_one))).pow 2 2
        have hcop_between : Nat.Coprime (∏ p ∈ T, p) (∏ p ∈ S \ T, p ^ 2) := by
          apply Nat.Coprime.prod_left
          intro p hp
          apply Nat.Coprime.prod_right
          intro q hq
          have hne : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
          exact (((hP p (hSsub (hTsub hp))).coprime_iff_not_dvd).mpr (fun hd =>
            hne (((hP q (hSsub (Finset.mem_sdiff.mp hq).1)).eq_one_or_self_of_dvd p hd).resolve_left
              (hP p (hSsub (hTsub hp))).ne_one))).pow_right 2
        have hmul_iff : (∏ p ∈ T, p) * (∏ p ∈ S \ T, p ^ 2) ∣ m ↔
            (∏ p ∈ T, p) ∣ m ∧ (∏ p ∈ S \ T, p ^ 2) ∣ m :=
          ⟨fun hd => ⟨dvd_trans (dvd_mul_right _ _) hd, dvd_trans (dvd_mul_left _ _) hd⟩,
            fun ⟨h1, h2⟩ => hcop_between.mul_dvd_of_dvd_of_dvd h1 h2⟩
        have hT_iff : (∏ p ∈ T, p) ∣ m ↔ ∀ p ∈ T, p ∣ m :=
          ⟨fun hd p hp => dvd_trans (Finset.dvd_prod_of_mem (fun r => r) hp) hd,
            fun hall => nat_prod_dvd_of_coprime T (fun r => r) hcop_T hall⟩
        have hST_iff : (∏ p ∈ S \ T, p ^ 2) ∣ m ↔ ∀ p ∈ S \ T, p ^ 2 ∣ m :=
          ⟨fun hd p hp => dvd_trans (Finset.dvd_prod_of_mem (fun r => r ^ 2) hp) hd,
            fun hall => nat_prod_dvd_of_coprime (S \ T) (fun r => r ^ 2) hcop_ST hall⟩
        rw [hmul_iff, hT_iff, hST_iff]
      by_cases hcond : (∀ p ∈ T, p ∣ m) ∧ (∀ p ∈ S \ T, p ^ 2 ∣ m)
      · have hdvd_yes : (∏ p ∈ T, p) * (∏ p ∈ S \ T, p ^ 2) ∣ m := hdvd_iff.mpr hcond
        simp only [hdvd_yes, ↓reduceIte, mul_one]
        congr 1
        · exact Finset.prod_congr rfl (fun p hp => by simp [hcond.1 p hp])
        · exact Finset.prod_congr rfl (fun p hp => by simp [hcond.2 p hp])
      · have hdvd_no : ¬ ((∏ p ∈ T, p) * (∏ p ∈ S \ T, p ^ 2) ∣ m) := fun h => hcond (hdvd_iff.mp h)
        simp only [hdvd_no, ↓reduceIte, mul_zero]
        rw [not_and_or] at hcond
        rcases hcond with hTfail | hSTfail
        · push Not at hTfail
          obtain ⟨p, hp, hndvd⟩ := hTfail
          have h0 : ∏ q ∈ T, (if q ∣ m then c1 q else 0) = 0 :=
            Finset.prod_eq_zero hp (by simp [hndvd])
          rw [h0, zero_mul]
        · push Not at hSTfail
          obtain ⟨p, hp, hndvd⟩ := hSTfail
          have h0 : ∏ q ∈ S \ T, (if q ^ 2 ∣ m then c2 q else 0) = 0 :=
            Finset.prod_eq_zero hp (by simp [hndvd])
          rw [h0, mul_zero]
    have hlimit_eq :
        ∏ p ∈ P, (1 - (1 - ‖f p‖) * ((p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹)) =
        ∑ S ∈ P.powerset, ∑ T ∈ S.powerset,
          ((∏ p ∈ T, c1 p) * (∏ p ∈ S \ T, c2 p)) *
            (((∏ p ∈ T, p) * (∏ p ∈ S \ T, p ^ 2) : ℕ) : ℝ)⁻¹ := by
      have hterm_eq : ∀ p ∈ P,
          1 - (1 - ‖f p‖) * ((p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹) =
          1 + (c1 p * (p : ℝ)⁻¹ + c2 p * ((p : ℝ) ^ 2)⁻¹) := by
        intro p _; dsimp [c1, c2]; ring
      rw [Finset.prod_congr rfl hterm_eq]
      have h1 :
          ∏ p ∈ P, (1 + (c1 p * (p : ℝ)⁻¹ + c2 p * ((p : ℝ) ^ 2)⁻¹)) =
          ∑ S ∈ P.powerset, ∏ p ∈ S, (c1 p * (p : ℝ)⁻¹ + c2 p * ((p : ℝ) ^ 2)⁻¹) := by
        have hpa := Finset.prod_add
          (fun p => c1 p * (p : ℝ)⁻¹ + c2 p * ((p : ℝ) ^ 2)⁻¹) (fun _ => (1 : ℝ)) P
        simpa [add_comm] using hpa
      rw [h1]
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.prod_add]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      push_cast
      rw [mul_inv, Finset.prod_inv_distrib, Finset.prod_inv_distrib]
      ring
    rw [hlimit_eq]
    have hfun_eq :
        (fun Y : ℕ => ((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y,
          ∏ p ∈ P, (if p ∣ m ∧ ¬ (p ^ 2 ∣ m) then ‖f p‖ else 1)) =
        (fun Y : ℕ => ∑ S ∈ P.powerset, ∑ T ∈ S.powerset,
          ((∏ p ∈ T, c1 p) * (∏ p ∈ S \ T, c2 p)) *
            (((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y,
              (if (∏ p ∈ T, p) * (∏ p ∈ S \ T, p ^ 2) ∣ m then (1 : ℝ) else 0))) := by
      funext Y
      simp_rw [hpoint]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      rw [← Finset.mul_sum]
      ring
    rw [hfun_eq]
    apply tendsto_finsetSum
    intro S hS
    have hSsub : S ⊆ P := Finset.mem_powerset.mp hS
    apply tendsto_finsetSum
    intro T hT
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
    apply Filter.Tendsto.const_mul
    have hd_pos : 1 ≤ (∏ p ∈ T, p) * (∏ p ∈ S \ T, p ^ 2) := by
      apply Nat.mul_pos
      · exact Finset.prod_pos (fun p hp => (hP p (hSsub (hTsub hp))).pos)
      · exact Finset.prod_pos (fun p hp => pow_pos (hP p (hSsub (Finset.mem_sdiff.mp hp).1)).pos 2)
    exact tendsto_Icc_dvd_avg _ hd_pos

/-! ### Part 2: Small-Prime Truncation `L¹` Approximation (Eq. 5.6) -/

private theorem smallPrime_trunc_L1 (f : ℕ → ℂ) (R J Y : ℕ)
    (hf : IsMultFn f) (hf_le : ∀ m, ‖f m‖ ≤ 1) (_hJ : 1 ≤ J) (hY : 1 ≤ Y) :
    ((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y,
      ‖f m - smallPrimeTrunc f R J m * roughPhase f R m‖ ≤
        (∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime, ((p : ℝ) ^ J)⁻¹) +
        (∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime,
          ((1 - ‖f p‖) / (p : ℝ) + 2 / (p : ℝ) ^ 2)) := by
  have hpoint : ∀ m ∈ Finset.Icc 1 Y,
      ‖f m - smallPrimeTrunc f R J m * roughPhase f R m‖ ≤
      (∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime, if p ^ J ∣ m then (1 : ℝ) else 0) +
      (∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime,
        ((if p ∣ m then 1 - ‖f p‖ else 0) + (if p ^ 2 ∣ m then (2 : ℝ) else 0))) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmY : m ≤ Y := (Finset.mem_Icc.mp hm).2
    have hS2_nn : 0 ≤ ∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime,
        ((if p ∣ m then 1 - ‖f p‖ else 0) + (if p ^ 2 ∣ m then (2 : ℝ) else 0)) := by
      apply Finset.sum_nonneg
      intro p _
      have h1 : 0 ≤ (if p ∣ m then 1 - ‖f p‖ else 0) := by
        split_ifs
        · linarith [hf_le p]
        · exact le_rfl
      have h2 : 0 ≤ (if p ^ 2 ∣ m then (2 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    by_cases hbad : ∃ p ∈ (Finset.Icc 1 R).filter Nat.Prime, J ≤ m.factorization p
    · obtain ⟨p₀, hp₀, hge⟩ := hbad
      have htrunc0 : smallPrimeTrunc f R J m = 0 := by
        unfold smallPrimeTrunc
        apply Finset.prod_eq_zero hp₀
        simp [not_lt.mpr hge]
      rw [htrunc0, zero_mul, sub_zero]
      have hp₀_prime : Nat.Prime p₀ := (Finset.mem_filter.mp hp₀).2
      have hdvd : p₀ ^ J ∣ m := (hp₀_prime.pow_dvd_iff_le_factorization (by omega)).mpr hge
      have h1le : (1 : ℝ) ≤ ∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime,
          if p ^ J ∣ m then (1 : ℝ) else 0 := by
        have hsingle := Finset.single_le_sum (f := fun p => if p ^ J ∣ m then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hp₀
        simpa [hdvd] using hsingle
      linarith [hf_le m]
    · push Not at hbad
      have hS1_nn : 0 ≤ ∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime,
          if p ^ J ∣ m then (1 : ℝ) else 0 :=
        Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      have hsmall_eq : smallPrimeTrunc f R J m =
          ∏ p ∈ m.primeFactors.filter (fun p => p ≤ R), f (p ^ m.factorization p) := by
        unfold smallPrimeTrunc
        have hcongr : ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime,
            (if m.factorization p < J then f (p ^ m.factorization p) else 0) =
            ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, f (p ^ m.factorization p) :=
          Finset.prod_congr rfl (fun p hp => by simp [hbad p hp])
        rw [hcongr]
        have hsub : m.primeFactors.filter (fun p => p ≤ R) ⊆ (Finset.Icc 1 R).filter Nat.Prime := by
          intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hp_prime := Nat.prime_of_mem_primeFactors hp'.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hp'.2⟩, hp_prime⟩
        symm
        apply Finset.prod_subset hsub
        intro p hp hpnot
        have hp_le : p ≤ R := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        have hnot_mem : p ∉ m.primeFactors := fun h => hpnot (Finset.mem_filter.mpr ⟨h, hp_le⟩)
        have hzero : m.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff]
          simpa [Nat.support_factorization] using hnot_mem
        rw [hzero, pow_zero]
        exact hf.1
      have hfm_split : f m = smallPrimeTrunc f R J m *
          ∏ p ∈ m.primeFactors.filter (fun p => R < p), f (p ^ m.factorization p) := by
        rw [mult_eq_prod_primeFactors hf hm1, hsmall_eq]
        have hunion : m.primeFactors =
            m.primeFactors.filter (fun p => p ≤ R) ∪ m.primeFactors.filter (fun p => R < p) := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hp; by_cases hle : p ≤ R <;> [exact Or.inl ⟨hp, hle⟩; exact Or.inr ⟨hp, by omega⟩]
          · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
        have hdisj : Disjoint (m.primeFactors.filter (fun p => p ≤ R))
            (m.primeFactors.filter (fun p => R < p)) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have := (Finset.mem_filter.mp hp1).2
          have := (Finset.mem_filter.mp hp2).2
          omega
        conv_lhs => rw [hunion]
        rw [Finset.prod_union hdisj]
      have hsmall_norm : ‖smallPrimeTrunc f R J m‖ ≤ 1 := by
        rw [hsmall_eq, norm_prod]
        exact real_prod_le_one_pa _ _ (fun _ _ => norm_nonneg _) (fun _ _ => hf_le _)
      have hunit_norm : ∀ p : ℕ, ‖if f p = 0 then (1 : ℂ) else f p / ((‖f p‖ : ℝ) : ℂ)‖ = 1 := by
        intro p
        by_cases h0 : f p = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
          exact div_self (norm_ne_zero_iff.mpr h0)
      have hdiff_le :
          ‖f m - smallPrimeTrunc f R J m * roughPhase f R m‖ ≤
          ∑ p ∈ m.primeFactors.filter (fun p => R < p),
            ‖f (p ^ m.factorization p) -
              (if f p = 0 then (1 : ℂ) else f p / ((‖f p‖ : ℝ) : ℂ)) ^ m.factorization p‖ := by
        rw [hfm_split, ← mul_sub, norm_mul]
        have htele :
            ‖(∏ p ∈ m.primeFactors.filter (fun p => R < p), f (p ^ m.factorization p)) -
              roughPhase f R m‖ ≤
            ∑ p ∈ m.primeFactors.filter (fun p => R < p),
              ‖f (p ^ m.factorization p) -
                (if f p = 0 then (1 : ℂ) else f p / ((‖f p‖ : ℝ) : ℂ)) ^ m.factorization p‖ := by
          unfold roughPhase
          apply contraction_prod_sub
          intro p _
          refine ⟨hf_le _, ?_⟩
          rw [norm_pow, hunit_norm, one_pow]
        calc ‖smallPrimeTrunc f R J m‖ *
              ‖(∏ p ∈ m.primeFactors.filter (fun p => R < p), f (p ^ m.factorization p)) -
                roughPhase f R m‖
            ≤ 1 * ‖(∏ p ∈ m.primeFactors.filter (fun p => R < p), f (p ^ m.factorization p)) -
                roughPhase f R m‖ := mul_le_mul_of_nonneg_right hsmall_norm (norm_nonneg _)
          _ ≤ ∑ p ∈ m.primeFactors.filter (fun p => R < p),
                ‖f (p ^ m.factorization p) -
                  (if f p = 0 then (1 : ℂ) else f p / ((‖f p‖ : ℝ) : ℂ)) ^ m.factorization p‖ := by
              rw [one_mul]; exact htele
      have hsub_RY : m.primeFactors.filter (fun p => R < p) ⊆ (Finset.Ioc R Y).filter Nat.Prime := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp'.1
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp'.1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hp'.2, (Nat.le_of_dvd (by omega) hp_dvd).trans hmY⟩, hp_prime⟩
      have hterm_le :
          ∑ p ∈ m.primeFactors.filter (fun p => R < p),
            ‖f (p ^ m.factorization p) -
              (if f p = 0 then (1 : ℂ) else f p / ((‖f p‖ : ℝ) : ℂ)) ^ m.factorization p‖ ≤
          ∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime,
            ((if p ∣ m then 1 - ‖f p‖ else 0) + (if p ^ 2 ∣ m then (2 : ℝ) else 0)) := by
        calc ∑ p ∈ m.primeFactors.filter (fun p => R < p),
              ‖f (p ^ m.factorization p) -
                (if f p = 0 then (1 : ℂ) else f p / ((‖f p‖ : ℝ) : ℂ)) ^ m.factorization p‖
            ≤ ∑ p ∈ m.primeFactors.filter (fun p => R < p),
                ((if p ∣ m then 1 - ‖f p‖ else 0) + (if p ^ 2 ∣ m then (2 : ℝ) else 0)) := by
              apply Finset.sum_le_sum
              intro p hp
              have hp' := Finset.mem_filter.mp hp
              have hp_prime := Nat.prime_of_mem_primeFactors hp'.1
              have hp_dvd := Nat.dvd_of_mem_primeFactors hp'.1
              have hv_pos : 1 ≤ m.factorization p :=
                (hp_prime.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hp_dvd)
              by_cases hv1 : m.factorization p = 1
              · rw [hv1, pow_one, pow_one]
                have hnorm_diff :
                    ‖f p - (if f p = 0 then (1 : ℂ) else f p / ((‖f p‖ : ℝ) : ℂ))‖ = 1 - ‖f p‖ := by
                  by_cases h0 : f p = 0
                  · simp [h0]
                  · simp only [h0, ↓reduceIte]
                    have hn_pos : 0 < ‖f p‖ := norm_pos_iff.mpr h0
                    have hrew : f p - f p / ((‖f p‖ : ℝ) : ℂ) =
                        f p * (((1 - (‖f p‖)⁻¹ : ℝ) : ℂ)) := by
                      push_cast; field_simp [show (‖f p‖ : ℂ) ≠ 0 by exact_mod_cast hn_pos.ne']
                    rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]
                    have hle1 : 1 - (‖f p‖)⁻¹ ≤ 0 := by
                      have : 1 ≤ (‖f p‖)⁻¹ := one_le_inv₀ hn_pos |>.mpr (hf_le p)
                      linarith
                    rw [abs_of_nonpos hle1]
                    field_simp [hn_pos.ne']
                    ring
                rw [hnorm_diff]
                have h2_nn : 0 ≤ (if p ^ 2 ∣ m then (2 : ℝ) else 0) := by split_ifs <;> norm_num
                simp only [hp_dvd, ↓reduceIte]
                linarith
              · have hv2 : 2 ≤ m.factorization p := by omega
                have hp2_dvd : p ^ 2 ∣ m :=
                  (hp_prime.pow_dvd_iff_le_factorization (by omega)).mpr hv2
                have hle2 :
                    ‖f (p ^ m.factorization p) -
                      (if f p = 0 then (1 : ℂ) else f p / ((‖f p‖ : ℝ) : ℂ)) ^ m.factorization p‖ ≤ 2 := by
                  calc ‖f (p ^ m.factorization p) -
                        (if f p = 0 then (1 : ℂ) else f p / ((‖f p‖ : ℝ) : ℂ)) ^ m.factorization p‖
                      ≤ ‖f (p ^ m.factorization p)‖ +
                        ‖(if f p = 0 then (1 : ℂ) else f p / ((‖f p‖ : ℝ) : ℂ)) ^ m.factorization p‖ :=
                        norm_sub_le _ _
                    _ ≤ 1 + 1 := by
                        rw [norm_pow, hunit_norm, one_pow]
                        linarith [hf_le (p ^ m.factorization p)]
                    _ = 2 := by norm_num
                have h1_nn : 0 ≤ 1 - ‖f p‖ := by linarith [hf_le p]
                simp only [hp_dvd, hp2_dvd, ↓reduceIte]
                linarith
          _ ≤ ∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime,
                ((if p ∣ m then 1 - ‖f p‖ else 0) + (if p ^ 2 ∣ m then (2 : ℝ) else 0)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_RY (fun p _ _ => by
                have h1 : 0 ≤ (if p ∣ m then 1 - ‖f p‖ else 0) := by
                  split_ifs
                  · linarith [hf_le p]
                  · exact le_rfl
                have h2 : 0 ≤ (if p ^ 2 ∣ m then (2 : ℝ) else 0) := by split_ifs <;> norm_num
                linarith)
      linarith
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hsum_le := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib] at hsum_le
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hY_pos.le)
  rw [mul_add] at hmul_le
  have hpart1 :
      (Y : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 Y,
        ∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime, (if p ^ J ∣ m then (1 : ℝ) else 0) ≤
      ∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime, ((p : ℝ) ^ J)⁻¹ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hbound := sum_Icc_dvd_le Y (p ^ J) (Nat.one_le_pow J p hp_prime.pos) hY
    simpa [Nat.cast_pow] using hbound
  have hpart2 :
      (Y : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 Y,
        ∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime,
          ((if p ∣ m then 1 - ‖f p‖ else 0) + (if p ^ 2 ∣ m then (2 : ℝ) else 0)) ≤
      ∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime, ((1 - ‖f p‖) / (p : ℝ) + 2 / (p : ℝ) ^ 2) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    rw [Finset.sum_add_distrib, mul_add]
    have h1 : (Y : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 Y, (if p ∣ m then 1 - ‖f p‖ else 0) ≤
        (1 - ‖f p‖) / (p : ℝ) := by
      have hfactor : ∑ m ∈ Finset.Icc 1 Y, (if p ∣ m then 1 - ‖f p‖ else 0) =
          (1 - ‖f p‖) * ∑ m ∈ Finset.Icc 1 Y, (if p ∣ m then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _; split_ifs <;> ring
      rw [hfactor]
      have h1_nn : 0 ≤ 1 - ‖f p‖ := by linarith [hf_le p]
      calc (Y : ℝ)⁻¹ * ((1 - ‖f p‖) * ∑ m ∈ Finset.Icc 1 Y, if p ∣ m then (1 : ℝ) else 0)
          = (1 - ‖f p‖) * ((Y : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 Y, if p ∣ m then (1 : ℝ) else 0) := by ring
        _ ≤ (1 - ‖f p‖) * (p : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (sum_Icc_dvd_le Y p hp_prime.one_le hY) h1_nn
        _ = (1 - ‖f p‖) / (p : ℝ) := by rw [div_eq_mul_inv]
    have h2 : (Y : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 Y, (if p ^ 2 ∣ m then (2 : ℝ) else 0) ≤
        2 / (p : ℝ) ^ 2 := by
      have hfactor : ∑ m ∈ Finset.Icc 1 Y, (if p ^ 2 ∣ m then (2 : ℝ) else 0) =
          2 * ∑ m ∈ Finset.Icc 1 Y, (if p ^ 2 ∣ m then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _; split_ifs <;> ring
      rw [hfactor]
      calc (Y : ℝ)⁻¹ * (2 * ∑ m ∈ Finset.Icc 1 Y, if p ^ 2 ∣ m then (1 : ℝ) else 0)
          = 2 * ((Y : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 Y, if p ^ 2 ∣ m then (1 : ℝ) else 0) := by ring
        _ ≤ 2 * ((p ^ 2 : ℕ) : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (sum_Icc_dvd_le Y (p ^ 2) (Nat.one_le_pow 2 p hp_prime.pos) hY) (by norm_num)
        _ = 2 / (p : ℝ) ^ 2 := by push_cast; rw [div_eq_mul_inv]
    linarith
  linarith

/-! ### Part 3: Exact Periodicity of `U_{f,R,J}` (Eq. 5.14) -/

private theorem periodic_approx_periodic (f χ : ℕ → ℂ) (q R J : ℕ)
    (_hq : 1 ≤ q) (_hqR : q ≤ R) (_hJ : 1 ≤ J) (hχ_per : ∀ n, χ (n + q) = χ n) :
    ∀ m ≥ 1,
      periodicApprox f χ R J (m + q * ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, p ^ J) =
        periodicApprox f χ R J m := by
  intro m hm
  set P_J : ℕ := ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, p ^ J
  have hχ_mul : ∀ n k : ℕ, χ (n + k * q) = χ n := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have : n + (k + 1) * q = (n + k * q) + q := by ring
      rw [this, hχ_per, ih]
  unfold periodicApprox
  by_cases hbad : ∃ p ∈ (Finset.Icc 1 R).filter Nat.Prime, J ≤ m.factorization p
  · obtain ⟨p₀, hp₀, hge⟩ := hbad
    have hp₀_prime : Nat.Prime p₀ := (Finset.mem_filter.mp hp₀).2
    have hdvd_P : p₀ ^ J ∣ P_J := Finset.dvd_prod_of_mem (fun p => p ^ J) hp₀
    obtain ⟨c, hc⟩ := hdvd_P
    have hrew : m + q * P_J = m + (q * c) * p₀ ^ J := by rw [hc]; ring
    have hge' : J ≤ (m + q * P_J).factorization p₀ := by
      rw [hrew]
      exact (factorization_add_mul_primePow hp₀_prime hm).2 hge
    have h0 : smallPrimeTrunc f R J m = 0 := by
      unfold smallPrimeTrunc
      exact Finset.prod_eq_zero hp₀ (by simp [not_lt.mpr hge])
    have h0' : smallPrimeTrunc f R J (m + q * P_J) = 0 := by
      unfold smallPrimeTrunc
      exact Finset.prod_eq_zero hp₀ (by simp [not_lt.mpr hge'])
    rw [h0, h0', zero_mul, zero_mul]
  · push Not at hbad
    have hval_eq : ∀ p ∈ (Finset.Icc 1 R).filter Nat.Prime,
        (m + q * P_J).factorization p = m.factorization p := by
      intro p hp
      have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun r => r ^ J) hp
      have hrew : m + q * P_J = m + (q * c) * p ^ J := by dsimp [P_J]; rw [hc]; ring
      rw [hrew]
      exact (factorization_add_mul_primePow hp_prime hm).1 (hbad p hp)
    have htrunc_eq : smallPrimeTrunc f R J (m + q * P_J) = smallPrimeTrunc f R J m := by
      unfold smallPrimeTrunc
      exact Finset.prod_congr rfl (fun p hp => by rw [hval_eq p hp])
    have hsmooth_eq : smoothPart R (m + q * P_J) = smoothPart R m := by
      unfold smoothPart
      exact Finset.prod_congr rfl (fun p hp => by rw [hval_eq p hp])
    have hS_pos : 0 < smoothPart R m := by
      unfold smoothPart
      exact Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _)
    have hS_dvd_m : smoothPart R m ∣ m := by
      unfold smoothPart
      have hsub : m.primeFactors.filter (fun p => p ≤ R) ⊆ (Finset.Icc 1 R).filter Nat.Prime := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp'.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hp'.2⟩, hp_prime⟩
      have hprod_eq : ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, p ^ m.factorization p =
          ∏ p ∈ m.primeFactors.filter (fun p => p ≤ R), p ^ m.factorization p := by
        symm
        apply Finset.prod_subset hsub
        intro p hp hpnot
        have hp_le : p ≤ R := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        have hnot : p ∉ m.primeFactors := fun h => hpnot (Finset.mem_filter.mpr ⟨h, hp_le⟩)
        have hz : m.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff]
          simpa [Nat.support_factorization] using hnot
        simp [hz]
      rw [hprod_eq]
      have hfac : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
        simpa [Finsupp.prod, Nat.support_factorization] using
          Nat.prod_factorization_pow_eq_self (show m ≠ 0 by omega)
      conv_rhs => rw [← hfac]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    have hS_dvd_P : smoothPart R m ∣ P_J := by
      unfold smoothPart
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => Nat.pow_dvd_pow p (hbad p hp).le)
    obtain ⟨K, hK⟩ := hS_dvd_P
    obtain ⟨r₀, hr₀⟩ := hS_dvd_m
    have hrough_m : roughPart R m = r₀ := by
      unfold roughPart
      exact Nat.div_eq_of_eq_mul_right hS_pos hr₀
    have hrough_mQ : roughPart R (m + q * P_J) = r₀ + K * q := by
      unfold roughPart
      rw [hsmooth_eq]
      have hsum : m + q * P_J = smoothPart R m * (r₀ + K * q) := by
        calc m + q * P_J = smoothPart R m * r₀ + q * (smoothPart R m * K) := by rw [← hr₀, ← hK]
          _ = smoothPart R m * (r₀ + K * q) := by ring
      rw [hsum, Nat.mul_div_cancel_left _ hS_pos]
    rw [htrunc_eq, hrough_m, hrough_mQ, hχ_mul]

/-! ### Part 4: Real-Character `L¹` Approximation (Eq. 5.14) -/

private theorem real_char_periodic_L1 (f χ : ℕ → ℝ) (R J Y : ℕ)
    (hf : IsMultFn (fun n => (f n : ℂ))) (hχ : IsCompMultFn (fun n => (χ n : ℂ)))
    (hf_le : ∀ m, |f m| ≤ 1) (hχ_le : ∀ m, |χ m| ≤ 1)
    (hχ_val : ∀ p, Nat.Prime p → R < p → χ p = 1 ∨ χ p = -1)
    (_hJ : 1 ≤ J) (hY : 1 ≤ Y) :
    ((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y,
      ‖(f m : ℂ) - periodicApprox (fun n => (f n : ℂ)) (fun n => (χ n : ℂ)) R J m‖ ≤
        (∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime, ((p : ℝ) ^ J)⁻¹) +
        (∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime,
          ((1 - f p * χ p) / (p : ℝ) + 2 / (p : ℝ) ^ 2)) := by
  let fc : ℕ → ℂ := fun n => (f n : ℂ)
  let χc : ℕ → ℂ := fun n => (χ n : ℂ)
  have hfc_le : ∀ m, ‖fc m‖ ≤ 1 := fun m => by
    dsimp [fc]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hf_le m
  have hχc_le : ∀ m, ‖χc m‖ ≤ 1 := fun m => by
    dsimp [χc]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hχ_le m
  have h1_m_fχ_nn : ∀ p : ℕ, 0 ≤ 1 - f p * χ p := by
    intro p
    have hmul : |f p * χ p| ≤ 1 := by
      rw [abs_mul]
      calc |f p| * |χ p| ≤ 1 * 1 := mul_le_mul (hf_le p) (hχ_le p) (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    linarith [(abs_le.mp hmul).2]
  have hpoint : ∀ m ∈ Finset.Icc 1 Y,
      ‖fc m - periodicApprox fc χc R J m‖ ≤
      (∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime, if p ^ J ∣ m then (1 : ℝ) else 0) +
      (∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime,
        ((if p ∣ m then 1 - f p * χ p else 0) + (if p ^ 2 ∣ m then (2 : ℝ) else 0))) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmY : m ≤ Y := (Finset.mem_Icc.mp hm).2
    have hS2_nn : 0 ≤ ∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime,
        ((if p ∣ m then 1 - f p * χ p else 0) + (if p ^ 2 ∣ m then (2 : ℝ) else 0)) := by
      apply Finset.sum_nonneg
      intro p _
      have h1 : 0 ≤ (if p ∣ m then 1 - f p * χ p else 0) := by
        split_ifs
        · exact h1_m_fχ_nn p
        · exact le_rfl
      have h2 : 0 ≤ (if p ^ 2 ∣ m then (2 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    by_cases hbad : ∃ p ∈ (Finset.Icc 1 R).filter Nat.Prime, J ≤ m.factorization p
    · obtain ⟨p₀, hp₀, hge⟩ := hbad
      have htrunc0 : smallPrimeTrunc fc R J m = 0 := by
        unfold smallPrimeTrunc
        exact Finset.prod_eq_zero hp₀ (by simp [not_lt.mpr hge])
      unfold periodicApprox
      rw [htrunc0, zero_mul, sub_zero]
      have hp₀_prime : Nat.Prime p₀ := (Finset.mem_filter.mp hp₀).2
      have hdvd : p₀ ^ J ∣ m := (hp₀_prime.pow_dvd_iff_le_factorization (by omega)).mpr hge
      have h1le : (1 : ℝ) ≤ ∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime,
          if p ^ J ∣ m then (1 : ℝ) else 0 := by
        have hsingle := Finset.single_le_sum (f := fun p => if p ^ J ∣ m then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hp₀
        simpa [hdvd] using hsingle
      linarith [hfc_le m]
    · push Not at hbad
      have hS1_nn : 0 ≤ ∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime,
          if p ^ J ∣ m then (1 : ℝ) else 0 :=
        Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      have hsmall_eq : smallPrimeTrunc fc R J m =
          ∏ p ∈ m.primeFactors.filter (fun p => p ≤ R), fc (p ^ m.factorization p) := by
        unfold smallPrimeTrunc
        have hcongr : ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime,
            (if m.factorization p < J then fc (p ^ m.factorization p) else 0) =
            ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, fc (p ^ m.factorization p) :=
          Finset.prod_congr rfl (fun p hp => by simp [hbad p hp])
        rw [hcongr]
        have hsub : m.primeFactors.filter (fun p => p ≤ R) ⊆ (Finset.Icc 1 R).filter Nat.Prime := by
          intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hp_prime := Nat.prime_of_mem_primeFactors hp'.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hp'.2⟩, hp_prime⟩
        symm
        apply Finset.prod_subset hsub
        intro p hp hpnot
        have hp_le : p ≤ R := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        have hnot_mem : p ∉ m.primeFactors := fun h => hpnot (Finset.mem_filter.mpr ⟨h, hp_le⟩)
        have hzero : m.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff]
          simpa [Nat.support_factorization] using hnot_mem
        rw [hzero, pow_zero]
        exact hf.1
      have hrough_eq : roughPart R m =
          ∏ p ∈ m.primeFactors.filter (fun p => R < p), p ^ m.factorization p := by
        have hS_eq : smoothPart R m =
            ∏ p ∈ m.primeFactors.filter (fun p => p ≤ R), p ^ m.factorization p := by
          unfold smoothPart
          have hsub : m.primeFactors.filter (fun p => p ≤ R) ⊆ (Finset.Icc 1 R).filter Nat.Prime := by
            intro p hp
            have hp' := Finset.mem_filter.mp hp
            have hp_prime := Nat.prime_of_mem_primeFactors hp'.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hp'.2⟩, hp_prime⟩
          symm
          apply Finset.prod_subset hsub
          intro p hp hpnot
          have hp_le : p ≤ R := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
          have hnot_mem : p ∉ m.primeFactors := fun h => hpnot (Finset.mem_filter.mpr ⟨h, hp_le⟩)
          have hzero : m.factorization p = 0 := by
            rw [← Finsupp.notMem_support_iff]
            simpa [Nat.support_factorization] using hnot_mem
          simp [hzero]
        have hunion : m.primeFactors =
            m.primeFactors.filter (fun p => p ≤ R) ∪ m.primeFactors.filter (fun p => R < p) := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hp; by_cases hle : p ≤ R <;> [exact Or.inl ⟨hp, hle⟩; exact Or.inr ⟨hp, by omega⟩]
          · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
        have hdisj : Disjoint (m.primeFactors.filter (fun p => p ≤ R))
            (m.primeFactors.filter (fun p => R < p)) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have := (Finset.mem_filter.mp hp1).2
          have := (Finset.mem_filter.mp hp2).2
          omega
        have hfac : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
          simpa [Finsupp.prod, Nat.support_factorization] using
            Nat.prod_factorization_pow_eq_self (show m ≠ 0 by omega)
        have hmul_m : smoothPart R m *
            ∏ p ∈ m.primeFactors.filter (fun p => R < p), p ^ m.factorization p = m := by
          rw [hS_eq, ← Finset.prod_union hdisj, ← hunion, hfac]
        have hS_pos : 0 < smoothPart R m := by
          unfold smoothPart
          exact Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _)
        unfold roughPart
        exact Nat.div_eq_of_eq_mul_right hS_pos hmul_m.symm
      have hχ_rough : χc (roughPart R m) =
          ∏ p ∈ m.primeFactors.filter (fun p => R < p), (χc p) ^ m.factorization p := by
        have hmult_χ : IsMultFn χc := ⟨hχ.1, fun a b hcop => by
          by_cases ha : a = 0
          · subst ha
            have hb : b = 1 := by simpa using hcop
            subst hb
            have h1 : χc 1 = 1 := hχ.1
            rw [zero_mul, h1, mul_one]
          · by_cases hb : b = 0
            · subst hb
              have ha1 : a = 1 := by simpa using hcop
              subst ha1
              have h1 : χc 1 = 1 := hχ.1
              rw [mul_zero, h1, one_mul]
            · exact hχ.2 a b (by omega) (by omega)⟩
        rw [hrough_eq, mult_prod_prime_powers hmult_χ _
          (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)]
        apply Finset.prod_congr rfl
        intro p hp
        have hp_pos : 1 ≤ p := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
        clear hp
        induction m.factorization p with
        | zero => rw [pow_zero, pow_zero]; exact hχ.1
        | succ k ih =>
          rw [pow_succ, pow_succ]
          have hmul_χ : χc (p ^ k * p) = χc (p ^ k) * χc p :=
            hχ.2 (p ^ k) p (Nat.one_le_pow k p hp_pos) hp_pos
          rw [hmul_χ, ih]
      have hfm_split : fc m = smallPrimeTrunc fc R J m *
          ∏ p ∈ m.primeFactors.filter (fun p => R < p), fc (p ^ m.factorization p) := by
        have hmult_fc : fc m = ∏ p ∈ m.primeFactors, fc (p ^ m.factorization p) :=
          mult_eq_prod_primeFactors hf hm1
        rw [hmult_fc, hsmall_eq]
        have hunion : m.primeFactors =
            m.primeFactors.filter (fun p => p ≤ R) ∪ m.primeFactors.filter (fun p => R < p) := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hp; by_cases hle : p ≤ R <;> [exact Or.inl ⟨hp, hle⟩; exact Or.inr ⟨hp, by omega⟩]
          · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
        have hdisj : Disjoint (m.primeFactors.filter (fun p => p ≤ R))
            (m.primeFactors.filter (fun p => R < p)) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have := (Finset.mem_filter.mp hp1).2
          have := (Finset.mem_filter.mp hp2).2
          omega
        conv_lhs => rw [hunion]
        rw [Finset.prod_union hdisj]
      have hsmall_norm : ‖smallPrimeTrunc fc R J m‖ ≤ 1 := by
        rw [hsmall_eq, norm_prod]
        exact real_prod_le_one_pa _ _ (fun _ _ => norm_nonneg _) (fun _ _ => hfc_le _)
      have hdiff_le :
          ‖fc m - periodicApprox fc χc R J m‖ ≤
          ∑ p ∈ m.primeFactors.filter (fun p => R < p),
            ‖fc (p ^ m.factorization p) - (χc p) ^ m.factorization p‖ := by
        unfold periodicApprox
        rw [hfm_split, hχ_rough, ← mul_sub, norm_mul]
        have htele :
            ‖(∏ p ∈ m.primeFactors.filter (fun p => R < p), fc (p ^ m.factorization p)) -
              (∏ p ∈ m.primeFactors.filter (fun p => R < p), (χc p) ^ m.factorization p)‖ ≤
            ∑ p ∈ m.primeFactors.filter (fun p => R < p),
              ‖fc (p ^ m.factorization p) - (χc p) ^ m.factorization p‖ := by
          apply contraction_prod_sub
          intro p _
          refine ⟨hfc_le _, ?_⟩
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) (hχc_le p)
        calc ‖smallPrimeTrunc fc R J m‖ *
              ‖(∏ p ∈ m.primeFactors.filter (fun p => R < p), fc (p ^ m.factorization p)) -
                (∏ p ∈ m.primeFactors.filter (fun p => R < p), (χc p) ^ m.factorization p)‖
            ≤ 1 * ‖(∏ p ∈ m.primeFactors.filter (fun p => R < p), fc (p ^ m.factorization p)) -
                (∏ p ∈ m.primeFactors.filter (fun p => R < p), (χc p) ^ m.factorization p)‖ :=
              mul_le_mul_of_nonneg_right hsmall_norm (norm_nonneg _)
          _ ≤ ∑ p ∈ m.primeFactors.filter (fun p => R < p),
                ‖fc (p ^ m.factorization p) - (χc p) ^ m.factorization p‖ := by
              rw [one_mul]; exact htele
      have hsub_RY : m.primeFactors.filter (fun p => R < p) ⊆ (Finset.Ioc R Y).filter Nat.Prime := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp'.1
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp'.1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hp'.2, (Nat.le_of_dvd (by omega) hp_dvd).trans hmY⟩, hp_prime⟩
      have hterm_le :
          ∑ p ∈ m.primeFactors.filter (fun p => R < p),
            ‖fc (p ^ m.factorization p) - (χc p) ^ m.factorization p‖ ≤
          ∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime,
            ((if p ∣ m then 1 - f p * χ p else 0) + (if p ^ 2 ∣ m then (2 : ℝ) else 0)) := by
        calc ∑ p ∈ m.primeFactors.filter (fun p => R < p),
              ‖fc (p ^ m.factorization p) - (χc p) ^ m.factorization p‖
            ≤ ∑ p ∈ m.primeFactors.filter (fun p => R < p),
                ((if p ∣ m then 1 - f p * χ p else 0) + (if p ^ 2 ∣ m then (2 : ℝ) else 0)) := by
              apply Finset.sum_le_sum
              intro p hp
              have hp' := Finset.mem_filter.mp hp
              have hp_prime := Nat.prime_of_mem_primeFactors hp'.1
              have hp_dvd := Nat.dvd_of_mem_primeFactors hp'.1
              have hv_pos : 1 ≤ m.factorization p :=
                (hp_prime.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hp_dvd)
              by_cases hv1 : m.factorization p = 1
              · rw [hv1, pow_one, pow_one]
                have hdiff_eq : ‖fc p - χc p‖ = 1 - f p * χ p := by
                  dsimp [fc, χc]
                  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                  rcases hχ_val p hp_prime hp'.2 with h1 | hm1'
                  · rw [h1, mul_one, abs_of_nonpos (by linarith [(abs_le.mp (hf_le p)).2])]
                    ring
                  · rw [hm1', abs_of_nonneg (by linarith [(abs_le.mp (hf_le p)).1])]
                    ring
                rw [hdiff_eq]
                have h2_nn : 0 ≤ (if p ^ 2 ∣ m then (2 : ℝ) else 0) := by split_ifs <;> norm_num
                simp only [hp_dvd, ↓reduceIte]
                linarith
              · have hv2 : 2 ≤ m.factorization p := by omega
                have hp2_dvd : p ^ 2 ∣ m :=
                  (hp_prime.pow_dvd_iff_le_factorization (by omega)).mpr hv2
                have hle2 : ‖fc (p ^ m.factorization p) - (χc p) ^ m.factorization p‖ ≤ 2 := by
                  calc ‖fc (p ^ m.factorization p) - (χc p) ^ m.factorization p‖
                      ≤ ‖fc (p ^ m.factorization p)‖ + ‖(χc p) ^ m.factorization p‖ := norm_sub_le _ _
                    _ ≤ 1 + 1 := by
                        rw [norm_pow]
                        have hpow_le : ‖χc p‖ ^ m.factorization p ≤ 1 :=
                          pow_le_one₀ (norm_nonneg (χc p)) (hχc_le p)
                        linarith [hfc_le (p ^ m.factorization p)]
                    _ = 2 := by norm_num
                have h1_nn := h1_m_fχ_nn p
                simp only [hp_dvd, hp2_dvd, ↓reduceIte]
                linarith
          _ ≤ ∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime,
                ((if p ∣ m then 1 - f p * χ p else 0) + (if p ^ 2 ∣ m then (2 : ℝ) else 0)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_RY (fun p _ _ => by
                have h1 : 0 ≤ (if p ∣ m then 1 - f p * χ p else 0) := by
                  split_ifs
                  · exact h1_m_fχ_nn p
                  · exact le_rfl
                have h2 : 0 ≤ (if p ^ 2 ∣ m then (2 : ℝ) else 0) := by split_ifs <;> norm_num
                linarith)
      linarith
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hsum_le := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib] at hsum_le
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hY_pos.le)
  rw [mul_add] at hmul_le
  have hpart1 :
      (Y : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 Y,
        ∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime, (if p ^ J ∣ m then (1 : ℝ) else 0) ≤
      ∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime, ((p : ℝ) ^ J)⁻¹ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    simpa [Nat.cast_pow] using sum_Icc_dvd_le Y (p ^ J) (Nat.one_le_pow J p hp_prime.pos) hY
  have hpart2 :
      (Y : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 Y,
        ∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime,
          ((if p ∣ m then 1 - f p * χ p else 0) + (if p ^ 2 ∣ m then (2 : ℝ) else 0)) ≤
      ∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime, ((1 - f p * χ p) / (p : ℝ) + 2 / (p : ℝ) ^ 2) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    rw [Finset.sum_add_distrib, mul_add]
    have h1 : (Y : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 Y, (if p ∣ m then 1 - f p * χ p else 0) ≤
        (1 - f p * χ p) / (p : ℝ) := by
      have hfactor : ∑ m ∈ Finset.Icc 1 Y, (if p ∣ m then 1 - f p * χ p else 0) =
          (1 - f p * χ p) * ∑ m ∈ Finset.Icc 1 Y, (if p ∣ m then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _; split_ifs <;> ring
      rw [hfactor]
      calc (Y : ℝ)⁻¹ * ((1 - f p * χ p) * ∑ m ∈ Finset.Icc 1 Y, if p ∣ m then (1 : ℝ) else 0)
          = (1 - f p * χ p) * ((Y : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 Y, if p ∣ m then (1 : ℝ) else 0) := by ring
        _ ≤ (1 - f p * χ p) * (p : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (sum_Icc_dvd_le Y p hp_prime.one_le hY) (h1_m_fχ_nn p)
        _ = (1 - f p * χ p) / (p : ℝ) := by rw [div_eq_mul_inv]
    have h2 : (Y : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 Y, (if p ^ 2 ∣ m then (2 : ℝ) else 0) ≤
        2 / (p : ℝ) ^ 2 := by
      have hfactor : ∑ m ∈ Finset.Icc 1 Y, (if p ^ 2 ∣ m then (2 : ℝ) else 0) =
          2 * ∑ m ∈ Finset.Icc 1 Y, (if p ^ 2 ∣ m then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _; split_ifs <;> ring
      rw [hfactor]
      calc (Y : ℝ)⁻¹ * (2 * ∑ m ∈ Finset.Icc 1 Y, if p ^ 2 ∣ m then (1 : ℝ) else 0)
          = 2 * ((Y : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 Y, if p ^ 2 ∣ m then (1 : ℝ) else 0) := by ring
        _ ≤ 2 * ((p ^ 2 : ℕ) : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (sum_Icc_dvd_le Y (p ^ 2) (Nat.one_le_pow 2 p hp_prime.pos) hY) (by norm_num)
        _ = 2 / (p : ℝ) ^ 2 := by push_cast; rw [div_eq_mul_inv]
    linarith
  linarith

/-! ### Part 5: Exact Resonance Merging Factorization (Theorem 5.2, Eq. 5.17) -/

private theorem resonance_merging (k : ℕ) (A : Fin k → ℕ) (f : Fin k → ℕ → ℂ)
    (hA : ∀ j, 0 < A j) (hf : ∀ j, IsMultFn (f j)) :
    IsMultFn (mergedMult A f) ∧
    (∀ m ≥ 1, ∏ j : Fin k, f j (A j * m) = mergedSmall A f m * mergedMult A f m) ∧
    (∀ J ≥ 1, ∀ m ≥ 1,
      mergedSmallTrunc A f J (m + ∏ p ∈ groupBadPrimes A, p ^ J) =
        mergedSmallTrunc A f J m) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · simp [mergedMult]
    · intro a b hcop
      by_cases ha : a = 0
      · subst ha
        have hb : b = 1 := by simpa using hcop
        subst hb; simp [mergedMult]
      · by_cases hb : b = 0
        · subst hb
          have ha1 : a = 1 := by simpa using hcop
          subst ha1; simp [mergedMult]
        · have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
          unfold mergedMult
          simp only [hab, ha, hb, ↓reduceIte]
          have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
            Nat.primeFactors_mul ha hb
          have hdisj_ab : Disjoint a.primeFactors b.primeFactors := hcop.disjoint_primeFactors
          have hsdiff : (a.primeFactors ∪ b.primeFactors) \ groupBadPrimes A =
              (a.primeFactors \ groupBadPrimes A) ∪ (b.primeFactors \ groupBadPrimes A) := by
            ext p; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
          have hdisj_sdiff : Disjoint (a.primeFactors \ groupBadPrimes A)
              (b.primeFactors \ groupBadPrimes A) :=
            hdisj_ab.mono Finset.sdiff_subset Finset.sdiff_subset
          rw [hpf, hsdiff, Finset.prod_union hdisj_sdiff]
          congr 1
          · apply Finset.prod_congr rfl
            intro p hp
            have hpa : p ∈ a.primeFactors := (Finset.mem_sdiff.mp hp).1
            have hpb : p ∉ b.primeFactors := Finset.disjoint_left.mp hdisj_ab hpa
            have hvb : b.factorization p = 0 := by
              rw [← Finsupp.notMem_support_iff]
              simpa [Nat.support_factorization] using hpb
            rw [Nat.factorization_mul ha hb, Finsupp.add_apply, hvb, add_zero]
          · apply Finset.prod_congr rfl
            intro p hp
            have hpb : p ∈ b.primeFactors := (Finset.mem_sdiff.mp hp).1
            have hpa : p ∉ a.primeFactors := Finset.disjoint_right.mp hdisj_ab hpb
            have hva : a.factorization p = 0 := by
              rw [← Finsupp.notMem_support_iff]
              simpa [Nat.support_factorization] using hpa
            rw [Nat.factorization_mul ha hb, Finsupp.add_apply, hva, zero_add]
  · intro m hm
    have hm0 : m ≠ 0 := by omega
    unfold mergedSmall mergedMult
    simp only [hm0, ↓reduceIte]
    rw [Finset.prod_comm (s := groupBadPrimes A), Finset.prod_comm (s := m.primeFactors \ groupBadPrimes A),
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    have hAj0 : A j ≠ 0 := (hA j).ne'
    have hprod_pos : 1 ≤ A j * m := Nat.mul_pos (hA j) (by omega)
    rw [mult_eq_prod_primeFactors (hf j) hprod_pos]
    have hAj_sub : (A j).primeFactors ⊆ groupBadPrimes A := by
      intro p hp
      unfold groupBadPrimes
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      have hprodA_ne : (∏ i : Fin k, A i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i _ => (hA i).ne')
      exact Nat.mem_primeFactors.mpr
        ⟨hp_prime, dvd_trans hp_dvd (Finset.dvd_prod_of_mem A (Finset.mem_univ j)), hprodA_ne⟩
    have hsub_union : (A j * m).primeFactors ⊆ groupBadPrimes A ∪ (m.primeFactors \ groupBadPrimes A) := by
      rw [Nat.primeFactors_mul hAj0 hm0]
      intro p hp
      rcases Finset.mem_union.mp hp with hpA | hpm
      · exact Finset.mem_union_left _ (hAj_sub hpA)
      · by_cases hbad : p ∈ groupBadPrimes A
        · exact Finset.mem_union_left _ hbad
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpm, hbad⟩)
    have hdisj : Disjoint (groupBadPrimes A) (m.primeFactors \ groupBadPrimes A) :=
      Finset.disjoint_sdiff
    have hprod_ext :
        ∏ p ∈ (A j * m).primeFactors, f j (p ^ (A j * m).factorization p) =
        ∏ p ∈ groupBadPrimes A ∪ (m.primeFactors \ groupBadPrimes A),
          f j (p ^ (A j * m).factorization p) := by
      apply Finset.prod_subset hsub_union
      intro p _ hpnot
      have hz : (A j * m).factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff]
        simpa [Nat.support_factorization] using hpnot
      simp [hz, (hf j).1]
    rw [hprod_ext, Finset.prod_union hdisj]
    congr 1
    · apply Finset.prod_congr rfl
      intro p _
      rw [Nat.factorization_mul hAj0 hm0, Finsupp.add_apply]
    · apply Finset.prod_congr rfl
      intro p hp
      have hnotbad : p ∉ groupBadPrimes A := (Finset.mem_sdiff.mp hp).2
      have hnotA : p ∉ (A j).primeFactors := fun h => hnotbad (hAj_sub h)
      have hvA : (A j).factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff]
        simpa [Nat.support_factorization] using hnotA
      rw [Nat.factorization_mul hAj0 hm0, Finsupp.add_apply, hvA, zero_add]
  · intro J _hJ m hm
    unfold mergedSmallTrunc
    have hprime_bad : ∀ p ∈ groupBadPrimes A, Nat.Prime p :=
      fun p hp => Nat.prime_of_mem_primeFactors hp
    by_cases hgood : ∀ p ∈ groupBadPrimes A, m.factorization p < J
    · have hval_eq : ∀ p ∈ groupBadPrimes A,
          (m + ∏ q ∈ groupBadPrimes A, q ^ J).factorization p = m.factorization p := by
        intro p hp
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun r => r ^ J) hp
        have hrew : m + ∏ q ∈ groupBadPrimes A, q ^ J = m + c * p ^ J := by rw [hc]; ring
        rw [hrew]
        exact (factorization_add_mul_primePow (hprime_bad p hp) hm).1 (hgood p hp)
      have hgood' : ∀ p ∈ groupBadPrimes A, (m + ∏ q ∈ groupBadPrimes A, q ^ J).factorization p < J :=
        fun p hp => by rw [hval_eq p hp]; exact hgood p hp
      split_ifs
      unfold mergedSmall
      exact Finset.prod_congr rfl (fun p hp => by rw [hval_eq p hp])
    · have hbad : ∃ p ∈ groupBadPrimes A, J ≤ m.factorization p := by
        push Not at hgood; exact hgood
      obtain ⟨p₀, hp₀, hge⟩ := hbad
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun r => r ^ J) hp₀
      have hrew : m + ∏ q ∈ groupBadPrimes A, q ^ J = m + c * p₀ ^ J := by rw [hc]; ring
      have hge' : J ≤ (m + ∏ q ∈ groupBadPrimes A, q ^ J).factorization p₀ := by
        rw [hrew]
        exact (factorization_add_mul_primePow (hprime_bad p₀ hp₀) hm).2 hge
      have hgood' : ¬ (∀ p ∈ groupBadPrimes A, (m + ∏ q ∈ groupBadPrimes A, q ^ J).factorization p < J) := by
        intro hall; exact not_lt.mpr hge' (hall p₀ hp₀)
      split_ifs
      rfl

/-- **Target 6 (Lemma 5.1 Eqs. (5.4), (5.6), Sec. 5.3 Eq. (5.14), Theorem 5.2 Eq. (5.17) — Unconditional):**
1. Divergent-loss finite-prime upper bound `|f(m)| ≤ ∏_{p ∈ P} ...` and exact CRT limiting mean
   `∏_{p ∈ P} (1 - (1 - |f(p)|)(1/p - 1/p²))` (Eq. 5.4);
2. Small-prime truncation `L¹` approximation `Y⁻¹ ∑_{m ≤ Y} |f(m) - P_{R,J}(m) u_R(m)|` (Eq. 5.6);
3. Real-character periodic approximation `U_{f,R,J}`: exact periodicity modulo `q ∏_{p ≤ R} p^J`
   and exact `L¹` error bound with numerator `1 - f(p) χ(p)` (Eq. 5.14);
4. Exact resonance merging factorization `∏_{j ∈ G} f_j(A_j m) = V_G(m) F_G(m)`, multiplicativity
   of `F_G`, and exact periodicity of `V_{G,J}` modulo `∏_{p ∈ P_G} p^J` (Theorem 5.2, Eq. 5.17). -/
theorem target6_periodic_approximation_and_resonance_merging :
    (∀ (f : ℕ → ℂ) (P : Finset ℕ),
      IsMultFn f → (∀ m, ‖f m‖ ≤ 1) → (∀ p ∈ P, Nat.Prime p) →
      (∀ m ≥ 1, ‖f m‖ ≤ ∏ p ∈ P, (if p ∣ m ∧ ¬ (p ^ 2 ∣ m) then ‖f p‖ else 1)) ∧
      Filter.Tendsto
        (fun Y : ℕ => ((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y,
          ∏ p ∈ P, (if p ∣ m ∧ ¬ (p ^ 2 ∣ m) then ‖f p‖ else 1))
        Filter.atTop
        (nhds (∏ p ∈ P, (1 - (1 - ‖f p‖) * ((p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹))))) ∧
    (∀ (f : ℕ → ℂ) (R J Y : ℕ),
      IsMultFn f → (∀ m, ‖f m‖ ≤ 1) → 1 ≤ J → 1 ≤ Y →
      ((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y,
        ‖f m - smallPrimeTrunc f R J m * roughPhase f R m‖ ≤
          (∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime, ((p : ℝ) ^ J)⁻¹) +
          (∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime,
            ((1 - ‖f p‖) / (p : ℝ) + 2 / (p : ℝ) ^ 2))) ∧
    (∀ (f χ : ℕ → ℂ) (q R J : ℕ),
      1 ≤ q → q ≤ R → 1 ≤ J → (∀ n, χ (n + q) = χ n) →
      ∀ m ≥ 1,
        periodicApprox f χ R J (m + q * ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, p ^ J) =
          periodicApprox f χ R J m) ∧
    (∀ (f χ : ℕ → ℝ) (R J Y : ℕ),
      IsMultFn (fun n => (f n : ℂ)) → IsCompMultFn (fun n => (χ n : ℂ)) →
      (∀ m, |f m| ≤ 1) → (∀ m, |χ m| ≤ 1) →
      (∀ p, Nat.Prime p → R < p → χ p = 1 ∨ χ p = -1) →
      1 ≤ J → 1 ≤ Y →
      ((Y : ℝ)⁻¹) * ∑ m ∈ Finset.Icc 1 Y,
        ‖(f m : ℂ) - periodicApprox (fun n => (f n : ℂ)) (fun n => (χ n : ℂ)) R J m‖ ≤
          (∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime, ((p : ℝ) ^ J)⁻¹) +
          (∑ p ∈ (Finset.Ioc R Y).filter Nat.Prime,
            ((1 - f p * χ p) / (p : ℝ) + 2 / (p : ℝ) ^ 2))) ∧
    (∀ (k : ℕ) (A : Fin k → ℕ) (f : Fin k → ℕ → ℂ),
      (∀ j, 0 < A j) → (∀ j, IsMultFn (f j)) →
      IsMultFn (mergedMult A f) ∧
      (∀ m ≥ 1, ∏ j : Fin k, f j (A j * m) = mergedSmall A f m * mergedMult A f m) ∧
      (∀ J ≥ 1, ∀ m ≥ 1,
        mergedSmallTrunc A f J (m + ∏ p ∈ groupBadPrimes A, p ^ J) =
          mergedSmallTrunc A f J m)) :=
  ⟨divergent_loss_bound_and_mean, smallPrime_trunc_L1, periodic_approx_periodic,
    real_char_periodic_L1, resonance_merging⟩

end BeattyChowlaElliott
