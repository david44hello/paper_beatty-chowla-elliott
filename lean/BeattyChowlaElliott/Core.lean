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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.MeasureTheory.Group.AddCircle

/-!
# Core Definitions and Quantitative Interfaces for Beatty–Chowla–Elliott

Shared vocabulary for
*The Chowla and Frantzikinakis Beatty Conjectures Hold in Ordinary Averages*.

## Scope Discipline
- **Targets 1–4 and 6–9** are standalone unconditional Lean 4 + Mathlib theorems proving
  the paper's standalone structural mechanisms:
  - Target 1 (Sec. 2.1, Prop. 3.1, Lemmas 3.2–3.4(1), Sec. 3.2, Lemma 3.5): preimage
    multiplicity, inverse-branch reduction, exact squarefree prime-collision exclusion,
    binary entropy quadratic deficit, Gibbs entropy comparison, and sampling exponent decay.
  - Target 2 (Lemma 4.1, Sec. 4.2–4.3): universal Farey-spacing height and common-prime
    counting bounds `O_{c,C}(1/M + D/X)` and `O_{c,C}(1/M + 1/P)`, exact connected-component
    fair-sign Walsh decomposition, and squarefree-mask truncation `O_{c,C}(1/R)`.
  - Target 3 (Sec. 4.4, Prop. 3.6, Sec. 5.2): nested bracket-linear generalized polynomial
    recursion and uniform boundedness, 1D floor-carry Sturmian word count `≤ H + 1` (finite),
    disjoint-class-to-overlapping short-interval reduction, and uniform ordinary-to-logarithmic
    partial summation.
  - Target 4 (Prop. 1.7, Cor. 1.5 core): abstract mean-zero sign reductions for all three
    Proposition 1.7 return-window obstructions (countable measurable Bohr set, Host–Kra
    `Nil₁ Bohr₀`-superset, and explicit open irrational-rotation return set of Lebesgue
    measure `≤ 3/40 < 1/10` with `limsup ≥ 1/4`), plus nilpotent polynomial growth and
    metric Urysohn separation.
  - Target 6 (Lemma 5.1, Sec. 5.3, Theorem 5.2 Eq. 5.17): divergent-loss finite-prime CRT
    bound, small-prime truncation and real-character periodic `L¹` approximation with exact
    period `q ∏_{p ≤ R} p^J`, and exact resonance merging factorization
    `∏ f_j(A_j m) = V_G(m) F_G(m)`.
  - Target 7 (Theorem 2.3(6), Lemma 6.2, Lemma 6.4): pretentious distance triangle inequality
    and prime-sum transfer, Rademacher unit-phase lift with deterministic `Re(z ω̄_±) = |z|²`,
    local `p`-adic factor bounds and telescoping, exact fixed dilation of `B_W` and `R_W`,
    and alternating binomial cancellation.
  - Target 8 (Lemma 7.1, Lemma 7.2(1), Eq. 7.19, Lemma 7.3, Theorem 1.4 Parts 2 & 4): uniform
    logarithmic Taylor expansion, single-step zero-wraparound cell lemma, `r`-fold discrete
    Leibniz rule, linear independence of `{log u, u⁻¹, ..., u⁻ᴰ}` and `{u⁻ʰ, ..., u⁻⁽ʰ⁺ᴰ⁾}`,
    closed-box `O(X)` height extraction from bounded `M₁(y)`, and Vandermonde `O(X^{m₀-1})`
    height inversion.
  - Target 9 (Lemma 7.4, Eq. 7.27, Theorem 1.4(1)): exact monotone-cotangent identity and
    Abel-summation exponential-sum bound `4 / sin(δ/2)`, one-step van der Corput differencing
    inequality, and `∃ c > 0` `O(X)` height sharpness witness (`> 1/2`) at every order `k ≥ 2`.
- **Targets 5 and 10** prove quantitative reductions from structured intermediate paper
  estimates (`MovingSlopeSamplingInput`, `FrantzikinakisCellInput`, and `ElliottMomentInput`,
  witnessed as inhabited interfaces in `BeattyChowlaElliott/ConsistencyWitnesses.lean`).
  Note that `beattyPos` maps nonpositive floor values to `0` via `Int.toNat`; this affects
  only finitely many indices and is asymptotically harmless on `[X, 2X]` for `X ≥ X₀`.
-/

namespace BeattyChowlaElliott

@[expose] public section

noncomputable section

open scoped BigOperators

/-! ### 1. Beatty Sequences, Reduced Rational Height, and Smooth/Rough Parts -/

/-- Perturbed inhomogeneous Beatty sequence `b̃(n) = ⌊α n + β⌋ + e(n)` in `ℤ`. -/
public def perturbedBeatty (α β : ℝ) (e : ℕ → ℤ) (n : ℕ) : ℤ :=
  ⌊α * (n : ℝ) + β⌋ + e n

/-- Unperturbed inhomogeneous Beatty sequence `b(n) = ⌊α n + β⌋` in `ℤ`. -/
public def beattyInt (α β : ℝ) (n : ℕ) : ℤ :=
  ⌊α * (n : ℝ) + β⌋

/-- Nonnegative integer value of a perturbed Beatty sequence `b̃(n)⁺ ∈ ℕ`. -/
public def beattyPos (α β : ℝ) (e : ℕ → ℤ) (n : ℕ) : ℕ :=
  (perturbedBeatty α β e n).toNat

/-- Preimage multiplicity constant `M_{c, C} = ⌊(2C + 1) / c⌋ + 1` (Eq. 2.2). -/
public def multiplicityBound (c C : ℝ) : ℕ :=
  Nat.floor ((2 * C + 1) / c) + 1

/-- Reduced rational height `h(a/b) = max(a, b) / gcd(a, b)` (Eq. 1.2 / 4.2). -/
public def ratHeight (a b : ℕ) : ℕ :=
  max a b / Nat.gcd a b

/-- `y`-smooth part `S_y(m) = ∏_{p ≤ y} p^{v_p(m)}` (Eq. 2.1). -/
public def smoothPart (y m : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, p ^ (Nat.factorization m p)

/-- `y`-rough part `R_y(m) = m / S_y(m)` (Eq. 2.1). -/
public def roughPart (y m : ℕ) : ℕ :=
  m / smoothPart y m

/-! ### 2. Shannon and Binary Entropy (Section 3, Lemmas 3.3 and 3.5) -/

/-- Single Shannon entropy summand `-p log p` (zero for `p ≤ 0`). -/
public def entropyTerm (p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else -p * Real.log p

/-- Discrete Shannon entropy `H(P) = -∑_a P(a) log P(a)` in nats. -/
public def shannonEntropy {α : Type*} [Fintype α] (P : α → ℝ) : ℝ :=
  ∑ a : α, entropyTerm (P a)

/-- Binary Shannon entropy `h₂(p) = -p log p - (1 - p) log(1 - p)` in nats. -/
public def binaryEntropy (p : ℝ) : ℝ :=
  entropyTerm p + entropyTerm (1 - p)

/-- Finite probability distribution predicate on a `Fintype`. -/
public def IsProbDist {α : Type*} [Fintype α] (P : α → ℝ) : Prop :=
  (∀ a, 0 ≤ P a) ∧ ∑ a : α, P a = 1

/-! ### 3. Connected-Component Fair-Sign Graph and Walsh Decomposition (Section 4.2) -/

/-- Completely multiplicative sign function on positive integers `ℓ : ℕ → {-1, +1}` with `ℓ(1) = 1`
(multiplicativity restricted to `a, b ≥ 1`, leaving `ℓ(0)` a dummy sign in `{-1, +1}`). -/
public def IsSignCompMult (ℓ : ℕ → ℤ) : Prop :=
  ℓ 1 = 1 ∧ (∀ n, ℓ n = 1 ∨ ℓ n = -1) ∧ ∀ a b, 1 ≤ a → 1 ≤ b → ℓ (a * b) = ℓ a * ℓ b

/-- Rational extension `λ(a/b) = λ(a) λ(b)` (Section 4.2). -/
public def ratSignExt (ℓ : ℕ → ℤ) (a b : ℕ) : ℤ :=
  ℓ a * ℓ b

/-- Canonical rooted partition of `Fin k`: idempotent map choosing the least index in each block. -/
public def IsRootedPartition {k : ℕ} (root : Fin k → Fin k) : Prop :=
  (∀ i, root (root i) = root i) ∧ (∀ i, root i ≤ i)

/-- Set of component roots `{r : Fin k | root r = r}`. -/
public def partRoots {k : ℕ} (root : Fin k → Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun r => root r = r)

/-- Component roots whose block intersects `J` in an odd number of vertices (`O_J(π)`). -/
public def oddRoots {k : ℕ} (root : Fin k → Fin k) (J : Finset (Fin k)) : Finset (Fin k) :=
  (partRoots root).filter (fun r => Odd (J.filter (fun i => root i = r)).card)

/-- Reachability in the height-`≤ M` graph `G_M(n)` on `Fin k` (Eq. 4.7). -/
public def heightReach {k : ℕ} (M : ℕ) (b : Fin k → ℕ) (i j : Fin k) : Prop :=
  Relation.ReflTransGen (fun u v => ratHeight (b u) (b v) ≤ M) i j

/-- Least-index connected-component root of vertex `i` in `G_M(n)`. -/
public def heightRoot {k : ℕ} (M : ℕ) (b : Fin k → ℕ) (i : Fin k) : Fin k :=
  haveI : DecidablePred (heightReach M b i) := Classical.decPred _
  (Finset.univ.filter (heightReach M b i)).min'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Relation.ReflTransGen.refl⟩⟩

/-- Component-relative sign product `∏_{j ∈ J} λ(b_j / b_{r(B)})` (Eq. 4.9). -/
public def compRatioProd {k : ℕ} (root : Fin k → Fin k) (ℓ : ℕ → ℤ) (b : Fin k → ℕ)
    (J : Finset (Fin k)) : ℤ :=
  ∏ j ∈ J, ratSignExt ℓ (b j) (b (root j))

/-- Fair-sign connected-component vector `Σ_j(σ) = σ_{root j} λ(b_j / b_{root j})` (Eq. 4.8). -/
public def compSignVec {k : ℕ} (root : Fin k → Fin k) (ℓ : ℕ → ℤ) (b : Fin k → ℕ)
    (σ : Fin k → Bool) (j : Fin k) : ℤ :=
  (if σ (root j) then 1 else -1) * ratSignExt ℓ (b j) (b (root j))

/-- Uniform fair-sign expectation `𝔼_σ[F(Σ(σ))]` over independent root signs `σ` (Eq. 4.8). -/
public def fairSignExpect {k : ℕ} (root : Fin k → Fin k) (F : (Fin k → ℤ) → ℂ)
    (ℓ : ℕ → ℤ) (b : Fin k → ℕ) : ℂ :=
  ((2 : ℂ) ^ k)⁻¹ * ∑ σ : Fin k → Bool, F (compSignVec root ℓ b σ)

/-- Walsh monomial `W_J(z) = ∏_{j ∈ J} z_j` on sign vectors. -/
public def walshMonomial {k : ℕ} (J : Finset (Fin k)) (z : Fin k → ℤ) : ℂ :=
  ∏ j ∈ J, (z j : ℂ)

/-! ### 4. Squarefree Masks and Nested Bracket-Linear Generalized Polynomials (Sections 4.3–4.4) -/

/-- Exact squarefree indicator `Q(m) = μ(m)² ∈ {0, 1}` (Eq. 4.20). -/
public def sqfreeMask (m : ℕ) : ℝ :=
  if Squarefree m then 1 else 0

/-- `R`-truncated squarefree indicator `Q_R(m) = ∏_{p ≤ R} (1 - 1_{p² ∣ m})` (Eq. 4.20). -/
public def truncSqfreeMask (R m : ℕ) : ℝ :=
  if ∀ p ∈ (Finset.Icc 1 R).filter Nat.Prime, ¬ (p ^ 2 ∣ m) then 1 else 0

/-- Depth-`r` iterated floor sequence `B_r(n)` (Eq. 4.23). -/
public def nestedBeatty : (r : ℕ) → (Fin r → ℝ) → (Fin r → ℝ) → ℕ → ℤ
  | 0, _, _, n => (n : ℤ)
  | r + 1, a, β, n =>
      ⌊a (Fin.last r) *
          (nestedBeatty r (fun i => a i.castSucc) (fun i => β i.castSucc) n : ℝ) +
        β (Fin.last r)⌋

/-- Effective slope `A_r = ∏_{i=1}^r a_i` of a depth-`r` nested floor sequence (Eq. 4.23). -/
public def nestedEffSlope : (r : ℕ) → (Fin r → ℝ) → ℝ
  | 0, _ => 1
  | r + 1, a => a (Fin.last r) * nestedEffSlope r (fun i => a i.castSucc)

/-- Perturbation error `E_r(n) = B_r(n) - ⌊A_r n⌋` of a depth-`r` nested floor (Eq. 4.24). -/
public def nestedError (r : ℕ) (a β : Fin r → ℝ) (n : ℕ) : ℤ :=
  nestedBeatty r a β n - ⌊nestedEffSlope r a * (n : ℝ)⌋

/-! ### 5. Multiplicative Functions, Periodic Approximants, and Pretentious Distance (Sections 5–6) -/

/-- Complex multiplicative function predicate (`f(1) = 1`, `f(ab) = f(a)f(b)` for coprime `a, b`). -/
public def IsMultFn (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ ∀ a b, Nat.Coprime a b → f (a * b) = f a * f b

/-- Completely multiplicative function on positive integers (`f(1) = 1`, `f(ab) = f(a)f(b)` for `a, b ≥ 1`). -/
public def IsCompMultFn (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ ∀ a b, 1 ≤ a → 1 ≤ b → f (a * b) = f a * f b

/-- Squared pretentious distance `D(f, g; X)² = ∑_{p ≤ X} (1 - Re(f(p) ḡ(p))) / p` (Eq. 1.3). -/
public def pretentiousDistSq (f g : ℕ → ℂ) (X : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (1 - (f p * star (g p)).re) / (p : ℝ)

/-- Small-prime valuation-capped factor `P_{R,J}(m)` (Eq. 5.5). -/
public def smallPrimeTrunc (f : ℕ → ℂ) (R J m : ℕ) : ℂ :=
  ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime,
    if Nat.factorization m p < J then f (p ^ Nat.factorization m p) else 0

/-- Large-prime unit-phase approximation `u_R(m)` (Eq. 5.5). -/
public def roughPhase (f : ℕ → ℂ) (R m : ℕ) : ℂ :=
  ∏ p ∈ m.primeFactors.filter (fun p => R < p),
    (if f p = 0 then (1 : ℂ) else f p / ((‖f p‖ : ℝ) : ℂ)) ^ (Nat.factorization m p)

/-- Real-character periodic approximation `U_{f,R,J}(m) = P_{R,J}(m) χ(R_R(m))` (Eq. 5.14). -/
public def periodicApprox (f χ : ℕ → ℂ) (R J m : ℕ) : ℂ :=
  smallPrimeTrunc f R J m * χ (roughPart R m)

/-- Exact finite-period mean of `U_{f,R,J}` over `1 ≤ r ≤ q ∏_{p ≤ R} p^J`. -/
public def periodicApproxMean (f χ : ℕ → ℝ) (q R J : ℕ) : ℝ :=
  let Q := q * ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, p ^ J
  ((Q : ℝ)⁻¹) * ∑ r ∈ Finset.Icc 1 Q,
    (periodicApprox (fun m => (f m : ℂ)) (fun m => (χ m : ℂ)) R J r).re

/-- Finite set of primes dividing `∏_{j ∈ G} A_j` for a resonance group `G` (Eq. 5.17). -/
public def groupBadPrimes {ι : Type*} [Fintype ι] (A : ι → ℕ) : Finset ℕ :=
  (∏ j : ι, A j).primeFactors

/-- Merged multiplicative function `F_G(m)` outside `P_G` (Eq. 5.17). -/
public def mergedMult {ι : Type*} [Fintype ι] (A : ι → ℕ) (f : ι → ℕ → ℂ) (m : ℕ) : ℂ :=
  if m = 0 then 0 else
    ∏ p ∈ m.primeFactors \ groupBadPrimes A, ∏ j : ι, f j (p ^ Nat.factorization m p)

/-- Merged finite-prime factor `V_G(m)` on `P_G` (Eq. 5.17). -/
public def mergedSmall {ι : Type*} [Fintype ι] (A : ι → ℕ) (f : ι → ℕ → ℂ) (m : ℕ) : ℂ :=
  ∏ p ∈ groupBadPrimes A, ∏ j : ι, f j (p ^ (Nat.factorization (A j) p + Nat.factorization m p))

/-- Valuation-capped periodic factor `V_{G,J}(m)` on `P_G` (Section 5.4). -/
public def mergedSmallTrunc {ι : Type*} [Fintype ι] (A : ι → ℕ) (f : ι → ℕ → ℂ)
    (J m : ℕ) : ℂ :=
  if ∀ p ∈ groupBadPrimes A, Nat.factorization m p < J then mergedSmall A f m else 0

/-- Local `p`-adic Haar expectation `ν_p = (1 - 1/p) / (1 - g(p)/p)` (Eq. 6.8). -/
public def localPadicFactor (g : ℂ) (p : ℕ) : ℂ :=
  (1 - (p : ℂ)⁻¹) / (1 - g / (p : ℂ))

/-- Fixed-prime centering model `B_W(n)` (Eq. 6.10). -/
public def centeringModel (mX : ℂ) (H g : ℕ → ℂ) (W z n : ℕ) : ℂ :=
  mX * (∏ p ∈ (Finset.Ioc W z).filter Nat.Prime, localPadicFactor (g p) p) *
    H n * g (smoothPart W n)

/-- Normalized centering residual `R_W(n) = (F(n) - B_W(n)) / 2` (Eq. 6.10). -/
public def centeringResidual (F : ℕ → ℂ) (mX : ℂ) (H g : ℕ → ℂ) (W z n : ℕ) : ℂ :=
  (F n - centeringModel mX H g W z n) / 2

/-! ### 6. Section 7 Finite Differences and Theorem 1.4(1) Sharpness Witness -/

/-- `r`-fold forward difference `Δ_l F(m)` along step tuple `l : Fin r → ℤ` (Eq. 7.16). -/
public def iteratedDiff {G : Type*} [AddCommGroup G] :
    (r : ℕ) → (Fin r → ℤ) → (ℤ → G) → ℤ → G
  | 0, _, F, m => F m
  | r + 1, l, F, m =>
      iteratedDiff r (fun i => l i.castSucc) (fun n => F (n + l (Fin.last r)) - F n) m

/-- Subset-indexed forward difference `Δ_{S, l} F(m) = ∑_{T ⊆ S} (-1)^{|S|-|T|} F(m + ∑_{i ∈ T} l_i)`. -/
public def finsetDiff {r : ℕ} (S : Finset (Fin r)) (l : Fin r → ℤ) (F : ℤ → ℝ) (m : ℤ) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * F (m + ∑ i ∈ T, l i)

/-- Basis functions `φ_0(u) = log u`, `φ_a(u) = ((-1)^{a+1} / a) u^{-a}` (`a ≥ 1`) (Eq. 7.10). -/
public def archBasis (a : ℕ) (u : ℝ) : ℝ :=
  if a = 0 then Real.log u else ((-1 : ℝ) ^ (a + 1) / (a : ℝ)) * u ^ (-(a : ℤ))

/-- Theorem 1.4(1) opposite-twist sharpness witness `f_j(n)` at order `k ≥ 2`. -/
public def sharpnessWitnessFn {k : ℕ} (c X : ℝ) (j : Fin k) (n : ℕ) : ℂ :=
  if j.val = 0 then
    if n = 0 then 0 else Complex.exp (Complex.I * ((c * X * Real.log (n : ℝ)) : ℂ))
  else if j.val = 1 then
    if n = 0 then 0 else Complex.exp (-Complex.I * ((c * X * Real.log (n : ℝ)) : ℂ))
  else 1

/-! ### 7. Quantitative Reduction Interfaces for Targets 5 and 10 -/

/-- Masked fixed-height Lemma 4.2 odd-block sampling input for Target 5 (Theorems 1.2 & 1.3).
Packages the paper's intermediate masked fixed-`M` odd-block cancellation estimate `≤ C_samp / M`
(uniform across fixed squarefree cutoffs `R` and masks `mask`, on dyadic intervals `I_X ⊆ [X, 2X]`);
Target 5 derives the `D_X`-adaptive moving-slope Liouville and Möbius/squarefree-mask laws and the
pairwise-irrational zero-edge / `2^{-k}` sign-uniformity specialization. -/
public structure MovingSlopeSamplingInput where
  /-- Number of Beatty sites `k ≥ 1`. -/
  k : ℕ
  hk : 1 ≤ k
  /-- Uniform slope/offset/perturbation bounds `0 < c ≤ C`. -/
  c : ℝ
  C : ℝ
  hc : 0 < c
  hcC : c ≤ C
  /-- Moving slopes `α_j(X) ∈ [c, C]`. -/
  α : ℕ → Fin k → ℝ
  hα : ∀ X j, c ≤ α X j ∧ α X j ≤ C
  /-- Moving offsets `|β_j(X)| ≤ C`. -/
  β : ℕ → Fin k → ℝ
  hβ : ∀ X j, |β X j| ≤ C
  /-- Bounded integer perturbations `|e_j(X, n)| ≤ C`. -/
  e : ℕ → Fin k → ℕ → ℤ
  he : ∀ X j n, |(e X j n : ℝ)| ≤ C
  /-- Dyadic subinterval endpoints `I_X = [I_lo X, I_hi X] ⊆ [X, 2X]`. -/
  I_lo : ℕ → ℕ
  I_hi : ℕ → ℕ
  hI : ∀ X, X ≤ I_lo X ∧ I_hi X ≤ 2 * X
  /-- Bounded deterministic test weight `|w_X(n)| ≤ 1`. -/
  w : ℕ → ℕ → ℂ
  hw : ∀ X n, ‖w X n‖ ≤ 1
  /-- Completely multiplicative sign function `ℓ : ℕ → {-1, +1}` (e.g. Liouville `λ`). -/
  ℓ : ℕ → ℤ
  hℓ : IsSignCompMult ℓ
  /-- Divergent sublinear height cutoff `D_X → ∞`, `D_X = o(X)`. -/
  D : ℕ → ℕ
  hD_top : Filter.Tendsto D Filter.atTop Filter.atTop
  hD_little : Filter.Tendsto (fun X : ℕ => (D X : ℝ) / (X : ℝ)) Filter.atTop (nhds 0)
  /-- Fixed-height odd-block sampling constant `C_samp ≥ 0` independent of `M`. -/
  C_samp : ℝ
  hC_samp : 0 ≤ C_samp
  /-- Lemma 4.2 odd-block bound at fixed height cutoff `M ≥ 1` and fixed squarefree cutoff `R`. -/
  hsamp :
    ∀ (R : ℕ) (mask : Fin k → Bool) (M : ℕ), 1 ≤ M →
      ∀ (J : Finset (Fin k)) (root : Fin k → Fin k),
        IsRootedPartition root → (oddRoots root J).Nonempty →
        ∀ ε > 0, ∃ X₀ : ℕ, ∀ X ≥ X₀,
          ‖((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (I_lo X) (I_hi X),
            (if (∀ j, (truncSqfreeMask R (beattyPos (α X j) (β X j) (e X j) n) = 1) ↔
                  mask j = true)
              then w X n else 0) *
            (if heightRoot M (fun j => beattyPos (α X j) (β X j) (e X j) n) = root then
              (compRatioProd root ℓ (fun j => beattyPos (α X j) (β X j) (e X j) n) J : ℂ) *
                ∏ r ∈ oddRoots root J,
                  (ℓ (beattyPos (α X r) (β X r) (e X r) n) : ℂ)
            else 0)‖ ≤ C_samp / (M : ℝ) + ε

/-- Pretentious-branch periodic-equidistribution input for Target 10 (Theorem 1.1(1) pretentious case).
Packages Eq. (5.13) (`∑_p (1 - f_j(p) χ_j(p)) / p < ∞`) together with joint equidistribution
Eq. (5.20) of the finite-period approximants `U_{f_j, R, J}` to the product of their exact finite
period means `periodicApproxMean`; Target 10 derives the individual ordinary means `M(f_j)`,
ordinary product factorization `∏ M(f_j)`, and the identical logarithmic-average limit. -/
public structure FrantzikinakisCellInput where
  /-- Number of Beatty sites `k ≥ 1`. -/
  k : ℕ
  hk : 1 ≤ k
  /-- Fixed positive real slopes `α_j > 0` and real offsets `β_j`. -/
  α : Fin k → ℝ
  hα : ∀ j, 0 < α j
  β : Fin k → ℝ
  /-- Fixed real multiplicative functions `f_j : ℕ → [-1, 1]`. -/
  f : Fin k → ℕ → ℝ
  hf_bound : ∀ j n, |f j n| ≤ 1
  hf_mult : ∀ j, IsMultFn (fun n => (f j n : ℂ))
  /-- Associated real completely multiplicative periodic characters `χ_j` of conductors `q_j ≥ 1`. -/
  χ : Fin k → ℕ → ℝ
  q : Fin k → ℕ
  hq : ∀ j, 1 ≤ q j
  hχ_bound : ∀ j n, |χ j n| ≤ 1
  hχ_mult : ∀ j, IsCompMultFn (fun n => (χ j n : ℂ))
  hχ_per : ∀ j n, χ j (n + q j) = χ j n
  hχ_val : ∀ j p, Nat.Prime p → q j < p → χ j p = 1 ∨ χ j p = -1
  /-- Pretentious convergence `∑_p (1 - f_j(p) χ_j(p)) / p < ∞` (Eq. 5.13). -/
  hpret : ∀ j, Summable (fun p : Nat.Primes => (1 - f j p.val * χ j p.val) / (p.val : ℝ))
  /-- Joint equidistribution of finite-period approximants along `(b_1(n), ..., b_k(n))` (Eq. 5.20). -/
  hper_prod :
    ∀ R J, (∀ j, q j ≤ R) → 1 ≤ J →
      Filter.Tendsto
        (fun X : ℕ => ((X : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
          ∏ j : Fin k,
            (periodicApprox (fun m => (f j m : ℂ)) (fun m => (χ j m : ℂ)) R J
              (beattyPos (α j) (β j) (fun _ => 0) n)).re)
        Filter.atTop (nhds (∏ j : Fin k, periodicApproxMean (f j) (χ j) (q j) R J))

/-- Intermediate twist-distance and boxed/separated moment-polynomial input for Target 10 (Theorem 1.4).
Supplies the Lemma 6.4/6.1 randomized-phase distances, the closed-box uniform bound on `M_1(y)`
over `∏ [lo_j, hi_j]`, and the separated general-slope moments `M_a(y_0)` (`0 ≤ a < m₀`);
Target 10 derives the transferred pretentious distance, the `O(X)` individual height bound by box
differencing, the Vandermonde `O(X^{m₀-1})` height bound, and the unconditional `∃ c > 0` sharpness
witness for `(α, β)`. -/
public structure ElliottMomentInput where
  /-- Order `k ≥ 2` and general merged count `m₀ ≥ 1`. -/
  k : ℕ
  hk : 2 ≤ k
  m₀ : ℕ
  hm₀ : 1 ≤ m₀
  /-- Positive real slopes `α_j > 0`, real offsets `β_j`, progression step `D₀ ≥ 1`. -/
  α : Fin k → ℝ
  hα : ∀ j, 0 < α j
  β : Fin k → ℝ
  D₀ : ℕ
  hD₀ : 1 ≤ D₀
  /-- Cell affine constants `β̃_j` and nonempty closed coordinate box `lo_j < hi_j`. -/
  β_tilde : Fin k → ℝ
  lo : Fin k → ℝ
  hi : Fin k → ℝ
  hbox : ∀ j, lo j < hi j
  /-- Uniform constants from Lemmas 6.1, 6.4, and Theorem 1.4 Part 1. -/
  K₀ : ℝ
  K₁ : ℝ
  K_mom : ℝ
  hK₀ : 0 ≤ K₀
  hK₁ : 0 ≤ K₁
  hK_mom : 0 ≤ K_mom
  /-- Scale-indexed varying functions, randomized phases, characters, and frequencies. -/
  f_X : ℕ → Fin k → ℕ → ℂ
  hf_X : ∀ X j n, ‖f_X X j n‖ ≤ 1
  ω_X : ℕ → Fin k → ℕ → ℂ
  hω_X : ∀ X j n, ‖ω_X X j n‖ = 1
  χ_X : ℕ → Fin k → ℕ → ℂ
  q_X : ℕ → Fin k → ℕ
  hq_X : ∀ X j, 1 ≤ q_X X j ∧ (q_X X j : ℝ) ≤ K₀
  hχ_X_bound : ∀ X j n, ‖χ_X X j n‖ ≤ 1
  hχ_X_unit : ∀ X j p, Nat.Prime p → ¬ (p ∣ q_X X j) → ‖χ_X X j p‖ = 1
  t_X : ℕ → Fin k → ℝ
  /-- Lemma 6.4 randomization distance `D(f_j, ω_j; X)² ≤ K₁`. -/
  hdist_fω : ∀ X j, pretentiousDistSq (f_X X j) (ω_X X j) X ≤ K₁
  /-- Lemma 6.1 phase twist distance `D(ω_j, χ_j n^{it_j}; X)² ≤ K₀`. -/
  hdist_ωχ : ∀ X j,
    pretentiousDistSq (ω_X X j)
      (fun n => χ_X X j n * Complex.exp (Complex.I * ((t_X X j * Real.log (n : ℝ)) : ℂ))) X ≤ K₀
  /-- First moment polynomial bound `|M_1(y)| ≤ K_mom` on the closed box `∏ [lo_j, hi_j]`. -/
  hmom_1 : ∀ (X : ℕ), 1 ≤ X → ∀ y : Fin k → ℝ, (∀ j, lo j ≤ y j ∧ y j ≤ hi j) →
    |((X : ℝ)⁻¹) * ∑ j : Fin k, t_X X j * (β_tilde j - ((D₀ : ℝ) / α j) * y j)| ≤ K_mom
  /-- General-slope separated evaluation points `q_pts` and moment bounds `0 ≤ a < m₀` (Eq. 7.29). -/
  q_pts : Fin m₀ → ℝ
  hq_pts : Function.Injective q_pts
  t_gen : ℕ → Fin m₀ → ℝ
  hmom_gen : ∀ (X : ℕ), 1 ≤ X → ∀ a : Fin m₀,
    |∑ j : Fin m₀, t_gen X j * (q_pts j) ^ (a : ℕ)| ≤ K_mom * (X : ℝ) ^ (a : ℕ)

end

end

end BeattyChowlaElliott
