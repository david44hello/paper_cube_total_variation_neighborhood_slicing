-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Order.Partition.Finpartition

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace CubeTV

abbrev Space (n : ℕ) := Fin n → ℝ
abbrev Frame (n : ℕ) := Space n ≃ₗ[ℝ] Space n
abbrev Density (n : ℕ) := Space n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

def cube (n : ℕ) : Set (Space n) := Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ))
def dilate (r : ℝ) (K : Set (Space n)) : Set (Space n) := (fun x => r • x) '' K
def vol (K : Set (Space n)) : ℝ := volume.real K
def unif (K : Set (Space n)) : Density n := K.indicator (fun _ => (vol K)⁻¹)
def sqNorm (x : Space n) : ℝ := ∑ i : Fin n, (x i) ^ 2

structure ConvexBody (K : Set (Space n)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  interiorNonempty : (interior K).Nonempty

structure SymmBody (K : Set (Space n)) : Prop extends ConvexBody K where
  symm : ∀ x ∈ K, -x ∈ K

def parallelotope (K : Set (Space n)) : Prop :=
  ∃ A : Frame n, K = A '' cube n

def logConcave (f : Density n) : Prop :=
  ∀ x y : Space n, ∀ t : ℝ, 0 < t → t < 1 →
    f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)

structure EvenLogConcave (f : Density n) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  even : ∀ x, f (-x) = f x
  measurable : Measurable f
  concave : logConcave f
  mass : (∫ x, f x) = 1

def law (f : Density n) : Measure (Space n) :=
  volume.withDensity fun x => ENNReal.ofReal (f x)

def entropy (f : Density n) : ℝ := -(∫ x, f x * Real.log (f x))

def meanVec (f : Density n) : Space n := fun i => ∫ x, x i * f x

def generalCov (f : Density n) : Mat n :=
  Matrix.of fun i j => ∫ x, (x i - meanVec f i) * (x j - meanVec f j) * f x

def gap (f : Density n) : ℝ :=
  2 * entropy f - (n : ℝ) * Real.log 12 - Real.log (generalCov f).det

def isotropicConstant (K : Set (Space n)) : ℝ :=
  ((generalCov (unif K)).det / vol K ^ 2) ^ (((2 * n : ℕ) : ℝ)⁻¹)

def tv (f g : Density n) : ℝ := (∫ x, |f x - g x|) / 2

def tvMeas (μ ν : Measure (Space n)) : ℝ :=
  ⨆ (A : Set (Space n)) (_ : MeasurableSet A), |μ.real A - ν.real A|

def distCube (f : Density n) : ℝ :=
  ⨅ A : Frame n, tv f (unif (A '' cube n))

def uniformImage (f : Density n) : Prop :=
  ∃ A : Frame n, f =ᵐ[volume] unif (A '' cube n)

def cubeProb (n : ℕ) : Measure (Space n) :=
  ((2 : ℝ≥0∞) ^ n)⁻¹ • volume.restrict (cube n)

def volFrac (K : Set (Space n)) : ℝ := vol K / (2 : ℝ) ^ n
def missingFrac (K : Set (Space n)) : ℝ := 1 - volFrac K
def coordScore (i : Fin n) (x : Space n) : ℝ := 3 * (x i) ^ 2 - 1

def missingTraceCoord (K : Set (Space n)) (i : Fin n) : ℝ :=
  ∫ x, Kᶜ.indicator (coordScore i) x ∂(cubeProb n)

def missingTrace (K : Set (Space n)) : ℝ :=
  ∑ i : Fin n, missingTraceCoord K i

def meanSqRadius (K : Set (Space n)) : ℝ :=
  ∫ x, sqNorm x * unif K x

def insertCoord (i : Fin n) (t : ℝ) (y : {j : Fin n // j ≠ i} → ℝ) : Space n :=
  fun j => if h : j = i then t else y ⟨j, h⟩

def coordSlice (K : Set (Space n)) (i : Fin n) (t : ℝ) : Set ({j : Fin n // j ≠ i} → ℝ) :=
  {y | insertCoord i t y ∈ K}

def condMissingProb (K : Set (Space n)) (i : Fin n) (t : ℝ) : ℝ :=
  1 - volume.real (coordSlice K i t) / (2 : ℝ) ^ (n - 1)

def coordReflect (i : Fin n) (x : Space n) : Space n :=
  Function.update x i (-x i)

def Unconditional (K : Set (Space n)) : Prop :=
  ∀ (i : Fin n) (x : Space n), x ∈ K → coordReflect i x ∈ K

def coordStrip (i : Fin n) (p : ℝ) : Set (Space n) :=
  {x ∈ cube n | |x i| ≤ p}

def blockNeg (b : Finset (Fin n)) (x : Space n) : Space n :=
  fun j => if j ∈ b then -x j else x j

def BlockInvariant (B : Finpartition (Finset.univ : Finset (Fin n))) (K : Set (Space n)) : Prop :=
  ∀ b ∈ B.parts, ∀ x ∈ K, blockNeg b x ∈ K

def BlockInvariantDensity (B : Finpartition (Finset.univ : Finset (Fin n)))
    (f : Density n) : Prop :=
  ∀ b ∈ B.parts, ∀ x, f (blockNeg b x) = f x

def BlockDiagFrame (B : Finpartition (Finset.univ : Finset (Fin n))) (A : Frame n) : Prop :=
  ∀ b ∈ B.parts, ∀ x : Space n, A (blockNeg b x) = blockNeg b (A x)

def distBlock (B : Finpartition (Finset.univ : Finset (Fin n))) (f : Density n) : ℝ :=
  ⨅ A : {A : Frame n // BlockDiagFrame B A}, tv f (unif (A.val '' cube n))

def IsIntervalDiamondProduct (K : Set (Space n)) : Prop :=
  ∃ (S₁ : Finset (Fin n)) (S₂ : Finset (Fin n × Fin n)) (r : Fin n → ℝ),
    (∀ i, 0 < r i) ∧
    (∀ p ∈ S₂, p.1 < p.2) ∧
    (∀ p ∈ S₂, p.1 ∉ S₁ ∧ p.2 ∉ S₁) ∧
    (∀ p ∈ S₂, ∀ q ∈ S₂, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
    (∀ k : Fin n, k ∈ S₁ ∨ ∃ p ∈ S₂, k = p.1 ∨ k = p.2) ∧
    K = {x : Space n |
      (∀ i ∈ S₁, |x i| ≤ r i) ∧
      (∀ p ∈ S₂, |x p.1| / r p.1 + |x p.2| / r p.2 ≤ 1)}

def bmFeasible (K : Set (Space n)) (r : ℝ) : Prop :=
  1 ≤ r ∧ ∃ A : Frame n, dilate r⁻¹ (cube n) ⊆ A '' K ∧ A '' K ⊆ cube n

def bmDist (K : Set (Space n)) : ℝ := sInf {r | bmFeasible K r}

namespace Inputs

def unifInterval : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (Ioo (-1 : ℝ) 1)

def Goel278G_Lemma3_1 : Prop :=
  ∃ (C : ℝ) (M : ℝ≥0∞) (μ : Measure (ℝ × ℝ)),
    0 < C ∧
    M ≠ ⊤ ∧
    IsProbabilityMeasure μ ∧
    μ.map Prod.fst = unifInterval ∧
    μ.map Prod.snd = unifInterval ∧
    (∀ᵐ p ∂μ, ∀ u ∈ Icc (-1 : ℝ) 2, p.1 + u * (p.2 - p.1) ∈ Ioo (-1 : ℝ) 1) ∧
    μ.map (fun p : ℝ × ℝ => (p.1 + p.2) / 2) ≤ M • unifInterval ∧
    (∀ (u : ℝ → ℝ), ConcaveOn ℝ (Ioo (-1 : ℝ) 1) u →
      BddBelow (u '' Ioo (-1 : ℝ) 1) →
      (∫ x, u x ∂unifInterval) = 0 →
      (∫ p, (u ((p.1 + p.2) / 2) - (u p.1 + u p.2) / 2) ∂μ) ≤
        2 * (-(∫ x, (3 * x ^ 2 - 1) * u x ∂unifInterval))) ∧
    (∀ (k : ℕ) (f : ℝ → Space k),
      AEStronglyMeasurable f unifInterval →
      Integrable (fun x => sqNorm (f x)) unifInterval →
      ∃ b v : Space k,
        (∫ x, sqNorm (f x - b - x • v) ∂unifInterval) ≤
          C * (∫ p, sqNorm (f p.1 + f p.2 - (2 : ℝ) • f ((p.1 + p.2) / 2)) ∂μ))

def covOpLe {k : ℕ} (M : Mat k) (R : ℝ) : Prop :=
  ∀ v : Space k, (∑ i : Fin k, ∑ j : Fin k, v i * M i j * v j) ≤ R * sqNorm v

def Goel278G_Lemma4_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ), 1 ≤ k →
    ∀ (a₀ b₀ a b R : ℝ), a₀ < a → a < b → b < b₀ → 0 ≤ R →
    ∀ (K : ℝ → Set (Space k)),
      (∀ s ∈ Ioo a₀ b₀, ConvexBody (K s)) →
      (∀ s ∈ Ioo a₀ b₀, ∀ t ∈ Ioo a₀ b₀, ∀ θ ∈ Icc (0 : ℝ) 1,
        ∀ x ∈ K s, ∀ y ∈ K t, (1 - θ) • x + θ • y ∈ K ((1 - θ) * s + θ * t)) →
      (∀ s ∈ Icc a b, covOpLe (generalCov (unif (K s))) R) →
      let ℓ : ℝ → ℝ := fun s => Real.log (vol (K s))
      let o : ℝ := (a + b) / 2
      let γ : ℝ := ℓ o - (ℓ a + ℓ b) / 2
      let g : ℝ → ℝ := fun s => deriv (fun t => derivWithin (fun r => -ℓ r) (Ioi t) t) s
      ∃ π : Measure (Space k × Space k),
        IsProbabilityMeasure π ∧
        π.map Prod.fst = law (unif (K a)) ∧
        π.map Prod.snd = law (unif (K b)) ∧
        π.map (fun p : Space k × Space k => (2 : ℝ)⁻¹ • (p.1 + p.2)) ≤
          ENNReal.ofReal (Real.exp γ) • law (unif (K o)) ∧
        (∫ p, sqNorm ((p.1 - meanVec (unif (K a))) - (p.2 - meanVec (unif (K b)))) ∂π) ≤
          C * R * (∫ s in Icc a b, Real.sqrt (max 0 (g s))) ^ 2

structure Goel278G : Prop where
  lemma_3_1 : Goel278G_Lemma3_1
  lemma_4_1 : Goel278G_Lemma4_1

def Goel278D_Local : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ), 2 ≤ n → ∀ (K : Set (Space n)), SymmBody K →
      bmDist K ≤ 1 + 1 / (1000000 * (n : ℝ)) →
      c * distCube (unif K) ≤ gap (unif K)

end Inputs

namespace Paper

/-- **Theorem 1.1 (`th:law`, v1).**
Given Goel (2026, Zenodo 25675795) Lemmas 3.1 and 4.1 (`Inputs.Goel278G`),
there exist absolute constants `c, δ > 0` such that for every `n ≥ 1` and every even
log-concave probability density `f` on `ℝ^n` with `distCube f ≤ δ`,
`c * distCube f ≤ gap f`, and `gap f = 0 ↔ uniformImage f`. -/
theorem theorem_1_1 (hG : Inputs.Goel278G) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (f : Density n), EvenLogConcave f → distCube f ≤ δ →
        c * distCube f ≤ gap f ∧ (gap f = 0 ↔ uniformImage f) := by
  sorry

/-- **Theorem 1.2 (`th:body`, v1).**
Given Goel (2026, Zenodo 25675795) Lemmas 3.1 and 4.1 (`Inputs.Goel278G`),
there exist absolute constants `c, δ > 0` such that for every `n ≥ 1` and every
origin-symmetric convex body `K ⊆ ℝ^n` with `distCube (unif K) ≤ δ`:
- `-2 * n * log (√12 * L_K) = gap (unif K)`,
- `c * distCube (unif K) ≤ gap (unif K)`,
- `L_K ≤ 1 / √12`, and `L_K = 1 / √12 ↔ parallelotope K`. -/
theorem theorem_1_2 (hG : Inputs.Goel278G) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), SymmBody K → distCube (unif K) ≤ δ →
        -2 * (n : ℝ) * Real.log (Real.sqrt 12 * isotropicConstant K) = gap (unif K) ∧
        c * distCube (unif K) ≤ gap (unif K) ∧
        isotropicConstant K ≤ 1 / Real.sqrt 12 ∧
        (isotropicConstant K = 1 / Real.sqrt 12 ↔ parallelotope K) := by
  sorry

/-- **Theorem 1.3 (`th:full`, v1).**
Given Goel (2026, Zenodo 25675795) Lemmas 3.1 and 4.1 (`Inputs.Goel278G`):
1. There is an absolute `C > 0` such that for every `n ≥ 1` and every convex subset
   `K ⊆ Q_n` (with no symmetry assumption), `T ≥ 2 a - C a^(9/8)`.
2. There are absolute `τ_*, c_* > 0` such that for every `n ≥ 1` and every convex subset
   `K ⊆ Q_n`, if `condMissingProb K i t ≤ τ_*` for every `i` and a.e. `t ∈ [-1, 1]`,
   then `T ≥ (2 + c_*) a`. -/
theorem theorem_1_3 (hG : Inputs.Goel278G) :
    (∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
        2 * missingFrac K - C * (missingFrac K) ^ ((9 : ℝ) / 8) ≤ missingTrace K) ∧
    (∃ τ c : ℝ, 0 < τ ∧ 0 < c ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
        (∀ i : Fin n, ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
          condMissingProb K i t ≤ τ) →
        (2 + c) * missingFrac K ≤ missingTrace K) := by
  sorry

/-- **Theorem 1.4 (`th:strip`, v1).** (Zero external inputs; pure standard axioms.)
For every `n ≥ 1` and every unconditional convex body `K ⊆ Q_n` with `p = volFrac K`:
- `3 * meanSqRadius K ≤ n - 1 + p^2`,
- equivalently `p * (1 - p^2) ≤ missingTrace K`,
- equality holds iff `K = coordStrip i p` for some `i : Fin n`. -/
theorem theorem_1_4 :
    ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), ConvexBody K → K ⊆ cube n → Unconditional K →
      3 * meanSqRadius K ≤ (n : ℝ) - 1 + (volFrac K) ^ 2 ∧
      volFrac K * (1 - (volFrac K) ^ 2) ≤ missingTrace K ∧
      (3 * meanSqRadius K = (n : ℝ) - 1 + (volFrac K) ^ 2 ↔
        ∃ i : Fin n, K = coordStrip i (volFrac K)) ∧
      (missingTrace K = volFrac K * (1 - (volFrac K) ^ 2) ↔
        ∃ i : Fin n, K = coordStrip i (volFrac K)) := by
  sorry

/-- **Theorem 1.5 (`th:trace`, v1).**
Given Goel (2026, Zenodo 25671062) Theorem 1.1 (`Inputs.Goel278D_Local`; does not use
Song–Zhang):
1. For every `r ≥ 1`, there exists `c_r > 0` depending only on `r` such that for every
   `n ≥ 1`, every partition `B` of `Fin n` into nonempty blocks of size `≤ r`, and every
   convex body `K ⊆ Q_n` invariant under negating each block separately,
   `c_r * (volFrac K)^2 * (1 - volFrac K) ≤ missingTrace K`.
2. For every `r ≥ 2`, the exponent `2` of `p` is optimal: there exists an absolute `C > 0`
   such that for every `ε > 0` there is an admissible block-invariant convex body `K ⊆ Q_n`
   with `0 < volFrac K < ε` and `missingTrace K ≤ C * (volFrac K)^2`. -/
theorem theorem_1_5 (hL : Inputs.Goel278D_Local) :
    (∀ (r : ℕ), 1 ≤ r → ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (B : Finpartition (Finset.univ : Finset (Fin n))),
        (∀ b ∈ B.parts, b.card ≤ r) →
      ∀ (K : Set (Space n)), ConvexBody K → K ⊆ cube n → BlockInvariant B K →
        c * (volFrac K) ^ 2 * (1 - volFrac K) ≤ missingTrace K) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ), 2 ≤ r → ∀ (ε : ℝ), 0 < ε →
        ∃ (n : ℕ) (_ : 1 ≤ n) (B : Finpartition (Finset.univ : Finset (Fin n)))
          (K : Set (Space n)),
          (∀ b ∈ B.parts, b.card ≤ r) ∧ ConvexBody K ∧ K ⊆ cube n ∧ BlockInvariant B K ∧
          0 < volFrac K ∧ volFrac K < ε ∧ missingTrace K ≤ C * (volFrac K) ^ 2) := by
  sorry

/-- **Theorem 9.1 (`th:fit`, v1).** (Zero external inputs; pure standard axioms.)
1. There exist absolute `δ₀, C > 0` such that for every `m ≥ 1`, every probability measure `μ`
   on `ℝ^m` invariant under a finite subgroup `Γ` of `GL(m, ℝ)`, every `δ ∈ [0, δ₀]`, and
   every centered parallelepiped `P` with `tvMeas μ (law (unif P)) ≤ δ`, there exists a
   `Γ`-invariant centered parallelepiped `P'` with `tvMeas μ (law (unif P')) ≤ C * δ`.
2. For the group of coordinate sign changes, the invariant centered parallelepipeds are
   exactly the products of centered intervals of positive length and 2D diamonds with positive radii on disjoint sets covering all
   coordinates. -/
theorem theorem_9_1 :
    (∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧
      ∀ (m : ℕ), 1 ≤ m →
      ∀ (μ : Measure (Space m)) [IsProbabilityMeasure μ],
      ∀ (Γ : Subgroup (Frame m)) [Finite Γ],
        (∀ g ∈ Γ, μ.map g = μ) →
      ∀ (δ : ℝ), 0 ≤ δ → δ ≤ δ₀ →
      ∀ (P : Set (Space m)), parallelotope P → tvMeas μ (law (unif P)) ≤ δ →
        ∃ P' : Set (Space m), parallelotope P' ∧
          (∀ g ∈ Γ, g '' P' = P') ∧
          tvMeas μ (law (unif P')) ≤ C * δ) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ (P : Set (Space m)),
      (parallelotope P ∧ Unconditional P ↔ IsIntervalDiamondProduct P)) := by
  sorry

/-- **Corollary 10.2 (v1, §10).**
Given Goel (2026, Zenodo 25675795) Lemmas 3.1 and 4.1 (`Inputs.Goel278G`),
there exist absolute `c, δ > 0` such that for every `n ≥ 1`, every partition `B` of `Fin n`
into nonempty blocks, and every even log-concave probability density `f` whose law is invariant under separate block
negations with `distBlock B f ≤ δ`, we have `c * distBlock B f ≤ gap f`. -/
theorem corollary_10_2 (hG : Inputs.Goel278G) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (B : Finpartition (Finset.univ : Finset (Fin n))),
      ∀ (f : Density n), EvenLogConcave f →
        (∀ b ∈ B.parts, (law f).map (blockNeg b) = law f) → distBlock B f ≤ δ →
        c * distBlock B f ≤ gap f := by
  sorry

/-- **Theorem 11.1 (`th:second`, v1).**
Given Goel (2026, Zenodo 25675795) Lemmas 3.1 and 4.1 (`Inputs.Goel278G`):
1. There exist absolute `c, C > 0` such that for every `n ≥ 1` and every origin-symmetric
   convex body `K ⊆ Q_n`,
   `2 a - 4 a^2 + c * distCube (unif K) - C * a^3 ≤ missingTrace K`.
2. For every `n ≥ 2` and `0 < a < 1/4`, there exists an origin-symmetric convex body
   `K ⊆ Q_n` with `missingFrac K = a` and `missingTrace K = 2 a - 4 a^2`.
3. Uniformly for `n ≥ 2` and `0 < a < 1/4`, the infimum of the missing trace over
   symmetric convex subsets of the cube at that missing fraction lies between
   `2 a - 4 a^2 - C a^3` and `2 a - 4 a^2` for an absolute `C > 0`. -/
theorem theorem_11_1 (hG : Inputs.Goel278G) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), SymmBody K → K ⊆ cube n →
        2 * missingFrac K - 4 * (missingFrac K) ^ 2 +
          c * distCube (unif K) - C * (missingFrac K) ^ 3 ≤ missingTrace K) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ (a : ℝ), 0 < a → a < 1 / 4 →
      ∃ K : Set (Space n), SymmBody K ∧ K ⊆ cube n ∧
        missingFrac K = a ∧ missingTrace K = 2 * a - 4 * a ^ 2) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (a : ℝ), 0 < a → a < 1 / 4 →
      let T := {t : ℝ | ∃ K : Set (Space n), Convex ℝ K ∧ (∀ x ∈ K, -x ∈ K) ∧
        K ⊆ cube n ∧ missingFrac K = a ∧ missingTrace K = t}
      2 * a - 4 * a ^ 2 - C * a ^ 3 ≤ sInf T ∧ sInf T ≤ 2 * a - 4 * a ^ 2) := by
  sorry

end Paper
end CubeTV
