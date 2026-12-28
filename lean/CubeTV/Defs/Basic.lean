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

/-- Ambient Euclidean coordinate space `ℝ^n`. -/
abbrev Space (n : ℕ) := Fin n → ℝ

/-- Invertible linear maps `GL(n, ℝ)`. -/
abbrev Frame (n : ℕ) := Space n ≃ₗ[ℝ] Space n

/-- Real-valued functions on `ℝ^n`. The hypotheses on a probability density are imposed separately. -/
abbrev Density (n : ℕ) := Space n → ℝ

/-- Real `n × n` matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

/-- The unit cube `Q_n = [-1, 1]^n`. -/
def cube (n : ℕ) : Set (Space n) := Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ))

/-- Dilation `r • K`. -/
def dilate (r : ℝ) (K : Set (Space n)) : Set (Space n) := (fun x => r • x) '' K

/-- Real Lebesgue volume `|K|`. -/
def vol (K : Set (Space n)) : ℝ := volume.real K

/-- For measurable `K` of positive finite volume, `unif K` is its uniform probability density. -/
def unif (K : Set (Space n)) : Density n := K.indicator (fun _ => (vol K)⁻¹)

/-- Squared Euclidean norm `|x|^2 = ∑ i, x_i^2`. -/
def sqNorm (x : Space n) : ℝ := ∑ i : Fin n, (x i) ^ 2

/-- A convex body in `ℝ^n`: compact, convex, with nonempty interior. -/
structure ConvexBody (K : Set (Space n)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  interiorNonempty : (interior K).Nonempty

/-- An origin-symmetric convex body `K = -K` in `ℝ^n`. -/
structure SymmBody (K : Set (Space n)) : Prop extends ConvexBody K where
  symm : ∀ x ∈ K, -x ∈ K

/-- A centered parallelepiped: an invertible linear image of `Q_n`. -/
def parallelotope (K : Set (Space n)) : Prop :=
  ∃ A : Frame n, K = A '' cube n

/-- Log-concavity of a nonnegative density `f : ℝ^n → ℝ`. -/
def logConcave (f : Density n) : Prop :=
  ∀ x y : Space n, ∀ t : ℝ, 0 < t → t < 1 →
    f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)

/-- An even full-dimensional log-concave probability density on `ℝ^n`. -/
structure EvenLogConcave (f : Density n) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  even : ∀ x, f (-x) = f x
  measurable : Measurable f
  concave : logConcave f
  mass : (∫ x, f x) = 1

/-- Measure obtained by weighting Lebesgue measure by `ENNReal.ofReal ∘ f`. It is a probability measure for a measurable nonnegative `f` of integral one. -/
def law (f : Density n) : Measure (Space n) :=
  volume.withDensity fun x => ENNReal.ofReal (f x)

/-- Differential entropy `h(f) = -∫ f log f` (natural logarithm). -/
def entropy (f : Density n) : ℝ := -(∫ x, f x * Real.log (f x))

/-- Uncentered second-moment matrix. For even densities with finite second moments it equals the covariance. -/
def cov (f : Density n) : Mat n :=
  Matrix.of fun i j => ∫ x, x i * x j * f x

/-- Mean vector of a probability density with finite first moments. -/
def meanVec (f : Density n) : Space n := fun i => ∫ x, x i * f x

/-- Covariance matrix for a probability density with finite second moments. -/
def generalCov (f : Density n) : Mat n :=
  Matrix.of fun i j => ∫ x, (x i - meanVec f i) * (x j - meanVec f j) * f x

/-- Entropy excess `G(f) = 2 h(f) - n log 12 - log det Cov(f)`. -/
def gap (f : Density n) : ℝ :=
  2 * entropy f - (n : ℝ) * Real.log 12 - Real.log (generalCov f).det

/-- Isotropic constant `L_K = (det Cov U_K)^{1/(2n)} / |K|^{1/n}`. -/
def isotropicConstant (K : Set (Space n)) : ℝ :=
  ((generalCov (unif K)).det / vol K ^ 2) ^ (((2 * n : ℕ) : ℝ)⁻¹)

/-- Total variation distance between two densities: `(1/2) ∫ |f - g|`. -/
def tv (f g : Density n) : ℝ := (∫ x, |f x - g x|) / 2

/-- For probability measures, total variation distance is the supremum of absolute mass differences over measurable sets. -/
def tvMeas (μ ν : Measure (Space n)) : ℝ :=
  ⨆ (A : Set (Space n)) (_ : MeasurableSet A), |μ.real A - ν.real A|

/-- Total variation distance `d(f) = inf_P TV(f, U_P)` to uniform centered parallelepipeds. -/
def distCube (f : Density n) : ℝ :=
  ⨅ A : Frame n, tv f (unif (A '' cube n))

/-- A density is a.e. equal to the uniform law on a centered parallelepiped. -/
def uniformImage (f : Density n) : Prop :=
  ∃ A : Frame n, f =ᵐ[volume] unif (A '' cube n)

/-- Uniform probability measure on the unit cube `Q_n = [-1, 1]^n`. -/
def cubeProb (n : ℕ) : Measure (Space n) :=
  ((2 : ℝ≥0∞) ^ n)⁻¹ • volume.restrict (cube n)

/-- Volume fraction `p = |K| / 2^n` of a subset `K ⊆ Q_n`. -/
def volFrac (K : Set (Space n)) : ℝ := vol K / (2 : ℝ) ^ n

/-- Missing fraction `a = 1 - p` of `K ⊆ Q_n`. -/
def missingFrac (K : Set (Space n)) : ℝ := 1 - volFrac K

/-- Individual coordinate score `D_i(x) = 3 x_i^2 - 1`. -/
def coordScore (i : Fin n) (x : Space n) : ℝ := 3 * (x i) ^ 2 - 1

/-- Total score `D(x) = ∑_i (3 x_i^2 - 1) = 3 |x|^2 - n`. -/
def totalScore (x : Space n) : ℝ := ∑ i : Fin n, coordScore i x

/-- Coordinate missing trace `T_i = E[D_i 1_{X ∉ K}]` under uniform cube probability. -/
def missingTraceCoord (K : Set (Space n)) (i : Fin n) : ℝ :=
  ∫ x, Kᶜ.indicator (coordScore i) x ∂(cubeProb n)

/-- Total missing trace `T = ∑_i T_i = E[D 1_{X ∉ K}]` under uniform cube probability. -/
def missingTrace (K : Set (Space n)) : ℝ :=
  ∑ i : Fin n, missingTraceCoord K i

/-- Mean squared radius `E_{U_K} |X|^2` under uniform probability on `K`. -/
def meanSqRadius (K : Set (Space n)) : ℝ :=
  ∫ x, sqNorm x * unif K x

/-- Insert scalar `t` at coordinate `i` into a transverse vector `y : {j // j ≠ i} → ℝ`. -/
def insertCoord (i : Fin n) (t : ℝ) (y : {j : Fin n // j ≠ i} → ℝ) : Space n :=
  fun j => if h : j = i then t else y ⟨j, h⟩

/-- Transverse slice `{y | insertCoord i t y ∈ K}` at `x_i = t`. -/
def coordSlice (K : Set (Space n)) (i : Fin n) (t : ℝ) : Set ({j : Fin n // j ≠ i} → ℝ) :=
  {y | insertCoord i t y ∈ K}

/-- For measurable `K ⊆ cube n` and uniform `X` on the cube, this gives `Pr(X ∉ K | X_i = t)` for almost every `t ∈ [-1,1]`. -/
def condMissingProb (K : Set (Space n)) (i : Fin n) (t : ℝ) : ℝ :=
  1 - volume.real (coordSlice K i t) / (2 : ℝ) ^ (n - 1)

/-- Coordinate reflection negating coordinate `i`. -/
def coordReflect (i : Fin n) (x : Space n) : Space n :=
  Function.update x i (-x i)

/-- Coordinate reflection as an invertible linear map. -/
def coordReflectFrame (i : Fin n) : Frame n where
  toFun := coordReflect i
  invFun := coordReflect i
  map_add' x y := by
    ext j; by_cases h : j = i <;> simp [coordReflect, h]; ring
  map_smul' c x := by
    ext j; by_cases h : j = i <;> simp [coordReflect, h]
  left_inv x := by
    ext j; by_cases h : j = i <;> simp [coordReflect, h]
  right_inv x := by
    ext j; by_cases h : j = i <;> simp [coordReflect, h]

/-- Unconditionality: invariance under every coordinate reflection. -/
def Unconditional (K : Set (Space n)) : Prop :=
  ∀ (i : Fin n) (x : Space n), x ∈ K → coordReflect i x ∈ K

/-- Coordinate strip `Q_n ∩ {|x_i| ≤ p}`. -/
def coordStrip (i : Fin n) (p : ℝ) : Set (Space n) :=
  {x ∈ cube n | |x i| ≤ p}

/-- Block negation: negates all coordinates in `b : Finset (Fin n)`. -/
def blockNeg (b : Finset (Fin n)) (x : Space n) : Space n :=
  fun j => if j ∈ b then -x j else x j

/-- Block negation as an invertible linear map. -/
def blockNegFrame (b : Finset (Fin n)) : Frame n where
  toFun := blockNeg b
  invFun := blockNeg b
  map_add' x y := by
    ext j; by_cases h : j ∈ b <;> simp [blockNeg, h]; ring
  map_smul' c x := by
    ext j; by_cases h : j ∈ b <;> simp [blockNeg, h]
  left_inv x := by
    ext j; by_cases h : j ∈ b <;> simp [blockNeg, h]
  right_inv x := by
    ext j; by_cases h : j ∈ b <;> simp [blockNeg, h]

/-- Invariance of a set `K` under negating each block of a partition `B` separately. -/
def BlockInvariant (B : Finpartition (Finset.univ : Finset (Fin n))) (K : Set (Space n)) : Prop :=
  ∀ b ∈ B.parts, ∀ x ∈ K, blockNeg b x ∈ K

/-- Invariance of a density `f` under negating each block of a partition `B` separately. -/
def BlockInvariantDensity (B : Finpartition (Finset.univ : Finset (Fin n)))
    (f : Density n) : Prop :=
  ∀ b ∈ B.parts, ∀ x, f (blockNeg b x) = f x

/-- A frame `A : Frame n` is block-diagonal with respect to partition `B` iff it commutes
with every block negation `blockNeg b`. -/
def BlockDiagFrame (B : Finpartition (Finset.univ : Finset (Fin n))) (A : Frame n) : Prop :=
  ∀ b ∈ B.parts, ∀ x : Space n, A (blockNeg b x) = blockNeg b (A x)

/-- Block-restricted total variation distance `d_B(f)` over products of centered
parallelepipeds in the blocks of `B`. -/
def distBlock (B : Finpartition (Finset.univ : Finset (Fin n))) (f : Density n) : ℝ :=
  ⨅ A : {A : Frame n // BlockDiagFrame B A}, tv f (unif (A.val '' cube n))

/-- Signed permutation matrices (invertible linear maps permuting coordinates with signs `±1`). -/
def signedPermutation (S : Frame n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∃ ε : Space n, (∀ i, |ε i| = 1) ∧
    ∀ (x : Space n) (i : Fin n), S x i = ε i * x (σ i)

/-- Sum of Euclidean row lengths `s(A) = ∑_i |A_{i:}|_2`. -/
def rowNormSum (A : Mat n) : ℝ :=
  ∑ i : Fin n, Real.sqrt (∑ j : Fin n, (A i j) ^ 2)

/-- Product of centered intervals `{|x_i| ≤ r_i}` and 2D diamonds `{|x_i|/r_i + |x_j|/r_j ≤ 1}`
on disjoint coordinate sets covering all of `Fin n`. Either type of factor may be absent. -/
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

/-- Multiplicative Banach–Mazur distance to the cube (used for the published input
`Goel278D_Local`, Zenodo 25671062 Theorem 1.1). -/
def bmFeasible (K : Set (Space n)) (r : ℝ) : Prop :=
  1 ≤ r ∧ ∃ A : Frame n, dilate r⁻¹ (cube n) ⊆ A '' K ∧ A '' K ⊆ cube n

def bmDist (K : Set (Space n)) : ℝ := sInf {r | bmFeasible K r}

namespace Inputs

/-- Uniform probability measure on the open interval `(-1, 1) ⊂ ℝ`. -/
def unifInterval : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (Ioo (-1 : ℝ) 1)

/-- Goel (2026, Zenodo 25675795), Lemma 3.1 in dimension one (`d = 1`, no symmetry):
There exist absolute constants `C > 0` and `M < ∞` and a probability measure `μ` on `ℝ × ℝ`
whose marginals are both uniform on `(-1, 1)`, such that:
- `μ`-a.e. `(s, t)` has the extended chord `s + u * (t - s) ∈ (-1, 1)` for all `u ∈ [-1, 2]`;
- the midpoint `(s + t) / 2` has density at most `M` relative to `unifInterval`;
- for every concave `u : ℝ → ℝ` bounded below on `(-1, 1)` with `∫ u d(unifInterval) = 0`,
  the expected midpoint concavity excess satisfies
  `∫ (u ((s+t)/2) - (u s + u t)/2) dμ ≤ 2 * (-∫ (3 x^2 - 1) u(x) d(unifInterval))`;
- for every `k : ℕ` and square-integrable `f : ℝ → Space k`, the squared `L^2` distance to affine
  functions is controlled by `C * ∫ |f(s) + f(t) - 2 f((s+t)/2)|^2 dμ`. -/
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

/-- Upper quadratic form bound `∀ v, vᵀ M v ≤ R |v|^2`. For a covariance matrix and `R ≥ 0`, it bounds the operator norm. -/
def covOpLe {k : ℕ} (M : Mat k) (R : ℝ) : Prop :=
  ∀ v : Space k, (∑ i : Fin k, ∑ j : Fin k, v i * M i j * v j) ≤ R * sqNorm v

/-- Goel (2026, Zenodo 25675795), Lemma 4.1 (uses Song–Zhang v3, Theorem 6.1):
There exists an absolute constant `C > 0` such that for every `k ≥ 1`, open interval `(a₀, b₀)`
containing `[a, b]` with `a < b`, and convex family of convex bodies `K : ℝ → Set (Space k)`
satisfying `(1 - θ) K_s + θ K_t ⊆ K_{(1 - θ) s + θ t}` on `(a₀, b₀)`:
writing `ℓ(s) = log |K_s|`, `o = (a + b)/2`, `γ = ℓ(o) - (ℓ(a) + ℓ(b))/2`,
`g(s) = deriv (fun t => derivWithin (fun r => -ℓ r) (Ioi t) t) s` (the a.c. density of `-ℓ''`,
using the everywhere-defined monotone right derivative of convex `-ℓ`),
and assuming `covOpLe (generalCov (unif (K s))) R` for all `s ∈ [a, b]` with `0 ≤ R`,
there exists a probability coupling `π` of `law (unif (K a))` and `law (unif (K b))` such that:
1. Midpoint density bound: `π.map (fun p => (2 : ℝ)⁻¹ • (p.1 + p.2)) ≤ ofReal (exp γ) • law (unif (K o))`.
2. Centered quadratic transport cost bound:
   `∫ p, sqNorm ((p.1 - m_a) - (p.2 - m_b)) dπ ≤ C * R * (∫ s in Icc a b, Real.sqrt (max 0 (g s)))^2`. -/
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

/-- Combined Goel (Zenodo 25675795) projection input (Lemmas 3.1 and 4.1). -/
structure Goel278G : Prop where
  lemma_3_1 : Goel278G_Lemma3_1
  lemma_4_1 : Goel278G_Lemma4_1

/-- Goel (2026, Zenodo 25671062), Theorem 1.1 (`Local`):
There exists an absolute constant `c > 0` such that for every `n ≥ 2` and every
origin-symmetric convex body `K ⊆ ℝ^n` with multiplicative Banach–Mazur distance
`bmDist K ≤ 1 + 1 / (10^6 * n)`, we have `c * distCube (unif K) ≤ gap (unif K)`.
(Used only in Lemma 13.1 / Theorem 1.5; independent of Song–Zhang.) -/
def Goel278D_Local : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ), 2 ≤ n → ∀ (K : Set (Space n)), SymmBody K →
      bmDist K ≤ 1 + 1 / (1000000 * (n : ℝ)) →
      c * distCube (unif K) ≤ gap (unif K)

end Inputs

end CubeTV
