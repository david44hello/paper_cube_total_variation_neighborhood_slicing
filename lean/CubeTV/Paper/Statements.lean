-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Defs.Basic
public import CubeTV.Inputs.Published
public import CubeTV.Proofs.StripND
public import CubeTV.Proofs.BlockCondition
public import CubeTV.Proofs.BlockSharpness
public import CubeTV.Proofs.RandomRestrict
public import CubeTV.Proofs.RowFitBody
public import CubeTV.Proofs.GroupFit
public import CubeTV.Proofs.CubeLift
public import CubeTV.Proofs.SecondTerm
public import CubeTV.Proofs.SecondExample

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeTV.Paper

/-!
# Main Theorem Statements

Theorem numbers match the live public version `v1`
(*Symmetric Convex Bodies within a Small Dimension-Free Total Variation Distance
of the Cube Satisfy the Sharp Slicing Conjecture*, Zenodo 25678434):

- `theorem_1_1` (`th:law`): Dimension-free TV neighborhood entropy inequality for even
  log-concave densities, with equality characterization.
- `theorem_1_2` (`th:body`): Dimension-free TV neighborhood sharp slicing / isotropic
  constant inequality for origin-symmetric convex bodies, with equality characterization.
- `theorem_1_3` (`th:full`): Nonsymmetric near-full-volume missing-trace lower bound
  `T ≥ 2a - C a^(9/8)` and strict surplus `T ≥ (2 + c_*) a` under small 1D conditional loss.
- `theorem_1_4` (`th:strip`): Sharp coordinate-strip maximizer of mean squared radius among
  unconditional convex bodies in `Q_n`, with exact equality characterization.
- `theorem_1_5` (`th:trace`): Block-reflection trace lower bound `T ≥ c_r p^2 (1 - p)`
  for blocks of size `≤ r`, and optimality of exponent `2` for `r ≥ 2`.
- `theorem_9_1` (`th:fit`): Finite-group-invariant parallelepiped fit and classification of
  coordinate-sign-invariant centered parallelepipeds.
- `corollary_10_2`: Block-sign-invariant version of Theorem 1.1.
- `theorem_11_1` (`th:second`): Sharp second-order trace bound `T ≥ 2a - 4a^2 + c d(K) - C a^3`
  and explicit attaining bodies with `T = 2a - 4a^2` for all `n ≥ 2`, `0 < a < 1/4`.
-/

/-- **Theorem 1.1 (`th:law`, v1).**
Given Goel (2026, Zenodo 25675795) Lemmas 3.1 and 4.1 (`Inputs.Goel278G`),
there exist absolute constants `c, δ > 0` such that for every `n ≥ 1` and every even
log-concave probability density `f` on `ℝ^n` with `distCube f ≤ δ`,
`c * distCube f ≤ gap f`, and `gap f = 0 ↔ uniformImage f`. -/
theorem theorem_1_1 (hG : Inputs.Goel278G) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (f : Density n), EvenLogConcave f → distCube f ≤ δ →
        c * distCube f ≤ gap f ∧ (gap f = 0 ↔ uniformImage f) :=
  Proofs.CubeLift.theorem_1_1_proof hG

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
        (isotropicConstant K = 1 / Real.sqrt 12 ↔ parallelotope K) :=
  Proofs.RowFitBody.theorem_1_2_proof hG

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
        (2 + c) * missingFrac K ≤ missingTrace K) :=
  Proofs.RandomRestrict.theorem_1_3_proof hG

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
        ∃ i : Fin n, K = coordStrip i (volFrac K)) :=
  Proofs.StripND.theorem_1_4_proof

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
          0 < volFrac K ∧ volFrac K < ε ∧ missingTrace K ≤ C * (volFrac K) ^ 2) :=
  ⟨Proofs.BlockCondition.theorem_1_5_lower hL, Proofs.BlockSharpness.theorem_1_5_sharpness⟩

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
  refine ⟨Proofs.GroupFit.theorem_9_1_proof.1, fun m hm P => ?_⟩
  constructor
  · rintro ⟨hP, hu⟩
    exact (Proofs.GroupFit.theorem_9_1_proof.2 m hm P hP).mp hu
  · intro hp
    have hP := Proofs.GroupFit.isIntervalDiamondProduct_parallelotope hp
    exact ⟨hP, (Proofs.GroupFit.theorem_9_1_proof.2 m hm P hP).mpr hp⟩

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
        c * distBlock B f ≤ gap f :=
  Proofs.CubeLift.corollary_10_2_proof hG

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
  have hlower := Proofs.SecondTerm.theorem_11_1_lower hG
  have hexample := Proofs.SecondExample.theorem_11_1_example
  refine ⟨hlower, hexample, ?_⟩
  obtain ⟨c, C, hc, hC, hbound⟩ := hlower
  refine ⟨C, hC, ?_⟩
  intro n hn a ha ha'
  let T := {t : ℝ | ∃ K : Set (Space n), Convex ℝ K ∧ (∀ x ∈ K, -x ∈ K) ∧
    K ⊆ cube n ∧ missingFrac K = a ∧ missingTrace K = t}
  obtain ⟨K₀, h₀, hsub₀, ha₀, heq₀⟩ := hexample n hn a ha ha'
  have hmem : 2 * a - 4 * a ^ 2 ∈ T := ⟨K₀, h₀.convex, h₀.symm, hsub₀, ha₀, heq₀⟩
  have hlow : 2 * a - 4 * a ^ 2 - C * a ^ 3 ∈ lowerBounds T := by
    rintro _ ⟨K, hconv, hsym, hsub, heqa, rfl⟩
    obtain ⟨hcl, hcv, hinc, _, hfrac, htrace, _⟩ :=
      Proofs.CentroidMove.closure_invariants hconv hsub
    have hpos : 0 < volume (closure K) := by
      by_contra! hzero
      have hv : volFrac (closure K) = 0 := by
        unfold volFrac vol Measure.real
        rw [le_antisymm hzero zero_le]
        simp
      unfold missingFrac at hfrac heqa
      linarith
    have hsymcl : ∀ x ∈ closure K, -x ∈ closure K :=
      by
        have hpre : K ⊆ (fun z : Space n => -z) ⁻¹' closure K :=
          fun y hy => show -y ∈ closure K from subset_closure (hsym y hy)
        exact fun x hx => closure_minimal hpre (hcl.preimage continuous_neg) hx
    have hbody : SymmBody (closure K) :=
      ⟨⟨(Witnesses.cube_symmBody n).compact.of_isClosed_subset hcl hinc, hcv,
        Proofs.CentroidMove.convex_interior_nonempty_of_volume_pos hcv hpos⟩, hsymcl⟩
    have hd : 0 ≤ distCube (unif (closure K)) :=
      Real.iInf_nonneg fun A => div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)
    have h := hbound n (by omega) (closure K) hbody hinc
    rw [← hfrac, heqa, ← htrace] at h
    linarith only [h, mul_nonneg hc.le hd]
  exact ⟨le_csInf ⟨_, hmem⟩ hlow, csInf_le ⟨_, hlow⟩ hmem⟩

end CubeTV.Paper
