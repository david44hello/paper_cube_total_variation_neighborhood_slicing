-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.LinearInvariance
public import CubeTV.Inputs.Published
public import CubeTV.Brunn.PDEFoundation.FunctionalInequalities.BrunnMinkowski.Core

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise Matrix
namespace CubeTV.Proofs.BlockFinite

/-! ## Section 1: Euclidean Geometry, Orthogonal Frames, Spectral Square Root, and `k = 1` -/

/-- Euclidean inner product on `Space k = Fin k → ℝ`. -/
private def dot {k : ℕ} (x y : Space k) : ℝ := ∑ i : Fin k, x i * y i

/-- Euclidean norm on `Space k`. -/
private def eucNorm {k : ℕ} (x : Space k) : ℝ := Real.sqrt (sqNorm x)

private lemma sqNorm_nonneg {k : ℕ} (x : Space k) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private lemma dot_self {k : ℕ} (x : Space k) : dot x x = sqNorm x := by
  simp [dot, sqNorm, sq]

private lemma dot_comm {k : ℕ} (x y : Space k) : dot x y = dot y x := by
  simp only [dot, mul_comm]

private lemma dot_add_left {k : ℕ} (x y z : Space k) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

private lemma dot_add_right {k : ℕ} (x y z : Space k) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private lemma dot_sub_left {k : ℕ} (x y z : Space k) : dot (x - y) z = dot x z - dot y z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

private lemma dot_sub_right {k : ℕ} (x y z : Space k) : dot x (y - z) = dot x y - dot x z := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

private lemma dot_smul_left {k : ℕ} (c : ℝ) (x y : Space k) : dot (c • x) y = c * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]

private lemma dot_smul_right {k : ℕ} (c : ℝ) (x y : Space k) : dot x (c • y) = c * dot x y := by
  simp [dot, Finset.mul_sum]; congr 1; ext i; ring

private lemma dot_neg_left {k : ℕ} (x y : Space k) : dot (-x) y = -dot x y := by
  simp [dot, Finset.sum_neg_distrib]

private lemma dot_neg_right {k : ℕ} (x y : Space k) : dot x (-y) = -dot x y := by
  simp [dot, Finset.sum_neg_distrib]

private lemma dot_single_left {k : ℕ} (i : Fin k) (x : Space k) :
    dot (Pi.single i (1 : ℝ)) x = x i := by
  simp [dot, Pi.single_apply]

private lemma sq_dot_le {k : ℕ} (x y : Space k) : (dot x y) ^ 2 ≤ sqNorm x * sqNorm y := by
  simpa [dot, sqNorm] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) x y

private lemma abs_dot_le {k : ℕ} (x y : Space k) : |dot x y| ≤ eucNorm x * eucNorm y := by
  rw [← Real.sqrt_sq_eq_abs, eucNorm, eucNorm, ← Real.sqrt_mul (sqNorm_nonneg x)]
  exact Real.sqrt_le_sqrt (sq_dot_le x y)

private lemma eucNorm_nonneg {k : ℕ} (x : Space k) : 0 ≤ eucNorm x :=
  Real.sqrt_nonneg _

private lemma sq_eucNorm {k : ℕ} (x : Space k) : (eucNorm x) ^ 2 = sqNorm x :=
  Real.sq_sqrt (sqNorm_nonneg x)

private lemma sqNorm_eq_zero_iff {k : ℕ} (x : Space k) : sqNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi : (x i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (x j)).mp h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro rfl; simp [sqNorm]

private lemma sqNorm_smul {k : ℕ} (c : ℝ) (x : Space k) : sqNorm (c • x) = c ^ 2 * sqNorm x := by
  simp [sqNorm, mul_pow, Finset.mul_sum]

private lemma sqNorm_add {k : ℕ} (x y : Space k) :
    sqNorm (x + y) = sqNorm x + 2 * dot x y + sqNorm y := by
  simp only [sqNorm, dot, Pi.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
  have h : (∑ i : Fin k, 2 * x i * y i) = ∑ i : Fin k, 2 * (x i * y i) :=
    Finset.sum_congr rfl fun i _ => by ring
  linarith

private lemma eucNorm_add_le {k : ℕ} (x y : Space k) : eucNorm (x + y) ≤ eucNorm x + eucNorm y := by
  have h1 : 0 ≤ eucNorm x + eucNorm y := add_nonneg (eucNorm_nonneg x) (eucNorm_nonneg y)
  rw [← Real.sqrt_sq h1, eucNorm]
  apply Real.sqrt_le_sqrt
  rw [sqNorm_add, add_sq, sq_eucNorm, sq_eucNorm]
  have hcs : dot x y ≤ eucNorm x * eucNorm y := (le_abs_self _).trans (abs_dot_le x y)
  linarith

private lemma abs_coord_le_eucNorm {k : ℕ} (x : Space k) (i : Fin k) : |x i| ≤ eucNorm x := by
  rw [← Real.sqrt_sq_eq_abs, eucNorm]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))

private lemma sqNorm_le_card_mul_norm_sq {k : ℕ} (x : Space k) :
    sqNorm x ≤ (k : ℝ) * ‖x‖ ^ 2 := by
  have h : ∀ i : Fin k, (x i) ^ 2 ≤ ‖x‖ ^ 2 := fun i => by
    have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    nlinarith [abs_nonneg (x i), norm_nonneg x, sq_abs (x i)]
  calc sqNorm x = ∑ i : Fin k, (x i) ^ 2 := rfl
    _ ≤ ∑ _i : Fin k, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = (k : ℝ) * ‖x‖ ^ 2 := by simp

private lemma norm_le_eucNorm {k : ℕ} (x : Space k) : ‖x‖ ≤ eucNorm x := by
  rw [pi_norm_le_iff_of_nonneg (eucNorm_nonneg x)]
  intro i
  simpa [Real.norm_eq_abs] using abs_coord_le_eucNorm x i

private lemma continuous_dot_left {k : ℕ} (u : Space k) : Continuous (fun x : Space k => dot u x) := by
  unfold dot; fun_prop

private lemma continuous_sqNorm {k : ℕ} : Continuous (sqNorm (n := k)) := by
  unfold sqNorm; fun_prop

private lemma continuous_eucNorm {k : ℕ} : Continuous (eucNorm (k := k)) :=
  continuous_sqNorm.sqrt

private lemma integrable_sum_finset' {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → Space n → ℝ) :
    (∀ k ∈ s, Integrable (g k)) → Integrable (fun y => ∑ k ∈ s, g k y) := by
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
    intro hg; simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun k hk => hg k (Finset.mem_insert_of_mem hk))

private lemma integral_sum_finset' {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → Space n → ℝ) :
    (∀ k ∈ s, Integrable (g k)) → (∫ y, ∑ k ∈ s, g k y) = ∑ k ∈ s, ∫ y, g k y := by
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
    intro hg; simp only [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_sum_finset' s g fun k hk => hg k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => hg k (Finset.mem_insert_of_mem hk)]

/-- Matrix-vector multiplication as an invertible `Frame k` when `M * N = 1` and `N * M = 1`. -/
private def frameOfMat {k : ℕ} (M N : Mat k) (hMN : M * N = 1) (hNM : N * M = 1) : Frame k where
  toFun x := M.mulVec x
  invFun x := N.mulVec x
  map_add' x y := Matrix.mulVec_add M x y
  map_smul' c x := Matrix.mulVec_smul M c x
  left_inv x := by simp [Matrix.mulVec_mulVec, hNM]
  right_inv x := by simp [Matrix.mulVec_mulVec, hMN]

private lemma toMatrix'_frameOfMat {k : ℕ} (M N : Mat k) (hMN : M * N = 1) (hNM : N * M = 1) :
    LinearMap.toMatrix' (frameOfMat M N hMN hNM).toLinearMap = M := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change (M.mulVec (Pi.single j 1)) i = M i j
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

private lemma det_frameOfMat {k : ℕ} (M N : Mat k) (hMN : M * N = 1) (hNM : N * M = 1) :
    (frameOfMat M N hMN hNM).det.val = M.det := by
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix', toMatrix'_frameOfMat]

/-- Orthogonal matrix `Q` (`Q * Qᵀ = 1`) defines a volume- and dot-preserving `Frame k`. -/
private def orthoFrame {k : ℕ} (Q : Mat k) (hQ : Q * Qᵀ = 1) : Frame k :=
  frameOfMat Q Qᵀ hQ (mul_eq_one_comm.mp hQ)

private lemma orthoFrame_abs_det {k : ℕ} (Q : Mat k) (hQ : Q * Qᵀ = 1) :
    |(orthoFrame Q hQ).det.val| = 1 := by
  rw [orthoFrame, det_frameOfMat]
  have h1 : Q.det ^ 2 = 1 := by
    calc Q.det ^ 2 = Q.det * Qᵀ.det := by rw [Matrix.det_transpose, sq]
      _ = (Q * Qᵀ).det := (Matrix.det_mul Q Qᵀ).symm
      _ = 1 := by rw [hQ, Matrix.det_one]
  rw [← sq_abs] at h1
  nlinarith [abs_nonneg Q.det]

private lemma orthoFrame_dot {k : ℕ} (Q : Mat k) (hQ : Q * Qᵀ = 1) (x y : Space k) :
    dot (orthoFrame Q hQ x) (orthoFrame Q hQ y) = dot x y := by
  have hQtQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  change dotProduct (Q.mulVec x) (Q.mulVec y) = dotProduct x y
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    ← Matrix.mulVec_transpose, hQtQ, Matrix.transpose_one, Matrix.one_mulVec]

private lemma orthoFrame_sqNorm {k : ℕ} (Q : Mat k) (hQ : Q * Qᵀ = 1) (x : Space k) :
    sqNorm (orthoFrame Q hQ x) = sqNorm x := by
  rw [← dot_self, orthoFrame_dot, dot_self]

/-- Build an orthogonal matrix whose rows are an `OrthonormalBasis` of `EuclideanSpace ℝ (Fin k)`. -/
private lemma orthoMatrix_of_orthonormalBasis {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k))) :
    let Q : Mat k := Matrix.of fun i j => (b i).ofLp j
    Q * Qᵀ = 1 ∧ ∀ (i : Fin k) (x : Space k), (Q.mulVec x) i = dot (b i).ofLp x := by
  intro Q
  refine ⟨?_, fun i x => rfl⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner : (∑ l : Fin k, (b i).ofLp l * (b j).ofLp l) = inner ℝ (b i) (b j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  change (∑ l : Fin k, (b i).ofLp l * (b j).ofLp l) = if i = j then 1 else 0
  rw [hinner, orthonormal_iff_ite.mp b.orthonormal i j]

/-- Given a unit vector `u` in `Space k` (`k ≥ 1`), there exists an orthogonal matrix `Q`
with `(Q *ᵥ x) 0 = dot u x`. -/
private lemma exists_ortho_sending_unit_to_e0 {k : ℕ} (hk : 1 ≤ k) (u : Space k)
    (hu : sqNorm u = 1) :
    ∃ Q : Mat k, Q * Qᵀ = 1 ∧ ∀ x : Space k, (Q.mulVec x) ⟨0, hk⟩ = dot u x := by
  let i0 : Fin k := ⟨0, hk⟩
  let uE : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 u
  have huE : ‖uE‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [uE, Real.norm_eq_abs, sq_abs]
    change Real.sqrt (sqNorm u) = 1
    rw [hu, Real.sqrt_one]
  let s : Set (Fin k) := {i0}
  let v : Fin k → EuclideanSpace ℝ (Fin k) := fun _ => uE
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a.1 = i0 := a.2
    have hb : b.1 = i0 := b.2
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab
    simp [v, huE]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  have hQ := orthoMatrix_of_orthonormalBasis b
  refine ⟨Matrix.of fun i j => (b i).ofLp j, hQ.1, fun x => ?_⟩
  rw [hQ.2 i0 x, hb i0 (Set.mem_singleton i0)]

/-- Given two orthogonal unit vectors `u, w` in `Space k` (`k ≥ 2`), there exists an orthogonal
matrix `Q` with `(Q *ᵥ x) 0 = dot u x` and `(Q *ᵥ x) 1 = dot w x`. -/
private lemma exists_ortho_sending_two_to_e0_e1 {k : ℕ} (hk : 2 ≤ k) (u w : Space k)
    (hu : sqNorm u = 1) (hw : sqNorm w = 1) (huw : dot u w = 0) :
    ∃ Q : Mat k, Q * Qᵀ = 1 ∧
      (∀ x : Space k, (Q.mulVec x) ⟨0, by omega⟩ = dot u x) ∧
      (∀ x : Space k, (Q.mulVec x) ⟨1, hk⟩ = dot w x) := by
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, hk⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let uE : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 u
  let wE : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 w
  have huE : ‖uE‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp only [uE, Real.norm_eq_abs, sq_abs]
    change Real.sqrt (sqNorm u) = 1; rw [hu, Real.sqrt_one]
  have hwE : ‖wE‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp only [wE, Real.norm_eq_abs, sq_abs]
    change Real.sqrt (sqNorm w) = 1; rw [hw, Real.sqrt_one]
  have huwE : inner ℝ uE wE = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ j : Fin k, w j * u j = 0
    simpa [dot, mul_comm] using huw
  let s : Set (Fin k) := {i0, i1}
  let v : Fin k → EuclideanSpace ℝ (Fin k) := fun i => if i = i0 then uE else wE
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha_cases : a.1 = i0 ∨ a.1 = i1 := by
      rcases a.2 with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hb_cases : b.1 = i0 ∨ b.1 = i1 := by
      rcases b.2 with h | h
      · exact Or.inl h
      · exact Or.inr h
    rcases ha_cases with ha | ha <;> rcases hb_cases with hb | hb
    · have hab : a = b := Subtype.ext (ha.trans hb.symm)
      subst hab; simp [v, ha, huE]
    · have hab : a ≠ b := fun h => h01 (ha.symm.trans ((congrArg Subtype.val h).trans hb))
      simp [v, ha, hb, hab, h01.symm, huwE]
    · have hab : a ≠ b := fun h => h01 (hb.symm.trans ((congrArg Subtype.val h).symm.trans ha))
      simp [v, ha, hb, hab, h01.symm, real_inner_comm, huwE]
    · have hab : a = b := Subtype.ext (ha.trans hb.symm)
      subst hab; simp [v, ha, h01.symm, hwE]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  have hQ := orthoMatrix_of_orthonormalBasis b
  refine ⟨Matrix.of fun i j => (b i).ofLp j, hQ.1, fun x => ?_, fun x => ?_⟩
  · rw [hQ.2 i0 x, hb i0 (by simp [s])]; simp [v]; rfl
  · rw [hQ.2 i1 x, hb i1 (by simp [s])]; simp [v, h01.symm]; rfl

/-- Basic `ConvexBody` and `SymmBody` lemmas. -/
private lemma convexBody_image_frame {k : ℕ} {K : Set (Space k)} (hK : ConvexBody K)
    (A : Frame k) : ConvexBody (A '' K) where
  compact := hK.compact.image A.toLinearMap.continuous_of_finiteDimensional
  convex := hK.convex.linear_image A.toLinearMap
  interiorNonempty := by
    obtain ⟨x, hx⟩ := hK.interiorNonempty
    refine ⟨A x, ?_⟩
    have hopen : IsOpen (A '' interior K) := by
      have h := A.toContinuousLinearEquiv.toHomeomorph.isOpenMap (interior K) isOpen_interior
      exact h
    exact interior_maximal (Set.image_mono interior_subset) hopen ⟨x, hx, rfl⟩

private lemma symmBody_image_frame {k : ℕ} {K : Set (Space k)} (hK : SymmBody K)
    (A : Frame k) : SymmBody (A '' K) where
  toConvexBody := convexBody_image_frame hK.toConvexBody A
  symm := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hK.symm x hx, map_neg A x⟩

private lemma symmBody_zero_mem_interior {k : ℕ} {K : Set (Space k)} (hK : SymmBody K) :
    (0 : Space k) ∈ interior K := by
  obtain ⟨x, hx⟩ := hK.interiorNonempty
  have hneg : -x ∈ interior K := by
    have hopen : IsOpen ((fun y : Space k => -y) '' interior K) :=
      (Homeomorph.neg (Space k)).isOpenMap _ isOpen_interior
    have hsub : ((fun y : Space k => -y) '' interior K) ⊆ K := by
      rintro _ ⟨y, hy, rfl⟩; exact hK.symm y (interior_subset hy)
    exact interior_maximal hsub hopen ⟨x, hx, rfl⟩
  have hconv : Convex ℝ (interior K) := hK.convex.interior
  have h0 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by ext i; simp
  rw [← h0]
  exact hconv hx hneg (by norm_num) (by norm_num) (by norm_num)

private lemma symmBody_zero_mem {k : ℕ} {K : Set (Space k)} (hK : SymmBody K) :
    (0 : Space k) ∈ K :=
  interior_subset (symmBody_zero_mem_interior hK)

private lemma symmBody_cov_isHermitian {k : ℕ} {K : Set (Space k)} (_hK : SymmBody K) :
    (cov (unif K)).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, cov, Matrix.of_apply]
  congr 1; ext x; ring

private lemma symmBody_quadForm_cov {k : ℕ} {K : Set (Space k)} (hK : SymmBody K) (v : Space k) :
    dotProduct v ((cov (unif K)).mulVec v) = ∫ x, (dot v x) ^ 2 * unif K x := by
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hint : ∀ i j : Fin k, Integrable (fun x : Space k => x i * x j * unif K x) := by
    intro i j
    have heq : (fun x : Space k => x i * x j * unif K x) =
        K.indicator (fun x => x i * x j * (vol K)⁻¹) := by
      ext x; by_cases hx : x ∈ K <;> simp [unif, hx]
    rw [heq, integrable_indicator_iff hKm]
    exact (((continuous_apply i).mul (continuous_apply j)).mul continuous_const).continuousOn.integrableOn_compact
      hK.compact
  have hdot : ∀ x : Space k, (dot v x) ^ 2 * unif K x =
      ∑ i : Fin k, ∑ j : Fin k, (v i * v j) * (x i * x j * unif K x) := by
    intro x
    rw [dot, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hdot]
  rw [integral_sum_finset' Finset.univ _ fun i _ =>
      integrable_sum_finset' Finset.univ _ fun j _ => (hint i j).const_mul _]
  have hstep : ∀ i : Fin k,
      (∫ x, ∑ j : Fin k, (v i * v j) * (x i * x j * unif K x)) =
        ∑ j : Fin k, v i * v j * cov (unif K) i j := by
    intro i
    rw [integral_sum_finset' Finset.univ _ fun j _ => (hint i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]; rfl
  simp_rw [hstep]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma symmBody_cov_posDef {k : ℕ} {K : Set (Space k)} (hK : SymmBody K) :
    (cov (unif K)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨symmBody_cov_isHermitian hK, fun v hv => ?_⟩
  simp only [star_trivial]
  rw [symmBody_quadForm_cov hK v]
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hvol : 0 < vol K := hK.vol_pos
  have heq : (fun x : Space k => (dot v x) ^ 2 * unif K x) =
      K.indicator (fun x => (dot v x) ^ 2 * (vol K)⁻¹) := by
    ext x; by_cases hx : x ∈ K <;> simp [unif, hx]
  rw [heq, integral_indicator hKm, integral_mul_const]
  refine mul_pos ?_ (inv_pos.mpr hvol)
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (symmBody_zero_mem_interior hK))
  have hvn : 0 < eucNorm v := by
    rw [eucNorm]
    exact Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg v) (Ne.symm (mt (sqNorm_eq_zero_iff v).mp hv)))
  let x0 : Space k := ((r / 2) / eucNorm v) • v
  have hx0_mem : x0 ∈ Metric.ball (0 : Space k) r := by
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖x0‖ ≤ eucNorm x0 := norm_le_eucNorm x0
      _ = Real.sqrt (((r / 2) / eucNorm v) ^ 2 * sqNorm v) := by rw [eucNorm, sqNorm_smul]
      _ = |(r / 2) / eucNorm v| * eucNorm v := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]; rfl
      _ = (r / 2) / eucNorm v * eucNorm v := by
          rw [abs_of_pos (div_pos (half_pos hr) hvn)]
      _ = r / 2 := div_mul_cancel₀ _ hvn.ne'
      _ < r := half_lt_self hr
  have hdot_pos : 0 < (dot v x0) ^ 2 := by
    have hdv : dot v x0 = (r / 2) * eucNorm v := by
      simp only [x0, dot_smul_right, dot_self]
      rw [← sq_eucNorm v]; field_simp [hvn.ne']
    rw [hdv]; positivity
  have hcont : Continuous (fun x : Space k => (dot v x) ^ 2) := (continuous_dot_left v).pow 2
  obtain ⟨δ, hδ, hδsub⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ((dot v x0) ^ 2 / 2)
    (half_pos hdot_pos)
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hx0_mem)
  let ρ := min ε δ
  have hρ : 0 < ρ := lt_min hε hδ
  have hsubK : Metric.ball x0 ρ ⊆ K :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans (hεball.trans hball)
  have hlb : ∀ x ∈ Metric.ball x0 ρ, (dot v x0) ^ 2 / 2 ≤ (dot v x) ^ 2 := by
    intro x hx
    have hdist : dist ((dot v x) ^ 2) ((dot v x0) ^ 2) < (dot v x0) ^ 2 / 2 :=
      hδsub (Metric.ball_subset_ball (min_le_right _ _) hx)
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1]
  have hintK : IntegrableOn (fun x : Space k => (dot v x) ^ 2) K volume :=
    hcont.continuousOn.integrableOn_compact hK.compact
  have hintB : IntegrableOn (fun x : Space k => (dot v x) ^ 2) (Metric.ball x0 ρ) volume :=
    hintK.mono_set hsubK
  have hBfin : volume (Metric.ball x0 ρ) < ∞ :=
    (measure_mono hsubK).trans_lt hK.compact.measure_lt_top
  have hBpos : 0 < (volume (Metric.ball x0 ρ)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x0 hρ).ne' hBfin.ne
  have h1 : (dot v x0) ^ 2 / 2 * (volume (Metric.ball x0 ρ)).toReal ≤
      ∫ x in Metric.ball x0 ρ, (dot v x) ^ 2 := by
    have hc : IntegrableOn (fun _ : Space k => (dot v x0) ^ 2 / 2) (Metric.ball x0 ρ) volume := by
      have : IsFiniteMeasure (volume.restrict (Metric.ball x0 ρ)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hBfin⟩
      exact integrable_const _
    have hle := setIntegral_mono_on hc hintB Metric.isOpen_ball.measurableSet hlb
    simpa [setIntegral_const, smul_eq_mul, Measure.real, mul_comm] using hle
  have h2 : (∫ x in Metric.ball x0 ρ, (dot v x) ^ 2) ≤ ∫ x in K, (dot v x) ^ 2 :=
    setIntegral_mono_set hintK (Eventually.of_forall fun x => sq_nonneg _)
      (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsubK, measure_empty]))
  linarith [mul_pos (half_pos hdot_pos) hBpos]

/-- Symmetric square root and inverse square root of a positive definite matrix `C`. -/
private lemma exists_posDef_sqrt_invSqrt {k : ℕ} {C : Mat k} (hC : C.PosDef) :
    ∃ (P Q : Mat k), Pᵀ = P ∧ Qᵀ = Q ∧ P * Q = 1 ∧ Q * P = 1 ∧
      P * P = C ∧ Q * C * Q = 1 ∧ 0 < P.det ∧ P.det = Real.sqrt C.det := by
  let U : Mat k := (hC.isHermitian.eigenvectorUnitary : Mat k)
  let ev : Fin k → ℝ := hC.isHermitian.eigenvalues
  have hev : ∀ i, 0 < ev i := fun i => hC.eigenvalues_pos i
  have hU1 : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hC.isHermitian.eigenvectorUnitary
  have hU2 : Uᵀ * U = 1 := mul_eq_one_comm.mp hU1
  have hspec : C = U * Matrix.diagonal ev * Uᵀ := by
    have hs := hC.isHermitian.spectral_theorem
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hs
  let P : Mat k := U * Matrix.diagonal (fun i => Real.sqrt (ev i)) * Uᵀ
  let Q : Mat k := U * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * Uᵀ
  have hPt : Pᵀ = P := by
    simp [P, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hQt : Qᵀ = Q := by
    simp [Q, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hPQ : P * Q = 1 := by
    have hdiag : Matrix.diagonal (fun i => Real.sqrt (ev i)) *
        Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hev i)).ne']
      · simp [hij]
    calc P * Q = U * Matrix.diagonal (fun i => Real.sqrt (ev i)) * (Uᵀ * U) *
          Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * Uᵀ := by simp [P, Q, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (ev i)) *
          Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹)) * Uᵀ := by
          rw [hU2, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [hdiag, Matrix.mul_one]
      _ = 1 := hU1
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  have hPP : P * P = C := by
    have hdiag : Matrix.diagonal (fun i => Real.sqrt (ev i)) *
        Matrix.diagonal (fun i => Real.sqrt (ev i)) = Matrix.diagonal ev := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i; exact Real.mul_self_sqrt (hev i).le
    calc P * P = U * Matrix.diagonal (fun i => Real.sqrt (ev i)) * (Uᵀ * U) *
          Matrix.diagonal (fun i => Real.sqrt (ev i)) * Uᵀ := by simp [P, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (ev i)) *
          Matrix.diagonal (fun i => Real.sqrt (ev i))) * Uᵀ := by
          rw [hU2, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = C := by rw [hdiag, hspec]
  have hQCQ : Q * C * Q = 1 := by
    calc Q * C * Q = (Q * P) * (P * Q) := by rw [← hPP]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hQP, hPQ, Matrix.mul_one]
  have hUdet : U.det * Uᵀ.det = 1 := by
    rw [← Matrix.det_mul, hU1, Matrix.det_one]
  have hPdet : P.det = ∏ i : Fin k, Real.sqrt (ev i) := by
    calc P.det = U.det * (Matrix.diagonal (fun i => Real.sqrt (ev i))).det * Uᵀ.det := by
          simp [P, Matrix.det_mul]
      _ = (U.det * Uᵀ.det) * (Matrix.diagonal (fun i => Real.sqrt (ev i))).det := by ring
      _ = ∏ i : Fin k, Real.sqrt (ev i) := by rw [hUdet, one_mul, Matrix.det_diagonal]
  have hPpos : 0 < P.det := by
    rw [hPdet]; exact Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hev i)
  have hCdet : C.det = P.det ^ 2 := by
    rw [← hPP, Matrix.det_mul, sq]
  have hPsqrt : P.det = Real.sqrt C.det := by
    rw [hCdet, Real.sqrt_sq hPpos.le]
  exact ⟨P, Q, hPt, hQt, hPQ, hQP, hPP, hQCQ, hPpos, hPsqrt⟩

/-- Hahn–Banach separation for a nonempty closed convex set in `Space k` expressed via `dot`. -/
private lemma exists_unit_dot_sep {k : ℕ} {K : Set (Space k)} (hconv : Convex ℝ K)
    (hclosed : IsClosed K) (hne : K.Nonempty) {y : Space k} (hy : y ∉ K) :
    ∃ u : Space k, sqNorm u = 1 ∧ ∃ c : ℝ, (∀ x ∈ K, dot u x < c) ∧ c < dot u y := by
  obtain ⟨f, c, hfK, hfy⟩ := geometric_hahn_banach_closed_point hconv hclosed hy
  let w : Space k := fun i => f (Pi.single i (1 : ℝ))
  have hfw : ∀ x : Space k, f x = dot w x := by
    intro x
    have hx : x = ∑ i : Fin k, x i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dot, w]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hw_ne : w ≠ 0 := by
    intro hw0
    obtain ⟨x, hx⟩ := hne
    have h1 : f x = 0 := by rw [hfw x, hw0]; simp [dot]
    have h2 : f y = 0 := by rw [hfw y, hw0]; simp [dot]
    linarith [hfK x hx, hfy]
  have hwn : 0 < eucNorm w := by
    rw [eucNorm]
    exact Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg w) (Ne.symm (mt (sqNorm_eq_zero_iff w).mp hw_ne)))
  refine ⟨(eucNorm w)⁻¹ • w, ?_, c / eucNorm w, ?_, ?_⟩
  · rw [sqNorm_smul, ← sq_eucNorm w, inv_pow, inv_mul_cancel₀ (pow_pos hwn 2).ne']
  · intro x hx
    rw [dot_smul_left, ← hfw x, div_eq_inv_mul]
    exact mul_lt_mul_of_pos_left (hfK x hx) (inv_pos.mpr hwn)
  · rw [dot_smul_left, ← hfw y, div_eq_inv_mul]
    exact mul_lt_mul_of_pos_left hfy (inv_pos.mpr hwn)

/-! ### Case `k = 1` -/

private lemma lem_finite_trace_one :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : Set (Space 1)), SymmBody A → A ⊆ cube 1 →
      c * (volFrac A) ^ 2 * missingFrac A ≤ missingTrace A := by
  refine ⟨1, zero_lt_one, fun A hA hsub => ?_⟩
  let e1 : Space 1 ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e1 volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  let s : Set ℝ := {t : ℝ | (fun _ : Fin 1 => t) ∈ A}
  have h0s : (0 : ℝ) ∈ s := by
    change (fun _ : Fin 1 => (0 : ℝ)) ∈ A
    exact symmBody_zero_mem hA
  have hs_ne : s.Nonempty := ⟨0, h0s⟩
  have hs_sub : s ⊆ Icc (-1 : ℝ) 1 := by
    intro t ht
    have hq : (fun _ : Fin 1 => t) ∈ cube 1 := hsub ht
    rw [Witnesses.cube_eq_pi, mem_univ_pi] at hq
    exact hq 0
  have hs_bdd : BddAbove s := ⟨1, fun t ht => (hs_sub ht).2⟩
  have hs_closed : IsClosed s := by
    have hcont : Continuous (fun t : ℝ => (fun _ : Fin 1 => t)) := continuous_pi fun _ => continuous_id
    exact hA.compact.isClosed.preimage hcont
  let p : ℝ := sSup s
  have hp_mem : p ∈ s := hs_closed.csSup_mem hs_ne hs_bdd
  have hp_le1 : p ≤ 1 := (hs_sub hp_mem).2
  have hp_nn : 0 ≤ p := le_csSup hs_bdd h0s
  have hs_eq : s = Icc (-p) p := by
    ext t
    constructor
    · intro ht
      have h1 : t ≤ p := le_csSup hs_bdd ht
      have hneg : -t ∈ s := by
        have := hA.symm _ ht
        convert this using 1
      have h2 : -t ≤ p := le_csSup hs_bdd hneg
      exact ⟨by linarith, h1⟩
    · rintro ⟨h1, h2⟩
      have hneg_mem : (fun _ : Fin 1 => -p) ∈ A := by
        convert hA.symm _ hp_mem using 1
      by_cases hp0 : p = 0
      · have ht0 : t = 0 := by linarith
        subst ht0; exact h0s
      · have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
        let θ : ℝ := (t + p) / (2 * p)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
        have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hcomb : (1 - θ) • (fun _ : Fin 1 => -p) + θ • (fun _ : Fin 1 => p) =
            fun _ : Fin 1 => t := by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, θ]
          field_simp [hp_pos.ne']; ring
        have hmem := hA.convex hneg_mem hp_mem (a := 1 - θ) (b := θ) (by linarith) hθ0 (by ring)
        rw [hcomb] at hmem
        exact hmem
  have hpre : e1 ⁻¹' s = A := by
    ext x
    simp only [mem_preimage, s, mem_ofPred_eq, e1, MeasurableEquiv.funUnique_apply]
    constructor <;> intro hx <;> convert hx using 1 <;> ext i <;> fin_cases i <;> rfl
  have hvolA : vol A = 2 * p := by
    rw [vol, Measure.real, ← hpre, hmp.measure_preimage (MeasurableSet.nullMeasurableSet hs_closed.measurableSet),
      hs_eq, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hp_pos : 0 < p := by
    have hvp := hA.vol_pos
    linarith
  have hvf : volFrac A = p := by
    rw [volFrac, hvolA]; simp
  have hmf : missingFrac A = 1 - p := by
    rw [missingFrac, hvf]
  have hsq : (∫ x in A, sqNorm x) = 2 * p ^ 3 / 3 := by
    have hrew : (∫ x in A, sqNorm x) = ∫ x, A.indicator sqNorm x :=
      (integral_indicator hA.compact.isClosed.measurableSet).symm
    rw [hrew]
    have hcomp : ∀ x : Space 1, A.indicator sqNorm x =
        (s.indicator (fun t : ℝ => t ^ 2)) (e1 x) := by
      intro x
      have hx : x ∈ A ↔ e1 x ∈ s := by rw [← hpre]; rfl
      by_cases h : x ∈ A
      · rw [indicator_of_mem h, indicator_of_mem (hx.mp h)]
        simp [sqNorm, e1]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt hx.mpr h)]
    simp_rw [hcomp]
    rw [hmp.integral_comp e1.measurableEmbedding (s.indicator (fun t : ℝ => t ^ 2)),
      integral_indicator hs_closed.measurableSet, hs_eq, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -p ≤ p), integral_pow]
    ring
  have hmsr : meanSqRadius A = p ^ 2 / 3 := by
    rw [meanSqRadius]
    have hfun : (fun x : Space 1 => sqNorm x * unif A x) =
        A.indicator (fun x => sqNorm x * (vol A)⁻¹) := by
      ext x; by_cases hx : x ∈ A <;> simp [unif, hx]
    rw [hfun, integral_indicator hA.compact.isClosed.measurableSet, integral_mul_const,
      hsq, hvolA]
    field_simp [hp_pos.ne']
  rw [missingTrace_eq_volFrac_mul hA.toConvexBody hsub, hvf, hmf, hmsr]
  push_cast
  have h1 : (1 : ℝ) * p ^ 2 * (1 - p) = p ^ 2 * (1 - p) := by ring
  have h2 : p * ((1 : ℝ) - 3 * (p ^ 2 / 3)) = p * (1 + p) * (1 - p) := by ring
  rw [h1, h2]
  nlinarith [hp_pos, hp_le1]

/-! ## Section 2: Coordinate-0 Slices, Fubini, Brunn–Minkowski Concavity, and 1D Chebyshev -/

private abbrev split0 (d : ℕ) : Space (d + 1) ≃ᵐ ℝ × Space d :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0

private def slice0 {d : ℕ} (K : Set (Space (d + 1))) (t : ℝ) : Set (Space d) :=
  {y | (split0 d).symm (t, y) ∈ K}

private def sliceVol {d : ℕ} (K : Set (Space (d + 1))) (t : ℝ) : ℝ :=
  vol (slice0 K t)

private def projMin {d : ℕ} (K : Set (Space (d + 1))) : ℝ :=
  sInf ((fun x : Space (d + 1) => x 0) '' K)

private def projMax {d : ℕ} (K : Set (Space (d + 1))) : ℝ :=
  sSup ((fun x : Space (d + 1) => x 0) '' K)

private lemma split0_fst {d : ℕ} (x : Space (d + 1)) : (split0 d x).1 = x 0 := rfl

private lemma split0_symm_zero {d : ℕ} (t : ℝ) (y : Space d) :
    ((split0 d).symm (t, y)) 0 = t := by
  simp [split0, MeasurableEquiv.piFinSuccAbove_symm_apply]

private lemma split0_symm_succ {d : ℕ} (t : ℝ) (y : Space d) (i : Fin d) :
    ((split0 d).symm (t, y)) i.succ = y i := by
  simp [split0, MeasurableEquiv.piFinSuccAbove_symm_apply]

private lemma split0_symm_continuous {d : ℕ} :
    Continuous (fun p : ℝ × Space d => (split0 d).symm p) := by
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa [split0_symm_zero] using continuous_fst
  · have heq : (fun p : ℝ × Space d => ((split0 d).symm p) i.succ) = fun p => p.2 i := by
      ext p; exact split0_symm_succ p.1 p.2 i
    rw [heq]
    exact (continuous_apply i).comp continuous_snd

private lemma split0_symm_linear {d : ℕ} (a b : ℝ) (p q : ℝ × Space d) :
    (split0 d).symm (a • p + b • q) = a • (split0 d).symm p + b • (split0 d).symm q := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · simp

private lemma split0_symm_neg {d : ℕ} (t : ℝ) (y : Space d) :
    (split0 d).symm (-t, -y) = -((split0 d).symm (t, y)) := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [split0_symm_zero]
  · simp [split0_symm_succ]

private lemma split0_symm_dist {d : ℕ} (t : ℝ) (y₁ y₂ : Space d) :
    dist ((split0 d).symm (t, y₁)) ((split0 d).symm (t, y₂)) = dist y₁ y₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp only [Pi.sub_apply, split0_symm_succ]
      exact norm_le_pi_norm (y₁ - y₂) i
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    have h := norm_le_pi_norm ((split0 d).symm (t, y₁) - (split0 d).symm (t, y₂)) i.succ
    simpa [Pi.sub_apply, split0_symm_succ] using h

private lemma convexBody_proj_bounds {d : ℕ} {K : Set (Space (d + 1))} (hK : ConvexBody K) :
    projMin K < projMax K ∧
    (∃ xm ∈ K, xm 0 = projMin K) ∧
    (∃ xM ∈ K, xM 0 = projMax K) ∧
    (∀ x ∈ K, x 0 ∈ Icc (projMin K) (projMax K)) := by
  let S : Set ℝ := (fun x : Space (d + 1) => x 0) '' K
  have hS_comp : IsCompact S := hK.compact.image (continuous_apply 0)
  obtain ⟨x0, hx0⟩ := hK.interiorNonempty
  have hS_ne : S.Nonempty := ⟨x0 0, ⟨x0, interior_subset hx0, rfl⟩⟩
  have hmin_mem : projMin K ∈ S := hS_comp.isClosed.csInf_mem hS_ne hS_comp.bddBelow
  have hmax_mem : projMax K ∈ S := hS_comp.isClosed.csSup_mem hS_ne hS_comp.bddAbove
  obtain ⟨xm, hxmK, hxm⟩ := hmin_mem
  obtain ⟨xM, hxMK, hxM⟩ := hmax_mem
  have hmem : ∀ x ∈ K, x 0 ∈ Icc (projMin K) (projMax K) := fun x hx =>
    ⟨csInf_le hS_comp.bddBelow ⟨x, hx, rfl⟩, le_csSup hS_comp.bddAbove ⟨x, hx, rfl⟩⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx0)
  let x1 : Space (d + 1) := x0 + (r / 2) • Pi.single 0 (1 : ℝ)
  have hx1 : x1 ∈ K := hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x1 - x0 = (r / 2) • Pi.single 0 (1 : ℝ) := by simp [x1]
    rw [hsub]
    calc ‖(r / 2) • Pi.single (0 : Fin (d + 1)) (1 : ℝ)‖
        = |r / 2| * ‖(Pi.single (0 : Fin (d + 1)) (1 : ℝ) : Space (d + 1))‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (r / 2) * 1 := by
          rw [abs_of_pos (half_pos hr)]
          gcongr
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro j; by_cases hj : j = 0 <;> simp [hj]
      _ < r := by linarith)
  have hlt : projMin K < projMax K := by
    have h1 := (hmem x0 (interior_subset hx0)).1
    have h2 := (hmem x1 hx1).2
    have hx10 : x1 0 = x0 0 + r / 2 := by simp [x1]
    linarith
  exact ⟨hlt, ⟨xm, hxmK, hxm⟩, ⟨xM, hxMK, hxM⟩, hmem⟩

private lemma slice0_eq_empty_of_notMem_Icc {d : ℕ} {K : Set (Space (d + 1))} (hK : ConvexBody K)
    {t : ℝ} (ht : t ∉ Icc (projMin K) (projMax K)) :
    slice0 K t = ∅ := by
  ext y
  simp only [slice0, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro hy
  have hmem := (convexBody_proj_bounds hK).2.2.2 _ hy
  rw [split0_symm_zero] at hmem
  exact ht hmem

private lemma slice0_convexBody {d : ℕ} {K : Set (Space (d + 1))} (hK : ConvexBody K)
    {t : ℝ} (ht : t ∈ Ioo (projMin K) (projMax K)) :
    ConvexBody (slice0 K t) := by
  have hclosed : IsClosed (slice0 K t) :=
    hK.compact.isClosed.preimage (split0_symm_continuous.comp (continuous_const.prodMk continuous_id))
  have hbdd : Bornology.IsBounded (slice0 K t) := by
    obtain ⟨R, hR⟩ := hK.compact.isBounded.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : Space d)) (r := R)).subset fun y hy => ?_
    have hmem : (split0 d).symm (t, y) ∈ Metric.closedBall 0 R := hR hy
    rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _ |>.trans hmem)]
    intro i
    have hi := norm_le_pi_norm ((split0 d).symm (t, y)) i.succ
    simpa [split0_symm_succ] using hi.trans hmem
  have hconv : Convex ℝ (slice0 K t) := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    change (split0 d).symm (t, a • y₁ + b • y₂) ∈ K
    have hp : (t, a • y₁ + b • y₂) = a • (t, y₁) + b • (t, y₂) := by
      apply Prod.ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        calc t = (a + b) * t := by rw [hab, one_mul]
          _ = a * t + b * t := add_mul a b t
      · rfl
    rw [hp, split0_symm_linear]
    exact hK.convex hy₁ hy₂ ha hb hab
  have hint : (interior (slice0 K t)).Nonempty := by
    obtain ⟨x0, hx0⟩ := hK.interiorNonempty
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx0)
    obtain ⟨_, ⟨xm, hxmK, hxm⟩, ⟨xM, hxMK, hxM⟩, _⟩ := convexBody_proj_bounds hK
    rcases lt_trichotomy t (x0 0) with hlt | heq | hgt
    · let θ : ℝ := (t - projMin K) / (x0 0 - projMin K)
      have hden : 0 < x0 0 - projMin K := by linarith [ht.1]
      have hθ0 : 0 < θ := div_pos (by linarith [ht.1]) hden
      have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
      let y0 : Space d := (1 - θ) • (split0 d xm).2 + θ • (split0 d x0).2
      refine ⟨y0, interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self (mul_pos hθ0 hr))⟩
      intro y hy
      let y' : Space d := θ⁻¹ • (y - (1 - θ) • (split0 d xm).2)
      have hy'_ball : (split0 d).symm (x0 0, y') ∈ Metric.ball x0 r := by
        have hx0_eq : x0 = (split0 d).symm (x0 0, (split0 d x0).2) := by
          change x0 = (split0 d).symm ((split0 d x0).1, (split0 d x0).2)
          simp
        rw [Metric.mem_ball]
        conv_lhs => arg 2; rw [hx0_eq]
        rw [split0_symm_dist]
        have hdiff : y' - (split0 d x0).2 = θ⁻¹ • (y - y0) := by
          ext i; simp only [y', y0, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hθ0.ne']; ring
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hθ0)]
        rw [Metric.mem_ball, dist_eq_norm] at hy
        calc θ⁻¹ * ‖y - y0‖ < θ⁻¹ * (θ * r) := mul_lt_mul_of_pos_left hy (inv_pos.mpr hθ0)
          _ = r := inv_mul_cancel_left₀ hθ0.ne' r
      have hy_comb : (split0 d).symm (t, y) =
          (1 - θ) • xm + θ • (split0 d).symm (x0 0, y') := by
        have hxm_eq : xm = (split0 d).symm (projMin K, (split0 d xm).2) := by
          rw [← hxm]; change xm = (split0 d).symm ((split0 d xm).1, (split0 d xm).2); simp
        conv_rhs => rw [hxm_eq]
        rw [← split0_symm_linear]
        congr 1; apply Prod.ext
        · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, θ]
          field_simp [hden.ne']; ring
        · ext i; simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, y', Pi.sub_apply]
          field_simp [hθ0.ne']; ring
      change (split0 d).symm (t, y) ∈ K
      rw [hy_comb]
      exact hK.convex hxmK (hball hy'_ball) (by linarith) hθ0.le (by ring)
    · subst heq
      refine ⟨(split0 d x0).2, interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hr)⟩
      intro y hy
      change (split0 d).symm (x0 0, y) ∈ K
      apply hball
      have hx0_eq : x0 = (split0 d).symm (x0 0, (split0 d x0).2) := by
        change x0 = (split0 d).symm ((split0 d x0).1, (split0 d x0).2); simp
      rw [Metric.mem_ball]
      conv_lhs => arg 2; rw [hx0_eq]
      rw [split0_symm_dist]
      exact hy
    · let θ : ℝ := (projMax K - t) / (projMax K - x0 0)
      have hden : 0 < projMax K - x0 0 := by linarith [ht.2]
      have hθ0 : 0 < θ := div_pos (by linarith [ht.2]) hden
      have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
      let y0 : Space d := (1 - θ) • (split0 d xM).2 + θ • (split0 d x0).2
      refine ⟨y0, interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self (mul_pos hθ0 hr))⟩
      intro y hy
      let y' : Space d := θ⁻¹ • (y - (1 - θ) • (split0 d xM).2)
      have hy'_ball : (split0 d).symm (x0 0, y') ∈ Metric.ball x0 r := by
        have hx0_eq : x0 = (split0 d).symm (x0 0, (split0 d x0).2) := by
          change x0 = (split0 d).symm ((split0 d x0).1, (split0 d x0).2); simp
        rw [Metric.mem_ball]
        conv_lhs => arg 2; rw [hx0_eq]
        rw [split0_symm_dist]
        have hdiff : y' - (split0 d x0).2 = θ⁻¹ • (y - y0) := by
          ext i; simp only [y', y0, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hθ0.ne']; ring
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hθ0)]
        rw [Metric.mem_ball, dist_eq_norm] at hy
        calc θ⁻¹ * ‖y - y0‖ < θ⁻¹ * (θ * r) := mul_lt_mul_of_pos_left hy (inv_pos.mpr hθ0)
          _ = r := inv_mul_cancel_left₀ hθ0.ne' r
      have hy_comb : (split0 d).symm (t, y) =
          (1 - θ) • xM + θ • (split0 d).symm (x0 0, y') := by
        have hxM_eq : xM = (split0 d).symm (projMax K, (split0 d xM).2) := by
          rw [← hxM]; change xM = (split0 d).symm ((split0 d xM).1, (split0 d xM).2); simp
        conv_rhs => rw [hxM_eq]
        rw [← split0_symm_linear]
        congr 1; apply Prod.ext
        · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, θ]
          field_simp [hden.ne']; ring
        · ext i; simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, y', Pi.sub_apply]
          field_simp [hθ0.ne']; ring
      change (split0 d).symm (t, y) ∈ K
      rw [hy_comb]
      exact hK.convex hxMK (hball hy'_ball) (by linarith) hθ0.le (by ring)
  exact ⟨Metric.isCompact_of_isClosed_isBounded hclosed hbdd, hconv, hint⟩

/-- Brunn–Minkowski on two slices of convex sets: if `(1-θ) • A + θ • B ⊆ C`, then
`(1-θ) (vol A)^(1/d) + θ (vol B)^(1/d) ≤ (vol C)^(1/d)`. -/
private lemma brunn_minkowski_convex_combo {d : ℕ} (hd : 1 ≤ d) {A B C : Set (Space d)}
    (hA : ConvexBody A) (hB : ConvexBody B) (hC : MeasurableSet C) (hCfin : volume C ≠ ∞)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hsub : ((1 - θ) • A) + (θ • B) ⊆ C) :
    (1 - θ) * (vol A) ^ ((1 : ℝ) / d) + θ * (vol B) ^ ((1 : ℝ) / d) ≤ (vol C) ^ ((1 : ℝ) / d) := by
  have hd0 : 0 < d := by omega
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hAm : MeasurableSet ((1 - θ) • A) := hA.compact.isClosed.measurableSet.const_smul₀ _
  have hBm : MeasurableSet (θ • B) := hB.compact.isClosed.measurableSet.const_smul₀ _
  have hVA : volume ((1 - θ) • A) = ENNReal.ofReal ((1 - θ) ^ d * vol A) := by
    rw [Measure.addHaar_smul, Module.finrank_fin_fun,
      abs_of_nonneg (pow_nonneg h1θ.le _), ENNReal.ofReal_mul (pow_nonneg h1θ.le _),
      vol, Measure.real, ENNReal.ofReal_toReal hA.compact.measure_lt_top.ne]
  have hVB : volume (θ • B) = ENNReal.ofReal (θ ^ d * vol B) := by
    rw [Measure.addHaar_smul, Module.finrank_fin_fun,
      abs_of_nonneg (pow_nonneg hθ0.le _), ENNReal.ofReal_mul (pow_nonneg hθ0.le _),
      vol, Measure.real, ENNReal.ofReal_toReal hB.compact.measure_lt_top.ne]
  have hVA0 : volume ((1 - θ) • A) ≠ 0 := by
    rw [hVA]; exact ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (pow_pos h1θ d) hA.vol_pos)
  have hVB0 : volume (θ • B) ≠ 0 := by
    rw [hVB]; exact ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (pow_pos hθ0 d) hB.vol_pos)
  have hVAt : volume ((1 - θ) • A) ≠ ∞ := by rw [hVA]; exact ENNReal.ofReal_ne_top
  have hVBt : volume (θ • B) ≠ ∞ := by rw [hVB]; exact ENNReal.ofReal_ne_top
  have hBM := PDE.BrunnMinkowskiProof.brunn_minkowski_subset hd0 hAm hBm hVA0 hVB0 hVAt hVBt hC hsub
  have hVC : volume C = ENNReal.ofReal (vol C) := (ENNReal.ofReal_toReal hCfin).symm
  have hCnn : 0 ≤ vol C := ENNReal.toReal_nonneg
  rw [hVA, hVB, hVC,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (pow_nonneg h1θ.le _) hA.vol_pos.le) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (pow_nonneg hθ0.le _) hB.vol_pos.le) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hCnn (by positivity),
    ← ENNReal.ofReal_add (Real.rpow_nonneg (mul_nonneg (pow_nonneg h1θ.le _) hA.vol_pos.le) _)
      (Real.rpow_nonneg (mul_nonneg (pow_nonneg hθ0.le _) hB.vol_pos.le) _),
    ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hCnn _)] at hBM
  have hA_pow : ((1 - θ) ^ d * vol A) ^ ((1 : ℝ) / d) = (1 - θ) * (vol A) ^ ((1 : ℝ) / d) := by
    rw [Real.mul_rpow (pow_nonneg h1θ.le _) hA.vol_pos.le, one_div,
      Real.pow_rpow_inv_natCast h1θ.le (by omega)]
  have hB_pow : (θ ^ d * vol B) ^ ((1 : ℝ) / d) = θ * (vol B) ^ ((1 : ℝ) / d) := by
    rw [Real.mul_rpow (pow_nonneg hθ0.le _) hB.vol_pos.le, one_div,
      Real.pow_rpow_inv_natCast hθ0.le (by omega)]
  rwa [hA_pow, hB_pow] at hBM

private lemma sliceVol_rpow_concaveOn {d : ℕ} (hd : 1 ≤ d) {K : Set (Space (d + 1))}
    (hK : ConvexBody K) :
    ConcaveOn ℝ (Ioo (projMin K) (projMax K)) (fun t => (sliceVol K t) ^ ((1 : ℝ) / d)) := by
  refine ⟨convex_Ioo _ _, fun s hs t ht a b ha hb hab => ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha0
  · simp only [zero_add] at hab ⊢; subst hab; simp
  rcases eq_or_lt_of_le hb with rfl | hb0
  · simp only [add_zero] at hab ⊢; subst hab; simp
  have ha1 : a < 1 := by linarith
  have hb_eq : a = 1 - b := by linarith
  subst hb_eq
  have hst : (1 - b) * s + b * t ∈ Ioo (projMin K) (projMax K) :=
    convex_Ioo _ _ hs ht (by linarith) hb0.le (by ring)
  have hsub : ((1 - b) • slice0 K s) + (b • slice0 K t) ⊆ slice0 K ((1 - b) * s + b * t) := by
    rintro _ ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
    change (split0 d).symm ((1 - b) * s + b * t, (1 - b) • y₁ + b • y₂) ∈ K
    have hp : ((1 - b) * s + b * t, (1 - b) • y₁ + b • y₂) =
        (1 - b) • (s, y₁) + b • (t, y₂) := rfl
    rw [hp, split0_symm_linear]
    exact hK.convex hy₁ hy₂ (by linarith) hb0.le (by ring)
  have hC := slice0_convexBody hK hst
  simpa [sliceVol, smul_eq_mul] using
    brunn_minkowski_convex_combo hd (slice0_convexBody hK hs) (slice0_convexBody hK ht)
      hC.compact.isClosed.measurableSet hC.compact.measure_lt_top.ne hb0 (by linarith) hsub

/-- Elementary continuity of a concave function on an open interval `(a, b)`. -/
private lemma concaveOn_Ioo_continuousOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ioo a b) f) : ContinuousOn f (Ioo a b) := by
  intro x hx
  apply ContinuousWithinAt.mono _ (subset_univ _)
  rw [continuousWithinAt_univ, Metric.continuousAt_iff]
  intro ε hε
  set a' := (a + x) / 2 with ha'_def
  set b' := (x + b) / 2 with hb'_def
  have ha' : a' ∈ Ioo a b := ⟨by linarith [ha'_def, hx.1], by linarith [ha'_def, hx.1, hx.2]⟩
  have hb' : b' ∈ Ioo a b := ⟨by linarith [hb'_def, hx.1, hx.2], by linarith [hb'_def, hx.2]⟩
  have hax : a' < x := by linarith [ha'_def, hx.1]
  have hxb : x < b' := by linarith [hb'_def, hx.2]
  set L : ℝ := max (|f x - f a'| / (x - a')) (|f b' - f x| / (b' - x)) + 1 with hL_def
  have hL : 0 < L := by positivity
  set δ := min (min (x - a') (b' - x) / 2) (ε / (2 * L)) with hδ_def
  have hδ : 0 < δ := lt_min (half_pos (lt_min (sub_pos.mpr hax) (sub_pos.mpr hxb)))
    (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hy_mem : y ∈ Ioo a' b' := by
    have h1 : δ ≤ (x - a') / 2 := (min_le_left _ _).trans (by gcongr; exact min_le_left _ _)
    have h2 : δ ≤ (b' - x) / 2 := (min_le_left _ _).trans (by gcongr; exact min_le_right _ _)
    exact ⟨by linarith [(abs_lt.mp hy).1], by linarith [(abs_lt.mp hy).2]⟩
  have hy_ab : y ∈ Ioo a b := ⟨by linarith [ha'.1, hy_mem.1], by linarith [hb'.2, hy_mem.2]⟩
  have hslope : |f y - f x| ≤ L * |y - x| := by
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · have h1 : f y ≥ ((x - y) / (x - a')) * f a' + ((y - a') / (x - a')) * f x := by
        have hcomb : ((x - y) / (x - a')) • a' + ((y - a') / (x - a')) • x = y := by
          simp only [smul_eq_mul]; field_simp [(sub_pos.mpr hax).ne']; ring
        have hc := hf.2 ha' hx
          (div_nonneg (by linarith : 0 ≤ x - y) (by linarith : 0 ≤ x - a'))
          (div_nonneg (by linarith [hy_mem.1] : 0 ≤ y - a') (by linarith : 0 ≤ x - a'))
          (by field_simp [(sub_pos.mpr hax).ne']; ring)
        rw [hcomb] at hc; simpa [smul_eq_mul] using hc
      have h2 : f x ≥ ((b' - x) / (b' - y)) * f y + ((x - y) / (b' - y)) * f b' := by
        have hcomb : ((b' - x) / (b' - y)) • y + ((x - y) / (b' - y)) • b' = x := by
          simp only [smul_eq_mul]; field_simp [(by linarith [hxb] : b' - y ≠ 0)]; ring
        have hc := hf.2 hy_ab hb'
          (div_nonneg (by linarith : 0 ≤ b' - x) (by linarith : 0 ≤ b' - y))
          (div_nonneg (by linarith : 0 ≤ x - y) (by linarith : 0 ≤ b' - y))
          (by field_simp [(by linarith [hxb] : b' - y ≠ 0)]; ring)
        rw [hcomb] at hc; simpa [smul_eq_mul] using hc
      have hlow : (f b' - f x) / (b' - x) * (x - y) ≤ f x - f y := by
        have hden : 0 < b' - y := by linarith
        have hden2 : 0 < b' - x := sub_pos.mpr hxb
        have h2' := mul_le_mul_of_nonneg_left h2 hden.le
        field_simp [hden.ne'] at h2'
        rw [div_mul_eq_mul_div, div_le_iff₀ hden2]
        nlinarith
      have hhigh : f x - f y ≤ (f x - f a') / (x - a') * (x - y) := by
        have hden : 0 < x - a' := sub_pos.mpr hax
        have h1' := mul_le_mul_of_nonneg_left h1 hden.le
        field_simp [hden.ne'] at h1'
        rw [div_mul_eq_mul_div, le_div_iff₀ hden]
        nlinarith
      have hLa : |f x - f a'| / (x - a') ≤ L := (le_max_left _ _).trans (by linarith [hL_def])
      have hLb : |f b' - f x| / (b' - x) ≤ L := (le_max_right _ _).trans (by linarith [hL_def])
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub, abs_le]
      have hxa : 0 < x - a' := sub_pos.mpr hax
      have hbx : 0 < b' - x := sub_pos.mpr hxb
      have h1a : (f x - f a') / (x - a') ≤ L :=
        (div_le_div_of_nonneg_right (le_abs_self _) hxa.le).trans hLa
      have h1b : -L ≤ (f b' - f x) / (b' - x) := by
        have hneg := (div_le_div_of_nonneg_right (neg_le_abs _) hbx.le).trans hLb
        rw [neg_div] at hneg
        linarith
      constructor <;> nlinarith
    · simp
    · have h1 : f y ≥ ((b' - y) / (b' - x)) * f x + ((y - x) / (b' - x)) * f b' := by
        have hcomb : ((b' - y) / (b' - x)) • x + ((y - x) / (b' - x)) • b' = y := by
          simp only [smul_eq_mul]; field_simp [(sub_pos.mpr hxb).ne']; ring
        have hc := hf.2 hx hb'
          (div_nonneg (by linarith [hy_mem.2] : 0 ≤ b' - y) (by linarith : 0 ≤ b' - x))
          (div_nonneg (by linarith : 0 ≤ y - x) (by linarith : 0 ≤ b' - x))
          (by field_simp [(sub_pos.mpr hxb).ne']; ring)
        rw [hcomb] at hc; simpa [smul_eq_mul] using hc
      have h2 : f x ≥ ((y - x) / (y - a')) * f a' + ((x - a') / (y - a')) * f y := by
        have hcomb : ((y - x) / (y - a')) • a' + ((x - a') / (y - a')) • y = x := by
          simp only [smul_eq_mul]; field_simp [(by linarith [hax] : y - a' ≠ 0)]; ring
        have hc := hf.2 ha' hy_ab
          (div_nonneg (by linarith : 0 ≤ y - x) (by linarith : 0 ≤ y - a'))
          (div_nonneg (by linarith : 0 ≤ x - a') (by linarith : 0 ≤ y - a'))
          (by field_simp [(by linarith [hax] : y - a' ≠ 0)]; ring)
        rw [hcomb] at hc; simpa [smul_eq_mul] using hc
      have hlow : (f b' - f x) / (b' - x) * (y - x) ≤ f y - f x := by
        have hden : 0 < b' - x := sub_pos.mpr hxb
        have h1' := mul_le_mul_of_nonneg_left h1 hden.le
        field_simp [hden.ne'] at h1'
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        nlinarith
      have hhigh : f y - f x ≤ (f x - f a') / (x - a') * (y - x) := by
        have hden : 0 < y - a' := by linarith
        have hden2 : 0 < x - a' := sub_pos.mpr hax
        have h2' := mul_le_mul_of_nonneg_left h2 hden.le
        field_simp [hden.ne'] at h2'
        rw [div_mul_eq_mul_div, le_div_iff₀ hden2]
        nlinarith
      have hLa : |f x - f a'| / (x - a') ≤ L := (le_max_left _ _).trans (by linarith [hL_def])
      have hLb : |f b' - f x| / (b' - x) ≤ L := (le_max_right _ _).trans (by linarith [hL_def])
      rw [abs_of_pos (sub_pos.mpr hgt), abs_le]
      have hxa : 0 < x - a' := sub_pos.mpr hax
      have hbx : 0 < b' - x := sub_pos.mpr hxb
      have h1a : (f x - f a') / (x - a') ≤ L :=
        (div_le_div_of_nonneg_right (le_abs_self _) hxa.le).trans hLa
      have h1b : -L ≤ (f b' - f x) / (b' - x) := by
        have hneg := (div_le_div_of_nonneg_right (neg_le_abs _) hbx.le).trans hLb
        rw [neg_div] at hneg
        linarith
      constructor <;> nlinarith
  have hδ2 : δ ≤ ε / (2 * L) := min_le_right _ _
  calc |f y - f x| ≤ L * |y - x| := hslope
    _ < L * δ := mul_lt_mul_of_pos_left hy hL
    _ ≤ L * (ε / (2 * L)) := mul_le_mul_of_nonneg_left hδ2 hL.le
    _ = ε / 2 := by field_simp [hL.ne']
    _ < ε := half_lt_self hε

private lemma sliceVol_continuousOn {d : ℕ} (hd : 1 ≤ d) {K : Set (Space (d + 1))}
    (hK : ConvexBody K) :
    ContinuousOn (sliceVol K) (Ioo (projMin K) (projMax K)) := by
  have hconc := concaveOn_Ioo_continuousOn (sliceVol_rpow_concaveOn hd hK)
  have hpow : ContinuousOn (fun t => ((sliceVol K t) ^ ((1 : ℝ) / d)) ^ d)
      (Ioo (projMin K) (projMax K)) := hconc.pow d
  refine hpow.congr fun t ht => ?_
  dsimp only
  have hpos : 0 ≤ sliceVol K t := (slice0_convexBody hK ht).vol_pos.le
  rw [one_div, Real.rpow_inv_natCast_pow hpos (by omega)]

/-- Fubini integration of `φ (x 0)` over a compact set `K ⊆ Space (d + 1)`. -/
private lemma integral_coord0_on_compact {d : ℕ} {K : Set (Space (d + 1))} (hK : IsCompact K)
    {φ : ℝ → ℝ} (hφ : IntegrableOn (fun x : Space (d + 1) => φ (x 0)) K volume) :
    (∫ x in K, φ (x 0)) = ∫ t : ℝ, φ t * sliceVol K t := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hmp : MeasurePreserving (split0 d) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have hind : (∫ x in K, φ (x 0)) = ∫ x, K.indicator (fun x => φ (x 0)) x :=
    (integral_indicator hKm).symm
  rw [hind]
  let S : Set (ℝ × Space d) := (split0 d).symm ⁻¹' K
  have hcomp : ∀ x : Space (d + 1), K.indicator (fun x => φ (x 0)) x =
      S.indicator (fun p => φ p.1) (split0 d x) := by
    intro x
    simp only [S]
    by_cases hx : x ∈ K
    · have hmem : split0 d x ∈ (split0 d).symm ⁻¹' K := by simpa using hx
      rw [indicator_of_mem hx, indicator_of_mem hmem]; rfl
    · have hmem : split0 d x ∉ (split0 d).symm ⁻¹' K := by simpa using hx
      rw [indicator_of_notMem hx, indicator_of_notMem hmem]
  simp_rw [hcomp]
  rw [hmp.integral_comp (split0 d).measurableEmbedding (S.indicator (fun p => φ p.1))]
  have hintS : Integrable (S.indicator (fun p : ℝ × Space d => φ p.1)) (volume.prod volume) := by
    have h1 : Integrable (K.indicator (fun x : Space (d + 1) => φ (x 0))) volume :=
      (integrable_indicator_iff hKm).mpr hφ
    have h1' : Integrable ((S.indicator (fun p : ℝ × Space d => φ p.1)) ∘ (split0 d)) volume := by
      simpa only [Function.comp_def, ← hcomp] using h1
    exact (hmp.integrable_comp_emb (split0 d).measurableEmbedding).mp h1'
  rw [show (volume : Measure (ℝ × Space d)) = volume.prod volume from rfl,
    MeasureTheory.integral_prod _ hintS]
  congr 1; ext t
  have hslice_m : MeasurableSet (slice0 K t) :=
    (hK.isClosed.preimage (split0_symm_continuous.comp (continuous_const.prodMk continuous_id))).measurableSet
  have hfun : (fun y : Space d => S.indicator (fun p : ℝ × Space d => φ p.1) (t, y)) =
      (slice0 K t).indicator (fun _ => φ t) := by
    ext y
    by_cases hy : y ∈ slice0 K t
    · rw [indicator_of_mem hy, indicator_of_mem (show (t, y) ∈ S from hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (show (t, y) ∉ S from hy)]
  rw [hfun, integral_indicator hslice_m, setIntegral_const, smul_eq_mul, mul_comm]
  rfl

private lemma integral_sliceVol_eq_vol {d : ℕ} {K : Set (Space (d + 1))} (hK : IsCompact K) :
    (∫ t : ℝ, sliceVol K t) = vol K := by
  have h1 := integral_coord0_on_compact hK (φ := fun _ => (1 : ℝ))
    (continuousOn_const.integrableOn_compact hK)
  simpa [vol, Measure.real, setIntegral_const, smul_eq_mul] using h1.symm

private lemma vol_inter_coord0_Icc {d : ℕ} {K : Set (Space (d + 1))} (hK : IsCompact K)
    {a b : ℝ} (hab : a ≤ b) :
    vol (K ∩ {x : Space (d + 1) | x 0 ∈ Icc a b}) = ∫ t in a..b, sliceVol K t := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hIm : MeasurableSet {x : Space (d + 1) | x 0 ∈ Icc a b} :=
    measurableSet_Icc.preimage (measurable_pi_apply 0)
  have hint : IntegrableOn (fun x : Space (d + 1) => (Icc a b).indicator (fun _ => (1 : ℝ)) (x 0))
      K volume := by
    have hcomp : (fun x : Space (d + 1) => (Icc a b).indicator (fun _ => (1 : ℝ)) (x 0)) =
        {x : Space (d + 1) | x 0 ∈ Icc a b}.indicator (fun _ => (1 : ℝ)) := by
      ext x; by_cases hx : x 0 ∈ Icc a b
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ {x : Space (d + 1) | x 0 ∈ Icc a b} from hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ {x : Space (d + 1) | x 0 ∈ Icc a b} from hx)]
    rw [hcomp]
    exact (continuousOn_const.integrableOn_compact hK).indicator hIm
  have h1 := integral_coord0_on_compact hK hint
  have hlhs : (∫ x in K, (Icc a b).indicator (fun _ => (1 : ℝ)) (x 0)) =
      vol (K ∩ {x : Space (d + 1) | x 0 ∈ Icc a b}) := by
    have hcomp : (fun x : Space (d + 1) => (Icc a b).indicator (fun _ => (1 : ℝ)) (x 0)) =
        {x : Space (d + 1) | x 0 ∈ Icc a b}.indicator (fun _ => (1 : ℝ)) := by
      ext x; by_cases hx : x 0 ∈ Icc a b
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ {x : Space (d + 1) | x 0 ∈ Icc a b} from hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ {x : Space (d + 1) | x 0 ∈ Icc a b} from hx)]
    rw [hcomp, setIntegral_indicator hIm, setIntegral_const, smul_eq_mul, mul_one,
      inter_comm]
    rfl
  have hrhs : (∫ t : ℝ, (Icc a b).indicator (fun _ => (1 : ℝ)) t * sliceVol K t) =
      ∫ t in a..b, sliceVol K t := by
    have hfun : (fun t : ℝ => (Icc a b).indicator (fun _ => (1 : ℝ)) t * sliceVol K t) =
        (Icc a b).indicator (sliceVol K) := by
      ext t; by_cases ht : t ∈ Icc a b <;> simp [ht]
    rw [hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]
  rw [← hlhs, h1, hrhs]

private lemma symmBody_sliceVol_even {d : ℕ} {K : Set (Space (d + 1))} (hK : SymmBody K) (t : ℝ) :
    sliceVol K (-t) = sliceVol K t := by
  have hset : slice0 K (-t) = (fun y : Space d => -y) '' slice0 K t := by
    ext y
    constructor
    · intro hy
      refine ⟨-y, ?_, neg_neg y⟩
      change (split0 d).symm (t, -y) ∈ K
      have hsym := hK.symm _ hy
      rw [← split0_symm_neg] at hsym
      simpa using hsym
    · rintro ⟨z, hz, rfl⟩
      change (split0 d).symm (-t, -z) ∈ K
      rw [split0_symm_neg]
      exact hK.symm _ hz
  rw [sliceVol, hset, vol, Measure.real,
    show ((fun y : Space d => -y) '' slice0 K t) = (-1 : ℝ) • slice0 K t by
      ext y; simp,
    Measure.addHaar_smul, Module.finrank_fin_fun]
  have h1 : |(-1 : ℝ) ^ d| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  rw [h1, ENNReal.ofReal_one, one_mul]
  rfl

private lemma symmBody_projMin_eq_neg_projMax {d : ℕ} {K : Set (Space (d + 1))} (hK : SymmBody K) :
    projMin K = -projMax K ∧ 0 < projMax K := by
  obtain ⟨hlt, ⟨xm, hxmK, hxm⟩, ⟨xM, hxMK, hxM⟩, hmem⟩ := convexBody_proj_bounds hK.toConvexBody
  have h1 : -projMax K ≤ projMin K := by
    have hneg : (-xm) 0 ≤ projMax K := (hmem (-xm) (hK.symm xm hxmK)).2
    simp only [Pi.neg_apply] at hneg
    linarith
  have h2 : projMin K ≤ -projMax K := by
    have hneg : projMin K ≤ (-xM) 0 := (hmem (-xM) (hK.symm xM hxMK)).1
    simp only [Pi.neg_apply] at hneg
    linarith
  have heq : projMin K = -projMax K := le_antisymm h2 h1
  exact ⟨heq, by linarith⟩

private lemma symmBody_sliceVol_antitoneOn {d : ℕ} (hd : 1 ≤ d) {K : Set (Space (d + 1))}
    (hK : SymmBody K) :
    AntitoneOn (sliceVol K) (Ici (0 : ℝ)) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_refl _
  have ht_pos : 0 < t := lt_of_le_of_lt hs hlt
  by_cases hvol0 : sliceVol K t = 0
  · rw [hvol0]; exact ENNReal.toReal_nonneg
  have hR := symmBody_projMin_eq_neg_projMax hK
  have htle : t ≤ projMax K := by
    by_contra hgt
    push Not at hgt
    have hemp : slice0 K t = ∅ := slice0_eq_empty_of_notMem_Icc hK.toConvexBody
      (fun h => not_le.mpr hgt h.2)
    exact hvol0 (by simp [sliceVol, hemp, vol])
  let θ : ℝ := (t + s) / (2 * t)
  have hθ0 : 0 < θ := div_pos (by linarith [hs.out]) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hcomb_t : (1 - θ) * (-t) + θ * t = s := by
    simp only [θ]; field_simp [ht_pos.ne']; ring
  have hsub : ((1 - θ) • slice0 K (-t)) + (θ • slice0 K t) ⊆ slice0 K s := by
    rintro _ ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
    change (split0 d).symm (s, (1 - θ) • y₁ + θ • y₂) ∈ K
    have hp : (s, (1 - θ) • y₁ + θ • y₂) = (1 - θ) • (-t, y₁) + θ • (t, y₂) := by
      apply Prod.ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; linarith [hcomb_t]
      · rfl
    rw [hp, split0_symm_linear]
    exact hK.convex hy₁ hy₂ h1θ.le hθ0.le (by ring)
  have hclosed_t : IsClosed (slice0 K t) :=
    hK.compact.isClosed.preimage (split0_symm_continuous.comp (continuous_const.prodMk continuous_id))
  have hclosed_nt : IsClosed (slice0 K (-t)) :=
    hK.compact.isClosed.preimage (split0_symm_continuous.comp (continuous_const.prodMk continuous_id))
  have hclosed_s : IsClosed (slice0 K s) :=
    hK.compact.isClosed.preimage (split0_symm_continuous.comp (continuous_const.prodMk continuous_id))
  have hfin : ∀ r : ℝ, volume (slice0 K r) ≠ ∞ := by
    intro r
    obtain ⟨R, hR⟩ := hK.compact.isBounded.subset_closedBall 0
    have hsub_ball : slice0 K r ⊆ Metric.closedBall (0 : Space d) R := fun y hy => by
      have hmem := hR hy
      rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
      rw [pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hmem)]
      intro i
      simpa [split0_symm_succ] using (norm_le_pi_norm ((split0 d).symm (r, y)) i.succ).trans hmem
    exact ((measure_mono hsub_ball).trans_lt measure_closedBall_lt_top).ne
  have hpos_t : 0 < sliceVol K t := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hvol0)
  have hpos_nt : 0 < sliceVol K (-t) := by rw [symmBody_sliceVol_even hK]; exact hpos_t
  have hVA : volume ((1 - θ) • slice0 K (-t)) = ENNReal.ofReal ((1 - θ) ^ d * sliceVol K (-t)) := by
    rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_nonneg (pow_nonneg h1θ.le _),
      ENNReal.ofReal_mul (pow_nonneg h1θ.le _), sliceVol, vol, Measure.real,
      ENNReal.ofReal_toReal (hfin (-t))]
  have hVB : volume (θ • slice0 K t) = ENNReal.ofReal (θ ^ d * sliceVol K t) := by
    rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_nonneg (pow_nonneg hθ0.le _),
      ENNReal.ofReal_mul (pow_nonneg hθ0.le _), sliceVol, vol, Measure.real,
      ENNReal.ofReal_toReal (hfin t)]
  have hBM := PDE.BrunnMinkowskiProof.brunn_minkowski_subset (by omega : 0 < d)
    (hclosed_nt.measurableSet.const_smul₀ _) (hclosed_t.measurableSet.const_smul₀ _)
    (by rw [hVA]; exact ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (pow_pos h1θ d) hpos_nt))
    (by rw [hVB]; exact ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (pow_pos hθ0 d) hpos_t))
    (by rw [hVA]; exact ENNReal.ofReal_ne_top)
    (by rw [hVB]; exact ENNReal.ofReal_ne_top)
    hclosed_s.measurableSet hsub
  have hVC : volume (slice0 K s) = ENNReal.ofReal (sliceVol K s) := (ENNReal.ofReal_toReal (hfin s)).symm
  have hsnn : 0 ≤ sliceVol K s := ENNReal.toReal_nonneg
  rw [hVA, hVB, hVC,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (pow_nonneg h1θ.le _) hpos_nt.le) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (pow_nonneg hθ0.le _) hpos_t.le) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hsnn (by positivity),
    ← ENNReal.ofReal_add (Real.rpow_nonneg (mul_nonneg (pow_nonneg h1θ.le _) hpos_nt.le) _)
      (Real.rpow_nonneg (mul_nonneg (pow_nonneg hθ0.le _) hpos_t.le) _),
    ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hsnn _)] at hBM
  rw [Real.mul_rpow (pow_nonneg h1θ.le _) hpos_nt.le, Real.mul_rpow (pow_nonneg hθ0.le _) hpos_t.le,
    one_div, Real.pow_rpow_inv_natCast h1θ.le (by omega),
    Real.pow_rpow_inv_natCast hθ0.le (by omega), symmBody_sliceVol_even hK] at hBM
  have hrpow_le : (sliceVol K t) ^ (d : ℝ)⁻¹ ≤ (sliceVol K s) ^ (d : ℝ)⁻¹ := by linarith
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hpos_t.le _) hrpow_le d
  rwa [Real.rpow_inv_natCast_pow hpos_t.le (by omega),
    Real.rpow_inv_natCast_pow hsnn (by omega)] at hpow

/-! ### 1D Chebyshev Inequalities for Antitone Densities -/

private lemma antitone_second_moment_le {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ}
    (hanti : AntitoneOn φ (Icc 0 R)) (hint : IntegrableOn φ (Icc 0 R) volume) :
    3 * (∫ t in (0 : ℝ)..R, t ^ 2 * φ t) ≤ R ^ 2 * (∫ t in (0 : ℝ)..R, φ t) := by
  let s0 : ℝ := R / Real.sqrt 3
  have hs0_mem : s0 ∈ Icc (0 : ℝ) R := by
    refine ⟨div_nonneg hR.le (Real.sqrt_nonneg 3), ?_⟩
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  have hsq : s0 ^ 2 = R ^ 2 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  let c : ℝ := φ s0
  have hint_t2 : IntegrableOn (fun t : ℝ => t ^ 2 * φ t) (Icc 0 R) volume := by
    have hb : ∀ t ∈ Icc (0 : ℝ) R, ‖t ^ 2 * φ t‖ ≤ R ^ 2 * ‖φ t‖ := fun t ht => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [ht.1, ht.2]) (norm_nonneg _)
    exact (hint.norm.const_mul (R ^ 2)).mono'
      (((continuous_pow 2).aestronglyMeasurable.restrict).mul hint.aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hb))
  have hint_w : IntervalIntegrable (fun t : ℝ => (R ^ 2 - 3 * t ^ 2) * (φ t - c)) volume 0 R := by
    have h1 : IntervalIntegrable (fun t : ℝ => R ^ 2 * φ t) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr (hint.const_mul (R ^ 2))
    have h2 : IntervalIntegrable (fun t : ℝ => 3 * (t ^ 2 * φ t)) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr (hint_t2.const_mul 3)
    have h3 : IntervalIntegrable (fun t : ℝ => (R ^ 2 - 3 * t ^ 2) * c) volume 0 R :=
      (by fun_prop : Continuous fun t : ℝ => (R ^ 2 - 3 * t ^ 2) * c).intervalIntegrable 0 R
    have heq : (fun t : ℝ => (R ^ 2 - 3 * t ^ 2) * (φ t - c)) =
        fun t => (R ^ 2 * φ t - 3 * (t ^ 2 * φ t)) - (R ^ 2 - 3 * t ^ 2) * c := by
      ext t; ring
    rw [heq]; exact (h1.sub h2).sub h3
  have hnn : ∀ t ∈ Icc (0 : ℝ) R, 0 ≤ (R ^ 2 - 3 * t ^ 2) * (φ t - c) := by
    intro t ht
    rcases le_total t s0 with hle | hge
    · have h1 : 0 ≤ R ^ 2 - 3 * t ^ 2 := by
        have ht2 : t ^ 2 ≤ s0 ^ 2 := sq_le_sq' (by linarith [ht.1, hs0_mem.1]) hle
        linarith [hsq]
      have h2 : 0 ≤ φ t - c := sub_nonneg.mpr (hanti ht hs0_mem hle)
      exact mul_nonneg h1 h2
    · have h1 : R ^ 2 - 3 * t ^ 2 ≤ 0 := by
        have ht2 : s0 ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [ht.1, hs0_mem.1]) hge
        linarith [hsq]
      have h2 : φ t - c ≤ 0 := sub_nonpos.mpr (hanti hs0_mem ht hge)
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  have hpos_int : 0 ≤ ∫ t in (0 : ℝ)..R, (R ^ 2 - 3 * t ^ 2) * (φ t - c) :=
    intervalIntegral.integral_nonneg hR.le fun t ht => hnn t ht
  have hzero : (∫ t in (0 : ℝ)..R, (R ^ 2 - 3 * t ^ 2) * c) = 0 := by
    rw [intervalIntegral.integral_mul_const]
    have hsub : (∫ t in (0 : ℝ)..R, (R ^ 2 - 3 * t ^ 2)) =
        (∫ _t in (0 : ℝ)..R, R ^ 2) - 3 * (∫ t in (0 : ℝ)..R, t ^ 2) := by
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ => R ^ 2) (g := fun t : ℝ => 3 * t ^ 2)
        (continuous_const.intervalIntegrable 0 R)
        ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 R),
        intervalIntegral.integral_const_mul]
    rw [hsub, intervalIntegral.integral_const, integral_pow]
    simp only [smul_eq_mul, sub_zero]
    ring
  have hsplit : (∫ t in (0 : ℝ)..R, (R ^ 2 - 3 * t ^ 2) * (φ t - c)) =
      R ^ 2 * (∫ t in (0 : ℝ)..R, φ t) - 3 * (∫ t in (0 : ℝ)..R, t ^ 2 * φ t) := by
    have h1 : IntervalIntegrable (fun t : ℝ => R ^ 2 * φ t) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr (hint.const_mul (R ^ 2))
    have h2 : IntervalIntegrable (fun t : ℝ => 3 * (t ^ 2 * φ t)) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr (hint_t2.const_mul 3)
    have h3 : IntervalIntegrable (fun t : ℝ => (R ^ 2 - 3 * t ^ 2) * c) volume 0 R :=
      (by fun_prop : Continuous fun t : ℝ => (R ^ 2 - 3 * t ^ 2) * c).intervalIntegrable 0 R
    have heq : (fun t : ℝ => (R ^ 2 - 3 * t ^ 2) * (φ t - c)) =
        fun t => (R ^ 2 * φ t - 3 * (t ^ 2 * φ t)) - (R ^ 2 - 3 * t ^ 2) * c := by
      ext t; ring
    rw [heq, intervalIntegral.integral_sub (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hzero, sub_zero]
  linarith

/-- Equality case of Chebyshev A: if `φ` is continuous on `(0, R)` and antitone on `[0, R]` with
`3 * ∫_0^R t^2 φ(t) = R^2 * ∫_0^R φ(t)`, then `φ` is constant on `(0, R)`. -/
private lemma antitone_second_moment_eq_const {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ}
    (hanti : AntitoneOn φ (Icc 0 R)) (hcont : ContinuousOn φ (Ioo 0 R))
    (hint : IntegrableOn φ (Icc 0 R) volume)
    (heq : 3 * (∫ t in (0 : ℝ)..R, t ^ 2 * φ t) = R ^ 2 * (∫ t in (0 : ℝ)..R, φ t)) :
    ∀ t ∈ Ioo (0 : ℝ) R, φ t = φ (R / Real.sqrt 3) := by
  let s0 : ℝ := R / Real.sqrt 3
  have hs0_mem : s0 ∈ Icc (0 : ℝ) R := by
    refine ⟨div_nonneg hR.le (Real.sqrt_nonneg 3), ?_⟩
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  have hsq : s0 ^ 2 = R ^ 2 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  let c : ℝ := φ s0
  let ψ : ℝ → ℝ := fun t => (R ^ 2 - 3 * t ^ 2) * (φ t - c)
  have hψ_nn : ∀ t ∈ Icc (0 : ℝ) R, 0 ≤ ψ t := by
    intro t ht
    rcases le_total t s0 with hle | hge
    · exact mul_nonneg (by have := sq_le_sq' (by linarith [ht.1, hs0_mem.1]) hle; linarith [hsq])
        (sub_nonneg.mpr (hanti ht hs0_mem hle))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (by have := sq_le_sq' (by linarith [ht.1, hs0_mem.1]) hge; linarith [hsq])
        (sub_nonpos.mpr (hanti hs0_mem ht hge))
  have hint_t2 : IntegrableOn (fun t : ℝ => t ^ 2 * φ t) (Icc 0 R) volume := by
    have hb : ∀ t ∈ Icc (0 : ℝ) R, ‖t ^ 2 * φ t‖ ≤ R ^ 2 * ‖φ t‖ := fun t ht => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [ht.1, ht.2]) (norm_nonneg _)
    exact (hint.norm.const_mul (R ^ 2)).mono'
      (((continuous_pow 2).aestronglyMeasurable.restrict).mul hint.aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hb))
  have hψ_int0 : (∫ t in (0 : ℝ)..R, ψ t) = 0 := by
    have h1 : IntervalIntegrable (fun t : ℝ => R ^ 2 * φ t) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr (hint.const_mul (R ^ 2))
    have h2 : IntervalIntegrable (fun t : ℝ => 3 * (t ^ 2 * φ t)) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr (hint_t2.const_mul 3)
    have h3 : IntervalIntegrable (fun t : ℝ => (R ^ 2 - 3 * t ^ 2) * c) volume 0 R :=
      (by fun_prop : Continuous fun t : ℝ => (R ^ 2 - 3 * t ^ 2) * c).intervalIntegrable 0 R
    have hzero : (∫ t in (0 : ℝ)..R, (R ^ 2 - 3 * t ^ 2) * c) = 0 := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub (f := fun _ : ℝ => R ^ 2) (g := fun t : ℝ => 3 * t ^ 2)
          (continuous_const.intervalIntegrable 0 R)
          ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 R),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_pow]
      simp only [smul_eq_mul, sub_zero]; ring
    have hfun : ψ = fun t => (R ^ 2 * φ t - 3 * (t ^ 2 * φ t)) - (R ^ 2 - 3 * t ^ 2) * c := by
      ext t; simp only [ψ]; ring
    rw [hfun, intervalIntegral.integral_sub (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hzero, sub_zero]
    linarith
  have hψ_int : IntegrableOn ψ (Icc 0 R) volume := by
    have h1 : IntegrableOn (fun t : ℝ => R ^ 2 * φ t) (Icc 0 R) volume := hint.const_mul (R ^ 2)
    have h2 : IntegrableOn (fun t : ℝ => 3 * (t ^ 2 * φ t)) (Icc 0 R) volume := hint_t2.const_mul 3
    have h3 : IntegrableOn (fun t : ℝ => (R ^ 2 - 3 * t ^ 2) * c) (Icc 0 R) volume :=
      (by fun_prop : Continuous fun t : ℝ => (R ^ 2 - 3 * t ^ 2) * c).continuousOn.integrableOn_compact
        isCompact_Icc
    have hfun : ψ = fun t => (R ^ 2 * φ t - 3 * (t ^ 2 * φ t)) - (R ^ 2 - 3 * t ^ 2) * c := by
      ext t; simp only [ψ]; ring
    rw [hfun]; exact (h1.sub h2).sub h3
  have hψ_cont : ContinuousOn ψ (Ioo 0 R) :=
    ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousOn).mul
      (hcont.sub continuousOn_const)
  -- Hence `ψ t = 0` for every `t ∈ Ioo 0 R`
  have hψ_zero : ∀ t ∈ Ioo (0 : ℝ) R, ψ t = 0 := by
    intro t ht
    by_contra hne
    have hpos : 0 < ψ t := lt_of_le_of_ne (hψ_nn t (Ioo_subset_Icc_self ht)) (Ne.symm hne)
    have hcontAt : ContinuousAt ψ t := hψ_cont.continuousAt (isOpen_Ioo.mem_nhds ht)
    obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.mp hcontAt (ψ t / 2) (half_pos hpos)
    let ε := min (δ / 2) (min (t / 2) ((R - t) / 2))
    have hε : 0 < ε := lt_min (half_pos hδ) (lt_min (half_pos ht.1) (half_pos (sub_pos.mpr ht.2)))
    have hsub : Icc (t - ε) (t + ε) ⊆ Icc (0 : ℝ) R := fun s hs =>
      ⟨by linarith [hs.1, min_le_right (δ / 2) (min (t / 2) ((R - t) / 2)),
        min_le_left (t / 2) ((R - t) / 2)],
       by linarith [hs.2, min_le_right (δ / 2) (min (t / 2) ((R - t) / 2)),
        min_le_right (t / 2) ((R - t) / 2)]⟩
    have hlb : ∀ s ∈ Icc (t - ε) (t + ε), ψ t / 2 ≤ ψ s := fun s hs => by
      have hd : dist s t < δ := by
        rw [Real.dist_eq, abs_lt]
        have hεd : ε ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith [hs.1, hs.2, hδ]
      have hval := hδball hd
      rw [Real.dist_eq] at hval
      linarith [(abs_lt.mp hval).1]
    have hle1 : (ψ t / 2) * (2 * ε) ≤ ∫ s in Icc (t - ε) (t + ε), ψ s := by
      have hc : IntegrableOn (fun _ : ℝ => ψ t / 2) (Icc (t - ε) (t + ε)) volume :=
        continuousOn_const.integrableOn_compact isCompact_Icc
      have hm := setIntegral_mono_on hc (hψ_int.mono_set hsub) measurableSet_Icc hlb
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)] at hm
      linarith
    have hle2 : (∫ s in Icc (t - ε) (t + ε), ψ s) ≤ ∫ s in Icc (0 : ℝ) R, ψ s :=
      setIntegral_mono_set hψ_int ((ae_restrict_iff' measurableSet_Icc).mpr
        (Eventually.of_forall hψ_nn))
        (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]))
    have hIcc_zero : (∫ s in Icc (0 : ℝ) R, ψ s) = 0 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR.le, hψ_int0]
    nlinarith [mul_pos (half_pos hpos) (mul_pos two_pos hε)]
  intro t ht
  by_cases hts : t = s0
  · rw [hts]
  · have hfac : R ^ 2 - 3 * t ^ 2 ≠ 0 := by
      intro h0
      have ht2 : t ^ 2 = s0 ^ 2 := by linarith [hsq]
      have habs : |t| = |s0| := by rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, ht2]
      rw [abs_of_pos ht.1, abs_of_pos (div_pos hR (Real.sqrt_pos.mpr (by norm_num)))] at habs
      exact hts habs
    have hmul : (R ^ 2 - 3 * t ^ 2) * (φ t - c) = 0 := hψ_zero t ht
    have hsub0 : φ t - c = 0 := (mul_eq_zero.mp hmul).resolve_left hfac
    linarith

/-- Chebyshev Inequality B: tail bound for an antitone density `g` on `[0, 1]` with `∫_0^1 g = 1`. -/
private lemma antitone_tail_lower {g : ℝ → ℝ} (hanti : AntitoneOn g (Icc 0 1))
    (hint : IntegrableOn g (Icc 0 1) volume)
    (hmass : (∫ s in (0 : ℝ)..1, g s) = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    1 - t - (1 - 3 * (∫ s in (0 : ℝ)..1, s ^ 2 * g s)) ≤ ∫ s in t..1, g s := by
  have hint_t2 : IntegrableOn (fun s : ℝ => s ^ 2 * g s) (Icc 0 1) volume := by
    have hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖s ^ 2 * g s‖ ≤ 1 * ‖g s‖ := fun s hs => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s), one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [hs.1, hs.2])
    exact (hint.norm.const_mul 1).mono'
      (((continuous_pow 2).aestronglyMeasurable.restrict).mul hint.aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hb))
  let s1 : ℝ := min t (Real.sqrt (t / 3))
  let s2 : ℝ := max t (Real.sqrt ((1 + t) / 3))
  have hs1_nn : 0 ≤ s1 := le_min ht0.le (Real.sqrt_nonneg _)
  have hs1_le_t : s1 ≤ t := min_le_left _ _
  have ht_le_s2 : t ≤ s2 := le_max_left _ _
  have hs2_le_1 : s2 ≤ 1 := max_le ht1.le (by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith))
  have hs1_mem : s1 ∈ Icc (0 : ℝ) 1 := ⟨hs1_nn, hs1_le_t.trans ht1.le⟩
  have hs2_mem : s2 ∈ Icc (0 : ℝ) 1 := ⟨ht0.le.trans ht_le_s2, hs2_le_1⟩
  have hg_ord : g s2 ≤ g s1 := hanti hs1_mem hs2_mem (hs1_le_t.trans ht_le_s2)
  have hint0t : IntegrableOn g (Icc 0 t) volume := hint.mono_set (Icc_subset_Icc_right ht1.le)
  have hintt1 : IntegrableOn g (Icc t 1) volume := hint.mono_set (Icc_subset_Icc_left ht0.le)
  have hint0t2 : IntegrableOn (fun s : ℝ => s ^ 2 * g s) (Icc 0 t) volume :=
    hint_t2.mono_set (Icc_subset_Icc_right ht1.le)
  have hintt12 : IntegrableOn (fun s : ℝ => s ^ 2 * g s) (Icc t 1) volume :=
    hint_t2.mono_set (Icc_subset_Icc_left ht0.le)
  -- On the first interval `[0, t]`: `∫_0^t (t - 3 s^2) * (g s - g s1) ≥ 0`
  have hpiece1 : g s1 * (t ^ 2 - t ^ 3) ≤
      t * (∫ s in (0 : ℝ)..t, g s) - 3 * (∫ s in (0 : ℝ)..t, s ^ 2 * g s) := by
    have hnn : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ (t - 3 * s ^ 2) * (g s - g s1) := fun s hs => by
      rcases le_or_gt s s1 with hle | hgt
      · have hs_le : s ≤ Real.sqrt (t / 3) := hle.trans (min_le_right _ _)
        have hsq : s ^ 2 ≤ t / 3 := by
          have := sq_le_sq' (by linarith [hs.1, Real.sqrt_nonneg (t / 3)]) hs_le
          rwa [Real.sq_sqrt (by linarith)] at this
        exact mul_nonneg (by linarith) (sub_nonneg.mpr (hanti ⟨hs.1, hs.2.trans ht1.le⟩ hs1_mem hle))
      · have hs1_lt_t : s1 < t := hgt.trans_le hs.2
        have hs1_eq : s1 = Real.sqrt (t / 3) :=
          min_eq_right (le_of_lt (lt_of_not_ge fun h => not_le.mpr hs1_lt_t (le_min (le_refl t) h)))
        have hsq : t / 3 ≤ s ^ 2 := by
          have := sq_le_sq' (by linarith [hs1_nn, hs.1]) (hs1_eq ▸ hgt.le)
          rwa [Real.sq_sqrt (by linarith)] at this
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (sub_nonpos.mpr (hanti hs1_mem ⟨hs.1, hs.2.trans ht1.le⟩ hgt.le))
    have hpos : 0 ≤ ∫ s in (0 : ℝ)..t, (t - 3 * s ^ 2) * (g s - g s1) :=
      intervalIntegral.integral_nonneg ht0.le hnn
    have h1 : IntervalIntegrable (fun s : ℝ => t * g s) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht0.le).mpr (hint0t.const_mul t)
    have h2 : IntervalIntegrable (fun s : ℝ => 3 * (s ^ 2 * g s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht0.le).mpr (hint0t2.const_mul 3)
    have h3 : IntervalIntegrable (fun s : ℝ => (t - 3 * s ^ 2) * g s1) volume 0 t :=
      (by fun_prop : Continuous fun s : ℝ => (t - 3 * s ^ 2) * g s1).intervalIntegrable 0 t
    have heq : (fun s : ℝ => (t - 3 * s ^ 2) * (g s - g s1)) =
        fun s => (t * g s - 3 * (s ^ 2 * g s)) - (t - 3 * s ^ 2) * g s1 := by ext s; ring
    have hval3 : (∫ s in (0 : ℝ)..t, (t - 3 * s ^ 2) * g s1) = g s1 * (t ^ 2 - t ^ 3) := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub (f := fun _ : ℝ => t) (g := fun s : ℝ => 3 * s ^ 2)
          (continuous_const.intervalIntegrable 0 t)
          ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 t),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_pow]
      simp only [smul_eq_mul, sub_zero]; ring
    rw [heq, intervalIntegral.integral_sub (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hval3] at hpos
    linarith
  -- On the second interval `[t, 1]`: `∫_t^1 (1 + t - 3 s^2) * (g s - g s2) ≥ 0`
  have hpiece2 : g s2 * (t ^ 3 - t ^ 2) ≤
      (1 + t) * (∫ s in t..1, g s) - 3 * (∫ s in t..1, s ^ 2 * g s) := by
    have hnn : ∀ s ∈ Icc t 1, 0 ≤ (1 + t - 3 * s ^ 2) * (g s - g s2) := fun s hs => by
      rcases lt_or_ge s s2 with hlt | hge
      · have hs2_eq : s2 = Real.sqrt ((1 + t) / 3) := by
          have : t < s2 := hs.1.trans_lt hlt
          exact max_eq_right (le_of_lt (lt_of_not_ge fun h => not_le.mpr this (max_le (le_refl t) h)))
        have hsq : s ^ 2 ≤ (1 + t) / 3 := by
          have := sq_le_sq' (by linarith [ht0, hs.1, Real.sqrt_nonneg ((1 + t) / 3)]) (hs2_eq ▸ hlt.le)
          rwa [Real.sq_sqrt (by linarith)] at this
        exact mul_nonneg (by linarith) (sub_nonneg.mpr (hanti ⟨ht0.le.trans hs.1, hs.2⟩ hs2_mem hlt.le))
      · have hs_ge : Real.sqrt ((1 + t) / 3) ≤ s := (le_max_right _ _).trans hge
        have hsq : (1 + t) / 3 ≤ s ^ 2 := by
          have := sq_le_sq' (by linarith [ht0, hs.1, Real.sqrt_nonneg ((1 + t) / 3)]) hs_ge
          rwa [Real.sq_sqrt (by linarith)] at this
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (sub_nonpos.mpr (hanti hs2_mem ⟨ht0.le.trans hs.1, hs.2⟩ hge))
    have hpos : 0 ≤ ∫ s in t..1, (1 + t - 3 * s ^ 2) * (g s - g s2) :=
      intervalIntegral.integral_nonneg ht1.le hnn
    have h1 : IntervalIntegrable (fun s : ℝ => (1 + t) * g s) volume t 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht1.le).mpr (hintt1.const_mul (1 + t))
    have h2 : IntervalIntegrable (fun s : ℝ => 3 * (s ^ 2 * g s)) volume t 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht1.le).mpr (hintt12.const_mul 3)
    have h3 : IntervalIntegrable (fun s : ℝ => (1 + t - 3 * s ^ 2) * g s2) volume t 1 :=
      (by fun_prop : Continuous fun s : ℝ => (1 + t - 3 * s ^ 2) * g s2).intervalIntegrable t 1
    have heq : (fun s : ℝ => (1 + t - 3 * s ^ 2) * (g s - g s2)) =
        fun s => ((1 + t) * g s - 3 * (s ^ 2 * g s)) - (1 + t - 3 * s ^ 2) * g s2 := by ext s; ring
    have hval3 : (∫ s in t..1, (1 + t - 3 * s ^ 2) * g s2) = g s2 * (t ^ 3 - t ^ 2) := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub (f := fun _ : ℝ => 1 + t) (g := fun s : ℝ => 3 * s ^ 2)
          (continuous_const.intervalIntegrable t 1)
          ((continuous_const.mul (continuous_pow 2)).intervalIntegrable t 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_pow]
      simp only [smul_eq_mul]; ring
    rw [heq, intervalIntegral.integral_sub (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hval3] at hpos
    linarith
  have hadd_g : (∫ s in (0 : ℝ)..t, g s) + (∫ s in t..1, g s) = 1 := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht0.le).mpr hint0t)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht1.le).mpr hintt1), hmass]
  have hadd_t2 : (∫ s in (0 : ℝ)..t, s ^ 2 * g s) + (∫ s in t..1, s ^ 2 * g s) =
      ∫ s in (0 : ℝ)..1, s ^ 2 * g s :=
    intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht0.le).mpr hint0t2)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht1.le).mpr hintt12)
  have hsum_nn : 0 ≤ g s1 * (t ^ 2 - t ^ 3) + g s2 * (t ^ 3 - t ^ 2) := by
    have hfac : g s1 * (t ^ 2 - t ^ 3) + g s2 * (t ^ 3 - t ^ 2) =
        (g s1 - g s2) * (t ^ 2 * (1 - t)) := by ring
    rw [hfac]
    exact mul_nonneg (sub_nonneg.mpr hg_ord) (mul_nonneg (sq_nonneg t) (by linarith))
  have hlin : t * (∫ s in (0 : ℝ)..t, g s) + (1 + t) * (∫ s in t..1, g s) =
      t + ∫ s in t..1, g s := by nlinarith [hadd_g]
  linarith

/-! ## Section 3: Small `a` Regime Using `Inputs.Goel278D_Local` -/

/-- Vertex-box inclusion: if `A ⊆ cube k` is a `SymmBody` with `missingFrac A < s ^ k` and
`0 < s ≤ 1 / 2`, then `dilate (1 - 2 * s) (cube k) ⊆ A`. -/
private lemma dilate_cube_subset_of_missingFrac_lt {k : ℕ} {A : Set (Space k)}
    (hA : SymmBody A) (hsub : A ⊆ cube k) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2)
    (hmiss : missingFrac A < s ^ k) :
    dilate (1 - 2 * s) (cube k) ⊆ A := by
  intro y hy
  by_contra hyA
  obtain ⟨u, hu_norm, c, huA, huy⟩ := exists_unit_dot_sep hA.convex hA.compact.isClosed
    ⟨0, symmBody_zero_mem hA⟩ hyA
  -- Build the corner box C around vertex v_j = sign(u_j)
  let box : Fin k → Set ℝ := fun j => if 0 ≤ u j then Icc (1 - 2 * s) 1 else Icc (-1) (-1 + 2 * s)
  let C : Set (Space k) := Set.univ.pi box
  have hC_sub : C ⊆ cube k := by
    intro x hx
    rw [Witnesses.cube_eq_pi, mem_univ_pi]
    intro j
    have hj := hx j (mem_univ j)
    by_cases hu : 0 ≤ u j
    · simp only [box, hu, ↓reduceIte, mem_Icc] at hj; exact ⟨by linarith, hj.2⟩
    · simp only [box, hu, ↓reduceIte, mem_Icc] at hj; exact ⟨hj.1, by linarith⟩
  have hC_vol : vol C = (2 * s) ^ k := by
    rw [vol, Measure.real, MeasureTheory.volume_pi_pi]
    have hterm : ∀ j : Fin k, volume (box j) = ENNReal.ofReal (2 * s) := fun j => by
      by_cases hu : 0 ≤ u j
      · simp only [box, hu, ↓reduceIte, Real.volume_Icc]; congr 1; ring
      · simp only [box, hu, ↓reduceIte, Real.volume_Icc]; congr 1; ring
    simp_rw [hterm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by linarith : (0 : ℝ) ≤ 2 * s),
      ENNReal.toReal_ofReal (by positivity)]
  have hC_meets : (C ∩ A).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint C A := Set.disjoint_iff_inter_eq_empty.mpr hemp
    have hAm : MeasurableSet A := hA.compact.isClosed.measurableSet
    have hCm : MeasurableSet C := MeasurableSet.univ_pi fun j => by
      by_cases hu : 0 ≤ u j <;> simp [box, hu, measurableSet_Icc]
    have hsum : volume C + volume A ≤ volume (cube k) := by
      rw [← measure_union hdisj hAm]
      exact measure_mono (union_subset hC_sub hsub)
    have hfinQ : volume (cube k) ≠ ∞ := (Witnesses.cube_symmBody k).compact.measure_lt_top.ne
    have hfinC : volume C ≠ ∞ := (measure_mono hC_sub |>.trans_lt (Witnesses.cube_symmBody k).compact.measure_lt_top).ne
    have hfinA : volume A ≠ ∞ := hA.compact.measure_lt_top.ne
    have hreal : vol C + vol A ≤ vol (cube k) := by
      rw [vol, vol, vol, Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_add hfinC hfinA]
      exact ENNReal.toReal_mono hfinQ hsum
    rw [hC_vol, Witnesses.vol_cube] at hreal
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hvf : (2 * s) ^ k / (2 : ℝ) ^ k = s ^ k := by rw [mul_pow]; field_simp [h2pos.ne']
    have hle : s ^ k ≤ missingFrac A := by
      rw [missingFrac, volFrac]
      have hdiv : (2 * s) ^ k / (2 : ℝ) ^ k + vol A / (2 : ℝ) ^ k ≤ 1 := by
        rw [← add_div, div_le_one h2pos]; exact hreal
      linarith
    linarith
  obtain ⟨xv, hxvC, hxvA⟩ := hC_meets
  obtain ⟨z, hzQ, rfl⟩ := hy
  have hdot_y : dot u ((1 - 2 * s) • z) ≤ (1 - 2 * s) * ∑ j : Fin k, |u j| := by
    rw [dot_smul_right, dot]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by linarith)
    rw [Witnesses.cube_eq_pi, mem_univ_pi] at hzQ
    have hzj : |z j| ≤ 1 := abs_le.mpr (hzQ j)
    calc u j * z j ≤ |u j * z j| := le_abs_self _
      _ = |u j| * |z j| := abs_mul _ _
      _ ≤ |u j| * 1 := mul_le_mul_of_nonneg_left hzj (abs_nonneg _)
      _ = |u j| := mul_one _
  have hdot_xv : (1 - 2 * s) * ∑ j : Fin k, |u j| ≤ dot u xv := by
    rw [dot, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj := hxvC j (mem_univ j)
    by_cases hu : 0 ≤ u j
    · simp only [box, hu, ↓reduceIte, mem_Icc] at hj
      rw [abs_of_nonneg hu]
      nlinarith [hj.1]
    · simp only [box, hu, ↓reduceIte, mem_Icc] at hj
      push Not at hu
      rw [abs_of_neg hu]
      nlinarith [hj.2]
  linarith [huA xv hxvA]

/-- Given `Inputs.Goel278D_Local`, for each `k ≥ 2` some `a_k > 0` makes `(volFrac A)^2 * missingFrac A ≤ missingTrace A` hold for symmetric convex bodies `A ⊆ cube k` with `missingFrac A ≤ a_k`. -/
private lemma small_missingFrac_bound (hL : Inputs.Goel278D_Local) (k : ℕ) (hk : 2 ≤ k) :
    ∃ ak : ℝ, 0 < ak ∧ ∀ (A : Set (Space k)), SymmBody A → A ⊆ cube k →
      missingFrac A ≤ ak → (volFrac A) ^ 2 * missingFrac A ≤ missingTrace A := by
  obtain ⟨cL, hcL, hLocal⟩ := hL
  let s0 : ℝ := 1 / (4000000 * (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hs0_pos : 0 < s0 := by positivity
  have hs0_half : s0 ≤ 1 / 2 := by
    dsimp only [s0]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  let ak : ℝ := min (s0 ^ k / 2) (1 / (128 * (k : ℝ) ^ 2))
  have hak_pos : 0 < ak := lt_min (half_pos (pow_pos hs0_pos k)) (by positivity)
  refine ⟨ak, hak_pos, fun A hA hsub ha_le => ?_⟩
  set p := volFrac A
  set a := missingFrac A
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hp_pos : 0 < p := div_pos hA.vol_pos h2pos
  have hp_le1 : p ≤ 1 := by
    rw [show p = vol A / (2 : ℝ) ^ k from rfl, div_le_one h2pos, ← Witnesses.vol_cube k]
    exact ENNReal.toReal_mono (Witnesses.cube_symmBody k).compact.measure_lt_top.ne (measure_mono hsub)
  have ha_nn : 0 ≤ a := by rw [show a = 1 - p from rfl]; linarith
  have ha_lt_sk : a < s0 ^ k := lt_of_le_of_lt (ha_le.trans (min_le_left _ _))
    (half_lt_self (pow_pos hs0_pos k))
  have ha_le_128 : a ≤ 1 / (128 * (k : ℝ) ^ 2) := ha_le.trans (min_le_right _ _)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ha_le_half : a ≤ 1 / 2 := by
    have h1 : 1 / (128 * (k : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    exact ha_le_128.trans h1
  have hp_ge_half : 1 / 2 ≤ p := by linarith [show a = 1 - p from rfl]
  -- Step 1: `bmDist A ≤ 1 + 1 / (1000000 * k)` via vertex box
  have hdil : dilate (1 - 2 * s0) (cube k) ⊆ A :=
    dilate_cube_subset_of_missingFrac_lt hA hsub hs0_pos hs0_half ha_lt_sk
  have h12s0 : 0 < 1 - 2 * s0 := by
    have : 2 * s0 < 1 := by
      dsimp only [s0]; rw [show 2 * (1 / (4000000 * (k : ℝ))) = 1 / (2000000 * (k : ℝ)) by ring,
        div_lt_one (by positivity)]; linarith
    linarith
  have hbm_feas : bmFeasible A (1 - 2 * s0)⁻¹ := by
    have hid : (LinearEquiv.refl ℝ (Space k) : Space k → Space k) '' A = A := by ext x; simp
    refine ⟨(one_le_inv₀ h12s0).mpr (by linarith), LinearEquiv.refl ℝ (Space k), ?_, ?_⟩
    · rw [hid, inv_inv]; exact hdil
    · rw [hid]; exact hsub
  have hbm_bdd : BddBelow {r | bmFeasible A r} := ⟨1, fun r hr => hr.1⟩
  have hbm_le : bmDist A ≤ 1 + 1 / (1000000 * (k : ℝ)) := by
    calc bmDist A ≤ (1 - 2 * s0)⁻¹ := csInf_le hbm_bdd hbm_feas
      _ ≤ 1 + 1 / (1000000 * (k : ℝ)) := by
        rw [inv_le_iff_one_le_mul₀' h12s0]
        dsimp only [s0]
        have hden : 0 < (k : ℝ) := hk_pos
        field_simp [hden.ne']
        nlinarith
  -- Step 2: `0 ≤ gap (unif A)` from `hL`
  have hdist_nn : 0 ≤ distCube (unif A) := by
    rw [distCube]
    refine le_ciInf fun F => ?_
    unfold tv
    exact div_nonneg (integral_nonneg fun x => abs_nonneg _) (by norm_num)
  have hgap_nn : 0 ≤ gap (unif A) :=
    (mul_nonneg hcL.le hdist_nn).trans (hLocal k hk A hA hbm_le)
  -- Step 3: Entrywise bound on `M = 3 • cov (unif A)`
  let S : Mat k := cov (unif A)
  let M : Mat k := (3 : ℝ) • S
  have hS_pd : S.PosDef := symmBody_cov_posDef hA
  have hM_pd : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian]; ext i j
      have h := congrFun (congrFun hS_pd.isHermitian.eq i) j
      simp only [M, Matrix.conjTranspose_apply, Matrix.smul_apply, star_trivial, smul_eq_mul] at h ⊢
      rw [h]
    · have hvpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hS_pd).2 hv
      simp only [M, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_trivial] at hvpos ⊢
      linarith
  have hKm : MeasurableSet A := hA.compact.isClosed.measurableSet
  have hQm : MeasurableSet (cube k) := (Witnesses.cube_symmBody k).compact.isClosed.measurableSet
  have hM_entry : ∀ i j : Fin k, |M i j - (1 : Mat k) i j| ≤ 8 * a := by
    intro i j
    have hcont_ij : Continuous (fun x : Space k => x i * x j) :=
      (continuous_apply i).mul (continuous_apply j)
    have hintQ : IntegrableOn (fun x : Space k => x i * x j) (cube k) volume :=
      hcont_ij.continuousOn.integrableOn_compact (Witnesses.cube_symmBody k).compact
    have hintA : IntegrableOn (fun x : Space k => x i * x j) A volume := hintQ.mono_set hsub
    have hsplit_int : (∫ x in A, x i * x j) + (∫ x in cube k \ A, x i * x j) =
        ∫ x in cube k, x i * x j := by
      have hdisj : Disjoint A (cube k \ A) := disjoint_sdiff_self_right
      rw [← setIntegral_union hdisj (hQm.diff hKm) hintA (hintQ.mono_set sdiff_subset),
        union_sdiff_cancel hsub]
    have hcube_ij : (∫ x in cube k, x i * x j) = (2 : ℝ) ^ k / 3 * ((1 : Mat k) i j) := by
      have hc := congrFun (congrFun (cov_cube k) i) j
      simp only [cov, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at hc
      have hfun : (fun x : Space k => x i * x j * unif (cube k) x) =
          (cube k).indicator (fun x => x i * x j * ((2 : ℝ) ^ k)⁻¹) := by
        ext x; by_cases hx : x ∈ cube k <;> simp [unif, hx, Witnesses.vol_cube]
      rw [hfun, integral_indicator hQm, integral_mul_const] at hc
      have h2ne : (2 : ℝ) ^ k ≠ 0 := h2pos.ne'
      calc ∫ x in cube k, x i * x j
          = ((∫ x in cube k, x i * x j) * ((2 : ℝ) ^ k)⁻¹) * (2 : ℝ) ^ k := by field_simp [h2ne]
        _ = (1 / 3 * (1 : Mat k) i j) * (2 : ℝ) ^ k := by rw [hc]
        _ = (2 : ℝ) ^ k / 3 * (1 : Mat k) i j := by ring
    have hA_ij : S i j = (vol A)⁻¹ * ∫ x in A, x i * x j := by
      change (∫ x : Space k, x i * x j * unif A x) = (vol A)⁻¹ * ∫ x in A, x i * x j
      have hfun : (fun x : Space k => x i * x j * unif A x) =
          A.indicator (fun x => x i * x j * (vol A)⁻¹) := by
        ext x; by_cases hx : x ∈ A <;> simp [unif, hx]
      rw [hfun, integral_indicator hKm, integral_mul_const, mul_comm]
    have hvol_diff : vol (cube k \ A) = (2 : ℝ) ^ k * a := by
      have hdisj : Disjoint A (cube k \ A) := disjoint_sdiff_self_right
      have hsum : volume A + volume (cube k \ A) = volume (cube k) := by
        rw [← measure_union hdisj (hQm.diff hKm), union_sdiff_cancel hsub]
      have hfinD : volume (cube k \ A) ≠ ∞ :=
        ((measure_mono sdiff_subset).trans_lt (Witnesses.cube_symmBody k).compact.measure_lt_top).ne
      have hreal : vol A + vol (cube k \ A) = vol (cube k) := by
        rw [vol, vol, vol, Measure.real, Measure.real, Measure.real,
          ← ENNReal.toReal_add hA.compact.measure_lt_top.ne hfinD, hsum]
      rw [Witnesses.vol_cube] at hreal
      have hvolA : vol A = (2 : ℝ) ^ k * p := by
        rw [show p = vol A / (2 : ℝ) ^ k from rfl]; field_simp [h2pos.ne']
      have ha_eq : a = 1 - p := rfl
      nlinarith
    have hE_bound : |∫ x in cube k \ A, x i * x j| ≤ (2 : ℝ) ^ k * a := by
      calc |∫ x in cube k \ A, x i * x j|
          ≤ ∫ x in cube k \ A, |x i * x j| := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (f := fun x : Space k => x i * x j)
                (μ := volume.restrict (cube k \ A))
        _ ≤ ∫ _x in cube k \ A, (1 : ℝ) := by
            refine setIntegral_mono_on (hintQ.mono_set sdiff_subset).abs
              (continuousOn_const.integrableOn_compact (Witnesses.cube_symmBody k).compact |>.mono_set sdiff_subset)
              (hQm.diff hKm) fun x hx => ?_
            have hq := hx.1
            rw [Witnesses.cube_eq_pi, mem_univ_pi] at hq
            rw [abs_mul]
            have hi1 : |x i| ≤ 1 := abs_le.mpr (hq i)
            have hj1 : |x j| ≤ 1 := abs_le.mpr (hq j)
            nlinarith [abs_nonneg (x i), abs_nonneg (x j)]
        _ = (2 : ℝ) ^ k * a := by
            rw [setIntegral_const, smul_eq_mul, mul_one]; exact hvol_diff
    have hvolA : vol A = (2 : ℝ) ^ k * p := by
      rw [show p = vol A / (2 : ℝ) ^ k from rfl]; field_simp [h2pos.ne']
    have hM_expr : M i j - (1 : Mat k) i j =
        p⁻¹ * (a * (1 : Mat k) i j - 3 * ((2 : ℝ) ^ k)⁻¹ * ∫ x in cube k \ A, x i * x j) := by
      simp only [M, Matrix.smul_apply, smul_eq_mul]
      rw [hA_ij, hvolA]
      have hIntA : (∫ x in A, x i * x j) =
          (2 : ℝ) ^ k / 3 * (1 : Mat k) i j - ∫ x in cube k \ A, x i * x j := by linarith
      rw [hIntA]
      have ha_eq : a = 1 - p := rfl
      rw [ha_eq]
      field_simp [h2pos.ne', hp_pos.ne']
      ring
    rw [hM_expr, abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
    have h1ij : |(1 : Mat k) i j| ≤ 1 := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have htri : |a * (1 : Mat k) i j - 3 * ((2 : ℝ) ^ k)⁻¹ * ∫ x in cube k \ A, x i * x j| ≤
        4 * a := by
      calc |a * (1 : Mat k) i j - 3 * ((2 : ℝ) ^ k)⁻¹ * ∫ x in cube k \ A, x i * x j|
          ≤ |a * (1 : Mat k) i j| + |3 * ((2 : ℝ) ^ k)⁻¹ * ∫ x in cube k \ A, x i * x j| :=
            abs_sub _ _
        _ = a * |(1 : Mat k) i j| + 3 * ((2 : ℝ) ^ k)⁻¹ * |∫ x in cube k \ A, x i * x j| := by
            rw [abs_mul, abs_of_nonneg ha_nn, abs_mul,
              abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 3) (inv_pos.mpr h2pos))]
        _ ≤ a * 1 + 3 * ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * a) := by
            gcongr
        _ = 4 * a := by field_simp [h2pos.ne']; ring
    have hpinv : p⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀' hp_pos]; linarith
    calc p⁻¹ * |a * (1 : Mat k) i j - 3 * ((2 : ℝ) ^ k)⁻¹ * ∫ x in cube k \ A, x i * x j|
        ≤ 2 * (4 * a) := mul_le_mul hpinv htri (abs_nonneg _) (by norm_num)
      _ = 8 * a := by ring
  -- Step 4: Spectral lower bound on `log (det M)`
  let ev : Fin k → ℝ := hM_pd.isHermitian.eigenvalues
  have hev_pos : ∀ i, 0 < ev i := fun i => hM_pd.eigenvalues_pos i
  have hdetM : M.det = ∏ i : Fin k, ev i := by
    simpa [ev] using hM_pd.isHermitian.det_eq_prod_eigenvalues
  have htrM : M.trace = ∑ i : Fin k, ev i := by
    simpa [ev] using hM_pd.isHermitian.trace_eq_sum_eigenvalues
  -- `∑ (ev i - 1)^2 = tr((M - 1)^2) = ∑_{i, j} (M i j - δ_{ij})^2 ≤ 64 k^2 a^2`
  have hsq_sum : (∑ i : Fin k, (ev i - 1) ^ 2) ≤ 64 * (k : ℝ) ^ 2 * a ^ 2 := by
    let U : Mat k := (hM_pd.isHermitian.eigenvectorUnitary : Mat k)
    have hU1 : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hM_pd.isHermitian.eigenvectorUnitary
    have hU2 : Uᵀ * U = 1 := mul_eq_one_comm.mp hU1
    have hspec : M = U * Matrix.diagonal ev * Uᵀ := by
      simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hM_pd.isHermitian.spectral_theorem
    have hdiff : M - 1 = U * Matrix.diagonal (fun i => ev i - 1) * Uᵀ := by
      have hd : Matrix.diagonal (fun i : Fin k => ev i - 1) = Matrix.diagonal ev - 1 := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU1, ← hspec]
    have hsq_mat : (M - 1) * (M - 1) = U * Matrix.diagonal (fun i => (ev i - 1) ^ 2) * Uᵀ := by
      rw [hdiff]
      have hdiag : Matrix.diagonal (fun i : Fin k => ev i - 1) *
          Matrix.diagonal (fun i : Fin k => ev i - 1) =
          Matrix.diagonal (fun i : Fin k => (ev i - 1) ^ 2) := by
        rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
      calc U * Matrix.diagonal (fun i => ev i - 1) * Uᵀ *
            (U * Matrix.diagonal (fun i => ev i - 1) * Uᵀ)
          = U * Matrix.diagonal (fun i => ev i - 1) * (Uᵀ * U) *
            Matrix.diagonal (fun i => ev i - 1) * Uᵀ := by simp [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => ev i - 1) *
            Matrix.diagonal (fun i => ev i - 1)) * Uᵀ := by
            rw [hU2, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (ev i - 1) ^ 2) * Uᵀ := by rw [hdiag]
    have htr_eq : ((M - 1) * (M - 1)).trace = ∑ i : Fin k, (ev i - 1) ^ 2 := by
      rw [hsq_mat, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul,
        Matrix.trace_diagonal]
    have hM_sym : ∀ i j : Fin k, (M - 1) j i = (M - 1) i j := by
      intro i j
      have hMs := congrFun (congrFun hM_pd.isHermitian.eq i) j
      simp only [Matrix.conjTranspose_apply, star_trivial] at hMs
      simp only [Matrix.sub_apply, Matrix.one_apply, hMs, eq_comm]
    have htr_frob : ((M - 1) * (M - 1)).trace = ∑ i : Fin k, ∑ j : Fin k, ((M - 1) i j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hM_sym i j, sq]
    rw [← htr_eq, htr_frob]
    calc ∑ i : Fin k, ∑ j : Fin k, ((M - 1) i j) ^ 2
        ≤ ∑ _i : Fin k, ∑ _j : Fin k, (8 * a) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM_entry i j) 2
      _ = 64 * (k : ℝ) ^ 2 * a ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hev_ge_half : ∀ i : Fin k, 1 / 2 ≤ ev i := by
    intro i
    have h1 : (ev i - 1) ^ 2 ≤ 64 * (k : ℝ) ^ 2 * a ^ 2 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (ev j - 1)) (Finset.mem_univ i)).trans hsq_sum
    have hka : 8 * (k : ℝ) * a ≤ 1 / 2 := by
      have : 8 * (k : ℝ) * a ≤ 8 * (k : ℝ) * (1 / (128 * (k : ℝ) ^ 2)) := by
        gcongr
      calc 8 * (k : ℝ) * a ≤ 8 * (k : ℝ) * (1 / (128 * (k : ℝ) ^ 2)) := this
        _ = 1 / (16 * (k : ℝ)) := by field_simp [hk_pos.ne']; ring
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have habs : |ev i - 1| ≤ 8 * (k : ℝ) * a := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ 8 * (k : ℝ) * a)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith [(abs_le.mp habs).1]
  have hlog_ev : ∀ i : Fin k, (ev i - 1) - 2 * (ev i - 1) ^ 2 ≤ Real.log (ev i) := by
    intro i
    have hpos := hev_pos i
    have hhalf := hev_ge_half i
    have hlog_inv : Real.log (ev i)⁻¹ ≤ (ev i)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlog_inv
    have h1 : 1 - (ev i)⁻¹ ≤ Real.log (ev i) := by linarith
    have h2 : (ev i - 1) - 2 * (ev i - 1) ^ 2 ≤ 1 - (ev i)⁻¹ := by
      have hdiff : (1 - (ev i)⁻¹) - ((ev i - 1) - 2 * (ev i - 1) ^ 2) =
          (ev i - 1) ^ 2 * (2 * ev i - 1) / ev i := by
        field_simp [hpos.ne']; ring
      have hnn : 0 ≤ (ev i - 1) ^ 2 * (2 * ev i - 1) / ev i :=
        div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hpos.le
      linarith
    exact h2.trans h1
  have hlog_detM : M.trace - (k : ℝ) - 128 * (k : ℝ) ^ 2 * a ^ 2 ≤ Real.log M.det := by
    rw [hdetM, Real.log_prod fun i _ => (hev_pos i).ne']
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hlog_ev i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← htrM] at hsum
    linarith
  -- Step 5: Rewrite `gap (unif A) = 2 log p - log det M` and conclude `missingTrace A ≥ p^2 a`
  have hgap_eq : gap (unif A) = 2 * Real.log p - Real.log M.det := by
    have hgc : generalCov (unif A) = S := generalCov_eq_cov_of_even hA.evenLogConcave.even
    have hent : entropy (unif A) = (k : ℝ) * Real.log 2 + Real.log p := by
      rw [hA.toConvexBody.entropy_unif,
        show vol A = (2 : ℝ) ^ k * p by rw [show p = vol A / (2 : ℝ) ^ k from rfl]; field_simp [h2pos.ne'],
        Real.log_mul h2pos.ne' hp_pos.ne', Real.log_pow]
    have hdetS_pos : 0 < S.det := hS_pd.det_pos
    have hdet_rel : Real.log M.det = (k : ℝ) * Real.log 3 + Real.log S.det := by
      simp only [M, Matrix.det_smul, Fintype.card_fin]
      rw [Real.log_mul (by positivity) hdetS_pos.ne', Real.log_pow]
    have hlog12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
      have h12 : (12 : ℝ) = (2 : ℝ) ^ 2 * 3 := by norm_num
      rw [h12, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; rfl
    rw [gap, hgc, hent, hlog12]
    linarith
  have hlogp : Real.log p ≤ -a := by
    have h := Real.log_le_sub_one_of_pos hp_pos
    linarith [show a = 1 - p from rfl]
  have htr_rel : M.trace = 3 * meanSqRadius A := by
    simp only [M, Matrix.trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    congr 1
    rw [meanSqRadius]
    have hKm' : MeasurableSet A := hA.compact.isClosed.measurableSet
    have hint : ∀ i : Fin k, Integrable (fun x : Space k => (x i) ^ 2 * unif A x) := fun i => by
      have heq : (fun x : Space k => (x i) ^ 2 * unif A x) =
          A.indicator (fun x => (x i) ^ 2 * (vol A)⁻¹) := by
        ext x; by_cases hx : x ∈ A <;> simp [unif, hx]
      rw [heq, integrable_indicator_iff hKm']
      exact (((continuous_apply i).pow 2).mul continuous_const).continuousOn.integrableOn_compact
        hA.compact
    have hfun : (fun x : Space k => sqNorm x * unif A x) =
        fun x => ∑ i : Fin k, (x i) ^ 2 * unif A x := by
      ext x; simp [sqNorm, Finset.sum_mul]
    rw [hfun, integral_sum_finset' Finset.univ _ fun i _ => hint i]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [S, cov, sq]
  have hsub_ge : a ≤ (k : ℝ) - 3 * meanSqRadius A := by
    have h128a : 128 * (k : ℝ) ^ 2 * a ≤ 1 := by
      calc 128 * (k : ℝ) ^ 2 * a ≤ 128 * (k : ℝ) ^ 2 * (1 / (128 * (k : ℝ) ^ 2)) := by gcongr
        _ = 1 := by field_simp [hk_pos.ne']
    have hquad : 128 * (k : ℝ) ^ 2 * a ^ 2 ≤ a := by
      calc 128 * (k : ℝ) ^ 2 * a ^ 2 = (128 * (k : ℝ) ^ 2 * a) * a := by ring
        _ ≤ 1 * a := mul_le_mul_of_nonneg_right h128a ha_nn
        _ = a := one_mul a
    linarith
  rw [missingTrace_eq_volFrac_mul hA.toConvexBody hsub]
  change p ^ 2 * a ≤ p * ((k : ℝ) - 3 * meanSqRadius A)
  calc p ^ 2 * a = p * (p * a) := by ring
    _ ≤ p * (1 * a) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp_le1 ha_nn) hp_pos.le
    _ = p * a := by ring
    _ ≤ p * ((k : ℝ) - 3 * meanSqRadius A) := mul_le_mul_of_nonneg_left hsub_ge hp_pos.le

/-! ## Section 4: Brunn–Minkowski Equality and Orthogonal Interval Factor -/

/-- Two convex bodies `K ⊆ L` with equal volume must be equal. -/
private lemma convexBody_eq_of_subset_of_vol_eq {k : ℕ} {K L : Set (Space k)}
    (hK : ConvexBody K) (hL : ConvexBody L) (hsub : K ⊆ L) (hvol : vol K = vol L) :
    K = L := by
  refine Subset.antisymm hsub fun x hxL => ?_
  by_contra hxK
  obtain ⟨y, hy⟩ := hL.interiorNonempty
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have hopen_compl : IsOpen Kᶜ := hK.compact.isClosed.isOpen_compl
  have htend : Tendsto (fun θ : ℝ => (1 - θ) • x + θ • y) (𝓝 (0 : ℝ)) (𝓝 x) := by
    have hcont : Continuous (fun θ : ℝ => (1 - θ) • x + θ • y) := by fun_prop
    have h0 := hcont.tendsto (0 : ℝ)
    simpa using h0
  have hev : ∀ᶠ θ in 𝓝 (0 : ℝ), (1 - θ) • x + θ • y ∈ Kᶜ :=
    htend.eventually (hopen_compl.mem_nhds hxK)
  obtain ⟨δ, hδ, hδmem⟩ := Metric.eventually_nhds_iff.mp hev
  let θ := min (δ / 2) (1 / 2)
  have hθ0 : 0 < θ := lt_min (half_pos hδ) (by norm_num)
  have hθ1 : θ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let z : Space k := (1 - θ) • x + θ • y
  have hz_notK : z ∉ K := hδmem (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ0]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ))
  have hz_intL : z ∈ interior L := by
    refine interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self (mul_pos hθ0 hr))
    intro w hw
    let y' : Space k := θ⁻¹ • (w - (1 - θ) • x)
    have hy'_ball : y' ∈ Metric.ball y r := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      have hdiff : y' - y = θ⁻¹ • (w - z) := by
        ext i; simp only [y', z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hθ0.ne']; ring
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hθ0)]
      calc θ⁻¹ * ‖w - z‖ < θ⁻¹ * (θ * r) := mul_lt_mul_of_pos_left hw (inv_pos.mpr hθ0)
        _ = r := inv_mul_cancel_left₀ hθ0.ne' r
    have hw_eq : w = (1 - θ) • x + θ • y' := by
      ext i; simp only [y', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hθ0.ne']; ring
    rw [hw_eq]
    exact hL.convex hxL (hball hy'_ball) (by linarith) hθ0.le (by ring)
  have hopen_U : IsOpen (interior L ∩ Kᶜ) := isOpen_interior.inter hopen_compl
  have hU_pos : 0 < volume (interior L ∩ Kᶜ) := hopen_U.measure_pos volume ⟨z, hz_intL, hz_notK⟩
  have hU_sub : interior L ∩ Kᶜ ⊆ L \ K := fun w hw => ⟨interior_subset hw.1, hw.2⟩
  have hdiff_pos : 0 < volume (L \ K) := hU_pos.trans_le (measure_mono hU_sub)
  have hdisj : Disjoint K (L \ K) := disjoint_sdiff_self_right
  have hLm : MeasurableSet L := hL.compact.isClosed.measurableSet
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hsum : volume K + volume (L \ K) = volume L := by
    rw [← measure_union hdisj (hLm.diff hKm), union_sdiff_cancel hsub]
  have hfinD : volume (L \ K) ≠ ∞ :=
    ((measure_mono sdiff_subset).trans_lt hL.compact.measure_lt_top).ne
  have hdiff_real_pos : 0 < vol (L \ K) := ENNReal.toReal_pos hdiff_pos.ne' hfinD
  have hreal_sum : vol K + vol (L \ K) = vol L := by
    rw [vol, vol, vol, Measure.real, Measure.real, Measure.real,
      ← ENNReal.toReal_add hK.compact.measure_lt_top.ne hfinD, hsum]
  linarith

/-- Support function of a set `K ⊆ Space k`. -/
private def suppFn {k : ℕ} (K : Set (Space k)) (u : Space k) : ℝ :=
  sSup ((fun x : Space k => dot u x) '' K)

private lemma convexBody_suppFn_mem {k : ℕ} {K : Set (Space k)} (hK : ConvexBody K) (u : Space k) :
    (∃ x ∈ K, dot u x = suppFn K u) ∧ ∀ x ∈ K, dot u x ≤ suppFn K u := by
  let S : Set ℝ := (fun x : Space k => dot u x) '' K
  have hS_comp : IsCompact S := hK.compact.image (continuous_dot_left u)
  obtain ⟨x0, hx0⟩ := hK.interiorNonempty
  have hS_ne : S.Nonempty := ⟨dot u x0, x0, interior_subset hx0, rfl⟩
  have hmem : suppFn K u ∈ S := hS_comp.isClosed.csSup_mem hS_ne hS_comp.bddAbove
  exact ⟨hmem, fun x hx => le_csSup hS_comp.bddAbove ⟨x, hx, rfl⟩⟩

/-- Two convex bodies with identical support functions on the unit sphere are equal. -/
private lemma convexBody_eq_of_suppFn_eq {k : ℕ} {K L : Set (Space k)}
    (hK : ConvexBody K) (hL : ConvexBody L)
    (hsupp : ∀ u : Space k, sqNorm u = 1 → suppFn K u = suppFn L u) :
    K = L := by
  have hsub : ∀ {A B : Set (Space k)}, ConvexBody A → ConvexBody B →
      (∀ u : Space k, sqNorm u = 1 → suppFn A u ≤ suppFn B u) → A ⊆ B := by
    intro A B hA hB hle x hxA
    by_contra hxB
    obtain ⟨y0, hy0⟩ := hB.interiorNonempty
    obtain ⟨u, hu, c, huB, hux⟩ :=
      exists_unit_dot_sep hB.convex hB.compact.isClosed ⟨y0, interior_subset hy0⟩ hxB
    obtain ⟨z, hzB, hz_eq⟩ := (convexBody_suppFn_mem hB u).1
    have h1 : suppFn B u < c := hz_eq ▸ huB z hzB
    have h2 : dot u x ≤ suppFn A u := (convexBody_suppFn_mem hA u).2 x hxA
    linarith [hle u hu]
  exact Subset.antisymm (hsub hK hL fun u hu => (hsupp u hu).le)
    (hsub hL hK fun u hu => (hsupp u hu).ge)

/-- Centroid of a set `K ⊆ Space k`. -/
private def centroid {k : ℕ} (K : Set (Space k)) : Space k :=
  fun i => (vol K)⁻¹ * ∫ x in K, x i

private lemma convexBody_translate {k : ℕ} {K : Set (Space k)} (hK : ConvexBody K) (v : Space k) :
    ConvexBody ((fun x => x + v) '' K) where
  compact := hK.compact.image (continuous_id.add continuous_const)
  convex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hK.convex hx hy ha hb hab, ?_⟩
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * x i + b * y i + v i = a * x i + b * y i + (a + b) * v i := by rw [hab, one_mul]
      _ = a * (x i + v i) + b * (y i + v i) := by ring
  interiorNonempty := by
    obtain ⟨x, hx⟩ := hK.interiorNonempty
    refine ⟨x + v, ?_⟩
    have hopen : IsOpen ((fun y : Space k => y + v) '' interior K) :=
      (Homeomorph.addRight v).isOpenMap _ isOpen_interior
    exact interior_maximal (Set.image_mono interior_subset) hopen ⟨x, hx, rfl⟩

private lemma vol_translate {k : ℕ} (K : Set (Space k)) (v : Space k) :
    vol ((fun x => x + v) '' K) = vol K := by
  have heq : (fun x : Space k => x + v) '' K = v +ᵥ K := by
    ext x
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, add_comm v y⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, add_comm y v⟩
  rw [vol, vol, Measure.real, Measure.real, heq, measure_vadd]

private lemma centroid_translate {k : ℕ} {K : Set (Space k)} (hK : ConvexBody K) (v : Space k) :
    centroid ((fun x => x + v) '' K) = centroid K + v := by
  ext i
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hTm : MeasurableSet ((fun x : Space k => x + v) '' K) :=
    (convexBody_translate hK v).compact.isClosed.measurableSet
  have hshift : (∫ x in (fun x : Space k => x + v) '' K, x i) =
      (∫ x in K, x i) + v i * vol K := by
    have h1 : (∫ x in (fun x : Space k => x + v) '' K, x i) =
        ∫ x, ((fun x : Space k => x + v) '' K).indicator (fun x => x i) x :=
      (integral_indicator hTm).symm
    rw [h1, ← integral_add_right_eq_self _ v]
    have hfun : (fun x : Space k =>
        ((fun y : Space k => y + v) '' K).indicator (fun z => z i) (x + v)) =
        K.indicator (fun x => x i + v i) := by
      ext x
      have hmem : x + v ∈ (fun y : Space k => y + v) '' K ↔ x ∈ K :=
        ⟨fun ⟨y, hy, hyx⟩ => by have : y = x := add_right_cancel hyx; rwa [← this],
         fun hx => ⟨x, hx, rfl⟩⟩
      by_cases hx : x ∈ K
      · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx]; rfl
      · rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]
    rw [hfun, integral_indicator hKm,
      integral_add ((continuous_apply i).continuousOn.integrableOn_compact hK.compact)
        (continuousOn_const.integrableOn_compact hK.compact),
      setIntegral_const, smul_eq_mul, mul_comm]
    rfl
  simp only [centroid, Pi.add_apply, vol_translate, hshift]
  field_simp [hK.vol_pos.ne']

private lemma centroid_orthoFrame {k : ℕ} {K : Set (Space k)} (hK : ConvexBody K)
    (Q : Mat k) (hQ : Q * Qᵀ = 1) :
    centroid (orthoFrame Q hQ '' K) = Q.mulVec (centroid K) := by
  ext i
  let F := orthoFrame Q hQ
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hFm : MeasurableSet (F '' K) := (convexBody_image_frame hK F).compact.isClosed.measurableSet
  have hvolF : vol (F '' K) = vol K := by
    rw [vol_image_frame, orthoFrame_abs_det, one_mul]
  have hint : ∀ j : Fin k, Integrable (K.indicator fun y : Space k => y j) := fun j =>
    (integrable_indicator_iff hKm).mpr ((continuous_apply j).continuousOn.integrableOn_compact hK.compact)
  have hchange : (∫ x in F '' K, x i) = ∑ j : Fin k, Q i j * ∫ y in K, y j := by
    rw [← integral_indicator hFm]
    have hcomp : ∀ x : Space k, (F '' K).indicator (fun x => x i) x =
        (K.indicator (fun y => (F y) i)) (F.symm x) := by
      intro x
      have hmem : x ∈ F '' K ↔ F.symm x ∈ K :=
        ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx, F.symm_apply_apply]; exact hy,
         fun h => ⟨F.symm x, h, F.apply_symm_apply x⟩⟩
      by_cases hx : x ∈ F '' K
      · rw [indicator_of_mem hx, indicator_of_mem (hmem.mp hx), F.apply_symm_apply]
      · rw [indicator_of_notMem hx, indicator_of_notMem (mt hmem.mpr hx)]
    simp_rw [hcomp]
    rw [integral_comp_symm F, orthoFrame_abs_det, one_mul]
    have hsum_fn : (fun y : Space k => K.indicator (fun y => (F y) i) y) =
        fun y => ∑ j : Fin k, Q i j * K.indicator (fun z => z j) y := by
      ext y
      by_cases hy : y ∈ K
      · simp only [indicator_of_mem hy]
        change (Q.mulVec y) i = ∑ j : Fin k, Q i j * y j
        rfl
      · simp [indicator_of_notMem hy]
    rw [hsum_fn, integral_sum_finset' Finset.univ _ fun j _ => (hint j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_indicator hKm]
  simp only [centroid, Matrix.mulVec, dotProduct]
  change (vol (F '' K))⁻¹ * (∫ x in F '' K, x i) = ∑ j : Fin k, Q i j * ((vol K)⁻¹ * ∫ y in K, y j)
  rw [hvolF, hchange, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma centroid_symmBody_eq_zero {k : ℕ} {K : Set (Space k)} (hK : SymmBody K) :
    centroid K = 0 := by
  ext i
  have hm := congrFun (meanVec_eq_zero_of_even hK.evenLogConcave.even) i
  simp only [meanVec, Pi.zero_apply] at hm
  have hfun : (fun x : Space k => x i * unif K x) = K.indicator (fun x => x i * (vol K)⁻¹) := by
    ext x; by_cases hx : x ∈ K <;> simp [unif, hx]
  rw [hfun, integral_indicator hK.compact.isClosed.measurableSet, integral_mul_const] at hm
  simp only [centroid, Pi.zero_apply]; linarith

private lemma neg_one_mulVec {k : ℕ} (y : Space k) : ((-1 : Mat k).mulVec y) = -y := by
  rw [Matrix.neg_mulVec, Matrix.one_mulVec]

private lemma centroid_neg {k : ℕ} {K : Set (Space k)} (hK : ConvexBody K) :
    centroid ((-1 : ℝ) • K) = -centroid K := by
  have hnegQ : (-1 : Mat k) * (-1 : Mat k)ᵀ = 1 := by simp
  have himg : (-1 : ℝ) • K = orthoFrame (-1 : Mat k) hnegQ '' K := by
    ext x
    simp only [Set.mem_smul_set, Set.mem_image, orthoFrame, frameOfMat, LinearEquiv.coe_mk]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, hy, ?_⟩
      change (-1 : Mat k).mulVec y = (-1 : ℝ) • y
      rw [neg_one_mulVec]; simp
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, hy, ?_⟩
      change (-1 : ℝ) • y = (-1 : Mat k).mulVec y
      rw [neg_one_mulVec]; simp
  rw [himg, centroid_orthoFrame hK (-1 : Mat k) hnegQ, neg_one_mulVec]

/-- Elementary derivative of a local left inverse on `ℝ`. -/
private lemma hasDerivAt_local_left_inverse {F x : ℝ → ℝ} {u c : ℝ}
    (hF : HasDerivAt F c (x u)) (hc : c ≠ 0) (hx_cont : ContinuousAt x u)
    (hinv : ∀ᶠ w in 𝓝 u, F (x w) = w) :
    HasDerivAt x c⁻¹ u := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hF_slope : Tendsto (slope F (x u)) (𝓝[≠] (x u)) (𝓝 c) :=
    hasDerivAt_iff_tendsto_slope.mp hF
  have hFu : F (x u) = u := hinv.self_of_nhds
  have hmap : Tendsto x (𝓝[≠] u) (𝓝[≠] (x u)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hx_cont.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hinv, self_mem_nhdsWithin] with w hw hne
    intro heq
    have hne' : w ≠ u := hne
    have heq' : x w = x u := heq
    exact hne' (by rw [← hw, heq', hFu])
  have hcomp : Tendsto (fun w => (slope F (x u) (x w))⁻¹) (𝓝[≠] u) (𝓝 c⁻¹) :=
    (hF_slope.comp hmap).inv₀ hc
  refine hcomp.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hinv, self_mem_nhdsWithin] with w hw hne
  have hne' : w ≠ u := hne
  have hxne : x w ≠ x u := fun heq => hne' (by rw [← hw, heq, hFu])
  simp only [slope_def_field, hw, hFu, inv_div]

/-- Helper: if `ψ` is continuous and nonnegative on `(0, 1)` and `∫_ε^{1-ε} ψ ≤ 2 V ε` for all
`ε ∈ (0, 1/2)`, then `ψ = 0` on `(0, 1)`. -/
private lemma continuousOn_nonneg_eq_zero_of_integral_bound {V : ℝ} (hV : 0 < V) {ψ : ℝ → ℝ}
    (hcont : ContinuousOn ψ (Ioo 0 1)) (hnn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ ψ u)
    (hbound : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → (∫ u in ε..(1 - ε), ψ u) ≤ 2 * V * ε) :
    ∀ u ∈ Ioo (0 : ℝ) 1, ψ u = 0 := by
  intro u hu
  by_contra hne
  have hpos : 0 < ψ u := lt_of_le_of_ne (hnn u hu) (Ne.symm hne)
  have hcontAt : ContinuousAt ψ u := hcont.continuousAt (isOpen_Ioo.mem_nhds hu)
  obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.mp hcontAt (ψ u / 2) (half_pos hpos)
  set ρ := min (δ / 2) (min (u / 2) ((1 - u) / 2)) with hρ_def
  have hρ : 0 < ρ := lt_min (half_pos hδ) (lt_min (half_pos hu.1) (half_pos (sub_pos.mpr hu.2)))
  have hρu : ρ ≤ u / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ1u : ρ ≤ (1 - u) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hρδ : ρ ≤ δ / 2 := min_le_left _ _
  -- Pick `ε` small enough that `[u - ρ, u + ρ] ⊆ [ε, 1 - ε]` and `2 V ε < ρ * ψ u`
  set ε := min (min ((u - ρ) / 2) ((1 - u - ρ) / 2)) (min (1 / 4) (ρ * ψ u / (4 * V))) with hε_def
  have hε0 : 0 < ε := lt_min (lt_min (by linarith [hu.1, hρu]) (by linarith [hu.2, hρ1u]))
    (lt_min (by norm_num) (div_pos (mul_pos hρ hpos) (by positivity)))
  have hε_half : ε < 1 / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hsub : Icc (u - ρ) (u + ρ) ⊆ Icc ε (1 - ε) := by
    have h1 : ε ≤ (u - ρ) / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : ε ≤ (1 - u - ρ) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    intro w hw
    exact ⟨by linarith [hw.1, hu.1, hρu], by linarith [hw.2, hu.2, hρ1u]⟩
  have hIcc_sub : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hint : IntegrableOn ψ (Icc ε (1 - ε)) volume :=
    (hcont.mono hIcc_sub).integrableOn_compact isCompact_Icc
  have hlb : ∀ w ∈ Icc (u - ρ) (u + ρ), ψ u / 2 ≤ ψ w := fun w hw => by
    have hd : dist w u < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2, hρδ, hδ]
    have hval := hδball hd
    rw [Real.dist_eq] at hval; linarith [(abs_lt.mp hval).1]
  have hle1 : (ψ u / 2) * (2 * ρ) ≤ ∫ w in Icc (u - ρ) (u + ρ), ψ w := by
    have hc : IntegrableOn (fun _ : ℝ => ψ u / 2) (Icc (u - ρ) (u + ρ)) volume :=
      continuousOn_const.integrableOn_compact isCompact_Icc
    have hm := setIntegral_mono_on hc (hint.mono_set hsub) measurableSet_Icc hlb
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)] at hm
    linarith
  have hle2 : (∫ w in Icc (u - ρ) (u + ρ), ψ w) ≤ ∫ w in Icc ε (1 - ε), ψ w :=
    setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun w hw => hnn w (hIcc_sub hw)))
      (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]))
  have hle3 : (∫ w in Icc ε (1 - ε), ψ w) ≤ 2 * V * ε := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    exact hbound ε hε0 hε_half
  have hε_small : 2 * V * ε ≤ ρ * ψ u / 2 := by
    have h4 : ε ≤ ρ * ψ u / (4 * V) := (min_le_right _ _).trans (min_le_right _ _)
    calc 2 * V * ε ≤ 2 * V * (ρ * ψ u / (4 * V)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = ρ * ψ u / 2 := by field_simp [hV.ne']; ring
  linarith [mul_pos hρ hpos]

/-- Standalone CDF inverse for a continuous positive integrable density `f` on `(a, b)` with
total mass `V > 0` and mean `0`. Extracting this keeps `brunn_minkowski_eq_of_centroid_zero` fast. -/
private lemma exists_cdf_inverse {a b V : ℝ} (hab : a < b) (hV : 0 < V) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioo a b)) (hf_pos : ∀ t ∈ Ioo a b, 0 < f t)
    (hf_int : Integrable f volume) (hf_tot : (∫ t in a..b, f t) = V)
    (hf_cent : (∫ t in a..b, t * f t) = 0) :
    ∃ x : ℝ → ℝ,
      (∀ u ∈ Ioo (0 : ℝ) 1, x u ∈ Ioo a b) ∧
      StrictMonoOn x (Ioo 0 1) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, ContinuousAt x u) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt x (V / f (x u)) u) ∧
      Tendsto (fun n : ℕ => x (1 - 1 / (n + 3 : ℝ))) atTop (𝓝 b) ∧
      Tendsto (fun n : ℕ => ∫ u in (1 / (n + 3 : ℝ))..(1 - 1 / (n + 3 : ℝ)), x u) atTop (𝓝 0) := by
  let F : ℝ → ℝ := fun t => V⁻¹ * ∫ s in a..t, f s
  have hF_cont : ContinuousOn F (Icc a b) := by
    rw [← uIcc_of_le hab.le]
    exact continuousOn_const.mul
      (intervalIntegral.continuousOn_primitive_interval hf_int.integrableOn)
  have hF_a : F a = 0 := by simp [F]
  have hF_b : F b = 1 := by simp [F, hf_tot, inv_mul_cancel₀ hV.ne']
  have hF_deriv : ∀ t ∈ Ioo a b, HasDerivAt F (V⁻¹ * f t) t := fun t ht => by
    have hca : ContinuousAt f t := hf_cont.continuousAt (isOpen_Ioo.mem_nhds ht)
    have hsm : StronglyMeasurableAtFilter f (𝓝 t) volume :=
      ⟨Ioo a b, isOpen_Ioo.mem_nhds ht, hf_cont.aestronglyMeasurable isOpen_Ioo.measurableSet⟩
    exact (intervalIntegral.integral_hasDerivAt_right
      hf_int.intervalIntegrable hsm hca).const_mul V⁻¹
  have hF_mono : StrictMonoOn F (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hF_cont fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hF_deriv t ht).deriv]
    exact mul_pos (inv_pos.mpr hV) (hf_pos t ht)
  have hx_ex : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo a b, F t = u := fun u hu => by
    have hmem : u ∈ Ioo (F a) (F b) := by rwa [hF_a, hF_b]
    exact intermediate_value_Ioo hab.le hF_cont hmem
  let x : ℝ → ℝ := fun u => if hu : u ∈ Ioo (0 : ℝ) 1 then (hx_ex u hu).choose else a
  have hx_mem : ∀ u ∈ Ioo (0 : ℝ) 1, x u ∈ Ioo a b := fun u hu => by
    simp only [x, dite_eq_left, hu]; exact (hx_ex u hu).choose_spec.1
  have hx_inv : ∀ u ∈ Ioo (0 : ℝ) 1, F (x u) = u := fun u hu => by
    simp only [x, dite_eq_left, hu]; exact (hx_ex u hu).choose_spec.2
  have hx_mono : StrictMonoOn x (Ioo 0 1) := fun u₁ hu₁ u₂ hu₂ hlt => by
    by_contra hge; push Not at hge
    have hle := hF_mono.monotoneOn (Ioo_subset_Icc_self (hx_mem u₂ hu₂))
      (Ioo_subset_Icc_self (hx_mem u₁ hu₁)) hge
    rw [hx_inv u₂ hu₂, hx_inv u₁ hu₁] at hle; linarith
  have hx_cont : ∀ u ∈ Ioo (0 : ℝ) 1, ContinuousAt x u := fun u hu => by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hxu := hx_mem u hu
    set ρ := min (ε / 2) (min ((x u - a) / 2) ((b - x u) / 2)) with hρ_def
    have hρ : 0 < ρ := lt_min (half_pos hε)
      (lt_min (half_pos (sub_pos.mpr hxu.1)) (half_pos (sub_pos.mpr hxu.2)))
    have hρ1 : ρ ≤ (x u - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hρ2 : ρ ≤ (b - x u) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have ht1_mem : x u - ρ ∈ Ioo a b := ⟨by linarith [hxu.1, hρ1], by linarith [hxu.2]⟩
    have ht2_mem : x u + ρ ∈ Ioo a b := ⟨by linarith [hxu.1], by linarith [hxu.2, hρ2]⟩
    have hlt1 : x u - ρ < x u := by linarith
    have hlt2 : x u < x u + ρ := by linarith
    have hu1 : F (x u - ρ) < u :=
      calc F (x u - ρ) < F (x u) := hF_mono (Ioo_subset_Icc_self ht1_mem) (Ioo_subset_Icc_self hxu) hlt1
        _ = u := hx_inv u hu
    have hu2 : u < F (x u + ρ) :=
      calc u = F (x u) := (hx_inv u hu).symm
        _ < F (x u + ρ) := hF_mono (Ioo_subset_Icc_self hxu) (Ioo_subset_Icc_self ht2_mem) hlt2
    have hu1_pos : 0 < F (x u - ρ) := by
      rw [← hF_a]; exact hF_mono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self ht1_mem) ht1_mem.1
    have hu2_lt1 : F (x u + ρ) < 1 := by
      rw [← hF_b]; exact hF_mono (Ioo_subset_Icc_self ht2_mem) (right_mem_Icc.mpr hab.le) ht2_mem.2
    set δ := min (u - F (x u - ρ)) (F (x u + ρ) - u)
    refine ⟨δ, lt_min (sub_pos.mpr hu1) (sub_pos.mpr hu2), fun w hw => ?_⟩
    rw [Real.dist_eq] at hw ⊢
    have hw_lo : F (x u - ρ) < w := by
      have := (abs_lt.mp hw).1; linarith [min_le_left (u - F (x u - ρ)) (F (x u + ρ) - u)]
    have hw_hi : w < F (x u + ρ) := by
      have := (abs_lt.mp hw).2; linarith [min_le_right (u - F (x u - ρ)) (F (x u + ρ) - u)]
    have hw_mem : w ∈ Ioo (0 : ℝ) 1 := ⟨hu1_pos.trans hw_lo, hw_hi.trans hu2_lt1⟩
    have hx_lo : x u - ρ < x w := by
      by_contra hle; push Not at hle
      have := hF_mono.monotoneOn (Ioo_subset_Icc_self (hx_mem w hw_mem))
        (Ioo_subset_Icc_self ht1_mem) hle
      rw [hx_inv w hw_mem] at this; linarith
    have hx_hi : x w < x u + ρ := by
      by_contra hge; push Not at hge
      have := hF_mono.monotoneOn (Ioo_subset_Icc_self ht2_mem)
        (Ioo_subset_Icc_self (hx_mem w hw_mem)) hge
      rw [hx_inv w hw_mem] at this; linarith
    have hρε : ρ ≤ ε / 2 := min_le_left _ _
    rw [abs_lt]; constructor <;> linarith
  have hx_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt x (V / f (x u)) u := fun u hu => by
    have h := hasDerivAt_local_left_inverse (hF_deriv (x u) (hx_mem u hu))
      (mul_ne_zero (inv_ne_zero hV.ne') (hf_pos (x u) (hx_mem u hu)).ne')
      (hx_cont u hu) (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) hx_inv)
    have hinv : (V⁻¹ * f (x u))⁻¹ = V / f (x u) := by
      rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    rwa [hinv] at h
  have hx_lo_lim : Tendsto (fun n : ℕ => x (1 / (n + 3 : ℝ))) atTop (𝓝 a) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set t0 := min (a + ε / 2) ((a + b) / 2)
    have ht0 : t0 ∈ Ioo a b := ⟨lt_min (by linarith) (by linarith),
      (min_le_right _ _).trans_lt (by linarith)⟩
    have hFt0 : 0 < F t0 := by
      rw [← hF_a]; exact hF_mono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self ht0) ht0.1
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / F t0)
    refine ⟨N, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
    have hu_mem : (1 / (n + 3 : ℝ)) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one hn_pos).mpr (by linarith)⟩
    have hu_lt : 1 / (n + 3 : ℝ) < F t0 := by
      rw [div_lt_iff₀ hn_pos]
      have h1 : 1 / F t0 < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
      have h2 : 1 < (n : ℝ) * F t0 := (div_lt_iff₀ hFt0).mp h1
      nlinarith
    have hxu_lt : x (1 / (n + 3 : ℝ)) < t0 := by
      by_contra hge; push Not at hge
      have := hF_mono.monotoneOn (Ioo_subset_Icc_self ht0)
        (Ioo_subset_Icc_self (hx_mem _ hu_mem)) hge
      rw [hx_inv _ hu_mem] at this; linarith
    have hxu_gt : a < x (1 / (n + 3 : ℝ)) := (hx_mem _ hu_mem).1
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxu_gt)]
    have ht0_le : t0 ≤ a + ε / 2 := min_le_left _ _
    linarith
  have hx_hi_lim : Tendsto (fun n : ℕ => x (1 - 1 / (n + 3 : ℝ))) atTop (𝓝 b) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set t0 := max (b - ε / 2) ((a + b) / 2)
    have ht0 : t0 ∈ Ioo a b := ⟨(by linarith : a < (a + b) / 2).trans_le (le_max_right _ _),
      max_lt (by linarith) (by linarith)⟩
    have hFt0 : F t0 < 1 := by
      rw [← hF_b]; exact hF_mono (Ioo_subset_Icc_self ht0) (right_mem_Icc.mpr hab.le) ht0.2
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - F t0))
    refine ⟨N, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
    have hfrac_pos : (0 : ℝ) < 1 / (n + 3 : ℝ) := by positivity
    have hfrac_lt1 : 1 / (n + 3 : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith)
    have hu_mem : 1 - 1 / (n + 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hu_gt : F t0 < 1 - 1 / (n + 3 : ℝ) := by
      have h1 : 1 / (1 - F t0) < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
      have h2 : 1 < (n : ℝ) * (1 - F t0) := (div_lt_iff₀ (sub_pos.mpr hFt0)).mp h1
      have h3 : 1 / (n + 3 : ℝ) < 1 - F t0 := by
        rw [div_lt_iff₀ hn_pos]; nlinarith [sub_pos.mpr hFt0]
      linarith
    have hxu_gt : t0 < x (1 - 1 / (n + 3 : ℝ)) := by
      by_contra hle; push Not at hle
      have := hF_mono.monotoneOn (Ioo_subset_Icc_self (hx_mem _ hu_mem))
        (Ioo_subset_Icc_self ht0) hle
      rw [hx_inv _ hu_mem] at this; linarith
    have hxu_lt : x (1 - 1 / (n + 3 : ℝ)) < b := (hx_mem _ hu_mem).2
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxu_lt), neg_sub]
    have ht0_ge : b - ε / 2 ≤ t0 := le_max_left _ _
    linarith
  have hx_int_lim :
      Tendsto (fun n : ℕ => ∫ u in (1 / (n + 3 : ℝ))..(1 - 1 / (n + 3 : ℝ)), x u) atTop (𝓝 0) := by
    have hint_tf : IntegrableOn (fun t : ℝ => t * f t) (Icc a b) volume := by
      have hb : ∀ t ∈ Icc a b, ‖t * f t‖ ≤ max |a| |b| * ‖f t‖ := fun t ht => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (by rw [abs_le]; constructor <;>
            [exact (neg_le_neg (le_max_left _ _)).trans (neg_abs_le a |>.trans ht.1);
             exact ht.2.trans ((le_abs_self b).trans (le_max_right _ _))])
          (norm_nonneg _)
      exact (hf_int.integrableOn.norm.const_mul (max |a| |b|)).mono'
        ((continuous_id.aestronglyMeasurable.restrict).mul hf_int.aestronglyMeasurable.restrict)
        ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hb))
    let P : ℝ → ℝ := fun t => ∫ s in a..t, s * f s
    have hP_cont : ContinuousOn P (Icc a b) := by
      rw [← uIcc_of_le hab.le]
      exact intervalIntegral.continuousOn_primitive_interval (by rwa [uIcc_of_le hab.le])
    have heq_n : ∀ n : ℕ, (∫ u in (1 / (n + 3 : ℝ))..(1 - 1 / (n + 3 : ℝ)), x u) =
        V⁻¹ * (P (x (1 - 1 / (n + 3 : ℝ))) - P (x (1 / (n + 3 : ℝ)))) := by
      intro n
      set ε := 1 / (n + 3 : ℝ) with hε_def
      have hε0 : 0 < ε := by positivity
      have hε1 : ε < 1 / 2 := by
        rw [hε_def, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hIcc : uIcc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := by
        rw [uIcc_of_le (by linarith)]
        intro w hw; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
      have hcov := intervalIntegral.integral_comp_mul_deriv'
        (f := x) (f' := fun u => V / f (x u)) (g := fun t => V⁻¹ * (t * f t))
        (fun w hw => hx_deriv w (hIcc hw))
        (continuousOn_const.div (hf_cont.comp (fun w hw => (hx_cont w hw).continuousWithinAt) hx_mem)
          (fun w hw => (hf_pos (x w) (hx_mem w hw)).ne') |>.mono hIcc)
        ((continuousOn_const.mul (continuousOn_id.mul hf_cont)).mono
          (by rintro _ ⟨w, hw, rfl⟩; exact hx_mem w (hIcc hw)))
      have hlhs : (∫ u in ε..(1 - ε), (V⁻¹ * (x u * f (x u))) * (V / f (x u))) =
          ∫ u in ε..(1 - ε), x u := by
        refine intervalIntegral.integral_congr fun w hw => ?_
        have hfp := (hf_pos (x w) (hx_mem w (hIcc hw))).ne'
        field_simp [hV.ne', hfp]
      have hrhs : (∫ t in x ε..x (1 - ε), V⁻¹ * (t * f t)) =
          V⁻¹ * (P (x (1 - ε)) - P (x ε)) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have h1 : IntervalIntegrable (fun s => s * f s) volume a (x ε) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le (hx_mem ε (hIcc left_mem_uIcc)).1.le).mpr
            (hint_tf.mono_set (Icc_subset_Icc_right (hx_mem ε (hIcc left_mem_uIcc)).2.le))
        have h2 : IntervalIntegrable (fun s => s * f s) volume (x ε) (x (1 - ε)) := by
          have hle := hx_mono.monotoneOn (hIcc left_mem_uIcc) (hIcc right_mem_uIcc) (by linarith)
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
            (hint_tf.mono_set (Icc_subset_Icc (hx_mem ε (hIcc left_mem_uIcc)).1.le
              (hx_mem (1 - ε) (hIcc right_mem_uIcc)).2.le))
        have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
        dsimp only [P]; linarith
      rw [← hlhs, ← hrhs]; exact hcov
    have hP_lo : Tendsto (fun n : ℕ => P (x (1 / (n + 3 : ℝ)))) atTop (𝓝 0) := by
      have h0 : P a = 0 := by simp [P]
      rw [← h0]
      refine (hP_cont.continuousWithinAt (left_mem_Icc.mpr hab.le)).tendsto.comp ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hx_lo_lim, Eventually.of_forall fun n => ?_⟩
      exact Ioo_subset_Icc_self (hx_mem _ ⟨by positivity,
        (div_lt_one (by positivity : (0 : ℝ) < n + 3)).mpr (by linarith)⟩)
    have hP_hi : Tendsto (fun n : ℕ => P (x (1 - 1 / (n + 3 : ℝ)))) atTop (𝓝 0) := by
      rw [← hf_cent]
      refine (hP_cont.continuousWithinAt (right_mem_Icc.mpr hab.le)).tendsto.comp ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hx_hi_lim, Eventually.of_forall fun n => ?_⟩
      have hn : (0 : ℝ) < n + 3 := by positivity
      have hfp : (0 : ℝ) < 1 / (n + 3 : ℝ) := by positivity
      have hfl : 1 / (n + 3 : ℝ) < 1 := (div_lt_one hn).mpr (by linarith)
      exact Ioo_subset_Icc_self (hx_mem _ ⟨by linarith, by linarith⟩)
    simp_rw [heq_n]
    have h := tendsto_const_nhds (x := V⁻¹) |>.mul (hP_hi.sub hP_lo)
    simpa using h
  exact ⟨x, hx_mem, hx_mono, hx_cont, hx_deriv, hx_hi_lim, hx_int_lim⟩

private lemma sqrt_pow_eq {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (Real.sqrt r) ^ n = Real.sqrt (r ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg hr n)]

set_option maxHeartbeats 800000 in
/-- **Brunn–Minkowski equality for equal-volume zero-centroid convex bodies**:
if `K, L, M ⊆ Space d` (`d ≥ 1`) are convex bodies with `vol K = vol L = vol M`,
`((1/2) • K) + ((1/2) • L) ⊆ M`, and `centroid K = 0 = centroid L`, then `K = L`. -/
private lemma brunn_minkowski_eq_of_centroid_zero {d : ℕ} (hd : 1 ≤ d)
    {K L M : Set (Space d)} (hK : ConvexBody K) (hL : ConvexBody L) (hM : ConvexBody M)
    (hvolKL : vol K = vol L) (hvolMK : vol M = vol K)
    (hsub : ((1 / 2 : ℝ) • K) + ((1 / 2 : ℝ) • L) ⊆ M)
    (hcK : centroid K = 0) (hcL : centroid L = 0) :
    K = L := by
  cases d with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      -- Dimension 1: compact convex body with vol V and centroid 0 is `[-V/2, V/2]`
      have h1d : ∀ {A : Set (Space 1)}, ConvexBody A → centroid A = 0 →
          A = {x : Space 1 | x 0 ∈ Icc (-(vol A / 2)) (vol A / 2)} := by
        intro A hA hcA
        let e1 : Space 1 ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
        have hmp : MeasurePreserving e1 volume volume :=
          MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
        let s : Set ℝ := {t : ℝ | (fun _ : Fin 1 => t) ∈ A}
        have hs_closed : IsClosed s :=
          hA.compact.isClosed.preimage (continuous_pi fun _ => continuous_id)
        obtain ⟨x0, hx0⟩ := hA.interiorNonempty
        have hs_ne : s.Nonempty := ⟨x0 0, by
          change (fun _ : Fin 1 => x0 0) ∈ A
          have hx0_eq : (fun _ : Fin 1 => x0 0) = x0 := by ext i; fin_cases i; rfl
          rw [hx0_eq]; exact interior_subset hx0⟩
        have hs_comp : IsCompact s := by
          have : s = (fun x : Space 1 => x 0) '' A := by
            ext t; constructor
            · intro ht; exact ⟨fun _ => t, ht, rfl⟩
            · rintro ⟨x, hx, rfl⟩
              change (fun _ : Fin 1 => x 0) ∈ A
              have hx_eq : (fun _ : Fin 1 => x 0) = x := by ext i; fin_cases i; rfl
              rwa [hx_eq]
          rw [this]; exact hA.compact.image (continuous_apply 0)
        set aA := sInf s
        set bA := sSup s
        have haA : aA ∈ s := hs_closed.csInf_mem hs_ne hs_comp.bddBelow
        have hbA : bA ∈ s := hs_closed.csSup_mem hs_ne hs_comp.bddAbove
        have hs_eq : s = Icc aA bA := by
          ext t; constructor
          · intro ht; exact ⟨csInf_le hs_comp.bddBelow ht, le_csSup hs_comp.bddAbove ht⟩
          · rintro ⟨h1, h2⟩
            by_cases hab : aA = bA
            · have ht : t = aA := by linarith
              rwa [ht]
            · have hlt : aA < bA := lt_of_le_of_ne (by linarith) hab
              let θ := (t - aA) / (bA - aA)
              have hcomb : (1 - θ) • (fun _ : Fin 1 => aA) + θ • (fun _ : Fin 1 => bA) =
                  fun _ : Fin 1 => t := by
                ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, θ]
                field_simp [(sub_pos.mpr hlt).ne']; ring
              have hmem := hA.convex haA hbA (a := 1 - θ) (b := θ)
                (by simp only [θ]; rw [sub_nonneg, div_le_one (sub_pos.mpr hlt)]; linarith)
                (div_nonneg (by linarith) (by linarith)) (by ring)
              rwa [hcomb] at hmem
        have hpre : e1 ⁻¹' s = A := by
          ext x; simp only [mem_preimage, s, mem_ofPred_eq, e1, MeasurableEquiv.funUnique_apply]
          constructor <;> intro hx <;> convert hx using 1 <;> ext i <;> fin_cases i <;> rfl
        have hvolA : vol A = bA - aA := by
          have hab : aA ≤ bA := csInf_le hs_comp.bddBelow hbA
          rw [vol, Measure.real, ← hpre,
            hmp.measure_preimage (MeasurableSet.nullMeasurableSet hs_closed.measurableSet),
            hs_eq, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        have hab : aA ≤ bA := csInf_le hs_comp.bddBelow hbA
        have hintA : (∫ x in A, x 0) = (bA ^ 2 - aA ^ 2) / 2 := by
          rw [← integral_indicator hA.compact.isClosed.measurableSet]
          have hcomp : ∀ x : Space 1, A.indicator (fun x => x 0) x =
              (s.indicator (fun t : ℝ => t)) (e1 x) := by
            intro x
            have hx : x ∈ A ↔ e1 x ∈ s := by rw [← hpre]; rfl
            by_cases h : x ∈ A
            · rw [indicator_of_mem h, indicator_of_mem (hx.mp h)]; rfl
            · rw [indicator_of_notMem h, indicator_of_notMem (mt hx.mpr h)]
          simp_rw [hcomp]
          rw [hmp.integral_comp e1.measurableEmbedding (s.indicator fun t : ℝ => t),
            integral_indicator hs_closed.measurableSet, hs_eq, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hab, integral_id]
        have hc0 : (vol A)⁻¹ * ∫ x in A, x 0 = 0 := by simpa [centroid] using congrFun hcA 0
        have hint0 : (∫ x in A, x 0) = 0 :=
          (mul_eq_zero.mp hc0).resolve_left (inv_ne_zero hA.vol_pos.ne')
        have hsum0 : aA + bA = 0 := by
          have hsq : bA ^ 2 - aA ^ 2 = 0 := by linarith [hintA, hint0]
          have hfac : (bA - aA) * (bA + aA) = 0 := by linarith
          have hba_pos : bA - aA ≠ 0 := by linarith [hA.vol_pos, hvolA]
          linarith [(mul_eq_zero.mp hfac).resolve_left hba_pos]
        have ha_eq : aA = -(vol A / 2) := by linarith
        have hb_eq : bA = vol A / 2 := by linarith
        have hpre_eq : A = e1 ⁻¹' Icc (-(vol A / 2)) (vol A / 2) := by
          rw [← ha_eq, ← hb_eq, ← hs_eq, hpre]
        ext x
        change x ∈ A ↔ x 0 ∈ Icc (-(vol A / 2)) (vol A / 2)
        conv_lhs => rw [hpre_eq]
        rfl
      rw [h1d hK hcK, h1d hL hcL, hvolKL]
    | succ d' =>
      let m' : ℕ := d' + 1
      have hm' : 1 ≤ m' := by omega
      apply convexBody_eq_of_suppFn_eq hK hL
      intro u hu
      obtain ⟨Q, hQ, hQ0⟩ := exists_ortho_sending_unit_to_e0 (by omega : 1 ≤ m' + 1) u hu
      let F := orthoFrame Q hQ
      let K' := F '' K
      let L' := F '' L
      let M' := F '' M
      have hK' : ConvexBody K' := convexBody_image_frame hK F
      have hL' : ConvexBody L' := convexBody_image_frame hL F
      have hM' : ConvexBody M' := convexBody_image_frame hM F
      set V := vol K' with hV_def
      have hVpos : 0 < V := hK'.vol_pos
      have hvolL' : vol L' = V := by
        rw [hV_def, vol_image_frame, vol_image_frame, orthoFrame_abs_det, one_mul, one_mul, hvolKL]
      have hvolM' : vol M' = V := by
        rw [hV_def, vol_image_frame, vol_image_frame, orthoFrame_abs_det, one_mul, one_mul, hvolMK]
      have hsub' : ((1 / 2 : ℝ) • K') + ((1 / 2 : ℝ) • L') ⊆ M' := by
        rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
        refine ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y, hsub ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
        rw [map_add, map_smul, map_smul]
      have hcK'0 : centroid K' 0 = 0 := by
        rw [centroid_orthoFrame hK Q hQ, hcK]; simp [Matrix.mulVec]
      have hcL'0 : centroid L' 0 = 0 := by
        rw [centroid_orthoFrame hL Q hQ, hcL]; simp [Matrix.mulVec]
      have hsuppK : suppFn K u = projMax K' := by
        unfold suppFn projMax; congr 1; ext t
        simp only [mem_image, K', F, orthoFrame, frameOfMat, LinearEquiv.coe_mk]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨Q.mulVec x, ⟨x, hx, rfl⟩, hQ0 x⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (hQ0 x).symm⟩
      have hsuppL : suppFn L u = projMax L' := by
        unfold suppFn projMax; congr 1; ext t
        simp only [mem_image, L', F, orthoFrame, frameOfMat, LinearEquiv.coe_mk]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨Q.mulVec x, ⟨x, hx, rfl⟩, hQ0 x⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (hQ0 x).symm⟩
      rw [hsuppK, hsuppL]
      let f : ℝ → ℝ := sliceVol K'
      let g : ℝ → ℝ := sliceVol L'
      let h : ℝ → ℝ := sliceVol M'
      set aK := projMin K'
      set bK := projMax K'
      set aL := projMin L'
      set bL := projMax L'
      set aM := projMin M'
      set bM := projMax M'
      obtain ⟨habK, ⟨xmK, hxmK, hxmK0⟩, ⟨xMK, hxMK, hxMK0⟩, hmemK⟩ := convexBody_proj_bounds hK'
      obtain ⟨habL, ⟨xmL, hxmL, hxmL0⟩, ⟨xML, hxML, hxML0⟩, hmemL⟩ := convexBody_proj_bounds hL'
      obtain ⟨habM, _, _, hmemM⟩ := convexBody_proj_bounds hM'
      have haM_le : aM ≤ (aK + aL) / 2 := by
        have hm := (hmemM _ (hsub' ⟨_, ⟨xmK, hxmK, rfl⟩, _, ⟨xmL, hxmL, rfl⟩, rfl⟩)).1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxmK0, hxmL0] at hm; linarith
      have hbM_ge : (bK + bL) / 2 ≤ bM := by
        have hm := (hmemM _ (hsub' ⟨_, ⟨xMK, hxMK, rfl⟩, _, ⟨xML, hxML, rfl⟩, rfl⟩)).2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxMK0, hxML0] at hm; linarith
      have hf_cont : ContinuousOn f (Ioo aK bK) := sliceVol_continuousOn hm' hK'
      have hg_cont : ContinuousOn g (Ioo aL bL) := sliceVol_continuousOn hm' hL'
      have hh_cont : ContinuousOn h (Ioo aM bM) := sliceVol_continuousOn hm' hM'
      have hf_pos : ∀ t ∈ Ioo aK bK, 0 < f t := fun t ht => (slice0_convexBody hK' ht).vol_pos
      have hg_pos : ∀ t ∈ Ioo aL bL, 0 < g t := fun t ht => (slice0_convexBody hL' ht).vol_pos
      have hh_nn : ∀ t, 0 ≤ h t := fun _ => ENNReal.toReal_nonneg
      have hint_slice : ∀ {A : Set (Space (m' + 1))}, ConvexBody A → Integrable (sliceVol A) volume := by
        intro A hA
        obtain ⟨R, hR⟩ := hA.compact.isBounded.subset_closedBall 0
        let C := vol (Metric.closedBall (0 : Space m') R)
        have hC : ∀ t : ℝ, sliceVol A t ≤ C := fun t => by
          have hsub_b : slice0 A t ⊆ Metric.closedBall (0 : Space m') R := fun y hy => by
            have hmem := hR hy
            rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
            rw [pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hmem)]
            intro i
            simpa [split0_symm_succ] using (norm_le_pi_norm ((split0 m').symm (t, y)) i.succ).trans hmem
          exact ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono hsub_b)
        have hsupp : sliceVol A = (Icc (projMin A) (projMax A)).indicator (sliceVol A) := by
          ext t; by_cases ht : t ∈ Icc (projMin A) (projMax A)
          · rw [indicator_of_mem ht]
          · rw [indicator_of_notMem ht]; simp [sliceVol, slice0_eq_empty_of_notMem_Icc hA ht, vol]
        have hae : AEStronglyMeasurable (sliceVol A) (volume.restrict (Icc (projMin A) (projMax A))) := by
          have hres : volume.restrict (Ioo (projMin A) (projMax A)) =
              volume.restrict (Icc (projMin A) (projMax A)) :=
            Measure.restrict_congr_set Ioo_ae_eq_Icc
          rw [← hres]; exact (sliceVol_continuousOn hm' hA).aestronglyMeasurable isOpen_Ioo.measurableSet
        have hIcc : IntegrableOn (sliceVol A) (Icc (projMin A) (projMax A)) volume := by
          have : IsFiniteMeasure (volume.restrict (Icc (projMin A) (projMax A))) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
          refine (integrable_const C).mono' hae ((ae_restrict_iff' measurableSet_Icc).mpr
            (Eventually.of_forall fun t _ => by
              rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ sliceVol A t from ENNReal.toReal_nonneg)]
              exact hC t))
        rw [hsupp]; exact (integrable_indicator_iff measurableSet_Icc).mpr hIcc
      have hf_int_all : Integrable f volume := hint_slice hK'
      have hg_int_all : Integrable g volume := hint_slice hL'
      have hh_int_all : Integrable h volume := hint_slice hM'
      have hf_tot : (∫ t in aK..bK, f t) = V := by
        rw [← vol_inter_coord0_Icc hK'.compact habK.le]
        rw [inter_eq_left.mpr fun x hx => hmemK x hx]
      have hg_tot : (∫ t in aL..bL, g t) = V := by
        rw [← vol_inter_coord0_Icc hL'.compact habL.le]
        rw [inter_eq_left.mpr fun x hx => hmemL x hx, hvolL']
      have hh_tot : (∫ t in aM..bM, h t) = V := by
        rw [← vol_inter_coord0_Icc hM'.compact habM.le]
        rw [inter_eq_left.mpr fun x hx => hmemM x hx, hvolM']
      have hf_cent : (∫ t in aK..bK, t * f t) = 0 := by
        have h1 := integral_coord0_on_compact hK'.compact (φ := id)
          ((continuous_apply 0).continuousOn.integrableOn_compact hK'.compact)
        have h0 : (∫ x in K', x 0) = 0 := by
          simp only [centroid] at hcK'0
          exact (mul_eq_zero.mp hcK'0).resolve_left (inv_ne_zero hVpos.ne')
        have hsupp : (fun t : ℝ => t * f t) = (Icc aK bK).indicator (fun t => t * f t) := by
          ext t; by_cases ht : t ∈ Icc aK bK
          · rw [indicator_of_mem ht]
          · rw [indicator_of_notMem ht]; simp [f, sliceVol, slice0_eq_empty_of_notMem_Icc hK' ht, vol]
        rw [intervalIntegral.integral_of_le habK.le, ← integral_Icc_eq_integral_Ioc,
          ← integral_indicator measurableSet_Icc, ← hsupp]
        simpa [f] using h1.symm.trans h0
      have hg_cent : (∫ t in aL..bL, t * g t) = 0 := by
        have h1 := integral_coord0_on_compact hL'.compact (φ := id)
          ((continuous_apply 0).continuousOn.integrableOn_compact hL'.compact)
        have h0 : (∫ x in L', x 0) = 0 := by
          simp only [centroid] at hcL'0
          exact (mul_eq_zero.mp hcL'0).resolve_left (inv_ne_zero (hvolL' ▸ hVpos).ne')
        have hsupp : (fun t : ℝ => t * g t) = (Icc aL bL).indicator (fun t => t * g t) := by
          ext t; by_cases ht : t ∈ Icc aL bL
          · rw [indicator_of_mem ht]
          · rw [indicator_of_notMem ht]; simp [g, sliceVol, slice0_eq_empty_of_notMem_Icc hL' ht, vol]
        rw [intervalIntegral.integral_of_le habL.le, ← integral_Icc_eq_integral_Ioc,
          ← integral_indicator measurableSet_Icc, ← hsupp]
        simpa [g] using h1.symm.trans h0
      obtain ⟨x, hx_mem, hx_mono, hx_cont, hx_deriv, hx_hi_lim, hx_int_lim⟩ :=
        exists_cdf_inverse habK hVpos hf_cont hf_pos hf_int_all hf_tot hf_cent
      obtain ⟨y, hy_mem, hy_mono, hy_cont, hy_deriv, hy_hi_lim, hy_int_lim⟩ :=
        exists_cdf_inverse habL hVpos hg_cont hg_pos hg_int_all hg_tot hg_cent
      let z : ℝ → ℝ := fun u => (x u + y u) / 2
      let z' : ℝ → ℝ := fun u => (V / f (x u) + V / g (y u)) / 2
      have hz_mem : ∀ u ∈ Ioo (0 : ℝ) 1, z u ∈ Ioo aM bM := fun u hu => by
        dsimp only [z]
        exact ⟨by linarith [(hx_mem u hu).1, (hy_mem u hu).1, haM_le],
         by linarith [(hx_mem u hu).2, (hy_mem u hu).2, hbM_ge]⟩
      have hz_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt z (z' u) u := fun u hu =>
        ((hx_deriv u hu).add (hy_deriv u hu)).div_const 2
      have hx_co : ContinuousOn x (Ioo 0 1) := fun u hu => (hx_cont u hu).continuousWithinAt
      have hy_co : ContinuousOn y (Ioo 0 1) := fun u hu => (hy_cont u hu).continuousWithinAt
      have hz'_cont : ContinuousOn z' (Ioo 0 1) :=
        ((continuousOn_const.div (hf_cont.comp hx_co hx_mem)
            fun u hu => (hf_pos (x u) (hx_mem u hu)).ne').add
         (continuousOn_const.div (hg_cont.comp hy_co hy_mem)
            fun u hu => (hg_pos (y u) (hy_mem u hu)).ne')).div_const 2
      have hBM_pt : ∀ u ∈ Ioo (0 : ℝ) 1, Real.sqrt (f (x u) * g (y u)) ≤ h (z u) := fun u hu => by
        have hsub_sl : ((1 - (1 / 2 : ℝ)) • slice0 K' (x u)) + ((1 / 2 : ℝ) • slice0 L' (y u)) ⊆
            slice0 M' (z u) := by
          rintro _ ⟨_, ⟨p₁, hp₁, rfl⟩, _, ⟨p₂, hp₂, rfl⟩, rfl⟩
          change (split0 m').symm (z u, (1 - 1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) ∈ M'
          have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
          rw [h12]
          have hp : (z u, (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) =
              (1 / 2 : ℝ) • (x u, p₁) + (1 / 2 : ℝ) • (y u, p₂) := by
            apply Prod.ext
            · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, z]; ring
            · rfl
          rw [hp, split0_symm_linear]
          exact hsub' ⟨_, ⟨_, hp₁, rfl⟩, _, ⟨_, hp₂, rfl⟩, rfl⟩
        have hBM := brunn_minkowski_convex_combo hm' (slice0_convexBody hK' (hx_mem u hu))
          (slice0_convexBody hL' (hy_mem u hu))
          (slice0_convexBody hM' (hz_mem u hu)).compact.isClosed.measurableSet
          (slice0_convexBody hM' (hz_mem u hu)).compact.measure_lt_top.ne
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hsub_sl
        have hf_p : 0 < f (x u) := hf_pos (x u) (hx_mem u hu)
        have hg_p : 0 < g (y u) := hg_pos (y u) (hy_mem u hu)
        have h_p : 0 ≤ h (z u) := hh_nn (z u)
        set A := (f (x u)) ^ ((1 : ℝ) / m')
        set B := (g (y u)) ^ ((1 : ℝ) / m')
        have hA : 0 < A := Real.rpow_pos_of_pos hf_p _
        have hB : 0 < B := Real.rpow_pos_of_pos hg_p _
        have hamgm : Real.sqrt (A * B) ≤ (1 - 1 / 2 : ℝ) * A + (1 / 2 : ℝ) * B := by
          have hsq : 0 ≤ (Real.sqrt A - Real.sqrt B) ^ 2 := sq_nonneg _
          have h1 : Real.sqrt (A * B) = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA.le B
          nlinarith [Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
        have hle : Real.sqrt (A * B) ≤ (h (z u)) ^ ((1 : ℝ) / m') := hamgm.trans hBM
        have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle m'
        rw [one_div, Real.rpow_inv_natCast_pow h_p (by omega)] at hpow
        have hlhs : (Real.sqrt (A * B)) ^ m' = Real.sqrt (f (x u) * g (y u)) := by
          rw [sqrt_pow_eq (mul_nonneg hA.le hB.le) m', mul_pow]
          dsimp only [A, B]
          rw [one_div, Real.rpow_inv_natCast_pow hf_p.le (by omega),
            Real.rpow_inv_natCast_pow hg_p.le (by omega)]
        rwa [hlhs] at hpow
      have hprod_ge : ∀ u ∈ Ioo (0 : ℝ) 1, V ≤ h (z u) * z' u := fun u hu => by
        have hf_p : 0 < f (x u) := hf_pos (x u) (hx_mem u hu)
        have hg_p : 0 < g (y u) := hg_pos (y u) (hy_mem u hu)
        have hz'_pos : 0 < z' u := by dsimp only [z']; positivity
        have h1 : Real.sqrt (f (x u) * g (y u)) * z' u ≤ h (z u) * z' u :=
          mul_le_mul_of_nonneg_right (hBM_pt u hu) hz'_pos.le
        have h2 : V ≤ Real.sqrt (f (x u) * g (y u)) * z' u := by
          have hsq : 0 ≤ (Real.sqrt (f (x u)) - Real.sqrt (g (y u))) ^ 2 := sq_nonneg _
          have hmul : Real.sqrt (f (x u) * g (y u)) = Real.sqrt (f (x u)) * Real.sqrt (g (y u)) :=
            Real.sqrt_mul hf_p.le _
          have hden : 0 < f (x u) * g (y u) := mul_pos hf_p hg_p
          have hsum_ge : 2 * Real.sqrt (f (x u) * g (y u)) ≤ f (x u) + g (y u) := by
            nlinarith [Real.sq_sqrt hf_p.le, Real.sq_sqrt hg_p.le]
          have hrew : Real.sqrt (f (x u) * g (y u)) * z' u =
              V * ((f (x u) + g (y u)) / (2 * Real.sqrt (f (x u) * g (y u)))) := by
            dsimp only [z']
            have hsr : Real.sqrt (f (x u) * g (y u)) ^ 2 = f (x u) * g (y u) := Real.sq_sqrt hden.le
            have hsr_ne : Real.sqrt (f (x u) * g (y u)) ≠ 0 := (Real.sqrt_pos.mpr hden).ne'
            field_simp [hf_p.ne', hg_p.ne', hsr_ne]; nlinarith [hsr]
          rw [hrew]
          have hge1 : 1 ≤ (f (x u) + g (y u)) / (2 * Real.sqrt (f (x u) * g (y u))) := by
            rw [one_le_div (by positivity)]; exact hsum_ge
          nlinarith
        exact h2.trans h1
      let ψ : ℝ → ℝ := fun u => h (z u) * z' u - V
      have hψ_cont : ContinuousOn ψ (Ioo 0 1) :=
        ((hh_cont.comp ((hx_co.add hy_co).div_const 2) hz_mem).mul hz'_cont).sub continuousOn_const
      have hψ_bound : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → (∫ u in ε..(1 - ε), ψ u) ≤ 2 * V * ε := by
        intro ε hε0 hε1
        have hIcc : uIcc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := by
          rw [uIcc_of_le (by linarith)]
          intro w hw; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
        have hcov : (∫ u in ε..(1 - ε), h (z u) * z' u) = ∫ t in z ε..z (1 - ε), h t :=
          intervalIntegral.integral_comp_mul_deriv' (fun w hw => hz_deriv w (hIcc hw))
            (hz'_cont.mono hIcc)
            (hh_cont.mono (by rintro _ ⟨w, hw, rfl⟩; exact hz_mem w (hIcc hw)))
        have hε_mem : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε0, by linarith⟩
        have h1ε_mem : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hz_le : z ε ≤ z (1 - ε) := by
          dsimp only [z]
          have hxle := hx_mono.monotoneOn hε_mem h1ε_mem (by linarith)
          have hyle := hy_mono.monotoneOn hε_mem h1ε_mem (by linarith)
          linarith
        have hz_sub : Icc (z ε) (z (1 - ε)) ⊆ Icc aM bM := fun t ht =>
          ⟨(hz_mem ε hε_mem).1.le.trans ht.1, ht.2.trans (hz_mem (1 - ε) h1ε_mem).2.le⟩
        have hleV : (∫ t in z ε..z (1 - ε), h t) ≤ V := by
          rw [← hh_tot, intervalIntegral.integral_of_le hz_le,
            intervalIntegral.integral_of_le habM.le,
            ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
          exact setIntegral_mono_set hh_int_all.integrableOn (Eventually.of_forall hh_nn)
            (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hz_sub, measure_empty]))
        have hint_hz : IntervalIntegrable (fun u => h (z u) * z' u) volume ε (1 - ε) :=
          (((hh_cont.comp ((hx_co.add hy_co).div_const 2) hz_mem).mul hz'_cont).mono hIcc).intervalIntegrable
        have hsplit : (∫ u in ε..(1 - ε), ψ u) =
            (∫ u in ε..(1 - ε), h (z u) * z' u) - ∫ _u in ε..(1 - ε), V :=
          intervalIntegral.integral_sub hint_hz (continuous_const.intervalIntegrable ε (1 - ε))
        rw [hsplit, hcov, intervalIntegral.integral_const, smul_eq_mul]
        linarith
      have hψ_zero : ∀ u ∈ Ioo (0 : ℝ) 1, ψ u = 0 :=
        continuousOn_nonneg_eq_zero_of_integral_bound hVpos hψ_cont
          (fun u hu => sub_nonneg.mpr (hprod_ge u hu)) hψ_bound
      have hfg_eq : ∀ u ∈ Ioo (0 : ℝ) 1, f (x u) = g (y u) := fun u hu => by
        have h0 : h (z u) * z' u = V := sub_eq_zero.mp (hψ_zero u hu)
        have hf_p : 0 < f (x u) := hf_pos (x u) (hx_mem u hu)
        have hg_p : 0 < g (y u) := hg_pos (y u) (hy_mem u hu)
        have hz'_pos : 0 < z' u := by dsimp only [z']; positivity
        have h1 : Real.sqrt (f (x u) * g (y u)) * z' u ≤ V :=
          (mul_le_mul_of_nonneg_right (hBM_pt u hu) hz'_pos.le).trans h0.le
        have hden : 0 < f (x u) * g (y u) := mul_pos hf_p hg_p
        have hsr : Real.sqrt (f (x u) * g (y u)) ^ 2 = f (x u) * g (y u) := Real.sq_sqrt hden.le
        have hsr_ne : Real.sqrt (f (x u) * g (y u)) ≠ 0 := (Real.sqrt_pos.mpr hden).ne'
        have hrew : Real.sqrt (f (x u) * g (y u)) * z' u =
            V * ((f (x u) + g (y u)) / (2 * Real.sqrt (f (x u) * g (y u)))) := by
          dsimp only [z']; field_simp [hf_p.ne', hg_p.ne', hsr_ne]; nlinarith [hsr]
        rw [hrew] at h1
        have hle1 : (f (x u) + g (y u)) / (2 * Real.sqrt (f (x u) * g (y u))) ≤ 1 := by nlinarith
        have hsum_le : f (x u) + g (y u) ≤ 2 * Real.sqrt (f (x u) * g (y u)) := by
          rwa [div_le_one (by positivity)] at hle1
        have hsq0 : (Real.sqrt (f (x u)) - Real.sqrt (g (y u))) ^ 2 ≤ 0 := by
          have hmul : Real.sqrt (f (x u) * g (y u)) = Real.sqrt (f (x u)) * Real.sqrt (g (y u)) :=
            Real.sqrt_mul hf_p.le _
          nlinarith [Real.sq_sqrt hf_p.le, Real.sq_sqrt hg_p.le]
        have heq_sr : Real.sqrt (f (x u)) = Real.sqrt (g (y u)) := by
          nlinarith [sq_nonneg (Real.sqrt (f (x u)) - Real.sqrt (g (y u)))]
        have := congrArg (fun r => r ^ 2) heq_sr
        simpa [Real.sq_sqrt hf_p.le, Real.sq_sqrt hg_p.le] using this
      have hdiff_const : ∀ u ∈ Ioo (0 : ℝ) 1, y u - x u = y (1 / 2) - x (1 / 2) := by
        have hd0 : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun w => y w - x w) 0 u := fun u hu => by
          have hsub_d := (hy_deriv u hu).sub (hx_deriv u hu)
          rw [hfg_eq u hu, sub_self] at hsub_d
          exact hsub_d
        intro u hu
        rcases lt_trichotomy u (1 / 2) with hlt | rfl | hgt
        · have hsub_Icc : Icc u (1 / 2) ⊆ Ioo (0 : ℝ) 1 := fun w hw =>
            ⟨hu.1.trans_le hw.1, hw.2.trans_lt (by norm_num)⟩
          obtain ⟨w, _, hw⟩ := exists_hasDerivAt_eq_slope (fun t => y t - x t) (fun _ => 0) hlt
            (fun t ht => (hd0 t (hsub_Icc ht)).continuousAt.continuousWithinAt)
            (fun t ht => hd0 t (hsub_Icc (Ioo_subset_Icc_self ht)))
          have h0 : (y (1 / 2) - x (1 / 2)) - (y u - x u) = 0 :=
            (div_eq_zero_iff.mp hw.symm).resolve_right (sub_pos.mpr hlt).ne'
          linarith
        · rfl
        · have hsub_Icc : Icc (1 / 2) u ⊆ Ioo (0 : ℝ) 1 := fun w hw =>
            ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le hw.1, hw.2.trans_lt hu.2⟩
          obtain ⟨w, _, hw⟩ := exists_hasDerivAt_eq_slope (fun t => y t - x t) (fun _ => 0) hgt
            (fun t ht => (hd0 t (hsub_Icc ht)).continuousAt.continuousWithinAt)
            (fun t ht => hd0 t (hsub_Icc (Ioo_subset_Icc_self ht)))
          have h0 : (y u - x u) - (y (1 / 2) - x (1 / 2)) = 0 :=
            (div_eq_zero_iff.mp hw.symm).resolve_right (sub_pos.mpr hgt).ne'
          linarith
      set c := y (1 / 2) - x (1 / 2)
      have hc0 : c = 0 := by
        have hseq_eq : ∀ n : ℕ, c * (1 - 2 / (n + 3 : ℝ)) =
            (∫ u in (1 / (n + 3 : ℝ))..(1 - 1 / (n + 3 : ℝ)), y u) -
            (∫ u in (1 / (n + 3 : ℝ))..(1 - 1 / (n + 3 : ℝ)), x u) := by
          intro n
          set ε := 1 / (n + 3 : ℝ) with hε_def
          have hε0 : 0 < ε := by positivity
          have hε1 : ε < 1 / 2 := by
            rw [hε_def, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
          have hIcc : uIcc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := by
            rw [uIcc_of_le (by linarith)]
            intro w hw; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
          have hsub_int := intervalIntegral.integral_sub (μ := volume)
            (hy_co.mono hIcc).intervalIntegrable (hx_co.mono hIcc).intervalIntegrable
          have hc_int : (∫ u in ε..(1 - ε), (y u - x u)) = c * (1 - 2 * ε) := by
            rw [intervalIntegral.integral_congr fun w hw => hdiff_const w (hIcc hw),
              intervalIntegral.integral_const, smul_eq_mul]; ring
          have h2ε : 1 - 2 / (n + 3 : ℝ) = 1 - 2 * ε := by rw [hε_def]; ring
          rw [h2ε, ← hc_int, hsub_int]
        have htend_lhs : Tendsto (fun n : ℕ => c * (1 - 2 / (n + 3 : ℝ))) atTop (𝓝 c) := by
          have h0 : Tendsto (fun n : ℕ => (2 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h1 := (tendsto_const_nhds (x := c)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
          simpa using h1
        have htend_rhs : Tendsto (fun n : ℕ => c * (1 - 2 / (n + 3 : ℝ))) atTop (𝓝 0) := by
          simp_rw [hseq_eq]
          simpa using hy_int_lim.sub hx_int_lim
        exact tendsto_nhds_unique htend_lhs htend_rhs
      have hyx_eq : ∀ n : ℕ, y (1 - 1 / (n + 3 : ℝ)) = x (1 - 1 / (n + 3 : ℝ)) := fun n => by
        have hn : (0 : ℝ) < n + 3 := by positivity
        have hfp : (0 : ℝ) < 1 / (n + 3 : ℝ) := by positivity
        have hfl : 1 / (n + 3 : ℝ) < 1 := (div_lt_one hn).mpr (by linarith)
        have hu_mem : 1 - 1 / (n + 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have h := hdiff_const _ hu_mem
        linarith [hc0]
      have hy_lim' : Tendsto (fun n : ℕ => x (1 - 1 / (n + 3 : ℝ))) atTop (𝓝 bL) := by
        simpa only [hyx_eq] using hy_hi_lim
      exact tendsto_nhds_unique hx_hi_lim hy_lim'

set_option maxHeartbeats 800000 in
/-- **Orthogonal interval factor**: if `B ⊆ Space (d + 1)` (`d ≥ 1`) is an isotropic `SymmBody`
with `|x 0| ≤ √3` on `B`, then `B = [-√3, √3] × B₀` where `B₀ = slice0 B 0` is an isotropic
`SymmBody` in `Space d` and `vol B = 2 √3 * vol B₀`. -/
private lemma symmBody_ortho_interval_factor {d : ℕ} (hd : 1 ≤ d) {B : Set (Space (d + 1))}
    (hB : SymmBody B) (hiso : cov (unif B) = 1) (hbound : ∀ x ∈ B, |x 0| ≤ Real.sqrt 3) :
    let B0 := slice0 B 0
    SymmBody B0 ∧ cov (unif B0) = 1 ∧ vol B = 2 * Real.sqrt 3 * vol B0 ∧
      B = {x : Space (d + 1) | x 0 ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) ∧ (split0 d x).2 ∈ B0} := by
  intro B0
  have hsr3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsr3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  obtain ⟨hmin_eq, hR_pos⟩ := symmBody_projMin_eq_neg_projMax hB
  set R := projMax B with hR_def
  have hR_le : R ≤ Real.sqrt 3 := by
    obtain ⟨_, _, ⟨xM, hxMB, hxM0⟩, _⟩ := convexBody_proj_bounds hB.toConvexBody
    rw [hR_def, ← hxM0]; exact (le_abs_self _).trans (hbound xM hxMB)
  let φ : ℝ → ℝ := sliceVol B
  have hφ_even : ∀ t, φ (-t) = φ t := symmBody_sliceVol_even hB
  have hφ_anti : AntitoneOn φ (Icc 0 R) := (symmBody_sliceVol_antitoneOn hd hB).mono fun _ h => h.1
  have hφ_cont : ContinuousOn φ (Ioo (-R) R) := by
    have := sliceVol_continuousOn hd hB.toConvexBody
    rwa [hmin_eq] at this
  have hφ_int_all : IntegrableOn φ (Icc (-R) R) volume := by
    have hsub_b : ∀ t : ℝ, φ t ≤ φ 0 := fun t => by
      by_cases ht : 0 ≤ t
      · exact symmBody_sliceVol_antitoneOn hd hB (le_refl 0) ht ht
      · rw [← hφ_even t]
        have hnt : (0 : ℝ) ≤ -t := by linarith
        exact symmBody_sliceVol_antitoneOn hd hB (le_refl 0) hnt hnt
    have hres : volume.restrict (Ioo (-R) R) = volume.restrict (Icc (-R) R) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc
    have hae : AEStronglyMeasurable φ (volume.restrict (Icc (-R) R)) := by
      rw [← hres]; exact hφ_cont.aestronglyMeasurable isOpen_Ioo.measurableSet
    have : IsFiniteMeasure (volume.restrict (Icc (-R) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    exact (integrable_const (φ 0)).mono' hae ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun t _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ φ t from ENNReal.toReal_nonneg)]; exact hsub_b t))
  have hφ_int : IntegrableOn φ (Icc 0 R) volume :=
    hφ_int_all.mono_set (Icc_subset_Icc_left (by linarith))
  have hφ_vol : 2 * (∫ t in (0 : ℝ)..R, φ t) = vol B := by
    have h1 := vol_inter_coord0_Icc hB.compact (a := -R) (b := R) (by linarith)
    have heq : B ∩ {x : Space (d + 1) | x 0 ∈ Icc (-R) R} = B :=
      inter_eq_left.mpr fun x hx => by
        simpa [hmin_eq] using (convexBody_proj_bounds hB.toConvexBody).2.2.2 x hx
    rw [heq] at h1
    have hsplit : (∫ t in (-R)..R, φ t) = (∫ t in (-R)..0, φ t) + (∫ t in (0 : ℝ)..R, φ t) := by
      have hi1 : IntervalIntegrable φ volume (-R) 0 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
          (hφ_int_all.mono_set (Icc_subset_Icc_right hR_pos.le))
      exact (intervalIntegral.integral_add_adjacent_intervals hi1
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hR_pos.le).mpr hφ_int)).symm
    have hneg_eq : (∫ t in (-R)..0, φ t) = ∫ t in (0 : ℝ)..R, φ t := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) (f := φ)
      simp only [neg_zero, hφ_even] at h
      exact h.symm
    linarith [h1, hsplit, hneg_eq]
  have hφ_sq : 2 * (∫ t in (0 : ℝ)..R, t ^ 2 * φ t) = vol B := by
    have hcov00 : (cov (unif B)) 0 0 = 1 := by rw [hiso]; simp
    have hA_sq : (∫ x in B, (x 0) ^ 2) = vol B := by
      simp only [cov, Matrix.of_apply] at hcov00
      have hfun : (fun x : Space (d + 1) => x 0 * x 0 * unif B x) =
          B.indicator (fun x => (x 0) ^ 2 * (vol B)⁻¹) := by
        ext x; by_cases hx : x ∈ B <;> simp [unif, hx, sq]
      rw [hfun, integral_indicator hB.compact.isClosed.measurableSet, integral_mul_const] at hcov00
      have hvol_ne := hB.vol_pos.ne'
      calc ∫ x in B, (x 0) ^ 2 = ((∫ x in B, (x 0) ^ 2) * (vol B)⁻¹) * vol B := by field_simp [hvol_ne]
        _ = 1 * vol B := by rw [hcov00]
        _ = vol B := one_mul _
    have hfub := integral_coord0_on_compact hB.compact (φ := fun t : ℝ => t ^ 2)
      (((continuous_apply 0).pow 2).continuousOn.integrableOn_compact hB.compact)
    have hsupp : (fun t : ℝ => t ^ 2 * φ t) = (Icc (-R) R).indicator (fun t => t ^ 2 * φ t) := by
      ext t; by_cases ht : t ∈ Icc (-R) R
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht]
        have ht' : t ∉ Icc (projMin B) (projMax B) := by rwa [hmin_eq]
        simp [φ, sliceVol, slice0_eq_empty_of_notMem_Icc hB.toConvexBody ht', vol]
    have htot : (∫ t in (-R)..R, t ^ 2 * φ t) = vol B := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
        ← integral_indicator measurableSet_Icc, ← hsupp]
      exact hfub.symm.trans hA_sq
    have hint_t2_all : IntegrableOn (fun t : ℝ => t ^ 2 * φ t) (Icc (-R) R) volume := by
      have hb : ∀ t ∈ Icc (-R) R, ‖t ^ 2 * φ t‖ ≤ R ^ 2 * ‖φ t‖ := fun t ht => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
        exact mul_le_mul_of_nonneg_right (by nlinarith [ht.1, ht.2]) (norm_nonneg _)
      exact (hφ_int_all.norm.const_mul (R ^ 2)).mono'
        (((continuous_pow 2).aestronglyMeasurable.restrict).mul hφ_int_all.aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hb))
    have hsplit : (∫ t in (-R)..R, t ^ 2 * φ t) =
        (∫ t in (-R)..0, t ^ 2 * φ t) + (∫ t in (0 : ℝ)..R, t ^ 2 * φ t) := by
      have hi1 : IntervalIntegrable (fun t : ℝ => t ^ 2 * φ t) volume (-R) 0 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
          (hint_t2_all.mono_set (Icc_subset_Icc_right hR_pos.le))
      have hi2 : IntervalIntegrable (fun t : ℝ => t ^ 2 * φ t) volume 0 R :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hR_pos.le).mpr
          (hint_t2_all.mono_set (Icc_subset_Icc_left (by linarith)))
      exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have hneg_eq : (∫ t in (-R)..0, t ^ 2 * φ t) = ∫ t in (0 : ℝ)..R, t ^ 2 * φ t := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) (f := fun t : ℝ => t ^ 2 * φ t)
      simp only [neg_zero, neg_sq, hφ_even] at h
      exact h.symm
    linarith [htot, hsplit, hneg_eq]
  -- Chebyshev A forces `R = √3` and `φ` constant on `(-√3, √3)`
  have hcheb := antitone_second_moment_le hR_pos hφ_anti hφ_int
  have hR_sq_ge : 3 ≤ R ^ 2 := by nlinarith [hB.vol_pos, hφ_vol, hφ_sq, hcheb]
  have hR_eq : R = Real.sqrt 3 := by
    have h1 : Real.sqrt 3 ≤ R := by
      rw [← Real.sqrt_sq hR_pos.le]; exact Real.sqrt_le_sqrt hR_sq_ge
    linarith [hR_le]
  have hcheb_eq : 3 * (∫ t in (0 : ℝ)..R, t ^ 2 * φ t) = R ^ 2 * (∫ t in (0 : ℝ)..R, φ t) := by
    have hR2 : R ^ 2 = 3 := by rw [hR_eq, hsr3_sq]
    rw [hR2]; linarith [hφ_vol, hφ_sq]
  have hφ_const_pos : ∀ t ∈ Ioo (0 : ℝ) R, φ t = φ (R / Real.sqrt 3) :=
    antitone_second_moment_eq_const hR_pos hφ_anti
      (hφ_cont.mono (Ioo_subset_Ioo (by linarith) (le_refl R))) hφ_int hcheb_eq
  have hφ_const_all : ∀ t ∈ Ioo (-R) R, φ t = φ 0 := by
    have hc0 : φ (R / Real.sqrt 3) = φ 0 := by
      have htend : Tendsto (fun n : ℕ => R / (n + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcont0 : ContinuousAt φ 0 :=
        hφ_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hR_pos⟩)
      have h1 : Tendsto (fun n : ℕ => φ (R / (n + 2 : ℝ))) atTop (𝓝 (φ 0)) :=
        hcont0.tendsto.comp htend
      have h2 : Tendsto (fun n : ℕ => φ (R / (n + 2 : ℝ))) atTop (𝓝 (φ (R / Real.sqrt 3))) := by
        refine tendsto_const_nhds.congr fun n => (hφ_const_pos _ ?_).symm
        exact ⟨by positivity, (div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)).mpr (by nlinarith)⟩
      exact tendsto_nhds_unique h2 h1
    intro t ht
    rcases lt_trichotomy t 0 with hneg | rfl | hpos
    · rw [← hφ_even t, hφ_const_pos (-t) ⟨by linarith, by linarith [ht.1]⟩, hc0]
    · rfl
    · rw [hφ_const_pos t ⟨hpos, ht.2⟩, hc0]
  -- `B0 = slice0 B 0` is a `SymmBody`
  have h0_mem : (0 : ℝ) ∈ Ioo (projMin B) (projMax B) := by rw [hmin_eq]; exact ⟨by linarith, hR_pos⟩
  have hB0_cb : ConvexBody B0 := slice0_convexBody hB.toConvexBody h0_mem
  have hB0 : SymmBody B0 :=
    { toConvexBody := hB0_cb
      symm := fun y hy => by
        change (split0 d).symm (0, -y) ∈ B
        have h := hB.symm _ hy
        rw [← split0_symm_neg, neg_zero] at h
        exact h }
  -- Volume of `B` is `2 √3 * vol B0`
  have hvolB : vol B = 2 * Real.sqrt 3 * vol B0 := by
    have h1 : (∫ t in (0 : ℝ)..R, φ t) = R * vol B0 := by
      have hcongr : (∫ t in Ioo (0 : ℝ) R, φ t) = ∫ _t in Ioo (0 : ℝ) R, vol B0 :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht =>
          hφ_const_all t ⟨by linarith [ht.1], ht.2⟩
      rw [intervalIntegral.integral_of_le hR_pos.le, integral_Ioc_eq_integral_Ioo, hcongr,
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hR_pos.le, sub_zero]
    rw [← hφ_vol, h1, hR_eq]; ring
  -- Every interior slice `slice0 B t` is a translate of `B0` by `c(t) = centroid (slice0 B t)`!
  let c : ℝ → Space d := fun t => centroid (slice0 B t)
  have hslice_trans : ∀ t ∈ Ioo (-R) R, slice0 B t = (fun y => y + c t) '' B0 := by
    intro t ht
    have ht_mem : t ∈ Ioo (projMin B) (projMax B) := by rwa [hmin_eq]
    have hSt : ConvexBody (slice0 B t) := slice0_convexBody hB.toConvexBody ht_mem
    have hvolSt : vol (slice0 B t) = vol B0 := hφ_const_all t ht
    let K := (fun y => y + (-c t)) '' slice0 B t
    let L := (-1 : ℝ) • K
    have hK_cb : ConvexBody K := convexBody_translate hSt (-c t)
    have hnegQ : (-1 : Mat d) * (-1 : Mat d)ᵀ = 1 := by simp
    have hL_img : L = orthoFrame (-1 : Mat d) hnegQ '' K := by
      ext y; simp only [L, Set.mem_smul_set, Set.mem_image, orthoFrame, frameOfMat, LinearEquiv.coe_mk]
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨z, hz, ?_⟩
        change (-1 : Mat d).mulVec z = (-1 : ℝ) • z
        rw [neg_one_mulVec]; simp
      · rintro ⟨z, hz, rfl⟩
        refine ⟨z, hz, ?_⟩
        change (-1 : ℝ) • z = (-1 : Mat d).mulVec z
        rw [neg_one_mulVec]; simp
    have hL_cb : ConvexBody L := hL_img ▸ convexBody_image_frame hK_cb (orthoFrame (-1 : Mat d) hnegQ)
    have hvolK : vol K = vol B0 := by rw [vol_translate, hvolSt]
    have hvolL : vol L = vol K := by
      rw [hL_img, vol_image_frame, orthoFrame_abs_det, one_mul]
    have hcK : centroid K = 0 := by
      rw [centroid_translate hSt (-c t)]; simp [c]
    have hcL : centroid L = 0 := by
      rw [centroid_neg hK_cb, hcK, neg_zero]
    have hmid_sub : ((1 / 2 : ℝ) • K) + ((1 / 2 : ℝ) • L) ⊆ B0 := by
      rintro _ ⟨_, ⟨_, ⟨y₁, hy₁, rfl⟩, rfl⟩, _, ⟨_, ⟨_, ⟨y₂, hy₂, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      have hneg_y2 : -y₂ ∈ slice0 B (-t) := by
        change (split0 d).symm (-t, -y₂) ∈ B
        rw [split0_symm_neg]
        exact hB.symm _ hy₂
      have hpt : (1 / 2 : ℝ) • (y₁ + -c t) + (1 / 2 : ℝ) • ((-1 : ℝ) • (y₂ + -c t)) =
          (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • (-y₂) := by
        ext i; simp; ring
      dsimp only
      rw [hpt]
      change (split0 d).symm (0, (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • (-y₂)) ∈ B
      have hp : (0, (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • (-y₂)) =
          (1 / 2 : ℝ) • (t, y₁) + (1 / 2 : ℝ) • (-t, -y₂) := by
        apply Prod.ext
        · simp
        · rfl
      rw [hp, split0_symm_linear]
      exact hB.convex hy₁ hneg_y2 (by norm_num) (by norm_num) (by norm_num)
    have hKL : K = L :=
      brunn_minkowski_eq_of_centroid_zero hd hK_cb hL_cb hB0_cb hvolL.symm hvolK.symm hmid_sub hcK hcL
    have hK_sub_B0 : K ⊆ B0 := by
      intro y hy
      have hsum : y = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y := by ext i; simp; ring
      rw [hsum]
      exact hmid_sub ⟨_, ⟨y, hy, rfl⟩, _, ⟨y, hKL ▸ hy, rfl⟩, rfl⟩
    have hK_eq_B0 : K = B0 := convexBody_eq_of_subset_of_vol_eq hK_cb hB0_cb hK_sub_B0 hvolK
    ext y
    constructor
    · intro hy
      refine ⟨y + -c t, hK_eq_B0 ▸ ⟨y, hy, rfl⟩, by ext i; simp⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hwz⟩ := hK_eq_B0.symm ▸ hz
      dsimp only at hwz ⊢
      have hzw : z + c t = w := by rw [← hwz]; ext i; simp
      rw [hzw]; exact hw
  -- `c(t)` is affine on `(-R, R)` with `c(0) = 0` and `c(-t) = -c(t)`, so `c(t) = t • v`
  have hc_zero : c 0 = 0 := centroid_symmBody_eq_zero hB0
  have hc_odd : ∀ t ∈ Ioo (-R) R, c (-t) = -c t := fun t ht => by
    have hset : slice0 B (-t) = (-1 : ℝ) • slice0 B t := by
      ext y; simp only [Set.mem_smul_set]
      constructor
      · intro hy
        refine ⟨-y, ?_, by simp⟩
        change (split0 d).symm (t, -y) ∈ B
        have h := hB.symm _ hy; rw [← split0_symm_neg] at h; simpa using h
      · rintro ⟨z, hz, rfl⟩
        change (split0 d).symm (-t, (-1 : ℝ) • z) ∈ B
        rw [show (-1 : ℝ) • z = -z by ext i; simp, split0_symm_neg]
        exact hB.symm _ hz
    have ht_mem : t ∈ Ioo (projMin B) (projMax B) := by rwa [hmin_eq]
    rw [show c (-t) = centroid (slice0 B (-t)) from rfl, hset,
      centroid_neg (slice0_convexBody hB.toConvexBody ht_mem)]
  have hc_affine : ∀ s ∈ Ioo (-R) R, ∀ t ∈ Ioo (-R) R, ∀ θ ∈ Ioo (0 : ℝ) 1,
      c ((1 - θ) * s + θ * t) = (1 - θ) • c s + θ • c t := by
    intro s hs t ht θ hθ
    have hst : (1 - θ) * s + θ * t ∈ Ioo (-R) R :=
      convex_Ioo (-R) R hs ht (by linarith [hθ.2]) hθ.1.le (by ring)
    have hsub_t : (fun y => y + ((1 - θ) • c s + θ • c t)) '' B0 ⊆ slice0 B ((1 - θ) * s + θ * t) := by
      rintro _ ⟨y, hy, rfl⟩
      have hy1 : y + c s ∈ slice0 B s := by rw [hslice_trans s hs]; exact ⟨y, hy, rfl⟩
      have hy2 : y + c t ∈ slice0 B t := by rw [hslice_trans t ht]; exact ⟨y, hy, rfl⟩
      change (split0 d).symm ((1 - θ) * s + θ * t, y + ((1 - θ) • c s + θ • c t)) ∈ B
      have hp : ((1 - θ) * s + θ * t, y + ((1 - θ) • c s + θ • c t)) =
          (1 - θ) • (s, y + c s) + θ • (t, y + c t) := by
        apply Prod.ext
        · rfl
        · ext i; simp; ring
      rw [hp, split0_symm_linear]
      exact hB.convex hy1 hy2 (by linarith [hθ.2]) hθ.1.le (by ring)
    have hst_mem : (1 - θ) * s + θ * t ∈ Ioo (projMin B) (projMax B) := by rwa [hmin_eq]
    have heq := convexBody_eq_of_subset_of_vol_eq
      (convexBody_translate hB0_cb ((1 - θ) • c s + θ • c t))
      (slice0_convexBody hB.toConvexBody hst_mem) hsub_t
      (by rw [vol_translate]; exact (hφ_const_all _ hst).symm)
    have hc_eq := congrArg centroid heq
    rw [centroid_translate hB0_cb, show centroid B0 = 0 from hc_zero, zero_add] at hc_eq
    exact hc_eq.symm
  have h1_mem : (1 : ℝ) ∈ Ioo (-R) R := by
    rw [hR_eq]
    have h1lt : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact ⟨by linarith, h1lt⟩
  let v : Space d := c 1
  have hc_lin : ∀ t ∈ Ioo (-R) R, c t = t • v := by
    have hpos_lin : ∀ t ∈ Ioo (0 : ℝ) R, c t = t • v := fun t ht => by
      rcases lt_trichotomy t 1 with hlt | rfl | hgt
      · have h := hc_affine 0 ⟨by linarith, hR_pos⟩ 1 h1_mem t ⟨ht.1, hlt⟩
        simpa [hc_zero] using h
      · simp [v]
      · have h := hc_affine 0 ⟨by linarith, hR_pos⟩ t ⟨by linarith [ht.1], ht.2⟩
          t⁻¹ ⟨inv_pos.mpr ht.1, inv_lt_one_of_one_lt₀ hgt⟩
        simp only [mul_zero, zero_add, inv_mul_cancel₀ ht.1.ne', hc_zero, smul_zero] at h
        have h' := congrArg (fun w : Space d => t • w) h
        simpa [smul_smul, mul_inv_cancel₀ ht.1.ne'] using h'.symm
    intro t ht
    rcases lt_trichotomy t 0 with hneg | rfl | hpos
    · rw [← neg_neg t, hc_odd (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        hpos_lin (-t) ⟨by linarith, by linarith [ht.1]⟩]
      ext i; simp
    · simp [hc_zero]
    · exact hpos_lin t ⟨hpos, ht.2⟩
  -- Use zero cross-covariance `cov (unif B) 0 j.succ = 0` to prove `v = 0`!
  have hv_zero : v = 0 := by
    ext j
    have hcov0j : (cov (unif B)) 0 j.succ = 0 := by
      rw [hiso, Matrix.one_apply_ne (Fin.succ_ne_zero j).symm]
    have hint0 : (∫ x in B, x 0 * x j.succ) = 0 := by
      simp only [cov, Matrix.of_apply] at hcov0j
      have hfun : (fun x : Space (d + 1) => x 0 * x j.succ * unif B x) =
          B.indicator (fun x => x 0 * x j.succ * (vol B)⁻¹) := by
        ext x; by_cases hx : x ∈ B <;> simp [unif, hx]
      rw [hfun, integral_indicator hB.compact.isClosed.measurableSet, integral_mul_const] at hcov0j
      exact (mul_eq_zero.mp hcov0j).resolve_right (inv_ne_zero hB.vol_pos.ne')
    -- Compute `∫ x in B, x 0 * x j.succ` by Fubini!
    have hmp : MeasurePreserving (split0 d) volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    let S : Set (ℝ × Space d) := (split0 d).symm ⁻¹' B
    have hcomp : ∀ x : Space (d + 1), B.indicator (fun x => x 0 * x j.succ) x =
        S.indicator (fun p : ℝ × Space d => p.1 * p.2 j) (split0 d x) := by
      intro x
      by_cases hx : x ∈ B
      · have hmem : split0 d x ∈ S := by simpa [S] using hx
        rw [indicator_of_mem hx, indicator_of_mem hmem]
        rfl
      · have hmem : split0 d x ∉ S := by simpa [S] using hx
        rw [indicator_of_notMem hx, indicator_of_notMem hmem]
    have hintB : Integrable (B.indicator (fun x : Space (d + 1) => x 0 * x j.succ)) volume :=
      (integrable_indicator_iff hB.compact.isClosed.measurableSet).mpr
        (((continuous_apply 0).mul (continuous_apply j.succ)).continuousOn.integrableOn_compact hB.compact)
    have hintS : Integrable (S.indicator (fun p : ℝ × Space d => p.1 * p.2 j)) (volume.prod volume) := by
      have h1 : Integrable ((S.indicator (fun p : ℝ × Space d => p.1 * p.2 j)) ∘ (split0 d)) volume := by
        simpa only [Function.comp_def, ← hcomp] using hintB
      exact (hmp.integrable_comp_emb (split0 d).measurableEmbedding).mp h1
    have hfub : (∫ x in B, x 0 * x j.succ) = ∫ t : ℝ, t * (∫ y in slice0 B t, y j) := by
      rw [← integral_indicator hB.compact.isClosed.measurableSet]
      simp_rw [hcomp]
      rw [hmp.integral_comp (split0 d).measurableEmbedding (S.indicator fun p : ℝ × Space d => p.1 * p.2 j),
        show (volume : Measure (ℝ × Space d)) = volume.prod volume from rfl,
        MeasureTheory.integral_prod _ hintS]
      congr 1; ext t
      have hsl_m : MeasurableSet (slice0 B t) :=
        (hB.compact.isClosed.preimage
          (split0_symm_continuous.comp (continuous_const.prodMk continuous_id))).measurableSet
      have hfn : (fun y : Space d => S.indicator (fun p : ℝ × Space d => p.1 * p.2 j) (t, y)) =
          (slice0 B t).indicator (fun y => t * y j) := by
        ext y; by_cases hy : y ∈ slice0 B t
        · rw [indicator_of_mem hy, indicator_of_mem (show (t, y) ∈ S from hy)]
        · rw [indicator_of_notMem hy, indicator_of_notMem (show (t, y) ∉ S from hy)]
      rw [hfn, integral_indicator hsl_m, integral_const_mul]
    have hinner : ∀ t ∈ Ioo (-R) R, t * (∫ y in slice0 B t, y j) = t ^ 2 * v j * vol B0 := by
      intro t ht
      have hct : centroid (slice0 B t) j = t * v j := by
        simpa [c] using congrFun (hc_lin t ht) j
      have hvol_t : vol (slice0 B t) = vol B0 := hφ_const_all t ht
      simp only [centroid, hvol_t] at hct
      have hint_y : (∫ y in slice0 B t, y j) = t * v j * vol B0 := by
        calc ∫ y in slice0 B t, y j = ((vol B0)⁻¹ * ∫ y in slice0 B t, y j) * vol B0 := by
              field_simp [hB0.vol_pos.ne']
          _ = t * v j * vol B0 := by rw [hct]
      rw [hint_y]; ring
    have hsupp_0 : ∀ t ∉ Icc (-R) R, t * (∫ y in slice0 B t, y j) = 0 := fun t ht => by
      have ht' : t ∉ Icc (projMin B) (projMax B) := by rwa [hmin_eq]
      rw [slice0_eq_empty_of_notMem_Icc hB.toConvexBody ht']; simp
    have hval : (∫ t : ℝ, t * (∫ y in slice0 B t, y j)) = v j * vol B0 * (2 * R ^ 3 / 3) := by
      have heq_ind : (fun t : ℝ => t * (∫ y in slice0 B t, y j)) =
          (Icc (-R) R).indicator (fun t => t * (∫ y in slice0 B t, y j)) := by
        ext t; by_cases ht : t ∈ Icc (-R) R
        · rw [indicator_of_mem ht]
        · rw [indicator_of_notMem ht, hsupp_0 t ht]
      rw [heq_ind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hinner,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
      have hfn : (fun t : ℝ => t ^ 2 * v j * vol B0) = fun t => (v j * vol B0) * t ^ 2 := by
        ext t; ring
      rw [hfn, intervalIntegral.integral_const_mul, integral_pow]
      ring
    have hprod0 : v j * vol B0 * (2 * R ^ 3 / 3) = 0 := by linarith [hint0, hfub, hval]
    have hpos_fac : 0 < vol B0 * (2 * R ^ 3 / 3) := mul_pos hB0.vol_pos (by positivity)
    have hmul0 : v j * (vol B0 * (2 * R ^ 3 / 3)) = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_right hpos_fac.ne'
  -- Hence `slice0 B t = B0` for all `t ∈ (-√3, √3)`, and by closure `B = [-√3, √3] × B0`!
  have hslice_eq : ∀ t ∈ Ioo (-Real.sqrt 3) (Real.sqrt 3), slice0 B t = B0 := fun t ht => by
    have htR : t ∈ Ioo (-R) R := by rwa [hR_eq]
    rw [hslice_trans t htR, hc_lin t htR, hv_zero, smul_zero]
    ext y; simp
  have hB_eq : B = {x : Space (d + 1) | x 0 ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) ∧
      (split0 d x).2 ∈ B0} := by
    ext x
    constructor
    · intro hx
      have hx0 : x 0 ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) := abs_le.mp (hbound x hx)
      refine ⟨hx0, ?_⟩
      have hseq : ∀ n : ℕ, (1 - 1 / (n + 2 : ℝ)) • (split0 d x).2 ∈ B0 := fun n => by
        have hn : (0 : ℝ) < n + 2 := by positivity
        set r := 1 - 1 / (n + 2 : ℝ) with hr_def
        have hpos_f : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
        have hlt1_f : 1 / (n + 2 : ℝ) < 1 := (div_lt_one hn).mpr (by linarith)
        have hr0 : 0 < r := by linarith [hr_def, hlt1_f]
        have hr1 : r < 1 := by linarith [hr_def, hpos_f]
        have hrx : r • x ∈ B := by
          have h0 : r • x = (1 - r) • (0 : Space (d + 1)) + r • x := by simp
          rw [h0]
          exact hB.convex (symmBody_zero_mem hB) hx (by linarith) hr0.le (by ring)
        have hrx0 : (r • x) 0 ∈ Ioo (-Real.sqrt 3) (Real.sqrt 3) := by
          simp only [Pi.smul_apply, smul_eq_mul]
          constructor <;> nlinarith [hx0.1, hx0.2, hsr3_pos]
        have hmem_sl : (split0 d (r • x)).2 ∈ slice0 B ((r • x) 0) := by
          change (split0 d).symm ((split0 d (r • x)).1, (split0 d (r • x)).2) ∈ B
          have hpair : ((split0 d (r • x)).1, (split0 d (r • x)).2) = split0 d (r • x) := rfl
          rw [hpair, (split0 d).symm_apply_apply]; exact hrx
        rw [hslice_eq _ hrx0] at hmem_sl
        have htail : (split0 d (r • x)).2 = r • (split0 d x).2 := by
          ext i; rfl
        rwa [← htail]
      have htend : Tendsto (fun n : ℕ => (1 - 1 / (n + 2 : ℝ)) • (split0 d x).2)
          atTop (𝓝 (split0 d x).2) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 := (tendsto_const_nhds (x := (1 : ℝ)).sub h0).smul
          (tendsto_const_nhds (x := (split0 d x).2))
        simpa using h1
      exact hB0.compact.isClosed.mem_of_tendsto htend (Eventually.of_forall hseq)
    · rintro ⟨hx0, hxt⟩
      have hseq : ∀ n : ℕ, (split0 d).symm ((1 - 1 / (n + 2 : ℝ)) * x 0, (split0 d x).2) ∈ B := fun n => by
        have hn : (0 : ℝ) < n + 2 := by positivity
        set r := 1 - 1 / (n + 2 : ℝ) with hr_def
        have hpos_f : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
        have hlt1_f : 1 / (n + 2 : ℝ) < 1 := (div_lt_one hn).mpr (by linarith)
        have hr0 : 0 < r := by linarith [hr_def, hlt1_f]
        have hr1 : r < 1 := by linarith [hr_def, hpos_f]
        have hrx0 : r * x 0 ∈ Ioo (-Real.sqrt 3) (Real.sqrt 3) :=
          ⟨by nlinarith [hx0.1, hsr3_pos], by nlinarith [hx0.2, hsr3_pos]⟩
        have hmem : (split0 d x).2 ∈ slice0 B (r * x 0) := by rwa [hslice_eq _ hrx0]
        exact hmem
      have htend : Tendsto (fun n : ℕ => (split0 d).symm ((1 - 1 / (n + 2 : ℝ)) * x 0, (split0 d x).2))
          atTop (𝓝 x) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun n : ℕ => (1 - 1 / (n + 2 : ℝ)) * x 0) atTop (𝓝 (x 0)) := by
          have h := (tendsto_const_nhds (x := (1 : ℝ)).sub h0).mul (tendsto_const_nhds (x := x 0))
          simpa using h
        have hpair : Tendsto (fun n : ℕ => ((1 - 1 / (n + 2 : ℝ)) * x 0, (split0 d x).2))
            atTop (𝓝 (x 0, (split0 d x).2)) :=
          h1.prodMk_nhds tendsto_const_nhds
        have hx_eq : (split0 d).symm (x 0, (split0 d x).2) = x := by
          change (split0 d).symm ((split0 d x).1, (split0 d x).2) = x; simp
        rw [← hx_eq]
        exact split0_symm_continuous.continuousAt.tendsto.comp hpair
      exact hB.compact.isClosed.mem_of_tendsto htend (Eventually.of_forall hseq)
  -- Finally, `cov (unif B0) = 1` by Fubini!
  have hcovB0 : cov (unif B0) = 1 := by
    ext i j
    have hcov_ij : (cov (unif B)) i.succ j.succ = (1 : Mat d) i j := by
      rw [hiso, Matrix.one_apply, Matrix.one_apply]
      simp [Fin.succ_inj]
    simp only [cov, Matrix.of_apply] at hcov_ij ⊢
    have hfunB : (fun x : Space (d + 1) => x i.succ * x j.succ * unif B x) =
        B.indicator (fun x => x i.succ * x j.succ * (vol B)⁻¹) := by
      ext x; by_cases hx : x ∈ B <;> simp [unif, hx]
    have hfunB0 : (fun y : Space d => y i * y j * unif B0 y) =
        B0.indicator (fun y => y i * y j * (vol B0)⁻¹) := by
      ext y; by_cases hy : y ∈ B0 <;> simp [unif, hy]
    rw [hfunB, integral_indicator hB.compact.isClosed.measurableSet, integral_mul_const] at hcov_ij
    rw [hfunB0, integral_indicator hB0.compact.isClosed.measurableSet, integral_mul_const]
    have hmp : MeasurePreserving (split0 d) volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hint_prod : (∫ x in B, x i.succ * x j.succ) =
        (2 * Real.sqrt 3) * (∫ y in B0, y i * y j) := by
      rw [← integral_indicator hB.compact.isClosed.measurableSet]
      have hcomp : ∀ x : Space (d + 1), B.indicator (fun x => x i.succ * x j.succ) x =
          ((Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ => (1 : ℝ)) (split0 d x).1) *
          (B0.indicator (fun y => y i * y j) (split0 d x).2) := by
        intro x
        by_cases hx : x ∈ B
        · rw [hB_eq] at hx
          rw [indicator_of_mem (hB_eq ▸ hx),
            indicator_of_mem (show (split0 d x).1 ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) from hx.1),
            indicator_of_mem hx.2, one_mul]
          rfl
        · rw [indicator_of_notMem hx]
          rw [hB_eq] at hx
          by_cases h1 : x 0 ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)
          · have h2 : (split0 d x).2 ∉ B0 := fun h2 => hx ⟨h1, h2⟩
            rw [indicator_of_notMem h2, mul_zero]
          · rw [indicator_of_notMem (show (split0 d x).1 ∉ Icc (-Real.sqrt 3) (Real.sqrt 3) from h1),
              zero_mul]
      simp_rw [hcomp]
      rw [hmp.integral_comp (split0 d).measurableEmbedding
        (fun p : ℝ × Space d => (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ => (1 : ℝ)) p.1 *
          B0.indicator (fun y => y i * y j) p.2),
        show (volume : Measure (ℝ × Space d)) = volume.prod volume from rfl,
        MeasureTheory.integral_prod_mul, integral_indicator measurableSet_Icc,
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith),
        integral_indicator hB0.compact.isClosed.measurableSet]
      ring
    rw [hint_prod, hvolB] at hcov_ij
    have h2sr : (2 * Real.sqrt 3) ≠ 0 := by positivity
    calc (∫ y in B0, y i * y j) * (vol B0)⁻¹
        = (2 * Real.sqrt 3 * ∫ y in B0, y i * y j) * (2 * Real.sqrt 3 * vol B0)⁻¹ := by
          field_simp [h2sr, hB0.vol_pos.ne']
      _ = (1 : Mat d) i j := hcov_ij
  exact ⟨hB0, hcovB0, hvolB, hB_eq⟩

/-! ## Section 5: Isotropic Bodies, Compactness, Case A / Case B, and Main Theorem -/

private lemma tendsto_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℕ → ℝ} {l : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun m => ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, l i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_prod_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℕ → ℝ} {l : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun m => ∏ i ∈ s, f i m) atTop (𝓝 (∏ i ∈ s, l i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Orthogonal permutation matrix swapping coordinates `i` and `j`. -/
private def swapMat {k : ℕ} (i j : Fin k) : Mat k :=
  Matrix.of fun a b => if b = Equiv.swap i j a then 1 else 0

private lemma swapMat_ortho {k : ℕ} (i j : Fin k) :
    swapMat i j * (swapMat i j)ᵀ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [swapMat, Matrix.of_apply, Matrix.transpose_apply]
  rw [Finset.sum_eq_single (Equiv.swap i j a)]
  · by_cases hab : a = b
    · subst hab; simp
    · have hne : Equiv.swap i j a ≠ Equiv.swap i j b := fun h => hab ((Equiv.swap i j).injective h)
      simp [hab, hne]
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma swapMat_mulVec {k : ℕ} (i j : Fin k) (x : Space k) (a : Fin k) :
    ((swapMat i j).mulVec x) a = x (Equiv.swap i j a) := by
  change ∑ b : Fin k, (if b = Equiv.swap i j a then (1 : ℝ) else 0) * x b = x (Equiv.swap i j a)
  simp

/-- Uniform inner and outer Euclidean balls and Lipschitz support function for isotropic `SymmBody`. -/
private lemma isotropic_inner_outer_balls {k : ℕ} (_hk : 1 ≤ k) {B : Set (Space k)}
    (hB : SymmBody B) (hiso : cov (unif B) = 1) :
    (∀ u : Space k, sqNorm u = 1 → 1 ≤ suppFn B u) ∧
    (∀ u : Space k, sqNorm u = 1 → suppFn B u ≤ 2 * (2 : ℝ) ^ k) ∧
    (∀ x : Space k, sqNorm x ≤ 1 → x ∈ B) ∧
    (∀ x ∈ B, eucNorm x ≤ 2 * (2 : ℝ) ^ k) ∧
    (∀ u v : Space k, |suppFn B u - suppFn B v| ≤ 2 * (2 : ℝ) ^ k * eucNorm (u - v)) := by
  have hKm : MeasurableSet B := hB.compact.isClosed.measurableSet
  have hvol_pos : 0 < vol B := hB.vol_pos
  have hinner_supp : ∀ u : Space k, sqNorm u = 1 → 1 ≤ suppFn B u := by
    intro u hu
    set R := suppFn B u
    have hR_nn : 0 ≤ R := by
      have h0 := (convexBody_suppFn_mem hB.toConvexBody u).2 0 (symmBody_zero_mem hB)
      simpa [dot] using h0
    have hquad : ∫ x, (dot u x) ^ 2 * unif B x = 1 := by
      rw [← symmBody_quadForm_cov hB u, hiso, Matrix.one_mulVec]
      change dot u u = 1; rwa [dot_self]
    have hbound : ∀ x ∈ B, (dot u x) ^ 2 ≤ R ^ 2 := fun x hx => by
      have h1 : dot u x ≤ R := (convexBody_suppFn_mem hB.toConvexBody u).2 x hx
      have h2 : -dot u x ≤ R := by
        rw [← dot_neg_right]
        exact (convexBody_suppFn_mem hB.toConvexBody u).2 (-x) (hB.symm x hx)
      have habs : |dot u x| ≤ R := abs_le.mpr ⟨by linarith, h1⟩
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hle : (∫ x, (dot u x) ^ 2 * unif B x) ≤ R ^ 2 := by
      have hfun : (fun x : Space k => (dot u x) ^ 2 * unif B x) =
          B.indicator (fun x => (dot u x) ^ 2 * (vol B)⁻¹) := by
        ext x; by_cases hx : x ∈ B <;> simp [unif, hx]
      rw [hfun, integral_indicator hKm, integral_mul_const]
      have hint1 : IntegrableOn (fun x : Space k => (dot u x) ^ 2) B volume :=
        ((continuous_dot_left u).pow 2).continuousOn.integrableOn_compact hB.compact
      have hint2 : IntegrableOn (fun _ : Space k => R ^ 2) B volume :=
        continuousOn_const.integrableOn_compact hB.compact
      have hm := setIntegral_mono_on hint1 hint2 hKm hbound
      rw [setIntegral_const, smul_eq_mul] at hm
      calc (∫ x in B, (dot u x) ^ 2) * (vol B)⁻¹
          ≤ (vol B * R ^ 2) * (vol B)⁻¹ := mul_le_mul_of_nonneg_right hm (inv_pos.mpr hvol_pos).le
        _ = R ^ 2 := by field_simp [hvol_pos.ne']
    have hR2 : 1 ≤ R ^ 2 := by linarith
    nlinarith
  have houter_supp : ∀ u : Space k, sqNorm u = 1 → suppFn B u ≤ 2 * (2 : ℝ) ^ k := by
    intro u hu
    set R := suppFn B u
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (hinner_supp u hu)
    obtain ⟨x0, hx0B, hx0_eq⟩ := (convexBody_suppFn_mem hB.toConvexBody u).1
    let C : Set (Space k) := (fun x : Space k => (3 / 4 : ℝ) • x0 + (1 / 4 : ℝ) • x) '' B
    have hC_sub : C ⊆ B := by
      rintro _ ⟨x, hx, rfl⟩
      exact hB.convex hx0B hx (by norm_num) (by norm_num) (by norm_num)
    have hC_comp : IsCompact C :=
      hB.compact.image (by fun_prop : Continuous fun x : Space k => (3 / 4 : ℝ) • x0 + (1 / 4 : ℝ) • x)
    have hC_m : MeasurableSet C := hC_comp.isClosed.measurableSet
    have hC_vol : vol C = (1 / 4 : ℝ) ^ k * vol B := by
      have hrew : C = (fun x => x + (3 / 4 : ℝ) • x0) '' ((1 / 4 : ℝ) • B) := by
        ext z; simp only [C, Set.mem_image, Set.mem_smul_set]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨(1 / 4 : ℝ) • x, ⟨x, hx, rfl⟩, add_comm _ _⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, add_comm _ _⟩
      rw [hrew, vol_translate, vol, vol, Measure.real, Measure.real,
        Measure.addHaar_smul, Module.finrank_fin_fun,
        abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hC_lb : ∀ z ∈ C, (R / 2) ^ 2 ≤ (dot u z) ^ 2 := by
      rintro _ ⟨x, hx, rfl⟩
      have hnx : -dot u x ≤ R := by
        rw [← dot_neg_right]
        exact (convexBody_suppFn_mem hB.toConvexBody u).2 (-x) (hB.symm x hx)
      have hdot_z : R / 2 ≤ dot u ((3 / 4 : ℝ) • x0 + (1 / 4 : ℝ) • x) := by
        rw [dot_add_right, dot_smul_right, dot_smul_right, hx0_eq]
        linarith
      exact pow_le_pow_left₀ (by linarith) hdot_z 2
    have hquad : (∫ x in B, (dot u x) ^ 2) = vol B := by
      have hq : ∫ x, (dot u x) ^ 2 * unif B x = 1 := by
        rw [← symmBody_quadForm_cov hB u, hiso, Matrix.one_mulVec]
        change dot u u = 1; rwa [dot_self]
      have hfun : (fun x : Space k => (dot u x) ^ 2 * unif B x) =
          B.indicator (fun x => (dot u x) ^ 2 * (vol B)⁻¹) := by
        ext x; by_cases hx : x ∈ B <;> simp [unif, hx]
      rw [hfun, integral_indicator hKm, integral_mul_const] at hq
      calc ∫ x in B, (dot u x) ^ 2
          = ((∫ x in B, (dot u x) ^ 2) * (vol B)⁻¹) * vol B := by field_simp [hvol_pos.ne']
        _ = 1 * vol B := by rw [hq]
        _ = vol B := one_mul _
    have hintB : IntegrableOn (fun x : Space k => (dot u x) ^ 2) B volume :=
      ((continuous_dot_left u).pow 2).continuousOn.integrableOn_compact hB.compact
    have h1 : (R / 2) ^ 2 * vol C ≤ ∫ z in C, (dot u z) ^ 2 := by
      have hc : IntegrableOn (fun _ : Space k => (R / 2) ^ 2) C volume :=
        continuousOn_const.integrableOn_compact hC_comp
      have hm := setIntegral_mono_on hc (hintB.mono_set hC_sub) hC_m hC_lb
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hm; exact hm
    have h2 : (∫ z in C, (dot u z) ^ 2) ≤ ∫ z in B, (dot u z) ^ 2 :=
      setIntegral_mono_set hintB (Eventually.of_forall fun z => sq_nonneg _)
        (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hC_sub, measure_empty]))
    have h3 : (R / 2) ^ 2 * (1 / 4 : ℝ) ^ k * vol B ≤ vol B := by
      have hle : (R / 2) ^ 2 * vol C ≤ vol B := by linarith [h1, h2, hquad]
      rw [hC_vol] at hle; linarith
    have h4 : (R / 2) ^ 2 * (1 / 4 : ℝ) ^ k ≤ 1 := by
      have := (mul_le_mul_iff_left₀ hvol_pos).mp (by linarith : (R / 2) ^ 2 * (1 / 4 : ℝ) ^ k * vol B ≤ 1 * vol B)
      exact this
    have hR2_le : R ^ 2 ≤ (2 * (2 : ℝ) ^ k) ^ 2 := by
      have h4k : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      have hpow : (1 / 4 : ℝ) ^ k = ((4 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
      have h4eq : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hpow] at h4
      have hmul := mul_le_mul_of_nonneg_right h4 h4k.le
      rw [mul_assoc, inv_mul_cancel₀ h4k.ne', mul_one, one_mul, h4eq] at hmul
      nlinarith
    nlinarith [show (0 : ℝ) < 2 * (2 : ℝ) ^ k by positivity]
  have hinner_ball : ∀ x : Space k, sqNorm x ≤ 1 → x ∈ B := by
    intro x hx
    by_contra hxB
    obtain ⟨u, hu, c, huB, hux⟩ :=
      exists_unit_dot_sep hB.convex hB.compact.isClosed ⟨0, symmBody_zero_mem hB⟩ hxB
    obtain ⟨z, hzB, hzeq⟩ := (convexBody_suppFn_mem hB.toConvexBody u).1
    have h1 : 1 ≤ dot u z := hzeq ▸ hinner_supp u hu
    have h2 : dot u x ≤ 1 := by
      calc dot u x ≤ |dot u x| := le_abs_self _
        _ ≤ eucNorm u * eucNorm x := abs_dot_le u x
        _ = 1 * eucNorm x := by rw [eucNorm, hu, Real.sqrt_one]
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left
            (by rw [eucNorm, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx) zero_le_one
        _ = 1 := one_mul 1
    linarith [huB z hzB]
  have houter_ball : ∀ x ∈ B, eucNorm x ≤ 2 * (2 : ℝ) ^ k := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp [eucNorm, sqNorm]
    · have hxn : 0 < eucNorm x := by
        rw [eucNorm]
        exact Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg x)
          (Ne.symm (mt (sqNorm_eq_zero_iff x).mp hx0)))
      let u : Space k := (eucNorm x)⁻¹ • x
      have hu : sqNorm u = 1 := by
        rw [sqNorm_smul, ← sq_eucNorm x, inv_pow, inv_mul_cancel₀ (pow_pos hxn 2).ne']
      have hdot : dot u x = eucNorm x := by
        rw [dot_smul_left, dot_self, ← sq_eucNorm x]; field_simp [hxn.ne']
      calc eucNorm x = dot u x := hdot.symm
        _ ≤ suppFn B u := (convexBody_suppFn_mem hB.toConvexBody u).2 x hx
        _ ≤ 2 * (2 : ℝ) ^ k := houter_supp u hu
  have hlip : ∀ u v : Space k, |suppFn B u - suppFn B v| ≤ 2 * (2 : ℝ) ^ k * eucNorm (u - v) := by
    have hside : ∀ u v : Space k, suppFn B u - suppFn B v ≤ 2 * (2 : ℝ) ^ k * eucNorm (u - v) := by
      intro u v
      obtain ⟨x, hxB, hxeq⟩ := (convexBody_suppFn_mem hB.toConvexBody u).1
      have hvx : dot v x ≤ suppFn B v := (convexBody_suppFn_mem hB.toConvexBody v).2 x hxB
      have hdiff : dot u x - dot v x = dot (u - v) x := (dot_sub_left u v x).symm
      have hcs : dot (u - v) x ≤ eucNorm (u - v) * eucNorm x :=
        (le_abs_self _).trans (abs_dot_le (u - v) x)
      have hx_le : eucNorm x ≤ 2 * (2 : ℝ) ^ k := houter_ball x hxB
      have h1 : dot (u - v) x ≤ 2 * (2 : ℝ) ^ k * eucNorm (u - v) := by
        calc dot (u - v) x ≤ eucNorm (u - v) * eucNorm x := hcs
          _ ≤ eucNorm (u - v) * (2 * (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left hx_le (eucNorm_nonneg _)
          _ = 2 * (2 : ℝ) ^ k * eucNorm (u - v) := mul_comm _ _
      linarith
    intro u v
    rw [abs_le]
    have hneg : eucNorm (v - u) = eucNorm (u - v) := by
      unfold eucNorm sqNorm; congr 1
      refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    have h1 := hside u v
    have h2 := hside v u
    rw [hneg] at h2
    exact ⟨by linarith, h1⟩
  exact ⟨hinner_supp, houter_supp, hinner_ball, houter_ball, hlip⟩

/-- Covariance transforms by `Q * cov * Qᵀ` under an orthogonal frame `orthoFrame Q hQ`. -/
private lemma cov_orthoFrame_image {k : ℕ} {B : Set (Space k)} (hB : SymmBody B)
    (Q : Mat k) (hQ : Q * Qᵀ = 1) :
    cov (unif (orthoFrame Q hQ '' B)) = Q * cov (unif B) * Qᵀ := by
  let F := orthoFrame Q hQ
  have hKm : MeasurableSet B := hB.compact.isClosed.measurableSet
  have hm : ∀ i j : Fin k, Integrable (fun x : Space k => x i * x j * unif B x) := fun i j => by
    have heq : (fun x : Space k => x i * x j * unif B x) =
        B.indicator (fun x => x i * x j * (vol B)⁻¹) := by
      ext x; by_cases hx : x ∈ B <;> simp [unif, hx]
    rw [heq, integrable_indicator_iff hKm]
    exact (((continuous_apply i).mul (continuous_apply j)).mul continuous_const).continuousOn.integrableOn_compact
      hB.compact
  have hunif : unif (F '' B) = fun x => |F.det.val|⁻¹ * unif B (F.symm x) := by
    ext x; exact unif_image_frame F B x
  have hF_mat : LinearMap.toMatrix' F.toLinearMap = Q := toMatrix'_frameOfMat Q Qᵀ hQ _
  rw [hunif, linear_cov F (unif B) hm, hF_mat]

/-- For ANY isotropic `SymmBody B ⊆ Space k` (`k ≥ 1`) and unit vector `u`, `√3 ≤ suppFn B u`. -/
private lemma isotropic_suppFn_ge_sqrt_three {k : ℕ} (hk : 1 ≤ k) {B : Set (Space k)}
    (hB : SymmBody B) (hiso : cov (unif B) = 1) (u : Space k) (hu : sqNorm u = 1) :
    Real.sqrt 3 ≤ suppFn B u := by
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      -- `k = 1`: `B = [-p, p]` with `p^2 / 3 = 1`, so `p = √3`
      let e1 : Space 1 ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
      have hmp : MeasurePreserving e1 volume volume :=
        MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
      let s : Set ℝ := {t : ℝ | (fun _ : Fin 1 => t) ∈ B}
      have h0s : (0 : ℝ) ∈ s := by change (fun _ : Fin 1 => (0 : ℝ)) ∈ B; exact symmBody_zero_mem hB
      have hs_comp : IsCompact s := by
        have : s = (fun x : Space 1 => x 0) '' B := by
          ext t; constructor
          · intro ht; exact ⟨fun _ => t, ht, rfl⟩
          · rintro ⟨x, hx, rfl⟩
            change (fun _ : Fin 1 => x 0) ∈ B
            have hx_eq : (fun _ : Fin 1 => x 0) = x := by ext i; fin_cases i; rfl
            rwa [hx_eq]
        rw [this]; exact hB.compact.image (continuous_apply 0)
      set p := sSup s
      have hp_mem : p ∈ s := hs_comp.isClosed.csSup_mem ⟨0, h0s⟩ hs_comp.bddAbove
      have hp_nn : 0 ≤ p := le_csSup hs_comp.bddAbove h0s
      have hs_eq : s = Icc (-p) p := by
        ext t; constructor
        · intro ht
          have h1 : t ≤ p := le_csSup hs_comp.bddAbove ht
          have hneg : -t ∈ s := by have := hB.symm _ ht; convert this using 1
          exact ⟨by linarith [le_csSup hs_comp.bddAbove hneg], h1⟩
        · rintro ⟨h1, h2⟩
          have hneg_mem : (fun _ : Fin 1 => -p) ∈ B := by convert hB.symm _ hp_mem using 1
          by_cases hp0 : p = 0
          · have ht0 : t = 0 := by linarith
            subst ht0; exact h0s
          · have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
            let θ := (t + p) / (2 * p)
            have hcomb : (1 - θ) • (fun _ : Fin 1 => -p) + θ • (fun _ : Fin 1 => p) =
                fun _ : Fin 1 => t := by
              ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, θ]
              field_simp [hp_pos.ne']; ring
            have hmem := hB.convex hneg_mem hp_mem (a := 1 - θ) (b := θ)
              (by simp only [θ]; rw [sub_nonneg, div_le_one (by linarith)]; linarith)
              (div_nonneg (by linarith) (by linarith)) (by ring)
            rwa [hcomb] at hmem
      have hpre : e1 ⁻¹' s = B := by
        ext x; simp only [mem_preimage, s, mem_ofPred_eq, e1, MeasurableEquiv.funUnique_apply]
        constructor <;> intro hx <;> convert hx using 1 <;> ext i <;> fin_cases i <;> rfl
      have hvolB : vol B = 2 * p := by
        rw [vol, Measure.real, ← hpre,
          hmp.measure_preimage (MeasurableSet.nullMeasurableSet hs_comp.isClosed.measurableSet),
          hs_eq, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        ring
      have hp_pos : 0 < p := by linarith [hB.vol_pos]
      have hsq : (∫ x in B, (x 0) ^ 2) = 2 * p ^ 3 / 3 := by
        rw [← integral_indicator hB.compact.isClosed.measurableSet]
        have hcomp : ∀ x : Space 1, B.indicator (fun x => (x 0) ^ 2) x =
            (s.indicator (fun t : ℝ => t ^ 2)) (e1 x) := by
          intro x
          have hx : x ∈ B ↔ e1 x ∈ s := by rw [← hpre]; rfl
          by_cases h : x ∈ B
          · rw [indicator_of_mem h, indicator_of_mem (hx.mp h)]; rfl
          · rw [indicator_of_notMem h, indicator_of_notMem (mt hx.mpr h)]
        simp_rw [hcomp]
        rw [hmp.integral_comp e1.measurableEmbedding (s.indicator fun t : ℝ => t ^ 2),
          integral_indicator hs_comp.isClosed.measurableSet, hs_eq, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : -p ≤ p), integral_pow]
        ring
      have hcov00 : (cov (unif B)) 0 0 = 1 := by rw [hiso]; simp
      simp only [cov, Matrix.of_apply] at hcov00
      have hfun : (fun x : Space 1 => x 0 * x 0 * unif B x) =
          B.indicator (fun x => (x 0) ^ 2 * (vol B)⁻¹) := by
        ext x; by_cases hx : x ∈ B <;> simp [unif, hx, sq]
      rw [hfun, integral_indicator hB.compact.isClosed.measurableSet, integral_mul_const, hsq, hvolB] at hcov00
      have hp2 : p ^ 2 = 3 := by
        have h1 : 2 * p ^ 3 / 3 * (2 * p)⁻¹ = p ^ 2 / 3 := by field_simp [hp_pos.ne']
        linarith
      have hp_eq : p = Real.sqrt 3 := by
        rw [← Real.sqrt_sq hp_pos.le, hp2]
      have hu0 : |u 0| = 1 := by
        have h1 : (u 0) ^ 2 = 1 := by simpa [sqNorm] using hu
        rw [← Real.sqrt_sq_eq_abs, h1, Real.sqrt_one]
      have hdot_le : Real.sqrt 3 ≤ suppFn B u := by
        by_cases hsign : 0 ≤ u 0
        · have hu1 : u 0 = 1 := by rwa [abs_of_nonneg hsign] at hu0
          have hmem := (convexBody_suppFn_mem hB.toConvexBody u).2 (fun _ => p) hp_mem
          have hdp : dot u (fun _ => p) = p := by simp [dot, hu1]
          linarith
        · push Not at hsign
          have hu1 : u 0 = -1 := by rw [abs_of_neg hsign] at hu0; linarith
          have hneg_mem : (fun _ : Fin 1 => -p) ∈ B := by convert hB.symm _ hp_mem using 1
          have hmem := (convexBody_suppFn_mem hB.toConvexBody u).2 (fun _ => -p) hneg_mem
          have hdp : dot u (fun _ => -p) = p := by simp [dot, hu1]
          linarith
      exact hdot_le
    | succ d' =>
      -- Dimension `m' + 1` with `m' = d' + 1 ≥ 1`
      let m' : ℕ := d' + 1
      have hm' : 1 ≤ m' := by omega
      obtain ⟨Q, hQ, hQ0⟩ := exists_ortho_sending_unit_to_e0 (by omega : 1 ≤ m' + 1) u hu
      let F := orthoFrame Q hQ
      let B' := F '' B
      have hB' : SymmBody B' := symmBody_image_frame hB F
      have hiso' : cov (unif B') = 1 := by
        rw [cov_orthoFrame_image hB Q hQ, hiso, Matrix.mul_one, hQ]
      have hsupp : suppFn B u = projMax B' := by
        unfold suppFn projMax; congr 1; ext t
        simp only [mem_image, B', F, orthoFrame, frameOfMat, LinearEquiv.coe_mk]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨Q.mulVec x, ⟨x, hx, rfl⟩, hQ0 x⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (hQ0 x).symm⟩
      rw [hsupp]
      obtain ⟨hmin_eq, hR_pos⟩ := symmBody_projMin_eq_neg_projMax hB'
      set R := projMax B'
      let φ : ℝ → ℝ := sliceVol B'
      have hφ_even : ∀ t, φ (-t) = φ t := symmBody_sliceVol_even hB'
      have hφ_anti : AntitoneOn φ (Icc 0 R) :=
        (symmBody_sliceVol_antitoneOn hm' hB').mono fun _ h => h.1
      have hφ_cont : ContinuousOn φ (Ioo (-R) R) := by
        have := sliceVol_continuousOn hm' hB'.toConvexBody; rwa [hmin_eq] at this
      have hφ_int_all : IntegrableOn φ (Icc (-R) R) volume := by
        have hsub_b : ∀ t : ℝ, φ t ≤ φ 0 := fun t => by
          by_cases ht : 0 ≤ t
          · exact symmBody_sliceVol_antitoneOn hm' hB' (le_refl 0) ht ht
          · rw [← hφ_even t]
            have hnt : (0 : ℝ) ≤ -t := by linarith
            exact symmBody_sliceVol_antitoneOn hm' hB' (le_refl 0) hnt hnt
        have hres : volume.restrict (Ioo (-R) R) = volume.restrict (Icc (-R) R) :=
          Measure.restrict_congr_set Ioo_ae_eq_Icc
        have hae : AEStronglyMeasurable φ (volume.restrict (Icc (-R) R)) := by
          rw [← hres]; exact hφ_cont.aestronglyMeasurable isOpen_Ioo.measurableSet
        have : IsFiniteMeasure (volume.restrict (Icc (-R) R)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
        exact (integrable_const (φ 0)).mono' hae ((ae_restrict_iff' measurableSet_Icc).mpr
          (Eventually.of_forall fun t _ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ φ t from ENNReal.toReal_nonneg)]; exact hsub_b t))
      have hφ_int : IntegrableOn φ (Icc 0 R) volume :=
        hφ_int_all.mono_set (Icc_subset_Icc_left (by linarith))
      have hφ_vol : 2 * (∫ t in (0 : ℝ)..R, φ t) = vol B' := by
        have h1 := vol_inter_coord0_Icc hB'.compact (a := -R) (b := R) (by linarith)
        have heq : B' ∩ {x : Space (m' + 1) | x 0 ∈ Icc (-R) R} = B' :=
          inter_eq_left.mpr fun x hx => by
            simpa [hmin_eq] using (convexBody_proj_bounds hB'.toConvexBody).2.2.2 x hx
        rw [heq] at h1
        have hsplit : (∫ t in (-R)..R, φ t) = (∫ t in (-R)..0, φ t) + (∫ t in (0 : ℝ)..R, φ t) := by
          have hi1 : IntervalIntegrable φ volume (-R) 0 :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
              (hφ_int_all.mono_set (Icc_subset_Icc_right hR_pos.le))
          exact (intervalIntegral.integral_add_adjacent_intervals hi1
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hR_pos.le).mpr hφ_int)).symm
        have hneg_eq : (∫ t in (-R)..0, φ t) = ∫ t in (0 : ℝ)..R, φ t := by
          have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) (f := φ)
          simp only [neg_zero, hφ_even] at h; exact h.symm
        linarith [h1, hsplit, hneg_eq]
      have hφ_sq : 2 * (∫ t in (0 : ℝ)..R, t ^ 2 * φ t) = vol B' := by
        have hcov00 : (cov (unif B')) 0 0 = 1 := by rw [hiso']; simp
        have hA_sq : (∫ x in B', (x 0) ^ 2) = vol B' := by
          simp only [cov, Matrix.of_apply] at hcov00
          have hfun : (fun x : Space (m' + 1) => x 0 * x 0 * unif B' x) =
              B'.indicator (fun x => (x 0) ^ 2 * (vol B')⁻¹) := by
            ext x; by_cases hx : x ∈ B' <;> simp [unif, hx, sq]
          rw [hfun, integral_indicator hB'.compact.isClosed.measurableSet, integral_mul_const] at hcov00
          have hvn := hB'.vol_pos.ne'
          calc ∫ x in B', (x 0) ^ 2 = ((∫ x in B', (x 0) ^ 2) * (vol B')⁻¹) * vol B' := by field_simp [hvn]
            _ = 1 * vol B' := by rw [hcov00]
            _ = vol B' := one_mul _
        have hfub := integral_coord0_on_compact hB'.compact (φ := fun t : ℝ => t ^ 2)
          (((continuous_apply 0).pow 2).continuousOn.integrableOn_compact hB'.compact)
        have hsupp0 : (fun t : ℝ => t ^ 2 * φ t) = (Icc (-R) R).indicator (fun t => t ^ 2 * φ t) := by
          ext t; by_cases ht : t ∈ Icc (-R) R
          · rw [indicator_of_mem ht]
          · rw [indicator_of_notMem ht]
            have ht' : t ∉ Icc (projMin B') (projMax B') := by rwa [hmin_eq]
            simp [φ, sliceVol, slice0_eq_empty_of_notMem_Icc hB'.toConvexBody ht', vol]
        have htot : (∫ t in (-R)..R, t ^ 2 * φ t) = vol B' := by
          rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
            ← integral_indicator measurableSet_Icc, ← hsupp0]
          exact hfub.symm.trans hA_sq
        have hint_t2_all : IntegrableOn (fun t : ℝ => t ^ 2 * φ t) (Icc (-R) R) volume := by
          have hb : ∀ t ∈ Icc (-R) R, ‖t ^ 2 * φ t‖ ≤ R ^ 2 * ‖φ t‖ := fun t ht => by
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
            exact mul_le_mul_of_nonneg_right (by nlinarith [ht.1, ht.2]) (norm_nonneg _)
          exact (hφ_int_all.norm.const_mul (R ^ 2)).mono'
            (((continuous_pow 2).aestronglyMeasurable.restrict).mul hφ_int_all.aestronglyMeasurable)
            ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hb))
        have hsplit : (∫ t in (-R)..R, t ^ 2 * φ t) =
            (∫ t in (-R)..0, t ^ 2 * φ t) + (∫ t in (0 : ℝ)..R, t ^ 2 * φ t) :=
          (intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
              (hint_t2_all.mono_set (Icc_subset_Icc_right hR_pos.le)))
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hR_pos.le).mpr
              (hint_t2_all.mono_set (Icc_subset_Icc_left (by linarith))))).symm
        have hneg_eq : (∫ t in (-R)..0, t ^ 2 * φ t) = ∫ t in (0 : ℝ)..R, t ^ 2 * φ t := by
          have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) (f := fun t : ℝ => t ^ 2 * φ t)
          simp only [neg_zero, neg_sq, hφ_even] at h; exact h.symm
        linarith [htot, hsplit, hneg_eq]
      have hcheb := antitone_second_moment_le hR_pos hφ_anti hφ_int
      have hR2 : 3 ≤ R ^ 2 := by nlinarith [hB'.vol_pos, hφ_vol, hφ_sq, hcheb]
      rw [← Real.sqrt_sq hR_pos.le]
      exact Real.sqrt_le_sqrt hR2

/-- Sequential Arzelà–Ascoli on the compact unit sphere `S = {u : Space k | sqNorm u = 1}`. -/
private lemma exists_uniform_subseq_on_sphere {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 1 ≤ R)
    {h : ℕ → Space k → ℝ}
    (hbdd : ∀ m u, sqNorm u = 1 → h m u ∈ Icc (1 : ℝ) R)
    (hlip : ∀ m u v, sqNorm u = 1 → sqNorm v = 1 → |h m u - h m v| ≤ R * eucNorm (u - v)) :
    ∃ (φ : ℕ → ℕ) (hstar : Space k → ℝ),
      StrictMono φ ∧
      (∀ u, sqNorm u = 1 → hstar u ∈ Icc (1 : ℝ) R) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ u : Space k, sqNorm u = 1 →
        |h (φ m) u - hstar u| ≤ ε) := by
  let S : Set (Space k) := {u | sqNorm u = 1}
  have hS_closed : IsClosed S := isClosed_eq continuous_sqNorm continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : Space k)) (r := 1)).subset fun u hu => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖u‖ ≤ eucNorm u := norm_le_eucNorm u
      _ = 1 := by rw [eucNorm, hu, Real.sqrt_one]
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hS_ne : Nonempty ↥S := ⟨⟨Pi.single ⟨0, hk⟩ (1 : ℝ), by
    simp [S, sqNorm, Pi.single_apply]⟩⟩
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq ↥S
  -- Compactness of `Set.univ.pi (fun _ : ℕ => Icc 1 R)` in `ℕ → ℝ`
  let Kpi : Set (ℕ → ℝ) := Set.univ.pi fun _ : ℕ => Icc (1 : ℝ) R
  have hKpi_comp : IsCompact Kpi := isCompact_univ_pi fun _ => isCompact_Icc
  let f : ℕ → (ℕ → ℝ) := fun m n => h m (q n).1
  have hf_mem : ∀ m, f m ∈ Kpi := fun m n _ => hbdd m (q n).1 (q n).2
  obtain ⟨g, hg_mem, φ, hφ_mono, hφ_lim⟩ := hKpi_comp.tendsto_subseq hf_mem
  have hq_lim : ∀ n : ℕ, Tendsto (fun m => h (φ m) (q n).1) atTop (𝓝 (g n)) := fun n =>
    (tendsto_pi_nhds.mp hφ_lim) n
  have heuc_le_norm : ∀ x : Space k, eucNorm x ≤ ((k : ℝ) + 1) * ‖x‖ := fun x => by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
    calc eucNorm x = Real.sqrt (sqNorm x) := rfl
      _ ≤ Real.sqrt ((k : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt (sqNorm_le_card_mul_norm_sq x)
      _ = Real.sqrt (k : ℝ) * ‖x‖ := by
          rw [Real.sqrt_mul hk_nn, Real.sqrt_sq (norm_nonneg x)]
      _ ≤ ((k : ℝ) + 1) * ‖x‖ := by
          gcongr
          have : Real.sqrt (k : ℝ) ≤ (k : ℝ) + 1 := by
            rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1)]
            exact Real.sqrt_le_sqrt (by nlinarith)
          exact this
  -- For every `u ∈ S`, `m ↦ h (φ m) u` is Cauchy, hence convergent
  have hpoint_conv : ∀ u ∈ S, ∃ l : ℝ, Tendsto (fun m => h (φ m) u) atTop (𝓝 l) := by
    intro u hu
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hRpos : 0 < R := by linarith
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    set δ := ε / (3 * R * ((k : ℝ) + 1)) with hδ_def
    have hδ : 0 < δ := by positivity
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp (hq_dense ⟨u, hu⟩) δ hδ
    have hdist_qn : dist (q n).1 u < δ := by simpa [Subtype.dist_eq, dist_comm] using hn
    have heuc_qn : eucNorm (u - (q n).1) ≤ ε / (3 * R) := by
      have hnorm_lt : ‖u - (q n).1‖ < δ := by rwa [dist_eq_norm, norm_sub_rev] at hdist_qn
      calc eucNorm (u - (q n).1) ≤ ((k : ℝ) + 1) * ‖u - (q n).1‖ := heuc_le_norm _
        _ ≤ ((k : ℝ) + 1) * δ := mul_le_mul_of_nonneg_left hnorm_lt.le hk1.le
        _ = ε / (3 * R) := by rw [hδ_def]; field_simp [hRpos.ne', hk1.ne']
    have hcauchy_n := (hq_lim n).cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy_n (ε / 3) (by positivity)
    refine ⟨N, fun m hm l hl => ?_⟩
    rw [Real.dist_eq]
    have h1 : |h (φ m) u - h (φ m) (q n).1| ≤ ε / 3 := by
      calc |h (φ m) u - h (φ m) (q n).1| ≤ R * eucNorm (u - (q n).1) := hlip (φ m) u (q n).1 hu (q n).2
        _ ≤ R * (ε / (3 * R)) := mul_le_mul_of_nonneg_left heuc_qn hRpos.le
        _ = ε / 3 := by field_simp [hRpos.ne']
    have h2 : |h (φ l) u - h (φ l) (q n).1| ≤ ε / 3 := by
      calc |h (φ l) u - h (φ l) (q n).1| ≤ R * eucNorm (u - (q n).1) := hlip (φ l) u (q n).1 hu (q n).2
        _ ≤ R * (ε / (3 * R)) := mul_le_mul_of_nonneg_left heuc_qn hRpos.le
        _ = ε / 3 := by field_simp [hRpos.ne']
    have h3 : |h (φ m) (q n).1 - h (φ l) (q n).1| < ε / 3 := by
      simpa [Real.dist_eq] using hN m hm l hl
    have htri : |h (φ m) u - h (φ l) u| ≤
        |h (φ m) u - h (φ m) (q n).1| + |h (φ m) (q n).1 - h (φ l) (q n).1| +
        |h (φ l) (q n).1 - h (φ l) u| := by
      have heq : h (φ m) u - h (φ l) u =
          (h (φ m) u - h (φ m) (q n).1) + (h (φ m) (q n).1 - h (φ l) (q n).1) +
          (h (φ l) (q n).1 - h (φ l) u) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    rw [abs_sub_comm (h (φ l) (q n).1) (h (φ l) u)] at htri
    linarith
  let hstar : Space k → ℝ := fun u => if hu : u ∈ S then (hpoint_conv u hu).choose else 0
  have hhstar_lim : ∀ u ∈ S, Tendsto (fun m => h (φ m) u) atTop (𝓝 (hstar u)) := fun u hu => by
    simp only [hstar, dite_eq_left, hu]; exact (hpoint_conv u hu).choose_spec
  have hhstar_mem : ∀ u, sqNorm u = 1 → hstar u ∈ Icc (1 : ℝ) R := fun u hu =>
    isClosed_Icc.mem_of_tendsto (hhstar_lim u hu) (Eventually.of_forall fun m => hbdd (φ m) u hu)
  have hhstar_lip : ∀ u v, sqNorm u = 1 → sqNorm v = 1 →
      |hstar u - hstar v| ≤ R * eucNorm (u - v) := fun u v hu hv =>
    le_of_tendsto ((hhstar_lim u hu).sub (hhstar_lim v hv) |>.abs)
      (Eventually.of_forall fun m => hlip (φ m) u v hu hv)
  -- Uniform convergence on `S` via finite subcover of `S` by balls around `q n`
  have hunif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ u : Space k, sqNorm u = 1 →
      |h (φ m) u - hstar u| ≤ ε := by
    intro ε hε
    have hRpos : 0 < R := by linarith
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    set δ := ε / (3 * R * ((k : ℝ) + 1)) with hδ_def
    have hδ : 0 < δ := by positivity
    have hcover : S ⊆ ⋃ n : ℕ, Metric.ball (q n).1 δ := by
      intro u hu
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp (hq_dense ⟨u, hu⟩) δ hδ
      exact mem_iUnion.mpr ⟨n, by simpa [Metric.mem_ball, Subtype.dist_eq, dist_comm] using hn⟩
    obtain ⟨F, hF_cover⟩ := hS_comp.elim_finite_subcover (fun n : ℕ => Metric.ball (q n).1 δ)
      (fun _ => Metric.isOpen_ball) hcover
    have hN_each : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, |h (φ m) (q n).1 - hstar (q n).1| ≤ ε / 3 := fun n => by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hhstar_lim (q n).1 (q n).2) (ε / 3) (by positivity)
      exact ⟨N, fun m hm => by simpa [Real.dist_eq] using (hN m hm).le⟩
    let Nmax : ℕ := F.sup fun n => (hN_each n).choose
    refine ⟨Nmax, fun m hm u hu => ?_⟩
    have hu_in := hF_cover hu
    simp only [mem_iUnion] at hu_in
    obtain ⟨n, hnF, hn_ball⟩ := hu_in
    have hnorm_lt : ‖u - (q n).1‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hn_ball
    have heuc_qn : eucNorm (u - (q n).1) ≤ ε / (3 * R) := by
      calc eucNorm (u - (q n).1) ≤ ((k : ℝ) + 1) * ‖u - (q n).1‖ := heuc_le_norm _
        _ ≤ ((k : ℝ) + 1) * δ := mul_le_mul_of_nonneg_left hnorm_lt.le hk1.le
        _ = ε / (3 * R) := by rw [hδ_def]; field_simp [hRpos.ne', hk1.ne']
    have h1 : |h (φ m) u - h (φ m) (q n).1| ≤ ε / 3 := by
      calc |h (φ m) u - h (φ m) (q n).1| ≤ R * eucNorm (u - (q n).1) := hlip (φ m) u (q n).1 hu (q n).2
        _ ≤ R * (ε / (3 * R)) := mul_le_mul_of_nonneg_left heuc_qn hRpos.le
        _ = ε / 3 := by field_simp [hRpos.ne']
    have h2 : |hstar u - hstar (q n).1| ≤ ε / 3 := by
      calc |hstar u - hstar (q n).1| ≤ R * eucNorm (u - (q n).1) := hhstar_lip u (q n).1 hu (q n).2
        _ ≤ R * (ε / (3 * R)) := mul_le_mul_of_nonneg_left heuc_qn hRpos.le
        _ = ε / 3 := by field_simp [hRpos.ne']
    have h3 : |h (φ m) (q n).1 - hstar (q n).1| ≤ ε / 3 :=
      (hN_each n).choose_spec m ((Finset.le_sup (f := fun n => (hN_each n).choose) hnF).trans hm)
    have htri : |h (φ m) u - hstar u| ≤
        |h (φ m) u - h (φ m) (q n).1| + |h (φ m) (q n).1 - hstar (q n).1| +
        |hstar (q n).1 - hstar u| := by
      have heq : h (φ m) u - hstar u =
          (h (φ m) u - h (φ m) (q n).1) + (h (φ m) (q n).1 - hstar (q n).1) +
          (hstar (q n).1 - hstar u) := by ring
      rw [heq]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    rw [abs_sub_comm (hstar (q n).1) (hstar u)] at htri
    linarith
  exact ⟨φ, hstar, hφ_mono, hhstar_mem, hunif⟩

/-- From uniform convergence of support functions `suppFn (B m) → hstar` on the unit sphere,
construct the limiting isotropic `SymmBody Bstar` with `dilate (1 - ε) Bstar ⊆ B m ⊆ dilate (1 + ε) Bstar`. -/
private lemma symmBody_of_suppFn_limit {k : ℕ} (hk : 1 ≤ k) {B : ℕ → Set (Space k)}
    (hB : ∀ m, SymmBody (B m)) (hiso : ∀ m, cov (unif (B m)) = 1)
    {hstar : Space k → ℝ}
    (hh_mem : ∀ u, sqNorm u = 1 → hstar u ∈ Icc (1 : ℝ) (2 * (2 : ℝ) ^ k))
    (hunif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ u : Space k, sqNorm u = 1 →
      |suppFn (B m) u - hstar u| ≤ ε) :
    let Bstar : Set (Space k) := {x : Space k | ∀ u : Space k, sqNorm u = 1 → dot u x ≤ hstar u}
    SymmBody Bstar ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ N : ℕ, ∀ m ≥ N,
      dilate (1 - ε) Bstar ⊆ B m ∧ B m ⊆ dilate (1 + ε) Bstar) ∧
    Tendsto (fun m => vol (B m)) atTop (𝓝 (vol Bstar)) ∧
    cov (unif Bstar) = 1 ∧
    (∀ u : Space k, sqNorm u = 1 → suppFn Bstar u = hstar u) := by
  intro Bstar
  set Rmax : ℝ := 2 * (2 : ℝ) ^ k
  have hRmax_pos : 0 < Rmax := by positivity
  have hh_even : ∀ u : Space k, sqNorm u = 1 → hstar (-u) = hstar u := by
    intro u hu
    have hnu : sqNorm (-u) = 1 := by simpa [sqNorm] using hu
    have hsupp_even : ∀ m, suppFn (B m) (-u) = suppFn (B m) u := fun m => by
      unfold suppFn; congr 1; ext t; simp only [mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨-x, (hB m).symm x hx, by rw [dot_neg_left, dot_neg_right]⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨-x, (hB m).symm x hx, by rw [dot_neg_left, dot_neg_right, neg_neg]⟩
    have ht1 : Tendsto (fun m => suppFn (B m) u) atTop (𝓝 (hstar u)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
      exact ⟨N, fun m hm => by rw [Real.dist_eq]; exact (hN m hm u hu).trans_lt (half_lt_self hε)⟩
    have ht2 : Tendsto (fun m => suppFn (B m) (-u)) atTop (𝓝 (hstar (-u))) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
      exact ⟨N, fun m hm => by rw [Real.dist_eq]; exact (hN m hm (-u) hnu).trans_lt (half_lt_self hε)⟩
    simp_rw [hsupp_even] at ht2
    exact tendsto_nhds_unique ht2 ht1
  have hBstar_closed : IsClosed Bstar := by
    have heq : Bstar = ⋂ u : {u : Space k // sqNorm u = 1}, {x : Space k | dot u.1 x ≤ hstar u.1} := by
      ext x; simp [Bstar]
    rw [heq]
    exact isClosed_iInter fun u => isClosed_le (continuous_dot_left u.1) continuous_const
  have hBstar_bdd : Bornology.IsBounded Bstar := by
    refine (Metric.isBounded_closedBall (x := (0 : Space k)) (r := Rmax)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hx0 : x = 0
    · subst hx0; simp [hRmax_pos.le]
    · have hxn : 0 < eucNorm x := by
        rw [eucNorm]
        exact Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg x)
          (Ne.symm (mt (sqNorm_eq_zero_iff x).mp hx0)))
      let u : Space k := (eucNorm x)⁻¹ • x
      have hu : sqNorm u = 1 := by
        rw [sqNorm_smul, ← sq_eucNorm x, inv_pow, inv_mul_cancel₀ (pow_pos hxn 2).ne']
      have hdot : dot u x = eucNorm x := by
        rw [dot_smul_left, dot_self, ← sq_eucNorm x]; field_simp [hxn.ne']
      calc ‖x‖ ≤ eucNorm x := norm_le_eucNorm x
        _ = dot u x := hdot.symm
        _ ≤ hstar u := hx u hu
        _ ≤ Rmax := (hh_mem u hu).2
  have hBstar_conv : Convex ℝ Bstar := by
    intro x hx y hy a b ha hb hab u hu
    rw [dot_add_right, dot_smul_right, dot_smul_right]
    calc a * dot u x + b * dot u y ≤ a * hstar u + b * hstar u :=
          add_le_add (mul_le_mul_of_nonneg_left (hx u hu) ha) (mul_le_mul_of_nonneg_left (hy u hu) hb)
      _ = hstar u := by rw [← add_mul, hab, one_mul]
  have hBstar_int : (interior Bstar).Nonempty := by
    refine ⟨0, interior_maximal ?_ Metric.isOpen_ball
      (Metric.mem_ball_self (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))⟩
    intro x hx u hu
    rw [Metric.mem_ball, dist_zero_right] at hx
    have heuc : eucNorm x ≤ 1 := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
      calc eucNorm x = Real.sqrt (sqNorm x) := rfl
        _ ≤ Real.sqrt ((k : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt (sqNorm_le_card_mul_norm_sq x)
        _ = Real.sqrt (k : ℝ) * ‖x‖ := by rw [Real.sqrt_mul hk_nn, Real.sqrt_sq (norm_nonneg x)]
        _ ≤ ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := by
            refine mul_le_mul ?_ hx.le (norm_nonneg x) (by positivity)
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
            exact Real.sqrt_le_sqrt (by nlinarith)
        _ = 1 := by field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
    calc dot u x ≤ |dot u x| := le_abs_self _
      _ ≤ eucNorm u * eucNorm x := abs_dot_le u x
      _ = 1 * eucNorm x := by rw [eucNorm, hu, Real.sqrt_one]
      _ ≤ 1 := by linarith
      _ ≤ hstar u := (hh_mem u hu).1
  have hBstar : SymmBody Bstar :=
    { compact := Metric.isCompact_of_isClosed_isBounded hBstar_closed hBstar_bdd
      convex := hBstar_conv
      interiorNonempty := hBstar_int
      symm := fun x hx u hu => by
        have hnu : sqNorm (-u) = 1 := by simpa [sqNorm] using hu
        rw [dot_neg_right, ← dot_neg_left, ← hh_even u hu]
        exact hx (-u) hnu }
  -- Sandwiching: `dilate (1 - ε) Bstar ⊆ B m ⊆ dilate (1 + ε) Bstar`
  have hsand : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ N : ℕ, ∀ m ≥ N,
      dilate (1 - ε) Bstar ⊆ B m ∧ B m ⊆ dilate (1 + ε) Bstar := by
    intro ε hε0 hε1
    obtain ⟨N, hN⟩ := hunif ε hε0
    refine ⟨N, fun m hm => ⟨?_, ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      by_contra hnot
      obtain ⟨u, hu, c, huB, hux⟩ :=
        exists_unit_dot_sep (hB m).convex (hB m).compact.isClosed ⟨0, symmBody_zero_mem (hB m)⟩ hnot
      obtain ⟨z, hzB, hzeq⟩ := (convexBody_suppFn_mem (hB m).toConvexBody u).1
      have h1 : suppFn (B m) u < c := hzeq ▸ huB z hzB
      have h2 : hstar u - ε ≤ suppFn (B m) u := by linarith [(abs_le.mp (hN m hm u hu)).1]
      have h3 : (1 - ε) * hstar u ≤ hstar u - ε := by nlinarith [(hh_mem u hu).1]
      have h4 : dot u ((1 - ε) • x) ≤ (1 - ε) * hstar u := by
        rw [dot_smul_right]; exact mul_le_mul_of_nonneg_left (hx u hu) (by linarith)
      linarith
    · intro x hx
      refine ⟨(1 + ε)⁻¹ • x, ?_, by dsimp only; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]⟩
      intro u hu
      rw [dot_smul_right]
      have h1 : dot u x ≤ suppFn (B m) u := (convexBody_suppFn_mem (hB m).toConvexBody u).2 x hx
      have h2 : suppFn (B m) u ≤ hstar u + ε := by linarith [(abs_le.mp (hN m hm u hu)).2]
      have h3 : hstar u + ε ≤ (1 + ε) * hstar u := by nlinarith [(hh_mem u hu).1]
      calc (1 + ε)⁻¹ * dot u x ≤ (1 + ε)⁻¹ * ((1 + ε) * hstar u) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr (by linarith)).le
        _ = hstar u := by field_simp [(by linarith : (1 : ℝ) + ε ≠ 0)]
  -- Volume scales under `dilate`
  have hvol_dil : ∀ {r : ℝ}, 0 < r → vol (dilate r Bstar) = r ^ k * vol Bstar := fun {r} hr => by
    have heq : dilate r Bstar = r • Bstar := by ext x; simp [dilate, Set.mem_smul_set]
    rw [vol, vol, Measure.real, Measure.real, heq, Measure.addHaar_smul, Module.finrank_fin_fun,
      abs_of_nonneg (pow_nonneg hr.le k), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  -- `vol (B m) → vol Bstar`
  have hvol_lim : Tendsto (fun m => vol (B m)) atTop (𝓝 (vol Bstar)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have hcont1 : ContinuousAt (fun ε : ℝ => (1 + ε) ^ k) 0 := by fun_prop
    have hcont2 : ContinuousAt (fun ε : ℝ => (1 - ε) ^ k) 0 := by fun_prop
    obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.mp hcont1 (η / (2 * vol Bstar))
      (div_pos hη (mul_pos two_pos hBstar.vol_pos))
    obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousAt_iff.mp hcont2 (η / (2 * vol Bstar))
      (div_pos hη (mul_pos two_pos hBstar.vol_pos))
    set ε := min (1 / 4) (min (δ1 / 2) (δ2 / 2))
    have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (half_pos hδ1) (half_pos hδ2))
    have hε1 : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    obtain ⟨N, hN⟩ := hsand ε hε0 hε1
    refine ⟨N, fun m hm => ?_⟩
    obtain ⟨hsub1, hsub2⟩ := hN m hm
    have hle1 : (1 - ε) ^ k * vol Bstar ≤ vol (B m) := by
      rw [← hvol_dil (by linarith)]
      exact ENNReal.toReal_mono (hB m).compact.measure_lt_top.ne (measure_mono hsub1)
    have hle2 : vol (B m) ≤ (1 + ε) ^ k * vol Bstar := by
      rw [← hvol_dil (by linarith)]
      have hfin : volume (dilate (1 + ε) Bstar) ≠ ∞ :=
        (hBstar.compact.image (by fun_prop : Continuous fun x : Space k => (1 + ε) • x)).measure_lt_top.ne
      exact ENNReal.toReal_mono hfin (measure_mono hsub2)
    have hd1 : |(1 + ε) ^ k - 1| < η / (2 * vol Bstar) := by
      have := h1 (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
        exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ1))
      simpa [Real.dist_eq] using this
    have hd2 : |(1 - ε) ^ k - 1| < η / (2 * vol Bstar) := by
      have := h2 (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
        exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ2))
      simpa [Real.dist_eq] using this
    rw [Real.dist_eq, abs_lt]
    have hp1 : ((1 + ε) ^ k - 1) * vol Bstar < η / 2 := by
      calc ((1 + ε) ^ k - 1) * vol Bstar ≤ |(1 + ε) ^ k - 1| * vol Bstar :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hBstar.vol_pos.le
        _ < (η / (2 * vol Bstar)) * vol Bstar := mul_lt_mul_of_pos_right hd1 hBstar.vol_pos
        _ = η / 2 := by field_simp [hBstar.vol_pos.ne']
    have hp2 : (1 - (1 - ε) ^ k) * vol Bstar < η / 2 := by
      calc (1 - (1 - ε) ^ k) * vol Bstar ≤ |(1 - ε) ^ k - 1| * vol Bstar :=
            mul_le_mul_of_nonneg_right (by rw [abs_sub_comm]; exact le_abs_self _) hBstar.vol_pos.le
        _ < (η / (2 * vol Bstar)) * vol Bstar := mul_lt_mul_of_pos_right hd2 hBstar.vol_pos
        _ = η / 2 := by field_simp [hBstar.vol_pos.ne']
    constructor <;> linarith
  -- `cov (unif Bstar) = 1`
  have hiso_star : cov (unif Bstar) = 1 := by
    ext i j
    have hcov_m : ∀ m, cov (unif (B m)) i j = (1 : Mat k) i j := fun m => by rw [hiso m]
    have hlim_int : Tendsto (fun m => ∫ x in B m, x i * x j) atTop (𝓝 (∫ x in Bstar, x i * x j)) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      have hcont1 : ContinuousAt (fun ε : ℝ => (1 + ε) ^ k) 0 := by fun_prop
      have hcont2 : ContinuousAt (fun ε : ℝ => (1 - ε) ^ k) 0 := by fun_prop
      set C := ((2 * Rmax) ^ 2 + 1) * vol Bstar
      have hC : 0 < C := mul_pos (by positivity) hBstar.vol_pos
      obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.mp hcont1 (η / (4 * C)) (by positivity)
      obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousAt_iff.mp hcont2 (η / (4 * C)) (by positivity)
      set ε := min (1 / 4) (min (δ1 / 2) (δ2 / 2))
      have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (half_pos hδ1) (half_pos hδ2))
      have hε1 : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
      obtain ⟨N, hN⟩ := hsand ε hε0 hε1
      refine ⟨N, fun m hm => ?_⟩
      obtain ⟨hsub1, hsub2⟩ := hN m hm
      have hBm_m : MeasurableSet (B m) := (hB m).compact.isClosed.measurableSet
      have hBs_m : MeasurableSet Bstar := hBstar.compact.isClosed.measurableSet
      have hcont_ij : Continuous (fun x : Space k => x i * x j) :=
        (continuous_apply i).mul (continuous_apply j)
      have hint_m : IntegrableOn (fun x : Space k => x i * x j) (B m) volume :=
        hcont_ij.continuousOn.integrableOn_compact (hB m).compact
      have hint_s : IntegrableOn (fun x : Space k => x i * x j) Bstar volume :=
        hcont_ij.continuousOn.integrableOn_compact hBstar.compact
      have hdiff_eq : (∫ x in B m, x i * x j) - (∫ x in Bstar, x i * x j) =
          (∫ x in B m \ Bstar, x i * x j) - (∫ x in Bstar \ B m, x i * x j) := by
        have hm_sp : (∫ x in B m, x i * x j) =
            (∫ x in B m ∩ Bstar, x i * x j) + (∫ x in B m \ Bstar, x i * x j) := by
          rw [← setIntegral_union disjoint_inf_sdiff (hBm_m.diff hBs_m)
            (hint_m.mono_set inter_subset_left) (hint_m.mono_set sdiff_subset),
            inter_union_sdiff]
        have hs_sp : (∫ x in Bstar, x i * x j) =
            (∫ x in B m ∩ Bstar, x i * x j) + (∫ x in Bstar \ B m, x i * x j) := by
          rw [inter_comm, ← setIntegral_union disjoint_inf_sdiff (hBs_m.diff hBm_m)
            (hint_s.mono_set inter_subset_left) (hint_s.mono_set sdiff_subset),
            inter_union_sdiff]
        linarith
      have hbound_x : ∀ x ∈ B m ∪ Bstar, |x i * x j| ≤ (2 * Rmax) ^ 2 := fun x hx => by
        have hnx : eucNorm x ≤ 2 * Rmax := by
          rcases hx with hxm | hxs
          · exact ((isotropic_inner_outer_balls hk (hB m) (hiso m)).2.2.2.1 x hxm).trans (by linarith)
          · by_cases hx0 : x = 0
            · subst hx0; simp [eucNorm, sqNorm]; linarith
            · have hxn : 0 < eucNorm x := by
                rw [eucNorm]
                exact Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg x)
                  (Ne.symm (mt (sqNorm_eq_zero_iff x).mp hx0)))
              let u : Space k := (eucNorm x)⁻¹ • x
              have hu : sqNorm u = 1 := by
                rw [sqNorm_smul, ← sq_eucNorm x, inv_pow, inv_mul_cancel₀ (pow_pos hxn 2).ne']
              have hdot : dot u x = eucNorm x := by
                rw [dot_smul_left, dot_self, ← sq_eucNorm x]; field_simp [hxn.ne']
              have h1 := hxs u hu
              linarith [(hh_mem u hu).2]
        rw [abs_mul]
        have hi := (abs_coord_le_eucNorm x i).trans hnx
        have hj := (abs_coord_le_eucNorm x j).trans hnx
        nlinarith [abs_nonneg (x i), abs_nonneg (x j)]
      have hvol_ms : vol (B m \ Bstar) ≤ ((1 + ε) ^ k - 1) * vol Bstar := by
        have hsub_d : B m \ Bstar ⊆ dilate (1 + ε) Bstar \ Bstar :=
          fun x hx => ⟨hsub2 hx.1, hx.2⟩
        have hsub_bs : Bstar ⊆ dilate (1 + ε) Bstar := fun x hx =>
          ⟨(1 + ε)⁻¹ • x, by
            have : (1 + ε)⁻¹ • x = (1 - (1 + ε)⁻¹) • (0 : Space k) + (1 + ε)⁻¹ • x := by simp
            rw [this]
            exact hBstar.convex (symmBody_zero_mem hBstar) hx
              (by rw [sub_nonneg, inv_le_one₀ (by linarith)]; linarith) (inv_pos.mpr (by linarith)).le (by ring),
            by dsimp only; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]⟩
        have hdil_comp : IsCompact (dilate (1 + ε) Bstar) :=
          hBstar.compact.image (by fun_prop : Continuous fun x : Space k => (1 + ε) • x)
        have hvol_d : vol (dilate (1 + ε) Bstar \ Bstar) = ((1 + ε) ^ k - 1) * vol Bstar := by
          have hsum : volume Bstar + volume (dilate (1 + ε) Bstar \ Bstar) =
              volume (dilate (1 + ε) Bstar) := by
            rw [← measure_union disjoint_sdiff_self_right (hdil_comp.isClosed.measurableSet.diff hBs_m),
              union_sdiff_cancel hsub_bs]
          have hfin : volume (dilate (1 + ε) Bstar \ Bstar) ≠ ∞ :=
            ((measure_mono sdiff_subset).trans_lt hdil_comp.measure_lt_top).ne
          have hr : vol Bstar + vol (dilate (1 + ε) Bstar \ Bstar) = vol (dilate (1 + ε) Bstar) := by
            rw [vol, vol, vol, Measure.real, Measure.real, Measure.real,
              ← ENNReal.toReal_add hBstar.compact.measure_lt_top.ne hfin, hsum]
          rw [hvol_dil (by linarith)] at hr; linarith
        calc vol (B m \ Bstar) ≤ vol (dilate (1 + ε) Bstar \ Bstar) :=
              ENNReal.toReal_mono ((measure_mono sdiff_subset).trans_lt hdil_comp.measure_lt_top).ne
                (measure_mono hsub_d)
          _ = ((1 + ε) ^ k - 1) * vol Bstar := hvol_d
      have hvol_sm : vol (Bstar \ B m) ≤ (1 - (1 - ε) ^ k) * vol Bstar := by
        have hsub_d : Bstar \ B m ⊆ Bstar \ dilate (1 - ε) Bstar :=
          fun x hx => ⟨hx.1, fun h => hx.2 (hsub1 h)⟩
        have hsub_bs : dilate (1 - ε) Bstar ⊆ Bstar := by
          rintro _ ⟨x, hx, rfl⟩
          dsimp only
          have : (1 - ε) • x = ε • (0 : Space k) + (1 - ε) • x := by simp
          rw [this]; exact hBstar.convex (symmBody_zero_mem hBstar) hx hε0.le (by linarith) (by ring)
        have hdil_comp : IsCompact (dilate (1 - ε) Bstar) :=
          hBstar.compact.image (by fun_prop : Continuous fun x : Space k => (1 - ε) • x)
        have hvol_d : vol (Bstar \ dilate (1 - ε) Bstar) = (1 - (1 - ε) ^ k) * vol Bstar := by
          have hsum : volume (dilate (1 - ε) Bstar) + volume (Bstar \ dilate (1 - ε) Bstar) =
              volume Bstar := by
            rw [← measure_union disjoint_sdiff_self_right
              (hBs_m.diff hdil_comp.isClosed.measurableSet), union_sdiff_cancel hsub_bs]
          have hfin : volume (Bstar \ dilate (1 - ε) Bstar) ≠ ∞ :=
            ((measure_mono sdiff_subset).trans_lt hBstar.compact.measure_lt_top).ne
          have hr : vol (dilate (1 - ε) Bstar) + vol (Bstar \ dilate (1 - ε) Bstar) = vol Bstar := by
            rw [vol, vol, vol, Measure.real, Measure.real, Measure.real,
              ← ENNReal.toReal_add hdil_comp.measure_lt_top.ne hfin, hsum]
          rw [hvol_dil (by linarith)] at hr; linarith
        calc vol (Bstar \ B m) ≤ vol (Bstar \ dilate (1 - ε) Bstar) :=
              ENNReal.toReal_mono ((measure_mono sdiff_subset).trans_lt hBstar.compact.measure_lt_top).ne
                (measure_mono hsub_d)
          _ = (1 - (1 - ε) ^ k) * vol Bstar := hvol_d
      have hI1 : |∫ x in B m \ Bstar, x i * x j| ≤ (2 * Rmax) ^ 2 * vol (B m \ Bstar) := by
        calc |∫ x in B m \ Bstar, x i * x j|
            ≤ ∫ x in B m \ Bstar, |x i * x j| := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (f := fun x : Space k => x i * x j)
                  (μ := volume.restrict (B m \ Bstar))
          _ ≤ ∫ _x in B m \ Bstar, (2 * Rmax) ^ 2 := by
              refine setIntegral_mono_on (hint_m.mono_set sdiff_subset).abs
                (continuousOn_const.integrableOn_compact (hB m).compact |>.mono_set sdiff_subset)
                (hBm_m.diff hBs_m) fun x hx => hbound_x x (Or.inl hx.1)
          _ = (2 * Rmax) ^ 2 * vol (B m \ Bstar) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      have hI2 : |∫ x in Bstar \ B m, x i * x j| ≤ (2 * Rmax) ^ 2 * vol (Bstar \ B m) := by
        calc |∫ x in Bstar \ B m, x i * x j|
            ≤ ∫ x in Bstar \ B m, |x i * x j| := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (f := fun x : Space k => x i * x j)
                  (μ := volume.restrict (Bstar \ B m))
          _ ≤ ∫ _x in Bstar \ B m, (2 * Rmax) ^ 2 := by
              refine setIntegral_mono_on (hint_s.mono_set sdiff_subset).abs
                (continuousOn_const.integrableOn_compact hBstar.compact |>.mono_set sdiff_subset)
                (hBs_m.diff hBm_m) fun x hx => hbound_x x (Or.inr hx.1)
          _ = (2 * Rmax) ^ 2 * vol (Bstar \ B m) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      have hd1 : |(1 + ε) ^ k - 1| < η / (4 * C) := by
        simpa [Real.dist_eq] using h1 (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
          exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ1))
      have hd2 : |(1 - ε) ^ k - 1| < η / (4 * C) := by
        simpa [Real.dist_eq] using h2 (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
          exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ2))
      have h1lt : (2 * Rmax) ^ 2 * (((1 + ε) ^ k - 1) * vol Bstar) < η / 4 := by
        have hleC : (2 * Rmax) ^ 2 * vol Bstar ≤ C := by dsimp only [C]; nlinarith [hBstar.vol_pos]
        calc (2 * Rmax) ^ 2 * (((1 + ε) ^ k - 1) * vol Bstar)
            = ((1 + ε) ^ k - 1) * ((2 * Rmax) ^ 2 * vol Bstar) := by ring
          _ ≤ |(1 + ε) ^ k - 1| * C := by
              refine mul_le_mul (le_abs_self _) hleC (mul_nonneg (sq_nonneg _) hBstar.vol_pos.le) (abs_nonneg _)
          _ < (η / (4 * C)) * C := mul_lt_mul_of_pos_right hd1 hC
          _ = η / 4 := by field_simp [hC.ne']
      have h2lt : (2 * Rmax) ^ 2 * ((1 - (1 - ε) ^ k) * vol Bstar) < η / 4 := by
        have hleC : (2 * Rmax) ^ 2 * vol Bstar ≤ C := by dsimp only [C]; nlinarith [hBstar.vol_pos]
        calc (2 * Rmax) ^ 2 * ((1 - (1 - ε) ^ k) * vol Bstar)
            = (1 - (1 - ε) ^ k) * ((2 * Rmax) ^ 2 * vol Bstar) := by ring
          _ ≤ |(1 - ε) ^ k - 1| * C := by
              refine mul_le_mul (by rw [abs_sub_comm]; exact le_abs_self _) hleC
                (mul_nonneg (sq_nonneg _) hBstar.vol_pos.le) (abs_nonneg _)
          _ < (η / (4 * C)) * C := mul_lt_mul_of_pos_right hd2 hC
          _ = η / 4 := by field_simp [hC.ne']
      rw [Real.dist_eq, hdiff_eq]
      calc |(∫ x in B m \ Bstar, x i * x j) - (∫ x in Bstar \ B m, x i * x j)|
          ≤ |∫ x in B m \ Bstar, x i * x j| + |∫ x in Bstar \ B m, x i * x j| := abs_sub _ _
        _ ≤ (2 * Rmax) ^ 2 * vol (B m \ Bstar) + (2 * Rmax) ^ 2 * vol (Bstar \ B m) :=
            add_le_add hI1 hI2
        _ ≤ (2 * Rmax) ^ 2 * (((1 + ε) ^ k - 1) * vol Bstar) +
            (2 * Rmax) ^ 2 * ((1 - (1 - ε) ^ k) * vol Bstar) :=
            add_le_add (mul_le_mul_of_nonneg_left hvol_ms (sq_nonneg _))
              (mul_le_mul_of_nonneg_left hvol_sm (sq_nonneg _))
        _ < η / 4 + η / 4 := add_lt_add h1lt h2lt
        _ < η := by linarith
    have hcov_eq_fn : ∀ {K : Set (Space k)}, SymmBody K →
        cov (unif K) i j = (∫ x in K, x i * x j) * (vol K)⁻¹ := fun {K} hK => by
      simp only [cov, Matrix.of_apply]
      have hfun : (fun x : Space k => x i * x j * unif K x) =
          K.indicator (fun x => x i * x j * (vol K)⁻¹) := by
        ext x; by_cases hx : x ∈ K <;> simp [unif, hx]
      rw [hfun, integral_indicator hK.compact.isClosed.measurableSet, integral_mul_const]
    have htend : Tendsto (fun m => cov (unif (B m)) i j) atTop (𝓝 (cov (unif Bstar) i j)) := by
      simp_rw [hcov_eq_fn (hB _)]
      rw [hcov_eq_fn hBstar]
      exact hlim_int.mul (hvol_lim.inv₀ hBstar.vol_pos.ne')
    have htend1 : Tendsto (fun m => cov (unif (B m)) i j) atTop (𝓝 ((1 : Mat k) i j)) := by
      simp_rw [hcov_m]; exact tendsto_const_nhds
    exact tendsto_nhds_unique htend htend1
  -- `suppFn Bstar u = hstar u`
  have hsupp_eq : ∀ u : Space k, sqNorm u = 1 → suppFn Bstar u = hstar u := by
    intro u hu
    apply le_antisymm
    · obtain ⟨x, hx, hxeq⟩ := (convexBody_suppFn_mem hBstar.toConvexBody u).1
      rw [← hxeq]; exact hx u hu
    · by_contra hlt; push Not at hlt
      set η := hstar u - suppFn Bstar u
      have hη : 0 < η := sub_pos.mpr hlt
      set ε := min (1 / 4) (η / (4 * Rmax))
      have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε1 : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
      obtain ⟨N1, hN1⟩ := hsand ε hε0 hε1
      obtain ⟨N2, hN2⟩ := hunif ε hε0
      set m := max N1 N2
      have hsub2 := (hN1 m (le_max_left _ _)).2
      obtain ⟨z, hzBm, hzeq⟩ := (convexBody_suppFn_mem (hB m).toConvexBody u).1
      obtain ⟨w, hwBs, rfl⟩ := hsub2 hzBm
      have h1 : dot u ((1 + ε) • w) ≤ (1 + ε) * suppFn Bstar u := by
        rw [dot_smul_right]
        exact mul_le_mul_of_nonneg_left ((convexBody_suppFn_mem hBstar.toConvexBody u).2 w hwBs) (by linarith)
      have h2 : hstar u - ε ≤ suppFn (B m) u := by
        linarith [(abs_le.mp (hN2 m (le_max_right _ _) u hu)).1]
      have h3 : suppFn Bstar u ≤ Rmax := by
        obtain ⟨x, hx, hx_eq⟩ := (convexBody_suppFn_mem hBstar.toConvexBody u).1
        rw [← hx_eq]; exact (hx u hu).trans (hh_mem u hu).2
      have h4 : ε * Rmax ≤ η / 4 := by
        calc ε * Rmax ≤ (η / (4 * Rmax)) * Rmax := mul_le_mul_of_nonneg_right (min_le_right _ _) hRmax_pos.le
          _ = η / 4 := by field_simp [hRmax_pos.ne']
      have h5 : ε ≤ η / 4 := by
        have hR1 : (1 : ℝ) ≤ Rmax := by
          have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
          dsimp only [Rmax]; linarith
        nlinarith
      nlinarith
  exact ⟨hBstar, hsand, hvol_lim, hiso_star, hsupp_eq⟩

/-- Two limiting unit directions of an isotropic `SymmBody` with support radius `≤ √3`
must be either parallel or orthogonal. -/
private lemma isotropic_dirs_parallel_or_ortho {d : ℕ} (hd : 1 ≤ d) {B : Set (Space (d + 1))}
    (hB : SymmBody B) (hiso : cov (unif B) = 1)
    {u w : Space (d + 1)} (hu : sqNorm u = 1) (hw : sqNorm w = 1)
    (hbu : ∀ z ∈ B, |dot u z| ≤ Real.sqrt 3) (hbw : ∀ z ∈ B, |dot w z| ≤ Real.sqrt 3) :
    |dot u w| = 1 ∨ dot u w = 0 := by
  by_contra hneither
  push Not at hneither
  obtain ⟨hne1, hne0⟩ := hneither
  set b := |dot u w| with hb_def
  have hb0 : 0 < b := abs_pos.mpr hne0
  have hb_le1 : b ≤ 1 := by
    calc b = |dot u w| := rfl
      _ ≤ eucNorm u * eucNorm w := abs_dot_le u w
      _ = 1 := by rw [eucNorm, eucNorm, hu, hw, Real.sqrt_one, mul_one]
  have hb1 : b < 1 := lt_of_le_of_ne hb_le1 hne1
  obtain ⟨Q, hQ, hQ0⟩ := exists_ortho_sending_unit_to_e0 (by omega : 1 ≤ d + 1) u hu
  let F := orthoFrame Q hQ
  let B' := F '' B
  have hB' : SymmBody B' := symmBody_image_frame hB F
  have hiso' : cov (unif B') = 1 := by rw [cov_orthoFrame_image hB Q hQ, hiso, Matrix.mul_one, hQ]
  have hQ0' : ∀ x : Space (d + 1), (Q.mulVec x) 0 = dot u x := hQ0
  have hbound0 : ∀ x ∈ B', |x 0| ≤ Real.sqrt 3 := by
    rintro _ ⟨z, hz, rfl⟩
    change |(Q.mulVec z) 0| ≤ Real.sqrt 3
    rw [hQ0' z]; exact hbu z hz
  obtain ⟨hB0, hiso0, _, hB'_eq⟩ := symmBody_ortho_interval_factor hd hB' hiso' hbound0
  let w' : Space (d + 1) := F w
  have hw'_norm : sqNorm w' = 1 := by rw [orthoFrame_sqNorm, hw]
  have hw'0 : |w' 0| = b := by change |(Q.mulVec w) 0| = b; rw [hQ0' w]
  let wt : Space d := (split0 d w').2
  have hwt_sq : sqNorm wt = 1 - b ^ 2 := by
    have hsplit : sqNorm w' = (w' 0) ^ 2 + sqNorm wt := by
      simp only [sqNorm, Fin.sum_univ_succ]
      rfl
    have hb2 : (w' 0) ^ 2 = b ^ 2 := by rw [← sq_abs, hw'0]
    linarith
  have hwt_pos : 0 < Real.sqrt (1 - b ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  let wt_unit : Space d := (Real.sqrt (1 - b ^ 2))⁻¹ • wt
  have hwt_u : sqNorm wt_unit = 1 := by
    rw [sqNorm_smul, hwt_sq, inv_pow, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - b ^ 2),
      inv_mul_cancel₀ (by nlinarith : 1 - b ^ 2 ≠ 0)]
  have hsupp_B0 : Real.sqrt 3 ≤ suppFn (slice0 B' 0) wt_unit :=
    isotropic_suppFn_ge_sqrt_three hd hB0 hiso0 wt_unit hwt_u
  obtain ⟨y, hyB0, hyeq⟩ := (convexBody_suppFn_mem hB0.toConvexBody wt_unit).1
  have hdot_wt : Real.sqrt 3 * Real.sqrt (1 - b ^ 2) ≤ dot wt y := by
    have h1 : Real.sqrt 3 ≤ dot wt_unit y := hyeq ▸ hsupp_B0
    rw [dot_smul_left] at h1
    calc Real.sqrt 3 * Real.sqrt (1 - b ^ 2)
        ≤ ((Real.sqrt (1 - b ^ 2))⁻¹ * dot wt y) * Real.sqrt (1 - b ^ 2) :=
          mul_le_mul_of_nonneg_right h1 hwt_pos.le
      _ = dot wt y := by field_simp [hwt_pos.ne']
  let t0 : ℝ := if 0 ≤ w' 0 then Real.sqrt 3 else -Real.sqrt 3
  have ht0_mem : t0 ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) := by
    have hsr : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    by_cases h : 0 ≤ w' 0 <;> simp [t0, h, hsr]
  have hw't0 : w' 0 * t0 = Real.sqrt 3 * b := by
    by_cases h : 0 ≤ w' 0
    · simp only [t0, h, ↓reduceIte]; rw [← hw'0, abs_of_nonneg h]; ring
    · simp only [t0, h, ↓reduceIte]; push Not at h; rw [← hw'0, abs_of_neg h]; ring
  let z' : Space (d + 1) := (split0 d).symm (t0, y)
  have hz'_mem : z' ∈ B' := by
    rw [hB'_eq]
    refine ⟨?_, ?_⟩
    · dsimp only [z']; rw [split0_symm_zero]; exact ht0_mem
    · change (split0 d ((split0 d).symm (t0, y))).2 ∈ slice0 B' 0
      simpa using hyB0
  obtain ⟨z, hzB, hFz⟩ := hz'_mem
  have hdot_wz : dot w z = w' 0 * t0 + dot wt y := by
    rw [← orthoFrame_dot Q hQ w z, hFz]
    change dot w' ((split0 d).symm (t0, y)) = w' 0 * t0 + dot wt y
    simp only [dot, Fin.sum_univ_succ]
    rw [split0_symm_zero]
    congr 1
  have hgt1 : 1 < b + Real.sqrt (1 - b ^ 2) := by
    have hsq : (b + Real.sqrt (1 - b ^ 2)) ^ 2 = 1 + 2 * b * Real.sqrt (1 - b ^ 2) := by
      ring_nf; rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - b ^ 2)]; ring
    have hprod : 0 < 2 * b * Real.sqrt (1 - b ^ 2) := by positivity
    nlinarith [add_pos hb0 hwt_pos]
  have hgt_sr3 : Real.sqrt 3 < dot w z := by
    have hsr3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    calc Real.sqrt 3 = Real.sqrt 3 * 1 := (mul_one _).symm
      _ < Real.sqrt 3 * (b + Real.sqrt (1 - b ^ 2)) := mul_lt_mul_of_pos_left hgt1 hsr3
      _ = Real.sqrt 3 * b + Real.sqrt 3 * Real.sqrt (1 - b ^ 2) := mul_add _ _ _
      _ ≤ w' 0 * t0 + dot wt y := by linarith
      _ = dot w z := hdot_wz.symm
  have hle_sr3 : dot w z ≤ Real.sqrt 3 := (le_abs_self _).trans (hbw z hzB)
  linarith

/-- Case A helper: if `d + 1` pairwise orthogonal unit directions all have support radius `≤ √3`
on an isotropic `SymmBody B ⊆ Space (d + 1)` (`d ≥ 1`), then `vol B = (2 √3)^(d + 1)`. -/
private lemma vol_eq_cube_of_ortho_dirs {d : ℕ} (hd : 1 ≤ d) {B : Set (Space (d + 1))}
    (hB : SymmBody B) (hiso : cov (unif B) = 1)
    {u : Fin (d + 1) → Space (d + 1)}
    (hu_unit : ∀ i, sqNorm (u i) = 1)
    (hu_ortho : ∀ i j, i ≠ j → dot (u i) (u j) = 0)
    (hbu : ∀ i, ∀ z ∈ B, |dot (u i) z| ≤ Real.sqrt 3) :
    vol B = (2 * Real.sqrt 3) ^ (d + 1) := by
  let Q : Mat (d + 1) := Matrix.of fun i j => u i j
  have hQ : Q * Qᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change dot (u i) (u j) = if i = j then 1 else 0
    by_cases hij : i = j
    · subst hij; rw [dot_self, hu_unit i]; simp
    · rw [hu_ortho i j hij]; simp [hij]
  let F := orthoFrame Q hQ
  let B' := F '' B
  have hB' : SymmBody B' := symmBody_image_frame hB F
  have hiso' : cov (unif B') = 1 := by rw [cov_orthoFrame_image hB Q hQ, hiso, Matrix.mul_one, hQ]
  have hB'_bound : ∀ x ∈ B', ∀ i : Fin (d + 1), |x i| ≤ Real.sqrt 3 := by
    rintro _ ⟨z, hz, rfl⟩ i
    change |dot (u i) z| ≤ Real.sqrt 3
    exact hbu i z hz
  -- For each coordinate `i`, updating coordinate `i` to any `t ∈ [-√3, √3]` preserves membership in `B'`!
  have hupdate : ∀ (i : Fin (d + 1)) (x : Space (d + 1)), x ∈ B' →
      ∀ t ∈ Icc (-Real.sqrt 3) (Real.sqrt 3), Function.update x i t ∈ B' := by
    intro i x hx t ht
    let P := swapMat (0 : Fin (d + 1)) i
    have hP : P * Pᵀ = 1 := swapMat_ortho 0 i
    let FP := orthoFrame P hP
    let B'' := FP '' B'
    have hB'' : SymmBody B'' := symmBody_image_frame hB' FP
    have hiso'' : cov (unif B'') = 1 := by rw [cov_orthoFrame_image hB' P hP, hiso', Matrix.mul_one, hP]
    have hbound0 : ∀ z ∈ B'', |z 0| ≤ Real.sqrt 3 := by
      rintro _ ⟨y, hy, rfl⟩
      change |(P.mulVec y) 0| ≤ Real.sqrt 3
      rw [swapMat_mulVec]; exact hB'_bound y hy _
    obtain ⟨_, _, _, hB''_eq⟩ := symmBody_ortho_interval_factor hd hB'' hiso'' hbound0
    have hFx_mem : FP x ∈ B'' := ⟨x, hx, rfl⟩
    rw [hB''_eq] at hFx_mem
    have hFupd_mem : FP (Function.update x i t) ∈ B'' := by
      rw [hB''_eq]
      refine ⟨?_, ?_⟩
      · change (P.mulVec (Function.update x i t)) 0 ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)
        rw [swapMat_mulVec, Equiv.swap_apply_left, Function.update_self]; exact ht
      · have htail_eq : (split0 d (FP (Function.update x i t))).2 = (split0 d (FP x)).2 := by
          ext j
          change (P.mulVec (Function.update x i t)) j.succ = (P.mulVec x) j.succ
          rw [swapMat_mulVec, swapMat_mulVec]
          have hne : Equiv.swap (0 : Fin (d + 1)) i j.succ ≠ i := by
            intro h
            have h0 : j.succ = 0 := by
              have := congrArg (Equiv.swap (0 : Fin (d + 1)) i) h
              simp at this
            exact Fin.succ_ne_zero j h0
          rw [Function.update_of_ne hne]
        rw [htail_eq]; exact hFx_mem.2
    obtain ⟨y, hy, hFy⟩ := hFupd_mem
    have hy_eq : y = Function.update x i t := FP.injective hFy
    rwa [← hy_eq]
  -- Hence `B' = dilate (√3) (cube (d + 1))`
  have hB'_eq : B' = dilate (Real.sqrt 3) (cube (d + 1)) := by
    have hsr3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    ext x
    constructor
    · intro hx
      refine ⟨(Real.sqrt 3)⁻¹ • x, ?_, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hsr3_pos.ne', one_smul]⟩
      rw [Witnesses.cube_eq_pi, mem_univ_pi]
      intro i
      rw [mem_Icc, ← abs_le, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hsr3_pos)]
      calc (Real.sqrt 3)⁻¹ * |x i| ≤ (Real.sqrt 3)⁻¹ * Real.sqrt 3 :=
            mul_le_mul_of_nonneg_left (hB'_bound x hx i) (inv_pos.mpr hsr3_pos).le
        _ = 1 := inv_mul_cancel₀ hsr3_pos.ne'
    · rintro ⟨z, hzQ, rfl⟩
      have hx_coord : ∀ i : Fin (d + 1), ((Real.sqrt 3) • z) i ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) := by
        intro i
        rw [Witnesses.cube_eq_pi, mem_univ_pi] at hzQ
        have hzi := hzQ i
        simp only [Pi.smul_apply, smul_eq_mul, mem_Icc]
        constructor <;> nlinarith [hzi.1, hzi.2, hsr3_pos]
      have hind : ∀ m : ℕ, m ≤ d + 1 →
          (fun j : Fin (d + 1) => if j.val < m then ((Real.sqrt 3) • z) j else 0) ∈ B' := by
        intro m hm
        induction m with
        | zero =>
          have h0 : (fun j : Fin (d + 1) => if j.val < 0 then ((Real.sqrt 3) • z) j else 0) = 0 := by
            ext j; simp
          rw [h0]; exact symmBody_zero_mem hB'
        | succ m ih =>
          let im : Fin (d + 1) := ⟨m, hm⟩
          have hprev := ih (by omega)
          have hupd := hupdate im _ hprev (((Real.sqrt 3) • z) im) (hx_coord im)
          have heq : Function.update (fun j : Fin (d + 1) => if j.val < m then ((Real.sqrt 3) • z) j else 0)
              im (((Real.sqrt 3) • z) im) =
              fun j : Fin (d + 1) => if j.val < m + 1 then ((Real.sqrt 3) • z) j else 0 := by
            ext j
            by_cases hj : j = im
            · subst hj; simp [im]
            · rw [Function.update_of_ne hj]
              have hjne : j.val ≠ m := fun h => hj (Fin.ext h)
              by_cases hlt : j.val < m
              · have hlt' : j.val < m + 1 := by omega
                simp [hlt, hlt']
              · have hlt' : ¬ j.val < m + 1 := by omega
                simp [hlt, hlt']
          rwa [heq] at hupd
      have hfull := hind (d + 1) (le_refl _)
      have hfin : (fun j : Fin (d + 1) => if j.val < d + 1 then ((Real.sqrt 3) • z) j else 0) =
          (Real.sqrt 3) • z := by
        ext j; simp [j.isLt]
      rwa [hfin] at hfull
  have hvol_eq : vol B = vol B' := by
    rw [show B' = F '' B from rfl, vol_image_frame, orthoFrame_abs_det, one_mul]
  rw [hvol_eq, hB'_eq]
  have hsr3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have heq_smul : dilate (Real.sqrt 3) (cube (d + 1)) = (Real.sqrt 3) • cube (d + 1) := by
    ext x; simp [dilate, Set.mem_smul_set]
  rw [vol, Measure.real, heq_smul, Measure.addHaar_smul, Module.finrank_fin_fun,
    abs_of_nonneg (pow_nonneg hsr3_pos.le _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  change (Real.sqrt 3) ^ (d + 1) * vol (cube (d + 1)) = (2 * Real.sqrt 3) ^ (d + 1)
  rw [Witnesses.vol_cube, mul_pow, mul_comm]

/-- 1D coordinate marginal inequalities for any `SymmBody A ⊆ cube (d + 1)` (`d ≥ 1`)
and any coordinate `i : Fin (d + 1)`: `1 - 3 * Σ_{ii} ≥ 0` and tail lower bound. -/
private lemma coord_marginal_tail_bound {d : ℕ} (hd : 1 ≤ d) {A : Set (Space (d + 1))}
    (hA : SymmBody A) (hsub : A ⊆ cube (d + 1)) (i : Fin (d + 1)) :
    0 ≤ 1 - 3 * cov (unif A) i i ∧
    ∀ t ∈ Ioo (0 : ℝ) 1,
      1 - t - (1 - 3 * cov (unif A) i i) ≤
        2 * vol (A ∩ {x : Space (d + 1) | x i ∈ Icc t 1}) / vol A := by
  let P := swapMat (0 : Fin (d + 1)) i
  have hP : P * Pᵀ = 1 := swapMat_ortho 0 i
  let FP := orthoFrame P hP
  let A' := FP '' A
  have hA' : SymmBody A' := symmBody_image_frame hA FP
  have hvolA' : vol A' = vol A := by rw [vol_image_frame, orthoFrame_abs_det, one_mul]
  have hA'_sub : A' ⊆ cube (d + 1) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Witnesses.cube_eq_pi, mem_univ_pi]
    intro j
    change (P.mulVec x) j ∈ Icc (-1 : ℝ) 1
    rw [swapMat_mulVec]
    have hq := hsub hx
    rw [Witnesses.cube_eq_pi, mem_univ_pi] at hq
    exact hq _
  have hcov_eq : cov (unif A') 0 0 = cov (unif A) i i := by
    have hP0 : ∀ j : Fin (d + 1), P 0 j = if j = i then 1 else 0 := fun j => by
      simp only [P, swapMat, Matrix.of_apply, Equiv.swap_apply_left]
    rw [cov_orthoFrame_image hA P hP]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hP0]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  let g : ℝ → ℝ := fun s => 2 * sliceVol A' s / vol A'
  have hg_anti : AntitoneOn g (Icc 0 1) := fun s hs t ht hst => by
    dsimp only [g]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (symmBody_sliceVol_antitoneOn hd hA' hs.1 ht.1 hst) zero_le_two)
      hA'.vol_pos.le
  obtain ⟨hmin_eq, hR_pos⟩ := symmBody_projMin_eq_neg_projMax hA'
  set R := projMax A' with hR_def
  have hR_le1 : R ≤ 1 := by
    obtain ⟨_, _, ⟨xM, hxM, hxM0⟩, _⟩ := convexBody_proj_bounds hA'.toConvexBody
    rw [hR_def, ← hxM0]
    have hq := hA'_sub hxM; rw [Witnesses.cube_eq_pi, mem_univ_pi] at hq
    exact (hq 0).2
  have hg_zero_gt : ∀ s, R < s → g s = 0 := fun s hs => by
    have hemp : slice0 A' s = ∅ := slice0_eq_empty_of_notMem_Icc hA'.toConvexBody
      (fun h => not_le.mpr hs h.2)
    simp [g, sliceVol, hemp, vol]
  have hg_int : IntegrableOn g (Icc 0 1) volume := by
    have hcont : ContinuousOn (sliceVol A') (Ioo (-R) R) := by
      have := sliceVol_continuousOn hd hA'.toConvexBody; rwa [hmin_eq] at this
    have hbdd : ∀ s ∈ Icc (0 : ℝ) 1, g s ≤ g 0 := fun s hs =>
      hg_anti (left_mem_Icc.mpr zero_le_one) hs hs.1
    have hnn : ∀ s, 0 ≤ g s := fun s => div_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg) hA'.vol_pos.le
    have hae_R : AEStronglyMeasurable g (volume.restrict (Icc 0 R)) := by
      have hres : volume.restrict (Ioo 0 R) = volume.restrict (Icc 0 R) :=
        Measure.restrict_congr_set Ioo_ae_eq_Icc
      rw [← hres]
      exact (((continuousOn_const.mul (hcont.mono (Ioo_subset_Ioo (by linarith) (le_refl R)))).div_const _).aestronglyMeasurable
        isOpen_Ioo.measurableSet)
    have hae_gt : AEStronglyMeasurable g (volume.restrict (Ioc R 1)) :=
      (aestronglyMeasurable_const (b := (0 : ℝ))).congr
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => (hg_zero_gt s hs.1).symm))
    have hae : AEStronglyMeasurable g (volume.restrict (Icc 0 1)) := by
      have hunion : Icc (0 : ℝ) 1 = Icc 0 R ∪ Ioc R 1 := (Icc_union_Ioc_eq_Icc hR_pos.le hR_le1).symm
      rw [hunion, Measure.restrict_union
        (disjoint_iff.mpr (by ext x; simp; intro _ h2 h3; linarith)) measurableSet_Ioc]
      exact aestronglyMeasurable_add_measure_iff.mpr ⟨hae_R, hae_gt⟩
    have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    exact (integrable_const (g 0)).mono' hae ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun s hs => by rw [Real.norm_eq_abs, abs_of_nonneg (hnn s)]; exact hbdd s hs))
  have hg_even : ∀ s, sliceVol A' (-s) = sliceVol A' s := symmBody_sliceVol_even hA'
  have hphi_int_1 : IntegrableOn (sliceVol A') (Icc (-1 : ℝ) 1) volume := by
    have hphi_01 : IntegrableOn (sliceVol A') (Icc (0 : ℝ) 1) volume := by
      have hfun : (fun s : ℝ => (vol A' / 2) * g s) = sliceVol A' := by
        ext s; dsimp only [g]; field_simp [hA'.vol_pos.ne']
      rw [← hfun]; exact hg_int.const_mul _
    have hphi_neg : IntegrableOn (sliceVol A') (Icc (-1 : ℝ) 0) volume := by
      have h := hphi_01.comp_neg
      have hneg_set : (-Icc (0 : ℝ) 1) = Icc (-1 : ℝ) 0 := by
        ext s; simp only [Set.mem_neg, mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
      rw [hneg_set] at h
      simpa [hg_even] using h
    have hunion : Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 0 ∪ Icc 0 1 := (Icc_union_Icc_eq_Icc (by norm_num) zero_le_one).symm
    rw [hunion]; exact hphi_neg.union hphi_01
  have hg_mass : (∫ s in (0 : ℝ)..1, g s) = 1 := by
    have hvol1 := vol_inter_coord0_Icc hA'.compact (a := -1) (b := 1) (by norm_num)
    have heq : A' ∩ {x : Space (d + 1) | x 0 ∈ Icc (-1 : ℝ) 1} = A' :=
      inter_eq_left.mpr fun x hx => by
        have hq := hA'_sub hx; rw [Witnesses.cube_eq_pi, mem_univ_pi] at hq; exact hq 0
    rw [heq] at hvol1
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 0)).mpr
        (hphi_int_1.mono_set (Icc_subset_Icc_right zero_le_one)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        (hphi_int_1.mono_set (Icc_subset_Icc_left (by norm_num))))).symm
    have hneg_eq : (∫ s in (-1 : ℝ)..0, sliceVol A' s) = ∫ s in (0 : ℝ)..1, sliceVol A' s := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (f := sliceVol A')
      simp only [neg_zero, hg_even] at h; exact h.symm
    have h2int : 2 * (∫ s in (0 : ℝ)..1, sliceVol A' s) = vol A' := by linarith [hvol1, hsplit, hneg_eq]
    have hg_rew : (fun s => g s) = fun s => (2 / vol A') * sliceVol A' s := by ext s; dsimp only [g]; ring
    rw [hg_rew, intervalIntegral.integral_const_mul]
    have hvp := hA'.vol_pos.ne'
    calc 2 / vol A' * ∫ s in (0 : ℝ)..1, sliceVol A' s
        = (2 * ∫ s in (0 : ℝ)..1, sliceVol A' s) / vol A' := by ring
      _ = vol A' / vol A' := by rw [h2int]
      _ = 1 := div_self hvp
  have hg_sq : (∫ s in (0 : ℝ)..1, s ^ 2 * g s) = cov (unif A) i i := by
    rw [← hcov_eq]
    have hfun : (fun x : Space (d + 1) => x 0 * x 0 * unif A' x) =
        A'.indicator (fun x => (x 0) ^ 2 * (vol A')⁻¹) := by
      ext x; by_cases hx : x ∈ A' <;> simp [unif, hx, sq]
    have hcov_rew : cov (unif A') 0 0 = (∫ x in A', (x 0) ^ 2) * (vol A')⁻¹ := by
      simp only [cov, Matrix.of_apply]
      rw [hfun, integral_indicator hA'.compact.isClosed.measurableSet, integral_mul_const]
    have hfub := integral_coord0_on_compact hA'.compact (φ := fun s : ℝ => s ^ 2)
      (((continuous_apply 0).pow 2).continuousOn.integrableOn_compact hA'.compact)
    have hsupp1 : (fun s : ℝ => s ^ 2 * sliceVol A' s) =
        (Icc (-1 : ℝ) 1).indicator (fun s => s ^ 2 * sliceVol A' s) := by
      ext s; by_cases hs : s ∈ Icc (-1 : ℝ) 1
      · rw [indicator_of_mem hs]
      · rw [indicator_of_notMem hs]
        have hs' : s ∉ Icc (projMin A') (projMax A') := fun h =>
          hs ⟨by linarith [h.1, hmin_eq, hR_le1], h.2.trans hR_le1⟩
        simp [sliceVol, slice0_eq_empty_of_notMem_Icc hA'.toConvexBody hs', vol]
    have htot : (∫ s in (-1 : ℝ)..1, s ^ 2 * sliceVol A' s) = ∫ x in A', (x 0) ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
        ← integral_indicator measurableSet_Icc, ← hsupp1]; exact hfub.symm
    have hint_t2 : IntegrableOn (fun s : ℝ => s ^ 2 * sliceVol A' s) (Icc (-1 : ℝ) 1) volume := by
      have hb : ∀ s ∈ Icc (-1 : ℝ) 1, ‖s ^ 2 * sliceVol A' s‖ ≤ 1 * ‖sliceVol A' s‖ := fun s hs => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s), one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [hs.1, hs.2])
      exact (hphi_int_1.norm.const_mul 1).mono'
        (((continuous_pow 2).aestronglyMeasurable.restrict).mul hphi_int_1.aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hb))
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 0)).mpr
        (hint_t2.mono_set (Icc_subset_Icc_right zero_le_one)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        (hint_t2.mono_set (Icc_subset_Icc_left (by norm_num))))).symm
    have hneg_eq : (∫ s in (-1 : ℝ)..0, s ^ 2 * sliceVol A' s) =
        ∫ s in (0 : ℝ)..1, s ^ 2 * sliceVol A' s := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (f := fun s : ℝ => s ^ 2 * sliceVol A' s)
      simp only [neg_zero, neg_sq, hg_even] at h; exact h.symm
    have h2sq : 2 * (∫ s in (0 : ℝ)..1, s ^ 2 * sliceVol A' s) = ∫ x in A', (x 0) ^ 2 := by
      linarith [htot, hsplit, hneg_eq]
    rw [hcov_rew]
    have hg_rew : (fun s => s ^ 2 * g s) = fun s => (2 / vol A') * (s ^ 2 * sliceVol A' s) := by
      ext s; dsimp only [g]; ring
    rw [hg_rew, intervalIntegral.integral_const_mul, ← h2sq]
    ring
  refine ⟨?_, fun t ht => ?_⟩
  · have hcheb := antitone_second_moment_le zero_lt_one hg_anti hg_int
    rw [hg_mass, hg_sq] at hcheb; linarith
  · have htail := antitone_tail_lower hg_anti hg_int hg_mass ht.1 ht.2
    rw [hg_sq] at htail
    have hvol_t : (∫ s in t..1, g s) =
        2 * vol (A ∩ {x : Space (d + 1) | x i ∈ Icc t 1}) / vol A := by
      have hg_rew : (fun s => g s) = fun s => (2 / vol A') * sliceVol A' s := by ext s; dsimp only [g]; ring
      rw [hg_rew, intervalIntegral.integral_const_mul, ← vol_inter_coord0_Icc hA'.compact ht.2.le]
      have hset_eq : A' ∩ {x : Space (d + 1) | x 0 ∈ Icc t 1} =
          FP '' (A ∩ {x : Space (d + 1) | x i ∈ Icc t 1}) := by
        ext y
        simp only [mem_inter_iff, mem_image, A']
        constructor
        · rintro ⟨⟨x, hxA, rfl⟩, hy0⟩
          refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
          change (P.mulVec x) 0 ∈ Icc t 1 at hy0
          rw [swapMat_mulVec, Equiv.swap_apply_left] at hy0
          exact hy0
        · rintro ⟨x, ⟨hxA, hxi⟩, rfl⟩
          refine ⟨⟨x, hxA, rfl⟩, ?_⟩
          change (P.mulVec x) 0 ∈ Icc t 1
          rw [swapMat_mulVec, Equiv.swap_apply_left]
          exact hxi
      rw [hvolA', hset_eq, vol_image_frame, orthoFrame_abs_det, one_mul]; ring
    rwa [← hvol_t]

/-- Slab second-moment lower bound for Case B: for `i ≠ j`, `|sgn| = 1`, `σj ∈ (0, 1]`,
`∫ (sgn * x_j / σj - γ * x_i / σi)^2 * unif A ≥ (volFrac A)^2 / 8`. -/
private lemma slab_second_moment_bound {d : ℕ} {A : Set (Space (d + 1))}
    (hA : SymmBody A) (hsub : A ⊆ cube (d + 1)) {i j : Fin (d + 1)} (hij : i ≠ j)
    {sgn γ σi σj : ℝ} (hsgn : |sgn| = 1) (hσj_pos : 0 < σj) (hσj_le1 : σj ≤ 1) :
    (volFrac A) ^ 2 / 8 ≤ ∫ x, (sgn * x j / σj - γ * x i / σi) ^ 2 * unif A x := by
  set p := volFrac A
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
  have hp_pos : 0 < p := div_pos hA.vol_pos h2pos
  have hvolA : vol A = (2 : ℝ) ^ (d + 1) * p := by
    rw [show p = vol A / (2 : ℝ) ^ (d + 1) from rfl]; field_simp [h2pos.ne']
  let E : Set (Space (d + 1)) := {x ∈ A | |sgn * x j / σj - γ * x i / σi| ≤ p / 2}
  have hE_sub : E ⊆ A := fun _ h => h.1
  have hEm : MeasurableSet E :=
    hA.compact.isClosed.measurableSet.inter
      (isClosed_le (by fun_prop : Continuous fun x : Space (d + 1) => |sgn * x j / σj - γ * x i / σi|)
        continuous_const).measurableSet
  -- Bound `vol E ≤ vol A / 2` by Fubini in coordinate `j`!
  have hvolE : vol E ≤ vol A / 2 := by
    let ej : Space (d + 1) ≃ᵐ ℝ × Space d := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j
    have hmp : MeasurePreserving ej volume volume :=
      volume_preserving_piFinSuccAbove (fun _ => ℝ) j
    let S : Set (ℝ × Space d) := ej.symm ⁻¹' E
    have hE_fin : volume E ≠ ∞ := ((measure_mono hE_sub).trans_lt hA.compact.measure_lt_top).ne
    have hS_m : MeasurableSet S := hEm.preimage ej.symm.measurable
    have hE_ind : vol E = ∫ y : Space d, volume.real {t : ℝ | ej.symm (t, y) ∈ E} := by
      have h1 : vol E = ∫ x, E.indicator (fun _ => (1 : ℝ)) x := by
        rw [integral_indicator hEm, setIntegral_const, smul_eq_mul, mul_one]; rfl
      rw [h1]
      have hcomp : ∀ x : Space (d + 1), E.indicator (fun _ => (1 : ℝ)) x =
          S.indicator (fun _ => (1 : ℝ)) (ej x) := by
        intro x; by_cases hx : x ∈ E
        · rw [indicator_of_mem hx, indicator_of_mem (show ej x ∈ S by simpa [S] using hx)]
        · rw [indicator_of_notMem hx, indicator_of_notMem (show ej x ∉ S by simpa [S] using hx)]
      simp_rw [hcomp]
      rw [hmp.integral_comp ej.measurableEmbedding (S.indicator fun _ => (1 : ℝ))]
      have hintS : Integrable (S.indicator fun _ : ℝ × Space d => (1 : ℝ)) (volume.prod volume) := by
        have h1' : Integrable (E.indicator fun _ : Space (d + 1) => (1 : ℝ)) volume :=
          (integrable_indicator_iff hEm).mpr
            (continuousOn_const.integrableOn_compact hA.compact |>.mono_set hE_sub)
        have h2' : Integrable ((S.indicator fun _ : ℝ × Space d => (1 : ℝ)) ∘ ej) volume := by
          simpa only [Function.comp_def, ← hcomp] using h1'
        exact (hmp.integrable_comp_emb ej.measurableEmbedding).mp h2'
      rw [show (volume : Measure (ℝ × Space d)) = volume.prod volume from rfl,
        MeasureTheory.integral_prod_symm _ hintS]
      congr 1; ext y
      have hslice_m : MeasurableSet {t : ℝ | ej.symm (t, y) ∈ E} :=
        hEm.preimage (ej.symm.measurable.comp (measurable_id.prodMk measurable_const))
      have hfn : (fun t : ℝ => S.indicator (fun _ => (1 : ℝ)) (t, y)) =
          {t : ℝ | ej.symm (t, y) ∈ E}.indicator (fun _ => (1 : ℝ)) := by
        ext t; by_cases ht : ej.symm (t, y) ∈ E
        · rw [indicator_of_mem (show (t, y) ∈ S from ht),
            indicator_of_mem (show t ∈ {t : ℝ | ej.symm (t, y) ∈ E} from ht)]
        · rw [indicator_of_notMem (show (t, y) ∉ S from ht),
            indicator_of_notMem (show t ∉ {t : ℝ | ej.symm (t, y) ∈ E} from ht)]
      rw [hfn, integral_indicator hslice_m, setIntegral_const, smul_eq_mul, mul_one]
    have hslice_le : ∀ y : Space d, volume.real {t : ℝ | ej.symm (t, y) ∈ E} ≤
        (cube d).indicator (fun _ => p * σj) y := by
      intro y
      by_cases hy : y ∈ cube d
      · rw [indicator_of_mem hy]
        let c0 : ℝ := sgn * σj * (γ * (ej.symm (0, y) i) / σi)
        have hsub_Icc : {t : ℝ | ej.symm (t, y) ∈ E} ⊆ Icc (c0 - p * σj / 2) (c0 + p * σj / 2) := by
          intro t ht
          have hti : ej.symm (t, y) i = ej.symm (0, y) i := by
            simp only [ej, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
              Equiv.coe_fn_mk, Fin.insertNth]
            obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hij
            simp [Fin.succAboveCases]
          have htj : ej.symm (t, y) j = t := by
            simp [ej, MeasurableEquiv.piFinSuccAbove_symm_apply]
          have hineq : |sgn * t / σj - γ * (ej.symm (0, y) i) / σi| ≤ p / 2 := by
            simpa [htj, hti] using ht.2
          have hsgn2 : sgn * sgn = 1 := by rw [← sq, ← sq_abs, hsgn, one_pow]
          have hrew : t - c0 = (sgn * σj) * (sgn * t / σj - γ * (ej.symm (0, y) i) / σi) := by
            dsimp only [c0]
            calc t - sgn * σj * (γ * ej.symm (0, y) i / σi)
                = (sgn * sgn) * t - sgn * σj * (γ * ej.symm (0, y) i / σi) := by rw [hsgn2, one_mul]
              _ = sgn * σj * (sgn * t / σj - γ * ej.symm (0, y) i / σi) := by field_simp [hσj_pos.ne']
          have habs : |t - c0| ≤ p * σj / 2 := by
            rw [hrew, abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hσj_pos]
            calc σj * |sgn * t / σj - γ * ej.symm (0, y) i / σi|
                ≤ σj * (p / 2) := mul_le_mul_of_nonneg_left hineq hσj_pos.le
              _ = p * σj / 2 := by ring
          exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
        calc volume.real {t : ℝ | ej.symm (t, y) ∈ E}
            ≤ volume.real (Icc (c0 - p * σj / 2) (c0 + p * σj / 2)) :=
              ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono hsub_Icc)
          _ = p * σj := by
              rw [Real.volume_real_Icc_of_le (by linarith [mul_pos hp_pos hσj_pos])]; ring
      · rw [indicator_of_notMem hy]
        have hemp : {t : ℝ | ej.symm (t, y) ∈ E} = ∅ := by
          ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro ht
          have hq := hsub ht.1
          rw [Witnesses.cube_eq_pi, mem_univ_pi] at hq
          apply hy
          rw [Witnesses.cube_eq_pi, mem_univ_pi]
          intro l
          have hl := hq (j.succAbove l)
          simpa [ej, MeasurableEquiv.piFinSuccAbove_symm_apply] using hl
        simp [hemp]
    rw [hE_ind]
    have hint_lhs : Integrable (fun y : Space d => volume.real {t : ℝ | ej.symm (t, y) ∈ E}) volume := by
      have hintS' : Integrable (S.indicator fun _ : ℝ × Space d => (1 : ℝ)) (volume.prod volume) := by
        have h1' : Integrable (E.indicator fun _ : Space (d + 1) => (1 : ℝ)) volume :=
          (integrable_indicator_iff hEm).mpr
            (continuousOn_const.integrableOn_compact hA.compact |>.mono_set hE_sub)
        have hcomp : ∀ x : Space (d + 1), E.indicator (fun _ => (1 : ℝ)) x =
            S.indicator (fun _ => (1 : ℝ)) (ej x) := by
          intro x; by_cases hx : x ∈ E
          · rw [indicator_of_mem hx, indicator_of_mem (show ej x ∈ S by simpa [S] using hx)]
          · rw [indicator_of_notMem hx, indicator_of_notMem (show ej x ∉ S by simpa [S] using hx)]
        have h2' : Integrable ((S.indicator fun _ : ℝ × Space d => (1 : ℝ)) ∘ ej) volume := by
          simpa only [Function.comp_def, ← hcomp] using h1'
        exact (hmp.integrable_comp_emb ej.measurableEmbedding).mp h2'
      have hright := hintS'.integral_prod_right
      refine hright.congr (Eventually.of_forall fun y => ?_)
      have hslice_m : MeasurableSet {t : ℝ | ej.symm (t, y) ∈ E} :=
        hEm.preimage (ej.symm.measurable.comp (measurable_id.prodMk measurable_const))
      have hfn : (fun t : ℝ => S.indicator (fun _ => (1 : ℝ)) (t, y)) =
          {t : ℝ | ej.symm (t, y) ∈ E}.indicator (fun _ => (1 : ℝ)) := by
        ext t; by_cases ht : ej.symm (t, y) ∈ E
        · rw [indicator_of_mem (show (t, y) ∈ S from ht),
            indicator_of_mem (show t ∈ {t : ℝ | ej.symm (t, y) ∈ E} from ht)]
        · rw [indicator_of_notMem (show (t, y) ∉ S from ht),
            indicator_of_notMem (show t ∉ {t : ℝ | ej.symm (t, y) ∈ E} from ht)]
      dsimp only
      rw [hfn, integral_indicator hslice_m, setIntegral_const, smul_eq_mul, mul_one]
    have hint_rhs : Integrable (fun y : Space d => (cube d).indicator (fun _ => p * σj) y) volume :=
      (integrable_indicator_iff (Witnesses.cube_symmBody d).compact.isClosed.measurableSet).mpr
        (continuousOn_const.integrableOn_compact (Witnesses.cube_symmBody d).compact)
    calc (∫ y : Space d, volume.real {t : ℝ | ej.symm (t, y) ∈ E})
        ≤ ∫ y : Space d, (cube d).indicator (fun _ => p * σj) y :=
          integral_mono hint_lhs hint_rhs hslice_le
      _ = (2 : ℝ) ^ d * (p * σj) := by
          rw [integral_indicator (Witnesses.cube_symmBody d).compact.isClosed.measurableSet,
            setIntegral_const, smul_eq_mul]
          change vol (cube d) * (p * σj) = (2 : ℝ) ^ d * (p * σj)
          rw [Witnesses.vol_cube]
      _ ≤ (2 : ℝ) ^ d * p := by
          have : p * σj ≤ p := by nlinarith
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ = vol A / 2 := by rw [hvolA, pow_succ]; ring
  -- Now integrate over `A \ E`: `vol (A \ E) ≥ vol A / 2` and integrand `≥ p^2 / 4`!
  have hAm : MeasurableSet A := hA.compact.isClosed.measurableSet
  have hvol_diff : vol A / 2 ≤ vol (A \ E) := by
    have hsum : volume E + volume (A \ E) = volume A := by
      rw [← measure_union disjoint_sdiff_self_right (hAm.diff hEm), union_sdiff_cancel hE_sub]
    have hfinE : volume E ≠ ∞ := ((measure_mono hE_sub).trans_lt hA.compact.measure_lt_top).ne
    have hfinD : volume (A \ E) ≠ ∞ := ((measure_mono sdiff_subset).trans_lt hA.compact.measure_lt_top).ne
    have hr : vol E + vol (A \ E) = vol A := by
      rw [vol, vol, vol, Measure.real, Measure.real, Measure.real,
        ← ENNReal.toReal_add hfinE hfinD, hsum]
    linarith
  have hfun : (fun x : Space (d + 1) => (sgn * x j / σj - γ * x i / σi) ^ 2 * unif A x) =
      A.indicator (fun x => (sgn * x j / σj - γ * x i / σi) ^ 2 * (vol A)⁻¹) := by
    ext x; by_cases hx : x ∈ A <;> simp [unif, hx]
  rw [hfun, integral_indicator hAm, integral_mul_const]
  have hintA : IntegrableOn (fun x : Space (d + 1) => (sgn * x j / σj - γ * x i / σi) ^ 2) A volume :=
    (by fun_prop : Continuous fun x : Space (d + 1) =>
      (sgn * x j / σj - γ * x i / σi) ^ 2).continuousOn.integrableOn_compact hA.compact
  have hlb : ∀ x ∈ A \ E, (p / 2) ^ 2 ≤ (sgn * x j / σj - γ * x i / σi) ^ 2 := fun x hx => by
    have hnot : p / 2 < |sgn * x j / σj - γ * x i / σi| := by
      by_contra hle; push Not at hle; exact hx.2 ⟨hx.1, hle⟩
    rw [← sq_abs (sgn * x j / σj - γ * x i / σi)]
    exact pow_le_pow_left₀ (by positivity) hnot.le 2
  have h1 : (p / 2) ^ 2 * vol (A \ E) ≤ ∫ x in A \ E, (sgn * x j / σj - γ * x i / σi) ^ 2 := by
    have hc : IntegrableOn (fun _ : Space (d + 1) => (p / 2) ^ 2) (A \ E) volume :=
      (continuousOn_const.integrableOn_compact hA.compact).mono_set sdiff_subset
    have hm := setIntegral_mono_on hc (hintA.mono_set sdiff_subset) (hAm.diff hEm) hlb
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hm; exact hm
  have h2 : (∫ x in A \ E, (sgn * x j / σj - γ * x i / σi) ^ 2) ≤
      ∫ x in A, (sgn * x j / σj - γ * x i / σi) ^ 2 :=
    setIntegral_mono_set hintA (Eventually.of_forall fun _ => sq_nonneg _)
      (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr sdiff_subset, measure_empty]))
  have h3 : (p / 2) ^ 2 * (vol A / 2) ≤ ∫ x in A, (sgn * x j / σj - γ * x i / σi) ^ 2 :=
    (mul_le_mul_of_nonneg_left hvol_diff (sq_nonneg _)).trans (h1.trans h2)
  calc p ^ 2 / 8 = ((p / 2) ^ 2 * (vol A / 2)) * (vol A)⁻¹ := by field_simp [hA.vol_pos.ne']; ring
    _ ≤ (∫ x in A, (sgn * x j / σj - γ * x i / σi) ^ 2) * (vol A)⁻¹ :=
        mul_le_mul_of_nonneg_right h3 (inv_pos.mpr hA.vol_pos).le

set_option maxHeartbeats 1200000 in
/-- Main fixed-dimension theorem for `k = d + 1 ≥ 2` (`d ≥ 1`). -/
private lemma lem_finite_trace_ge_two (hL : Inputs.Goel278D_Local) (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : Set (Space (d + 1))), SymmBody A → A ⊆ cube (d + 1) →
      c * (volFrac A) ^ 2 * missingFrac A ≤ missingTrace A := by
  let k : ℕ := d + 1
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨ak, hak_pos, hsmall⟩ := small_missingFrac_bound hL k hk2
  by_contra hno
  push Not at hno
  -- Extract a counterexample sequence `A m` with `missingTrace (A m) < (1 / (m + 1)) * p_m^2 * a_m`
  have hex : ∀ m : ℕ, ∃ A : Set (Space (d + 1)), SymmBody A ∧ A ⊆ cube (d + 1) ∧
      missingTrace A < (1 / (m + 1 : ℝ)) * (volFrac A) ^ 2 * missingFrac A := fun m =>
    hno (1 / (m + 1 : ℝ)) (by positivity)
  let A : ℕ → Set (Space (d + 1)) := fun m => (hex m).choose
  have hA : ∀ m, SymmBody (A m) := fun m => (hex m).choose_spec.1
  have hA_sub : ∀ m, A m ⊆ cube (d + 1) := fun m => (hex m).choose_spec.2.1
  have hA_lt : ∀ m, missingTrace (A m) < (1 / (m + 1 : ℝ)) * (volFrac (A m)) ^ 2 * missingFrac (A m) :=
    fun m => (hex m).choose_spec.2.2
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
  have hp_pos : ∀ m, 0 < volFrac (A m) := fun m => div_pos (hA m).vol_pos h2pos
  have hp_le1 : ∀ m, volFrac (A m) ≤ 1 := fun m => by
    rw [volFrac, div_le_one h2pos, ← Witnesses.vol_cube]
    exact ENNReal.toReal_mono (Witnesses.cube_symmBody _).compact.measure_lt_top.ne (measure_mono (hA_sub m))
  have ha_gt : ∀ m, ak < missingFrac (A m) := fun m => by
    by_contra hle; push Not at hle
    have hsm := hsmall (A m) (hA m) (hA_sub m) hle
    have h1m : 1 / (m + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hnn : 0 ≤ (volFrac (A m)) ^ 2 * missingFrac (A m) :=
      mul_nonneg (sq_nonneg _) (by rw [missingFrac]; linarith [hp_le1 m])
    have hmul : (1 / (m + 1 : ℝ)) * (volFrac (A m)) ^ 2 * missingFrac (A m) ≤
        (volFrac (A m)) ^ 2 * missingFrac (A m) := by
      have := mul_le_mul_of_nonneg_right h1m hnn; linarith
    linarith [hA_lt m]
  -- Covariance `C m`, square root `P m`, inverse square root `Q m`, isotropic body `B m`
  let C : ℕ → Mat (d + 1) := fun m => cov (unif (A m))
  have hC_pd : ∀ m, (C m).PosDef := fun m => symmBody_cov_posDef (hA m)
  let P : ℕ → Mat (d + 1) := fun m => (exists_posDef_sqrt_invSqrt (hC_pd m)).choose
  let Q : ℕ → Mat (d + 1) := fun m => (exists_posDef_sqrt_invSqrt (hC_pd m)).choose_spec.choose
  have hPQ_spec : ∀ m, (P m)ᵀ = P m ∧ (Q m)ᵀ = Q m ∧ P m * Q m = 1 ∧ Q m * P m = 1 ∧
      P m * P m = C m ∧ Q m * C m * Q m = 1 ∧ 0 < (P m).det ∧ (P m).det = Real.sqrt (C m).det :=
    fun m => (exists_posDef_sqrt_invSqrt (hC_pd m)).choose_spec.choose_spec
  let Sframe : ℕ → Frame (d + 1) := fun m =>
    frameOfMat (Q m) (P m) (hPQ_spec m).2.2.2.1 (hPQ_spec m).2.2.1
  let B : ℕ → Set (Space (d + 1)) := fun m => Sframe m '' A m
  have hB : ∀ m, SymmBody (B m) := fun m => symmBody_image_frame (hA m) (Sframe m)
  have hB_iso : ∀ m, cov (unif (B m)) = 1 := fun m => by
    have hKm : MeasurableSet (A m) := (hA m).compact.isClosed.measurableSet
    have hm : ∀ i j : Fin (d + 1), Integrable (fun x : Space (d + 1) => x i * x j * unif (A m) x) :=
      fun i j => by
        have heq : (fun x : Space (d + 1) => x i * x j * unif (A m) x) =
            (A m).indicator (fun x => x i * x j * (vol (A m))⁻¹) := by
          ext x; by_cases hx : x ∈ A m <;> simp [unif, hx]
        rw [heq, integrable_indicator_iff hKm]
        exact (((continuous_apply i).mul (continuous_apply j)).mul continuous_const).continuousOn.integrableOn_compact
          (hA m).compact
    have hunif : unif (B m) = fun x => |(Sframe m).det.val|⁻¹ * unif (A m) ((Sframe m).symm x) := by
      ext x; exact unif_image_frame (Sframe m) (A m) x
    rw [hunif, linear_cov (Sframe m) (unif (A m)) hm, toMatrix'_frameOfMat, (hPQ_spec m).2.1]
    exact (hPQ_spec m).2.2.2.2.2.1
  -- Coordinate std devs `σ m i`, deficits `z m i`, unit vectors `u m i`
  let σ : ℕ → Fin (d + 1) → ℝ := fun m i => Real.sqrt (C m i i)
  have hσ_pos : ∀ m i, 0 < σ m i := fun m i => by
    have hdiag : 0 < C m i i := by
      have hne : (Pi.single i (1 : ℝ) : Space (d + 1)) ≠ 0 := by
        intro h; have := congrFun h i; simp at this
      have h := (Matrix.posDef_iff_dotProduct_mulVec.mp (hC_pd m)).2 hne
      simpa [Matrix.mulVec_single_one, dotProduct_single] using h
    exact Real.sqrt_pos.mpr hdiag
  have hσ_sq : ∀ m i, (σ m i) ^ 2 = C m i i := fun m i =>
    Real.sq_sqrt (by have := hσ_pos m i; exact (Real.sqrt_pos.mp this).le)
  let zc : ℕ → Fin (d + 1) → ℝ := fun m i => 1 - 3 * C m i i
  have hzc_nn : ∀ m i, 0 ≤ zc m i := fun m i => (coord_marginal_tail_bound hd (hA m) (hA_sub m) i).1
  have hσ_le1 : ∀ m i, σ m i ≤ 1 := fun m i => by
    have h1 : C m i i ≤ 1 / 3 := by linarith [hzc_nn m i]
    have h2 : (σ m i) ^ 2 ≤ 1 := by linarith [hσ_sq m i]
    nlinarith [hσ_pos m i]
  have htr_sum : ∀ m, missingTrace (A m) = volFrac (A m) * ∑ i : Fin (d + 1), zc m i := fun m => by
    rw [missingTrace_eq_volFrac_mul (hA m).toConvexBody (hA_sub m)]
    congr 1
    have hKm : MeasurableSet (A m) := (hA m).compact.isClosed.measurableSet
    have hint : ∀ i : Fin (d + 1), Integrable (fun x : Space (d + 1) => (x i) ^ 2 * unif (A m) x) :=
      fun i => by
        have heq : (fun x : Space (d + 1) => (x i) ^ 2 * unif (A m) x) =
            (A m).indicator (fun x => (x i) ^ 2 * (vol (A m))⁻¹) := by
          ext x; by_cases hx : x ∈ A m <;> simp [unif, hx]
        rw [heq, integrable_indicator_iff hKm]
        exact (((continuous_apply i).pow 2).mul continuous_const).continuousOn.integrableOn_compact
          (hA m).compact
    have hmsr : meanSqRadius (A m) = ∑ i : Fin (d + 1), C m i i := by
      rw [meanSqRadius]
      have hfun : (fun x : Space (d + 1) => sqNorm x * unif (A m) x) =
          fun x => ∑ i : Fin (d + 1), (x i) ^ 2 * unif (A m) x := by
        ext x; simp [sqNorm, Finset.sum_mul]
      rw [hfun, integral_sum_finset' Finset.univ _ fun i _ => hint i]
      refine Finset.sum_congr rfl fun i _ => by simp [C, cov, sq]
    rw [hmsr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hzc_bound : ∀ m i, zc m i < (1 / (m + 1 : ℝ)) * volFrac (A m) := fun m i => by
    have hlt := hA_lt m
    rw [htr_sum m] at hlt
    have hmf_le1 : missingFrac (A m) ≤ 1 := by rw [missingFrac]; linarith [hp_pos m]
    have hrhs : (1 / (m + 1 : ℝ)) * (volFrac (A m)) ^ 2 * missingFrac (A m) ≤
        volFrac (A m) * ((1 / (m + 1 : ℝ)) * volFrac (A m)) := by
      have hnn : 0 ≤ (1 / (m + 1 : ℝ)) * (volFrac (A m)) ^ 2 := by positivity
      calc (1 / (m + 1 : ℝ)) * (volFrac (A m)) ^ 2 * missingFrac (A m)
          ≤ (1 / (m + 1 : ℝ)) * (volFrac (A m)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hmf_le1 hnn
        _ = volFrac (A m) * ((1 / (m + 1 : ℝ)) * volFrac (A m)) := by ring
    have hsum_lt : (∑ j : Fin (d + 1), zc m j) < (1 / (m + 1 : ℝ)) * volFrac (A m) :=
      lt_of_mul_lt_mul_left (hlt.trans_le hrhs) (hp_pos m).le
    exact (Finset.single_le_sum (fun j _ => hzc_nn m j) (Finset.mem_univ i)).trans_lt hsum_lt
  have hzc_tend : ∀ i, Tendsto (fun m => zc m i) atTop (𝓝 0) := fun i => by
    have hlim1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun m => hzc_nn m i) (fun m => ?_) hlim1
    exact (hzc_bound m i).le.trans (mul_le_of_le_one_right (by positivity) (hp_le1 m))
  have hσ_tend : ∀ i, Tendsto (fun m => σ m i) atTop (𝓝 (1 / Real.sqrt 3)) := fun i => by
    have hC_lim : Tendsto (fun m => C m i i) atTop (𝓝 (1 / 3 : ℝ)) := by
      have hrew : (fun m => C m i i) = fun m => (1 - zc m i) / 3 := by
        ext m; dsimp only [zc]; ring
      rw [hrew]
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hzc_tend i)).div_const (3 : ℝ)
      simpa using h
    have hsr := hC_lim.sqrt
    simpa [σ, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] using hsr
  -- Unit vectors `u m i = (σ m i)⁻¹ • (P m *ᵥ Pi.single i 1)`
  let u : ℕ → Fin (d + 1) → Space (d + 1) := fun m i =>
    (σ m i)⁻¹ • ((P m).mulVec (Pi.single i (1 : ℝ)))
  have hu_dot : ∀ m i j, dot (u m i) (u m j) = C m i j / (σ m i * σ m j) := fun m i j => by
    dsimp only [u]
    rw [dot_smul_left, dot_smul_right]
    have hdp : dot ((P m).mulVec (Pi.single i (1 : ℝ))) ((P m).mulVec (Pi.single j (1 : ℝ))) =
        C m i j := by
      change dotProduct ((P m).mulVec (Pi.single i 1)) ((P m).mulVec (Pi.single j 1)) = C m i j
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
        (hPQ_spec m).1, (hPQ_spec m).2.2.2.2.1, Matrix.mulVec_single_one, dotProduct_single]
      simp
    rw [hdp]; ring
  have hu_unit : ∀ m i, sqNorm (u m i) = 1 := fun m i => by
    rw [← dot_self, hu_dot m i i, ← sq, hσ_sq m i, div_self (by have := hσ_pos m i; rw [← hσ_sq m i]; positivity)]
  have hu_coord : ∀ m i (x : Space (d + 1)), dot (u m i) (Sframe m x) = x i / σ m i := fun m i x => by
    change dot ((σ m i)⁻¹ • ((P m).mulVec (Pi.single i (1 : ℝ)))) ((Q m).mulVec x) = x i / σ m i
    rw [dot_smul_left]
    have hdp : dot ((P m).mulVec (Pi.single i (1 : ℝ))) ((Q m).mulVec x) = x i := by
      change dotProduct ((P m).mulVec (Pi.single i 1)) ((Q m).mulVec x) = x i
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
        (hPQ_spec m).1, (hPQ_spec m).2.2.1, Matrix.transpose_one, Matrix.one_mulVec, single_dotProduct,
        one_mul]
    rw [hdp]; ring
  have hB_u_bound : ∀ m i, ∀ z ∈ B m, |dot (u m i) z| ≤ (σ m i)⁻¹ := by
    rintro m i _ ⟨x, hx, rfl⟩
    rw [hu_coord m i x, div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr (hσ_pos m i))]
    have hq := hA_sub m hx; rw [Witnesses.cube_eq_pi, mem_univ_pi] at hq
    exact mul_le_of_le_one_left (inv_pos.mpr (hσ_pos m i)).le (abs_le.mpr (hq i))
  -- Step 1: Extract subsequence `φ₁` so `suppFn (B (φ₁ m)) → hstar` uniformly on `S`
  set Rmax : ℝ := 2 * (2 : ℝ) ^ (d + 1)
  have hRmax1 : 1 ≤ Rmax := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
    dsimp only [Rmax]; linarith
  obtain ⟨φ₁, hstar, hφ₁_mono, hhstar_mem, hunif₁⟩ := exists_uniform_subseq_on_sphere hk1 hRmax1
    (h := fun m => suppFn (B m))
    (fun m v hv => ⟨(isotropic_inner_outer_balls hk1 (hB m) (hB_iso m)).1 v hv,
      (isotropic_inner_outer_balls hk1 (hB m) (hB_iso m)).2.1 v hv⟩)
    (fun m v w _ _ => (isotropic_inner_outer_balls hk1 (hB m) (hB_iso m)).2.2.2.2 v w)
  -- Step 2: Extract further subsequence `φ₂` so `u (φ₁ (φ₂ m)) → ustar`
  let Uset : Set (Fin (d + 1) → Space (d + 1)) := Set.univ.pi fun _ => {v : Space (d + 1) | sqNorm v = 1}
  have hU_comp : IsCompact Uset := isCompact_univ_pi fun _ =>
    Metric.isCompact_of_isClosed_isBounded (isClosed_eq continuous_sqNorm continuous_const)
      ((Metric.isBounded_closedBall (x := (0 : Space (d + 1))) (r := 1)).subset fun v hv => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_le_eucNorm v).trans (by rw [eucNorm, hv, Real.sqrt_one]))
  obtain ⟨ustar, hustar_mem, φ₂, hφ₂_mono, hφ₂_lim⟩ :=
    hU_comp.tendsto_subseq (x := fun m => u (φ₁ m)) fun m i _ => hu_unit (φ₁ m) i
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hustar_unit : ∀ i, sqNorm (ustar i) = 1 := fun i => hustar_mem i (mem_univ i)
  have hu_lim : ∀ i, Tendsto (fun m => u (φ m) i) atTop (𝓝 (ustar i)) := fun i =>
    (tendsto_pi_nhds.mp hφ₂_lim) i
  have hunif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ v : Space (d + 1), sqNorm v = 1 →
      |suppFn (B (φ m)) v - hstar v| ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := hunif₁ ε hε
    exact ⟨N, fun m hm v hv => hN (φ₂ m) (hm.trans (hφ₂_mono.id_le m)) v hv⟩
  -- Step 3: Build isotropic limit `Bstar`
  obtain ⟨hBstar, hsand, hvol_lim, hBstar_iso, hsupp_star⟩ :=
    symmBody_of_suppFn_limit hk1 (fun m => hB (φ m)) (fun m => hB_iso (φ m)) hhstar_mem hunif
  let Bstar : Set (Space (d + 1)) := {x | ∀ v, sqNorm v = 1 → dot v x ≤ hstar v}
  -- Step 4: Every `ustar i` has `|dot (ustar i) z| ≤ √3` on `Bstar`
  have hBstar_u_bound : ∀ i, ∀ z ∈ Bstar, |dot (ustar i) z| ≤ Real.sqrt 3 := by
    intro i z hz
    have hsupp_le : hstar (ustar i) ≤ Real.sqrt 3 := by
      have hlim_supp : Tendsto (fun m => suppFn (B (φ m)) (u (φ m) i)) atTop (𝓝 (hstar (ustar i))) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N1, hN1⟩ := hunif (ε / 2) (half_pos hε)
        have heuc_lim : Tendsto (fun m => eucNorm (u (φ m) i - ustar i)) atTop (𝓝 0) := by
          have hsub : Tendsto (fun m => u (φ m) i - ustar i) atTop (𝓝 0) := by
            simpa using (hu_lim i).sub (tendsto_const_nhds (x := ustar i))
          have hcomp := continuous_eucNorm.continuousAt.tendsto.comp hsub
          have h0 : eucNorm (0 : Space (d + 1)) = 0 := by simp [eucNorm, sqNorm]
          rw [h0] at hcomp
          exact hcomp
        obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp heuc_lim (ε / (2 * Rmax)) (by positivity)
        refine ⟨max N1 N2, fun m hm => ?_⟩
        have h1 : |suppFn (B (φ m)) (u (φ m) i) - suppFn (B (φ m)) (ustar i)| < ε / 2 := by
          have hlip := (isotropic_inner_outer_balls hk1 (hB (φ m)) (hB_iso (φ m))).2.2.2.2
            (u (φ m) i) (ustar i)
          have h2 : eucNorm (u (φ m) i - ustar i) < ε / (2 * Rmax) := by
            have := hN2 m ((le_max_right _ _).trans hm)
            rwa [Real.dist_eq, sub_zero, abs_of_nonneg (eucNorm_nonneg _)] at this
          calc |suppFn (B (φ m)) (u (φ m) i) - suppFn (B (φ m)) (ustar i)|
              ≤ Rmax * eucNorm (u (φ m) i - ustar i) := hlip
            _ < Rmax * (ε / (2 * Rmax)) := mul_lt_mul_of_pos_left h2 (by positivity)
            _ = ε / 2 := by field_simp [(by positivity : Rmax ≠ 0)]
        have h2 : |suppFn (B (φ m)) (ustar i) - hstar (ustar i)| ≤ ε / 2 :=
          hN1 m ((le_max_left _ _).trans hm) (ustar i) (hustar_unit i)
        rw [Real.dist_eq]
        have htri := abs_add_le (suppFn (B (φ m)) (u (φ m) i) - suppFn (B (φ m)) (ustar i))
          (suppFn (B (φ m)) (ustar i) - hstar (ustar i))
        have heq : suppFn (B (φ m)) (u (φ m) i) - suppFn (B (φ m)) (ustar i) +
            (suppFn (B (φ m)) (ustar i) - hstar (ustar i)) =
            suppFn (B (φ m)) (u (φ m) i) - hstar (ustar i) := by ring
        rw [heq] at htri; linarith
      have hσ_inv_lim : Tendsto (fun m => (σ (φ m) i)⁻¹) atTop (𝓝 (Real.sqrt 3)) := by
        have h := ((hσ_tend i).comp hφ_mono.tendsto_atTop).inv₀ (by positivity)
        simpa using h
      have hle_m : ∀ m, suppFn (B (φ m)) (u (φ m) i) ≤ (σ (φ m) i)⁻¹ := fun m => by
        obtain ⟨z', hz', hzeq⟩ := (convexBody_suppFn_mem (hB (φ m)).toConvexBody (u (φ m) i)).1
        rw [← hzeq]; exact (le_abs_self _).trans (hB_u_bound (φ m) i z' hz')
      exact le_of_tendsto_of_tendsto hlim_supp hσ_inv_lim (Eventually.of_forall hle_m)
    rw [abs_le]
    have h1 : dot (ustar i) z ≤ Real.sqrt 3 := (hz (ustar i) (hustar_unit i)).trans hsupp_le
    have h2 : dot (ustar i) (-z) ≤ Real.sqrt 3 :=
      (hBstar.symm z hz (ustar i) (hustar_unit i)).trans hsupp_le
    rw [dot_neg_right] at h2
    exact ⟨by linarith, h1⟩
  -- Step 5: Split into Case A (all pairwise orthogonal) vs Case B (some pair parallel)
  by_cases hpar : ∃ i j : Fin (d + 1), i ≠ j ∧ |dot (ustar i) (ustar j)| = 1
  · -- **CASE B**: some pair `i ≠ j` is parallel
    obtain ⟨i, j, hij, hdot_ij⟩ := hpar
    let sgn : ℝ := if 0 ≤ dot (ustar i) (ustar j) then 1 else -1
    have hsgn_abs : |sgn| = 1 := by by_cases h : 0 ≤ dot (ustar i) (ustar j) <;> simp [sgn, h]
    let w : ℕ → Space (d + 1) := fun m => sgn • u (φ m) j
    let γ : ℕ → ℝ := fun m => dot (u (φ m) i) (w m)
    have hγ_lim : Tendsto γ atTop (𝓝 1) := by
      have hdot_lim : Tendsto (fun m => dot (u (φ m) i) (u (φ m) j)) atTop
          (𝓝 (dot (ustar i) (ustar j))) := by
        unfold dot
        exact tendsto_sum_finset Finset.univ fun l _ =>
          ((continuous_apply l).continuousAt.tendsto.comp (hu_lim i)).mul
            ((continuous_apply l).continuousAt.tendsto.comp (hu_lim j))
      have hrew : γ = fun m => sgn * dot (u (φ m) i) (u (φ m) j) := by
        ext m; simp [γ, w, dot_smul_right]
      rw [hrew]
      have h1 : sgn * dot (ustar i) (ustar j) = 1 := by
        by_cases h : 0 ≤ dot (ustar i) (ustar j)
        · simp only [sgn, h, ↓reduceIte, one_mul]; rwa [abs_of_nonneg h] at hdot_ij
        · simp only [sgn, h, ↓reduceIte]; push Not at h; rw [abs_of_neg h] at hdot_ij; linarith
      rw [← h1]; exact tendsto_const_nhds.mul hdot_lim
    -- `|γ m| < 1` for every `m` since `P (φ m)` is invertible and `i ≠ j`
    have hγ_lt1 : ∀ m, |γ m| < 1 := fun m => by
      have hle : |γ m| ≤ 1 := by
        calc |γ m| = |sgn * dot (u (φ m) i) (u (φ m) j)| := by simp [γ, w, dot_smul_right]
          _ = |dot (u (φ m) i) (u (φ m) j)| := by rw [abs_mul, hsgn_abs, one_mul]
          _ ≤ eucNorm (u (φ m) i) * eucNorm (u (φ m) j) := abs_dot_le _ _
          _ = 1 := by rw [eucNorm, eucNorm, hu_unit, hu_unit, Real.sqrt_one, mul_one]
      refine lt_of_le_of_ne hle fun heq => ?_
      have hsq1 : (γ m) ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
      have hdiff0 : sqNorm (w m - γ m • u (φ m) i) = 0 := by
        have hw_sq : sqNorm (w m) = 1 := by
          rw [sqNorm_smul, ← sq_abs, hsgn_abs, one_pow, one_mul, hu_unit]
        have hsub : w m - γ m • u (φ m) i = w m + (-γ m) • u (φ m) i := by ext l; simp; ring
        rw [hsub, sqNorm_add, hw_sq, sqNorm_smul, hu_unit, dot_smul_right, dot_comm (w m)]
        change 1 + 2 * (-γ m * γ m) + (-γ m) ^ 2 * 1 = 0
        linarith
      have hvec0 : w m = γ m • u (φ m) i := sub_eq_zero.mp ((sqNorm_eq_zero_iff _).mp hdiff0)
      have hlin : (Q (φ m)).mulVec (w m) = (Q (φ m)).mulVec (γ m • u (φ m) i) := congrArg _ hvec0
      have hQl : ∀ l, (Q (φ m)).mulVec (u (φ m) l) = (σ (φ m) l)⁻¹ • Pi.single l (1 : ℝ) := fun l => by
        dsimp only [u]
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, (hPQ_spec (φ m)).2.2.2.1, Matrix.one_mulVec]
      simp only [w, Matrix.mulVec_smul, hQl] at hlin
      have heval := congrFun hlin j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, mul_zero] at heval
      have hne0 : sgn * ((σ (φ m) j)⁻¹ * 1) ≠ 0 := by
        refine mul_ne_zero (fun h => by rw [h, abs_zero] at hsgn_abs; norm_num at hsgn_abs)
          (mul_ne_zero (inv_ne_zero (hσ_pos (φ m) j).ne') one_ne_zero)
      exact hne0 heval
    let s : ℕ → ℝ := fun m => Real.sqrt (1 - (γ m) ^ 2)
    have hs_pos : ∀ m, 0 < s m := fun m => by
      have h1 : (γ m) ^ 2 < 1 := by
        rw [← sq_abs]; nlinarith [hγ_lt1 m, abs_nonneg (γ m)]
      exact Real.sqrt_pos.mpr (by linarith)
    have hs_lim : Tendsto s atTop (𝓝 0) := by
      have h1 : Tendsto (fun m => 1 - (γ m) ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hγ_lim.pow 2)
      simpa [s] using h1.sqrt
    let v : ℕ → Space (d + 1) := fun m => (s m)⁻¹ • (w m - γ m • u (φ m) i)
    have hv_unit : ∀ m, sqNorm (v m) = 1 := fun m => by
      have hw_sq : sqNorm (w m) = 1 := by
        rw [sqNorm_smul, ← sq_abs, hsgn_abs, one_pow, one_mul, hu_unit]
      have hsub_sq : sqNorm (w m - γ m • u (φ m) i) = (s m) ^ 2 := by
        have hsub : w m - γ m • u (φ m) i = w m + (-γ m) • u (φ m) i := by ext l; simp; ring
        rw [hsub, sqNorm_add, hw_sq, sqNorm_smul, hu_unit, dot_smul_right, dot_comm (w m)]
        change 1 + 2 * (-γ m * γ m) + (-γ m) ^ 2 * 1 = (s m) ^ 2
        have h1 : (γ m) ^ 2 < 1 := by rw [← sq_abs]; nlinarith [hγ_lt1 m, abs_nonneg (γ m)]
        rw [Real.sq_sqrt (by linarith)]; ring
      rw [sqNorm_smul, hsub_sq, inv_pow, inv_mul_cancel₀ (pow_pos (hs_pos m) 2).ne']
    have hv_ortho : ∀ m, dot (u (φ m) i) (v m) = 0 := fun m => by
      change dot (u (φ m) i) ((s m)⁻¹ • (w m - γ m • u (φ m) i)) = 0
      rw [dot_smul_right, dot_sub_right, dot_smul_right (γ m), dot_self, hu_unit]
      change (s m)⁻¹ * (γ m - γ m * 1) = 0; ring
    have hw_decomp : ∀ m, w m = γ m • u (φ m) i + s m • v m := fun m => by
      change w m = γ m • u (φ m) i + s m • (s m)⁻¹ • (w m - γ m • u (φ m) i)
      rw [smul_smul (s m), mul_inv_cancel₀ (hs_pos m).ne', one_smul]; abel
    -- Slab bound: `(volFrac (A (φ m)))^2 / 8 ≤ (s m)^2`, hence `zc (φ m) l / s m → 0`
    have hs_ge_p : ∀ m, (volFrac (A (φ m))) ^ 2 / 8 ≤ (s m) ^ 2 := fun m => by
      have hslab := slab_second_moment_bound (hA (φ m)) (hA_sub (φ m)) hij hsgn_abs
        (hσ_pos (φ m) j) (hσ_le1 (φ m) j) (γ := γ m) (σi := σ (φ m) i)
      have hint_eq : (∫ x, (sgn * x j / σ (φ m) j - γ m * x i / σ (φ m) i) ^ 2 * unif (A (φ m)) x) =
          (s m) ^ 2 := by
        have hchange : (∫ z, (s m * dot (v m) z) ^ 2 * unif (B (φ m)) z) =
            ∫ x, (sgn * x j / σ (φ m) j - γ m * x i / σ (φ m) i) ^ 2 * unif (A (φ m)) x := by
          have hunif : ∀ z, unif (B (φ m)) z =
              |(Sframe (φ m)).det.val|⁻¹ * unif (A (φ m)) ((Sframe (φ m)).symm z) :=
            unif_image_frame (Sframe (φ m)) (A (φ m))
          let gfun : Space (d + 1) → ℝ := fun x =>
            (s m * dot (v m) (Sframe (φ m) x)) ^ 2 * (|(Sframe (φ m)).det.val|⁻¹ * unif (A (φ m)) x)
          have hrew : ∀ z, (s m * dot (v m) z) ^ 2 * unif (B (φ m)) z = gfun ((Sframe (φ m)).symm z) := by
            intro z; simp only [gfun, hunif, LinearEquiv.apply_symm_apply]
          simp_rw [hrew]
          rw [integral_comp_symm (Sframe (φ m)) gfun]
          have hdet_ne : |(Sframe (φ m)).det.val| ≠ 0 := abs_ne_zero.mpr (Sframe (φ m)).det.ne_zero
          have hpt : ∀ x, gfun x =
              |(Sframe (φ m)).det.val|⁻¹ *
                ((sgn * x j / σ (φ m) j - γ m * x i / σ (φ m) i) ^ 2 * unif (A (φ m)) x) := by
            intro x
            dsimp only [gfun]
            have hdot_v : s m * dot (v m) (Sframe (φ m) x) =
                sgn * x j / σ (φ m) j - γ m * x i / σ (φ m) i := by
              have h2 : dot (w m) (Sframe (φ m) x) = sgn * x j / σ (φ m) j := by
                simp only [w, dot_smul_left, hu_coord]; ring
              have h1 := congrArg (fun a => dot a (Sframe (φ m) x)) (hw_decomp m)
              rw [h2, dot_add_left, dot_smul_left (γ m), dot_smul_left (s m), hu_coord,
                ← mul_div_assoc] at h1
              linarith
            rw [hdot_v]; ring
          simp_rw [hpt]
          rw [integral_const_mul, mul_inv_cancel_left₀ hdet_ne]
        rw [← hchange]
        have hpull : (fun z => (s m * dot (v m) z) ^ 2 * unif (B (φ m)) z) =
            fun z => (s m) ^ 2 * ((dot (v m) z) ^ 2 * unif (B (φ m)) z) := by ext z; ring
        rw [hpull, integral_const_mul, ← symmBody_quadForm_cov (hB (φ m)) (v m),
          hB_iso (φ m), Matrix.one_mulVec]
        change (s m) ^ 2 * dot (v m) (v m) = (s m) ^ 2
        rw [dot_self, hv_unit m, mul_one]
      linarith
    have hzc_div_s : ∀ l : Fin (d + 1), Tendsto (fun m => zc (φ m) l / s m) atTop (𝓝 0) := fun l => by
      have h3lim : Tendsto (fun m : ℕ => (3 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine squeeze_zero (fun m => div_nonneg (hzc_nn (φ m) l) (hs_pos m).le) (fun m => ?_) h3lim
      have hp_le_3s : volFrac (A (φ m)) ≤ 3 * s m := by
        have h1 := hs_ge_p m
        nlinarith [hp_pos (φ m), hs_pos m]
      have hlt := hzc_bound (φ m) l
      have hφ_ge : (m : ℝ) + 1 ≤ (φ m : ℝ) + 1 := by
        have := hφ_mono.id_le m; exact_mod_cast Nat.add_le_add_right this 1
      have h1 : 1 / ((φ m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hφ_ge
      have h1m : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
      calc zc (φ m) l / s m
          ≤ ((1 / ((φ m : ℝ) + 1)) * volFrac (A (φ m))) / s m :=
            div_le_div_of_nonneg_right hlt.le (hs_pos m).le
        _ ≤ ((1 / ((m : ℝ) + 1)) * (3 * s m)) / s m :=
            div_le_div_of_nonneg_right (mul_le_mul h1 hp_le_3s (hp_pos (φ m)).le h1m) (hs_pos m).le
        _ = 3 / ((m : ℝ) + 1) := by field_simp [(hs_pos m).ne']
    -- Build orthogonal rotations `Rmat m` sending `u (φ m) i ↦ e_0`, `v m ↦ e_1`, pass to subseq `Rmat → Rstar`
    have hR_ex : ∀ m, ∃ R : Mat (d + 1), R * Rᵀ = 1 ∧
        (∀ z : Space (d + 1), (R.mulVec z) 0 = dot (u (φ m) i) z) ∧
        (∀ z : Space (d + 1), (R.mulVec z) ⟨1, hk2⟩ = dot (v m) z) := fun m =>
      exists_ortho_sending_two_to_e0_e1 hk2 (u (φ m) i) (v m) (hu_unit (φ m) i) (hv_unit m) (hv_ortho m)
    let Rmat : ℕ → Mat (d + 1) := fun m => (hR_ex m).choose
    have hRmat_spec : ∀ m, Rmat m * (Rmat m)ᵀ = 1 ∧
        (∀ z : Space (d + 1), ((Rmat m).mulVec z) 0 = dot (u (φ m) i) z) ∧
        (∀ z : Space (d + 1), ((Rmat m).mulVec z) ⟨1, hk2⟩ = dot (v m) z) := fun m =>
      (hR_ex m).choose_spec
    -- Extract convergent subsequence of `Rmat` in `Fin (d + 1) → Space (d + 1)` (canonical metric topology!)
    let Oset : Set (Fin (d + 1) → Space (d + 1)) :=
      {M | ∀ a b : Fin (d + 1), (∑ l : Fin (d + 1), M a l * M b l) = if a = b then 1 else 0}
    have hO_comp : IsCompact Oset := by
      have hO_closed : IsClosed Oset := by
        have heq : Oset = ⋂ (a : Fin (d + 1)) (b : Fin (d + 1)),
            {M : Fin (d + 1) → Space (d + 1) |
              (∑ l : Fin (d + 1), M a l * M b l) = if a = b then 1 else 0} := by
          ext M; simp [Oset]
        rw [heq]
        refine isClosed_iInter fun a => isClosed_iInter fun b =>
          isClosed_eq ?_ continuous_const
        fun_prop
      refine Metric.isCompact_of_isClosed_isBounded hO_closed ?_
      refine (Metric.isBounded_closedBall (x := (0 : Fin (d + 1) → Space (d + 1))) (r := 1)).subset fun M hM => ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro a
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro b
      have hdiag := hM a a
      simp only [↓reduceIte] at hdiag
      have hsq : (M a b) ^ 2 ≤ 1 := by
        calc (M a b) ^ 2 = M a b * M a b := sq _
          _ ≤ ∑ l : Fin (d + 1), M a l * M a l :=
              Finset.single_le_sum (f := fun l => M a l * M a l)
                (fun l _ => mul_self_nonneg _) (Finset.mem_univ b)
          _ = 1 := hdiag
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hsq
    have hRmat_in_O : ∀ m, (fun a b => Rmat m a b) ∈ Oset := fun m a b => by
      have h := congrFun (congrFun (hRmat_spec m).1 a) b
      simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply] using h
    obtain ⟨Rstar_fn, hRstar_mem, ψ, hψ_mono, hR_lim_fn⟩ := hO_comp.tendsto_subseq hRmat_in_O
    let Rstar : Mat (d + 1) := Matrix.of Rstar_fn
    have hR_entry_lim : ∀ a b : Fin (d + 1), Tendsto (fun n => Rmat (ψ n) a b) atTop (𝓝 (Rstar a b)) :=
      fun a b => (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hR_lim_fn) a)) b
    have hRstar_ortho : Rstar * Rstarᵀ = 1 := by
      ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [Rstar, Matrix.transpose_apply] using hRstar_mem a b
    have hRstar_0 : ∀ z : Space (d + 1), (Rstar.mulVec z) 0 = dot (ustar i) z := fun z => by
      have h1 : Tendsto (fun n => ((Rmat (ψ n)).mulVec z) 0) atTop (𝓝 ((Rstar.mulVec z) 0)) := by
        change Tendsto (fun n => ∑ l : Fin (d + 1), Rmat (ψ n) 0 l * z l) atTop
          (𝓝 (∑ l : Fin (d + 1), Rstar 0 l * z l))
        exact tendsto_sum_finset Finset.univ fun l _ => (hR_entry_lim 0 l).mul tendsto_const_nhds
      have h2 : Tendsto (fun n => dot (u (φ (ψ n)) i) z) atTop (𝓝 (dot (ustar i) z)) := by
        unfold dot
        exact tendsto_sum_finset Finset.univ fun l _ =>
          ((continuous_apply l).continuousAt.tendsto.comp ((hu_lim i).comp hψ_mono.tendsto_atTop)).mul
            tendsto_const_nhds
      simp_rw [(hRmat_spec (ψ _)).2.1 z] at h1
      exact tendsto_nhds_unique h1 h2
    -- Apply `symmBody_ortho_interval_factor` to `Bstar' = orthoFrame Rstar '' Bstar`!
    let Fstar := orthoFrame Rstar hRstar_ortho
    let Bstar' := Fstar '' Bstar
    have hBstar' : SymmBody Bstar' := symmBody_image_frame hBstar Fstar
    have hBstar'_iso : cov (unif Bstar') = 1 := by
      rw [cov_orthoFrame_image hBstar Rstar hRstar_ortho, hBstar_iso, Matrix.mul_one, hRstar_ortho]
    have hBstar'_b0 : ∀ z ∈ Bstar', |z 0| ≤ Real.sqrt 3 := by
      rintro _ ⟨z, hz, rfl⟩
      change |(Rstar.mulVec z) 0| ≤ Real.sqrt 3
      rw [hRstar_0 z]; exact hBstar_u_bound i z hz
    obtain ⟨hB0, hB0_iso, hvolBstar', hBstar'_eq⟩ :=
      symmBody_ortho_interval_factor hd hBstar' hBstar'_iso hBstar'_b0
    let B0 : Set (Space d) := slice0 Bstar' 0
    have hvolBstar_eq : vol Bstar = 2 * Real.sqrt 3 * vol B0 := by
      have h1 : vol Bstar' = vol Bstar := by rw [vol_image_frame, orthoFrame_abs_det, one_mul]
      linarith
    -- Rotated bodies `Bm' n = orthoFrame (Rmat (ψ n)) '' B (φ (ψ n))` satisfy `Bm' n ⊆ dilate (1 + ε) Bstar'`
    let Fm : ℕ → Frame (d + 1) := fun n => orthoFrame (Rmat (ψ n)) (hRmat_spec (ψ n)).1
    let Bm' : ℕ → Set (Space (d + 1)) := fun n => Fm n '' B (φ (ψ n))
    have hBm' : ∀ n, SymmBody (Bm' n) := fun n => symmBody_image_frame (hB (φ (ψ n))) (Fm n)
    have hBm'_iso : ∀ n, cov (unif (Bm' n)) = 1 := fun n => by
      rw [cov_orthoFrame_image (hB (φ (ψ n))) (Rmat (ψ n)) (hRmat_spec (ψ n)).1,
        hB_iso (φ (ψ n)), Matrix.mul_one, (hRmat_spec (ψ n)).1]
    have hBm'_sub_dil : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Bm' n ⊆ dilate (1 + ε) Bstar' := by
      intro ε hε
      obtain ⟨N1, hN1⟩ := hunif (ε / 2) (half_pos hε)
      set Cmat := ((d + 1 : ℝ) + 1) ^ 2 * Rmax
      have hCmat : 0 < Cmat := by positivity
      have h_each : ∀ p : Fin (d + 1) × Fin (d + 1),
          ∃ N, ∀ n ≥ N, |Rmat (ψ n) p.2 p.1 - Rstar p.2 p.1| < ε / (2 * Cmat) := fun p => by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hR_entry_lim p.2 p.1) (ε / (2 * Cmat)) (by positivity)
        exact ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
      let N2 : ℕ := Finset.univ.sup fun p : Fin (d + 1) × Fin (d + 1) => (h_each p).choose
      have hN2 : ∀ n ≥ N2, ∀ a b : Fin (d + 1), |Rmat (ψ n) b a - Rstar b a| < ε / (2 * Cmat) := by
        intro n hn a b
        have hnb := (Finset.le_sup (f := fun p : Fin (d + 1) × Fin (d + 1) => (h_each p).choose)
          (Finset.mem_univ (a, b))).trans hn
        exact (h_each (a, b)).choose_spec n hnb
      refine ⟨max N1 N2, fun n hn => ?_⟩
      -- Show `suppFn (Bm' n) v ≤ (1 + ε) * suppFn Bstar' v` for all unit `v`
      have hsupp_le : ∀ v : Space (d + 1), sqNorm v = 1 →
          suppFn (Bm' n) v ≤ (1 + ε) * suppFn Bstar' v := by
        intro v hv
        let v1 := (Rmat (ψ n))ᵀ.mulVec v
        let v2 := Rstarᵀ.mulVec v
        have hv1_u : sqNorm v1 = 1 := by
          have hQt : (Rmat (ψ n))ᵀ * ((Rmat (ψ n))ᵀ)ᵀ = 1 := by
            rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp (hRmat_spec (ψ n)).1
          have h := orthoFrame_sqNorm (Rmat (ψ n))ᵀ hQt v
          simpa [v1, orthoFrame, frameOfMat, hv] using h
        have hv2_u : sqNorm v2 = 1 := by
          have hQt : Rstarᵀ * (Rstarᵀ)ᵀ = 1 := by
            rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hRstar_ortho
          have h := orthoFrame_sqNorm Rstarᵀ hQt v
          simpa [v2, orthoFrame, frameOfMat, hv] using h
        have hBm_v : suppFn (Bm' n) v = suppFn (B (φ (ψ n))) v1 := by
          unfold suppFn; congr 1; ext t; simp only [mem_image, Bm']
          constructor
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            refine ⟨z, hz, ?_⟩
            change dotProduct ((Rmat (ψ n))ᵀ.mulVec v) z = dotProduct v ((Rmat (ψ n)).mulVec z)
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          · rintro ⟨z, hz, rfl⟩
            refine ⟨Fm n z, ⟨z, hz, rfl⟩, ?_⟩
            change dotProduct v ((Rmat (ψ n)).mulVec z) = dotProduct ((Rmat (ψ n))ᵀ.mulVec v) z
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        have hBs_v : suppFn Bstar' v = suppFn Bstar v2 := by
          unfold suppFn; congr 1; ext t; simp only [mem_image, Bstar']
          constructor
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            refine ⟨z, hz, ?_⟩
            change dotProduct (Rstarᵀ.mulVec v) z = dotProduct v (Rstar.mulVec z)
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          · rintro ⟨z, hz, rfl⟩
            refine ⟨Fstar z, ⟨z, hz, rfl⟩, ?_⟩
            change dotProduct v (Rstar.mulVec z) = dotProduct (Rstarᵀ.mulVec v) z
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        rw [hBm_v, hBs_v, hsupp_star v2 hv2_u]
        have hlip := (isotropic_inner_outer_balls hk1 (hB (φ (ψ n))) (hB_iso (φ (ψ n)))).2.2.2.2 v1 v2
        have hδ_pos : 0 < ε / (2 * Cmat) := by positivity
        have heuc_diff : eucNorm (v1 - v2) ≤ ((d + 1 : ℝ) + 1) ^ 2 * (ε / (2 * Cmat)) := by
          have hcoord : ∀ a : Fin (d + 1), |(v1 - v2) a| ≤ (d + 1 : ℝ) * (ε / (2 * Cmat)) := by
            intro a
            have hrew : (v1 - v2) a = ∑ b : Fin (d + 1), (Rmat (ψ n) b a - Rstar b a) * v b := by
              simp [v1, v2, Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, sub_mul]
            rw [hrew]
            calc |∑ b : Fin (d + 1), (Rmat (ψ n) b a - Rstar b a) * v b|
                ≤ ∑ b : Fin (d + 1), |(Rmat (ψ n) b a - Rstar b a) * v b| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _b : Fin (d + 1), (ε / (2 * Cmat)) := by
                  refine Finset.sum_le_sum fun b _ => ?_
                  rw [abs_mul]
                  have hm1 : |Rmat (ψ n) b a - Rstar b a| ≤ ε / (2 * Cmat) :=
                    (hN2 n ((le_max_right _ _).trans hn) a b).le
                  have hv1 : |v b| ≤ 1 := (abs_coord_le_eucNorm v b).trans (by rw [eucNorm, hv, Real.sqrt_one])
                  exact (mul_le_mul hm1 hv1 (abs_nonneg _) hδ_pos.le).trans (by rw [mul_one])
              _ = (d + 1 : ℝ) * (ε / (2 * Cmat)) := by simp
          have hnorm_le : ‖v1 - v2‖ ≤ (d + 1 : ℝ) * (ε / (2 * Cmat)) := by
            rw [pi_norm_le_iff_of_nonneg (by positivity)]
            intro a; simpa [Real.norm_eq_abs] using hcoord a
          have hk_nn : (0 : ℝ) ≤ (d + 1 : ℝ) := by positivity
          calc eucNorm (v1 - v2) = Real.sqrt (sqNorm (v1 - v2)) := rfl
            _ ≤ Real.sqrt ((d + 1 : ℝ) * ‖v1 - v2‖ ^ 2) :=
                Real.sqrt_le_sqrt (by simpa using sqNorm_le_card_mul_norm_sq (v1 - v2))
            _ = Real.sqrt (d + 1 : ℝ) * ‖v1 - v2‖ := by
                rw [Real.sqrt_mul hk_nn, Real.sqrt_sq (norm_nonneg _)]
            _ ≤ ((d + 1 : ℝ) + 1) * ((d + 1 : ℝ) * (ε / (2 * Cmat))) := by
                refine mul_le_mul ?_ hnorm_le (norm_nonneg _) (by positivity)
                rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (d + 1 : ℝ) + 1)]
                exact Real.sqrt_le_sqrt (by nlinarith)
            _ ≤ ((d + 1 : ℝ) + 1) ^ 2 * (ε / (2 * Cmat)) := by nlinarith
        have hterm1 : |suppFn (B (φ (ψ n))) v1 - suppFn (B (φ (ψ n))) v2| ≤ ε / 2 := by
          calc |suppFn (B (φ (ψ n))) v1 - suppFn (B (φ (ψ n))) v2|
              ≤ Rmax * eucNorm (v1 - v2) := hlip
            _ ≤ Rmax * (((d + 1 : ℝ) + 1) ^ 2 * (ε / (2 * Cmat))) :=
                mul_le_mul_of_nonneg_left heuc_diff (by positivity)
            _ = Cmat * (ε / (2 * Cmat)) := by dsimp only [Cmat]; ring
            _ = ε / 2 := by field_simp [hCmat.ne']
        have hterm2 : |suppFn (B (φ (ψ n))) v2 - hstar v2| ≤ ε / 2 :=
          hN1 (ψ n) (((le_max_left _ _).trans hn).trans (hψ_mono.id_le n)) v2 hv2_u
        have hge1 : 1 ≤ hstar v2 := (hhstar_mem v2 hv2_u).1
        have hdiff_le : suppFn (B (φ (ψ n))) v1 - hstar v2 ≤ ε := by
          linarith [(abs_le.mp hterm1).2, (abs_le.mp hterm2).2]
        nlinarith
      intro z hz
      refine ⟨(1 + ε)⁻¹ • z, ?_, by dsimp only; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]⟩
      by_contra hnot
      obtain ⟨v, hv, c, hvB, hvz⟩ :=
        exists_unit_dot_sep hBstar'.convex hBstar'.compact.isClosed ⟨0, symmBody_zero_mem hBstar'⟩ hnot
      obtain ⟨w', hw'B, hw'eq⟩ := (convexBody_suppFn_mem hBstar'.toConvexBody v).1
      have h1 : suppFn Bstar' v < c := hw'eq ▸ hvB w' hw'B
      have h2 : dot v ((1 + ε)⁻¹ • z) ≤ (1 + ε)⁻¹ * suppFn (Bm' n) v := by
        rw [dot_smul_right]
        exact mul_le_mul_of_nonneg_left ((convexBody_suppFn_mem (hBm' n).toConvexBody v).2 z hz)
          (inv_pos.mpr (by linarith)).le
      have h3 : (1 + ε)⁻¹ * suppFn (Bm' n) v ≤ suppFn Bstar' v := by
        calc (1 + ε)⁻¹ * suppFn (Bm' n) v ≤ (1 + ε)⁻¹ * ((1 + ε) * suppFn Bstar' v) :=
              mul_le_mul_of_nonneg_left (hsupp_le v hv) (inv_pos.mpr (by linarith)).le
          _ = suppFn Bstar' v := by field_simp [(by linarith : (1 : ℝ) + ε ≠ 0)]
      linarith
    -- Now pick `t_n = 1 - s (ψ n) / 8`, `τ_n = t_n / σ (φ (ψ n)) i` and compare slice volumes!
    let tn : ℕ → ℝ := fun n => 1 - s (ψ n) / 8
    let τn : ℕ → ℝ := fun n => tn n / σ (φ (ψ n)) i
    let Mn : ℕ → ℝ := fun n =>
      ((σ (φ (ψ n)) j)⁻¹ - γ (ψ n) * tn n / σ (φ (ψ n)) i) / s (ψ n)
    -- Step B1: `Mn → √3 / 8`
    have hMn_lim : Tendsto Mn atTop (𝓝 (Real.sqrt 3 / 8)) := by
      have hsr3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hinv_diff : ∀ l : Fin (d + 1),
          Tendsto (fun n => ((σ (φ (ψ n)) l)⁻¹ - Real.sqrt 3) / s (ψ n)) atTop (𝓝 0) := fun l => by
        have hrew : ∀ n, ((σ (φ (ψ n)) l)⁻¹ - Real.sqrt 3) / s (ψ n) =
            (zc (φ (ψ n)) l / s (ψ n)) / (σ (φ (ψ n)) l * (1 + Real.sqrt 3 * σ (φ (ψ n)) l)) := by
          intro n
          have hσp := hσ_pos (φ (ψ n)) l
          have hden : 1 + Real.sqrt 3 * σ (φ (ψ n)) l ≠ 0 := by positivity
          have hsq := hσ_sq (φ (ψ n)) l
          have hzc_eq : zc (φ (ψ n)) l = 1 - 3 * (σ (φ (ψ n)) l) ^ 2 := by rw [hsq]
          rw [hzc_eq]
          field_simp [hσp.ne', hden, (hs_pos (ψ n)).ne']
          have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
          nlinarith [h3]
        simp_rw [hrew]
        have hnum : Tendsto (fun n => zc (φ (ψ n)) l / s (ψ n)) atTop (𝓝 0) :=
          (hzc_div_s l).comp hψ_mono.tendsto_atTop
        have hden : Tendsto (fun n => σ (φ (ψ n)) l * (1 + Real.sqrt 3 * σ (φ (ψ n)) l)) atTop
            (𝓝 ((1 / Real.sqrt 3) * (1 + Real.sqrt 3 * (1 / Real.sqrt 3)))) := by
          have hσl : Tendsto (fun n => σ (φ (ψ n)) l) atTop (𝓝 (1 / Real.sqrt 3)) :=
            (hσ_tend l).comp (hφ_mono.comp hψ_mono).tendsto_atTop
          exact hσl.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hσl))
        have hden_ne : (1 / Real.sqrt 3) * (1 + Real.sqrt 3 * (1 / Real.sqrt 3)) ≠ 0 := by positivity
        have hdiv := hnum.div hden hden_ne
        simpa [Pi.div_def] using hdiv
      have hrew_M : ∀ n, Mn n =
          (((σ (φ (ψ n)) j)⁻¹ - Real.sqrt 3) / s (ψ n)) -
          (((σ (φ (ψ n)) i)⁻¹ - Real.sqrt 3) / s (ψ n)) +
          ((s (ψ n) / (1 + γ (ψ n))) * (σ (φ (ψ n)) i)⁻¹) +
          (γ (ψ n) / (8 * σ (φ (ψ n)) i)) := by
        intro n
        have hsp := hs_pos (ψ n)
        have hσi := hσ_pos (φ (ψ n)) i
        have hσj := hσ_pos (φ (ψ n)) j
        have h1γ : 1 + γ (ψ n) ≠ 0 := by
          have hlt := (abs_lt.mp (hγ_lt1 (ψ n))).1; linarith
        have hs2 : (s (ψ n)) ^ 2 = 1 - (γ (ψ n)) ^ 2 :=
          Real.sq_sqrt (by have := hγ_lt1 (ψ n); rw [← sq_abs]; nlinarith [abs_nonneg (γ (ψ n))])
        dsimp only [Mn, tn]
        field_simp [hsp.ne', hσi.ne', hσj.ne', h1γ]
        nlinarith [hs2]
      have hMn_eq : Mn = fun n =>
          (((σ (φ (ψ n)) j)⁻¹ - Real.sqrt 3) / s (ψ n)) -
          (((σ (φ (ψ n)) i)⁻¹ - Real.sqrt 3) / s (ψ n)) +
          ((s (ψ n) / (1 + γ (ψ n))) * (σ (φ (ψ n)) i)⁻¹) +
          (γ (ψ n) / (8 * σ (φ (ψ n)) i)) := funext hrew_M
      rw [hMn_eq]
      have hγ_sub : Tendsto (fun n => γ (ψ n)) atTop (𝓝 1) := hγ_lim.comp hψ_mono.tendsto_atTop
      have hs_sub : Tendsto (fun n => s (ψ n)) atTop (𝓝 0) := hs_lim.comp hψ_mono.tendsto_atTop
      have hσi_inv : Tendsto (fun n => (σ (φ (ψ n)) i)⁻¹) atTop (𝓝 (Real.sqrt 3)) := by
        simpa using ((hσ_tend i).comp (hφ_mono.comp hψ_mono).tendsto_atTop).inv₀ (by positivity)
      have ht3 : Tendsto (fun n => (s (ψ n) / (1 + γ (ψ n))) * (σ (φ (ψ n)) i)⁻¹) atTop (𝓝 0) := by
        have h1 := hs_sub.div (tendsto_const_nhds.add hγ_sub) (by norm_num : (1 : ℝ) + 1 ≠ 0)
        simpa using h1.mul hσi_inv
      have ht4 : Tendsto (fun n => γ (ψ n) / (8 * σ (φ (ψ n)) i)) atTop (𝓝 (Real.sqrt 3 / 8)) := by
        have h1 : Tendsto (fun n => γ (ψ n) * (σ (φ (ψ n)) i)⁻¹ / 8) atTop (𝓝 (1 * Real.sqrt 3 / 8)) :=
          (hγ_sub.mul hσi_inv).div_const 8
        have hrew4 : (fun n => γ (ψ n) / (8 * σ (φ (ψ n)) i)) =
            fun n => γ (ψ n) * (σ (φ (ψ n)) i)⁻¹ / 8 := by ext n; ring
        have hval4 : (1 : ℝ) * Real.sqrt 3 / 8 = Real.sqrt 3 / 8 := by ring
        rw [hrew4, ← hval4]; exact h1
      have htot := (((hinv_diff j).sub (hinv_diff i)).add ht3).add ht4
      have hval_t : (0 : ℝ) - 0 + 0 + Real.sqrt 3 / 8 = Real.sqrt 3 / 8 := by ring
      rwa [hval_t] at htot
    -- Step B2: Every `y ∈ slice0 (Bm' n) (τn n)` satisfies `y ⟨0, hd⟩ ≤ Mn n`
    have hslice_y0_le : ∀ n, ∀ y ∈ slice0 (Bm' n) (τn n), y ⟨0, hd⟩ ≤ Mn n := by
      intro n y hy
      let z : Space (d + 1) := (split0 d).symm (τn n, y)
      have hz_mem : z ∈ Bm' n := hy
      obtain ⟨b, hbB, hFb⟩ := hz_mem
      obtain ⟨x, hxA, rfl⟩ := hbB
      have hz0 : z 0 = dot (u (φ (ψ n)) i) (Sframe (φ (ψ n)) x) := by
        rw [← hFb]; exact (hRmat_spec (ψ n)).2.1 _
      have hz1 : z ⟨1, hk2⟩ = dot (v (ψ n)) (Sframe (φ (ψ n)) x) := by
        rw [← hFb]; exact (hRmat_spec (ψ n)).2.2 _
      have hz0_eq : z 0 = τn n := split0_symm_zero (τn n) y
      have hz1_eq : z ⟨1, hk2⟩ = y ⟨0, hd⟩ := by
        change ((split0 d).symm (τn n, y)) (Fin.succ ⟨0, hd⟩) = y ⟨0, hd⟩
        exact split0_symm_succ (τn n) y ⟨0, hd⟩
      have hdot_w : dot (w (ψ n)) (Sframe (φ (ψ n)) x) =
          γ (ψ n) * τn n + s (ψ n) * y ⟨0, hd⟩ := by
        have h1 := congrArg (fun a => dot a (Sframe (φ (ψ n)) x)) (hw_decomp (ψ n))
        rw [dot_add_left, dot_smul_left (γ (ψ n)), dot_smul_left (s (ψ n)),
          ← hz0, ← hz1, hz0_eq, hz1_eq] at h1
        exact h1
      have hdot_w_le : dot (w (ψ n)) (Sframe (φ (ψ n)) x) ≤ (σ (φ (ψ n)) j)⁻¹ := by
        have h1 : dot (w (ψ n)) (Sframe (φ (ψ n)) x) = sgn * x j / σ (φ (ψ n)) j := by
          simp only [w, dot_smul_left, hu_coord]; ring
        rw [h1]
        have hq := hA_sub (φ (ψ n)) hxA; rw [Witnesses.cube_eq_pi, mem_univ_pi] at hq
        have habs : |sgn * x j| ≤ 1 := by
          rw [abs_mul, hsgn_abs, one_mul]; exact abs_le.mpr (hq j)
        calc sgn * x j / σ (φ (ψ n)) j ≤ 1 / σ (φ (ψ n)) j :=
              div_le_div_of_nonneg_right ((le_abs_self _).trans habs) (hσ_pos (φ (ψ n)) j).le
          _ = (σ (φ (ψ n)) j)⁻¹ := one_div _
      have hprod : s (ψ n) * y ⟨0, hd⟩ ≤ (σ (φ (ψ n)) j)⁻¹ - γ (ψ n) * τn n := by linarith
      have hMn_def : Mn n = ((σ (φ (ψ n)) j)⁻¹ - γ (ψ n) * τn n) / s (ψ n) := by
        dsimp only [Mn, τn]; ring
      rw [hMn_def, le_div_iff₀ (hs_pos (ψ n))]
      linarith
    -- Step B3: Lower bound on `sliceVol (Bm' n) (τn n)` with limit `vol B0`
    have hlow_lb : ∃ N0 : ℕ, ∀ n ≥ N0,
        (vol (B (φ (ψ n))) * σ (φ (ψ n)) i / 2) * (1 - 8 * zc (φ (ψ n)) i / s (ψ n)) ≤
          sliceVol (Bm' n) (τn n) := by
      obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp (hs_lim.comp hψ_mono.tendsto_atTop) 4 (by norm_num)
      refine ⟨N0, fun n hn => ?_⟩
      have hs_lt4 : s (ψ n) < 4 := by
        have h := hN0 n hn
        simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_pos (hs_pos (ψ n))] at h
        exact h
      have htn_mem : tn n ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp only [tn]; linarith, by dsimp only [tn]; linarith [hs_pos (ψ n)]⟩
      have hσp := hσ_pos (φ (ψ n)) i
      have hτ_pos : 0 < τn n := div_pos htn_mem.1 hσp
      set τmax : ℝ := (σ (φ (ψ n)) i)⁻¹
      have hτ_lt : τn n < τmax := by
        dsimp only [τn, τmax, tn]; rw [div_lt_iff₀ hσp, inv_mul_cancel₀ hσp.ne']; linarith [hs_pos (ψ n)]
      -- Monotonicity of `sliceVol (Bm' n)` on `[τn n, τmax]`
      have hmono_int : (∫ τ in τn n..τmax, sliceVol (Bm' n) τ) ≤
          (τmax - τn n) * sliceVol (Bm' n) (τn n) := by
        have hanti := symmBody_sliceVol_antitoneOn hd (hBm' n)
        have hle_pt : ∀ τ ∈ Icc (τn n) τmax, sliceVol (Bm' n) τ ≤ sliceVol (Bm' n) (τn n) :=
          fun τ hτ => hanti hτ_pos.le (hτ_pos.le.trans hτ.1) hτ.1
        have hvol_eq := vol_inter_coord0_Icc (hBm' n).compact hτ_lt.le
        have hint_sl : IntegrableOn (sliceVol (Bm' n)) (Icc (τn n) τmax) volume := by
          obtain ⟨hmin_n, hRn_pos⟩ := symmBody_projMin_eq_neg_projMax (hBm' n)
          set Rn := projMax (Bm' n)
          have hbdd : ∀ τ ∈ Icc (τn n) τmax, sliceVol (Bm' n) τ ≤ sliceVol (Bm' n) 0 := fun τ hτ =>
            hanti (le_refl 0) (hτ_pos.le.trans hτ.1) (hτ_pos.le.trans hτ.1)
          have hae : AEStronglyMeasurable (sliceVol (Bm' n)) (volume.restrict (Icc (τn n) τmax)) := by
            have hcont := sliceVol_continuousOn hd (hBm' n).toConvexBody
            rw [hmin_n] at hcont
            by_cases hRle : Rn ≤ τn n
            · refine (aestronglyMeasurable_const (b := (0 : ℝ))).congr ?_
              have hres : volume.restrict (Ioo (τn n) τmax) = volume.restrict (Icc (τn n) τmax) :=
                Measure.restrict_congr_set Ioo_ae_eq_Icc
              rw [← hres]
              exact (ae_restrict_iff' isOpen_Ioo.measurableSet).mpr (Eventually.of_forall fun τ hτ => by
                have hemp : slice0 (Bm' n) τ = ∅ := slice0_eq_empty_of_notMem_Icc (hBm' n).toConvexBody
                  (fun h => not_le.mpr (hRle.trans_lt hτ.1) h.2)
                simp [sliceVol, hemp, vol])
            · push Not at hRle
              by_cases hRge : τmax ≤ Rn
              · have hres : volume.restrict (Ioo (τn n) τmax) = volume.restrict (Icc (τn n) τmax) :=
                  Measure.restrict_congr_set Ioo_ae_eq_Icc
                rw [← hres]
                exact (hcont.mono (Ioo_subset_Ioo (by linarith) hRge)).aestronglyMeasurable
                  isOpen_Ioo.measurableSet
              · push Not at hRge
                have hunion : Icc (τn n) τmax = Icc (τn n) Rn ∪ Ioc Rn τmax :=
                  (Icc_union_Ioc_eq_Icc hRle.le hRge.le).symm
                rw [hunion, Measure.restrict_union
                  (disjoint_iff.mpr (by ext x; simp; intro _ h2 h3; linarith)) measurableSet_Ioc]
                refine aestronglyMeasurable_add_measure_iff.mpr ⟨?_, ?_⟩
                · have hres : volume.restrict (Ioo (τn n) Rn) = volume.restrict (Icc (τn n) Rn) :=
                    Measure.restrict_congr_set Ioo_ae_eq_Icc
                  rw [← hres]
                  exact (hcont.mono (Ioo_subset_Ioo (by linarith) (le_refl Rn))).aestronglyMeasurable
                    isOpen_Ioo.measurableSet
                · exact (aestronglyMeasurable_const (b := (0 : ℝ))).congr
                    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ => by
                      have hemp : slice0 (Bm' n) τ = ∅ := slice0_eq_empty_of_notMem_Icc (hBm' n).toConvexBody
                        (fun h => not_le.mpr hτ.1 h.2)
                      simp [sliceVol, hemp, vol]))
          have : IsFiniteMeasure (volume.restrict (Icc (τn n) τmax)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
          exact (integrable_const (sliceVol (Bm' n) 0)).mono' hae
            ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ hτ => by
              rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ sliceVol (Bm' n) τ from ENNReal.toReal_nonneg)]
              exact hbdd τ hτ))
        have hm := intervalIntegral.integral_mono_on hτ_lt.le
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ_lt.le).mpr hint_sl)
          (continuous_const.intervalIntegrable _ _) hle_pt
        simpa [intervalIntegral.integral_const, smul_eq_mul] using hm
      -- Relate `∫_{τn}^{τmax} sliceVol (Bm' n)` to `vol (A (φ (ψ n)) ∩ {x i ∈ [tn, 1]})`
      have hvol_slab : (∫ τ in τn n..τmax, sliceVol (Bm' n) τ) =
          (vol (B (φ (ψ n))) / vol (A (φ (ψ n)))) *
            vol (A (φ (ψ n)) ∩ {x : Space (d + 1) | x i ∈ Icc (tn n) 1}) := by
        rw [← vol_inter_coord0_Icc (hBm' n).compact hτ_lt.le]
        let G : Frame (d + 1) := (Sframe (φ (ψ n))).trans (Fm n)
        have hset : Bm' n ∩ {z : Space (d + 1) | z 0 ∈ Icc (τn n) τmax} =
            G '' (A (φ (ψ n)) ∩ {x : Space (d + 1) | x i ∈ Icc (tn n) 1}) := by
          ext z
          simp only [mem_inter_iff, mem_image, Bm', G, LinearEquiv.trans_apply]
          constructor
          · rintro ⟨⟨_, ⟨x, hxA, rfl⟩, rfl⟩, hz0⟩
            refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
            change ((Rmat (ψ n)).mulVec (Sframe (φ (ψ n)) x)) 0 ∈ Icc (τn n) τmax at hz0
            rw [(hRmat_spec (ψ n)).2.1, hu_coord] at hz0
            have h1 : tn n ≤ x i := by
              have := hz0.1; dsimp only [τn] at this; exact (div_le_div_iff_of_pos_right hσp).mp this
            have h2 : x i ≤ 1 := by
              have := hz0.2; dsimp only [τmax] at this
              rw [div_le_iff₀ hσp, inv_mul_cancel₀ hσp.ne'] at this; exact this
            exact ⟨h1, h2⟩
          · rintro ⟨x, ⟨hxA, hxi⟩, rfl⟩
            refine ⟨⟨Sframe (φ (ψ n)) x, ⟨x, hxA, rfl⟩, rfl⟩, ?_⟩
            change ((Rmat (ψ n)).mulVec (Sframe (φ (ψ n)) x)) 0 ∈ Icc (τn n) τmax
            rw [(hRmat_spec (ψ n)).2.1, hu_coord]
            exact ⟨div_le_div_of_nonneg_right hxi.1 hσp.le,
              by dsimp only [τmax]; rw [div_le_iff₀ hσp, inv_mul_cancel₀ hσp.ne']; exact hxi.2⟩
        have hvolG : |G.det.val| = vol (B (φ (ψ n))) / vol (A (φ (ψ n))) := by
          have hB_eq : vol (Bm' n) = |G.det.val| * vol (A (φ (ψ n))) := by
            have hG : G '' A (φ (ψ n)) = Bm' n := by
              ext z; simp [G, Bm', B, Set.mem_image]
            rw [← hG, vol_image_frame]
          have hBm_B : vol (Bm' n) = vol (B (φ (ψ n))) := by
            rw [vol_image_frame, orthoFrame_abs_det, one_mul]
          rw [hBm_B] at hB_eq
          field_simp [(hA (φ (ψ n))).vol_pos.ne']; linarith
        rw [hset, vol_image_frame, hvolG]
      -- Apply `coord_marginal_tail_bound`!
      have htail := (coord_marginal_tail_bound hd (hA (φ (ψ n))) (hA_sub (φ (ψ n))) i).2 (tn n) htn_mem
      have hlen : τmax - τn n = s (ψ n) / (8 * σ (φ (ψ n)) i) := by
        dsimp only [τmax, τn, tn]; field_simp [hσp.ne']; ring
      have hlen_pos : 0 < τmax - τn n := sub_pos.mpr hτ_lt
      have h1_tn : 1 - tn n = s (ψ n) / 8 := by dsimp only [tn]; ring
      have hlb1 : (vol (B (φ (ψ n))) / 2) * (1 - tn n - zc (φ (ψ n)) i) ≤
          (τmax - τn n) * sliceVol (Bm' n) (τn n) := by
        have hmul := mul_le_mul_of_nonneg_left htail (div_nonneg (hB (φ (ψ n))).vol_pos.le zero_le_two)
        have heq_rhs : vol (B (φ (ψ n))) / 2 *
            (2 * vol (A (φ (ψ n)) ∩ {x : Space (d + 1) | x i ∈ Icc (tn n) 1}) / vol (A (φ (ψ n)))) =
            vol (B (φ (ψ n))) / vol (A (φ (ψ n))) *
              vol (A (φ (ψ n)) ∩ {x : Space (d + 1) | x i ∈ Icc (tn n) 1}) := by ring
        rw [heq_rhs, ← hvol_slab] at hmul
        exact hmul.trans hmono_int
      have hdiv := div_le_div_of_nonneg_right hlb1 hlen_pos.le
      rw [mul_div_cancel_left₀ _ hlen_pos.ne', hlen, h1_tn] at hdiv
      have hlhs_eq : vol (B (φ (ψ n))) / 2 * (s (ψ n) / 8 - zc (φ (ψ n)) i) /
            (s (ψ n) / (8 * σ (φ (ψ n)) i)) =
          (vol (B (φ (ψ n))) * σ (φ (ψ n)) i / 2) * (1 - 8 * zc (φ (ψ n)) i / s (ψ n)) := by
        field_simp [(hs_pos (ψ n)).ne', hσp.ne']
      rwa [hlhs_eq] at hdiv
    -- Step B4: Upper bound using `B0 ∩ {y 0 > √3 / 8}` having positive volume → CONTRADICTION!
    have hB0_pos_cap : 0 < vol (B0 ∩ {y : Space d | Real.sqrt 3 / 8 < y ⟨0, hd⟩}) := by
      let y0 : Space d := (3 / 4 : ℝ) • Pi.single ⟨0, hd⟩ (1 : ℝ)
      have hy0_ball : Metric.ball y0 (1 / (4 * ((d : ℝ) + 1))) ⊆
          B0 ∩ {y : Space d | Real.sqrt 3 / 8 < y ⟨0, hd⟩} := by
        intro y hy
        rw [Metric.mem_ball, dist_eq_norm] at hy
        have hsr3_lt2 : Real.sqrt 3 < 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
        have heuc_diff : eucNorm (y - y0) ≤ 1 / 4 := by
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
          calc eucNorm (y - y0) = Real.sqrt (sqNorm (y - y0)) := rfl
            _ ≤ Real.sqrt ((d : ℝ) * ‖y - y0‖ ^ 2) := Real.sqrt_le_sqrt (sqNorm_le_card_mul_norm_sq _)
            _ = Real.sqrt (d : ℝ) * ‖y - y0‖ := by rw [Real.sqrt_mul hd_nn, Real.sqrt_sq (norm_nonneg _)]
            _ ≤ ((d : ℝ) + 1) * (1 / (4 * ((d : ℝ) + 1))) := by
                refine mul_le_mul ?_ hy.le (norm_nonneg _) hd1.le
                rw [← Real.sqrt_sq hd1.le]; exact Real.sqrt_le_sqrt (by nlinarith)
            _ = 1 / 4 := by field_simp [hd1.ne']
        have heuc_y0 : eucNorm y0 = 3 / 4 := by
          rw [eucNorm, sqNorm_smul]
          have h1 : sqNorm (Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) = 1 := by simp [sqNorm, Pi.single_apply]
          rw [h1, mul_one, Real.sqrt_sq (by norm_num)]
        have heuc_y : eucNorm y ≤ 1 := by
          have h := eucNorm_add_le (y - y0) y0
          rw [sub_add_cancel] at h; linarith
        refine ⟨(isotropic_inner_outer_balls hd hB0 hB0_iso).2.2.1 y (by rw [← sq_eucNorm y]; nlinarith [eucNorm_nonneg y]), ?_⟩
        change Real.sqrt 3 / 8 < y ⟨0, hd⟩
        have hcoord : |y ⟨0, hd⟩ - y0 ⟨0, hd⟩| ≤ 1 / 4 := (abs_coord_le_eucNorm (y - y0) ⟨0, hd⟩).trans heuc_diff
        have hy0_0 : y0 ⟨0, hd⟩ = 3 / 4 := by simp [y0]
        linarith [(abs_le.mp hcoord).1]
      have hpos_m : 0 < volume (B0 ∩ {y : Space d | Real.sqrt 3 / 8 < y ⟨0, hd⟩}) :=
        (Metric.measure_ball_pos volume y0 (by positivity)).trans_le (measure_mono hy0_ball)
      have hfin : volume (B0 ∩ {y : Space d | Real.sqrt 3 / 8 < y ⟨0, hd⟩}) ≠ ∞ :=
        ((measure_mono inter_subset_left).trans_lt hB0.compact.measure_lt_top).ne
      exact ENNReal.toReal_pos hpos_m.ne' hfin
    set η := vol (B0 ∩ {y : Space d | Real.sqrt 3 / 8 < y ⟨0, hd⟩}) with hη_def
    have hη_pos : 0 < η := hB0_pos_cap
    -- Pick `ε > 0` small so `((1 + ε)^d - 1) * vol B0 < η / 4`
    have hcont_pow : ContinuousAt (fun ε : ℝ => (1 + ε) ^ d) 0 := by fun_prop
    obtain ⟨δe, hδe, hδe_b⟩ := Metric.continuousAt_iff.mp hcont_pow (η / (4 * vol B0))
      (div_pos hη_pos (mul_pos (by norm_num) hB0.vol_pos))
    set ε := min (1 / 4) (δe / 2)
    have hε0 : 0 < ε := lt_min (by norm_num) (half_pos hδe)
    have hε_vol : ((1 + ε) ^ d - 1) * vol B0 < η / 4 := by
      have hd1 : |(1 + ε) ^ d - 1| < η / (4 * vol B0) := by
        simpa [Real.dist_eq] using hδe_b (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; exact (min_le_right _ _).trans_lt (half_lt_self hδe))
      calc ((1 + ε) ^ d - 1) * vol B0 ≤ |(1 + ε) ^ d - 1| * vol B0 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hB0.vol_pos.le
        _ < (η / (4 * vol B0)) * vol B0 := mul_lt_mul_of_pos_right hd1 hB0.vol_pos
        _ = (η / 4) * (vol B0 / vol B0) := by ring
        _ = η / 4 := by rw [div_self hB0.vol_pos.ne', mul_one]
    -- Pick `δ > 0` small so `vol (B0 ∩ {y 0 ∈ (√3 / 8, √3 / 8 + δ]}) < η / 4`
    have hB0_out : ∀ y ∈ B0, ‖y‖ ≤ 2 * (2 : ℝ) ^ d := fun y hy =>
      (norm_le_eucNorm y).trans ((isotropic_inner_outer_balls hd hB0 hB0_iso).2.2.2.1 y hy)
    set Rb : ℝ := 2 * (2 : ℝ) ^ d
    have hRb_pos : 0 < Rb := by positivity
    set δ := η / (8 * (2 * Rb) ^ (d - 1) + 1)
    have hδ0 : 0 < δ := by positivity
    have hslab_small : vol (B0 ∩ {y : Space d | y ⟨0, hd⟩ ∈ Ioc (Real.sqrt 3 / 8) (Real.sqrt 3 / 8 + δ)}) ≤
        η / 4 := by
      let box : Fin d → Set ℝ := fun l =>
        if l = ⟨0, hd⟩ then Icc (Real.sqrt 3 / 8) (Real.sqrt 3 / 8 + δ) else Icc (-Rb) Rb
      have hsub_box : B0 ∩ {y : Space d | y ⟨0, hd⟩ ∈ Ioc (Real.sqrt 3 / 8) (Real.sqrt 3 / 8 + δ)} ⊆
          Set.univ.pi box := by
        rintro y ⟨hyB0, hy0⟩ l _
        by_cases hl : l = ⟨0, hd⟩
        · subst hl; simp only [box, ↓reduceIte, mem_Icc]; exact ⟨hy0.1.le, hy0.2⟩
        · simp only [box, hl, ↓reduceIte, mem_Icc]
          have h1 : |y l| ≤ Rb := by
            have := norm_le_pi_norm y l; rw [Real.norm_eq_abs] at this; exact this.trans (hB0_out y hyB0)
          exact abs_le.mp h1
      have hbox_vol : vol (Set.univ.pi box) = δ * (2 * Rb) ^ (d - 1) := by
        rw [vol, Measure.real, MeasureTheory.volume_pi_pi]
        have hterm : ∀ l : Fin d, volume (box l) =
            if l = ⟨0, hd⟩ then ENNReal.ofReal δ else ENNReal.ofReal (2 * Rb) := fun l => by
          by_cases hl : l = ⟨0, hd⟩
          · simp only [box, hl, ↓reduceIte, Real.volume_Icc]; congr 1; ring
          · simp only [box, hl, ↓reduceIte, Real.volume_Icc]; congr 1; ring
        simp_rw [hterm]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
        have hc1 : (Finset.univ.filter fun x : Fin d => x = ⟨0, hd⟩).card = 1 := by
          have heq : (Finset.univ.filter fun x : Fin d => x = ⟨0, hd⟩) = {⟨0, hd⟩} := by
            ext x; simp
          rw [heq, Finset.card_singleton]
        have hc2 : (Finset.univ.filter fun x : Fin d => ¬ x = ⟨0, hd⟩).card = d - 1 := by
          have heq : (Finset.univ.filter fun x : Fin d => ¬ x = ⟨0, hd⟩) = Finset.univ.erase ⟨0, hd⟩ := by
            ext x; simp [Finset.mem_erase]
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [hc1, hc2, pow_one, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hδ0.le,
          ENNReal.toReal_ofReal (by positivity)]
      have hfin_box : volume (Set.univ.pi box) ≠ ∞ := by
        rw [MeasureTheory.volume_pi_pi]
        refine (ENNReal.prod_lt_top fun l _ => ?_).ne
        by_cases hl : l = ⟨0, hd⟩ <;> simp [box, hl]
      calc vol (B0 ∩ {y : Space d | y ⟨0, hd⟩ ∈ Ioc (Real.sqrt 3 / 8) (Real.sqrt 3 / 8 + δ)})
          ≤ vol (Set.univ.pi box) := ENNReal.toReal_mono hfin_box (measure_mono hsub_box)
        _ = δ * (2 * Rb) ^ (d - 1) := hbox_vol
        _ ≤ η / 4 := by
            dsimp only [δ]
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * Rb) (d - 1)]
    -- Combine upper and lower bounds for large `n`!
    obtain ⟨N1, hN1⟩ := hBm'_sub_dil ε hε0
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hMn_lim δ hδ0
    obtain ⟨N0, hN0⟩ := hlow_lb
    have hlow_lim : Tendsto (fun n =>
        (vol (B (φ (ψ n))) * σ (φ (ψ n)) i / 2) * (1 - 8 * zc (φ (ψ n)) i / s (ψ n)))
        atTop (𝓝 (vol B0)) := by
      have hv : Tendsto (fun n => vol (B (φ (ψ n)))) atTop (𝓝 (2 * Real.sqrt 3 * vol B0)) := by
        rw [← hvolBstar_eq]; exact hvol_lim.comp hψ_mono.tendsto_atTop
      have hs1 : Tendsto (fun n => σ (φ (ψ n)) i) atTop (𝓝 (1 / Real.sqrt 3)) :=
        (hσ_tend i).comp (hφ_mono.comp hψ_mono).tendsto_atTop
      have hz1 : Tendsto (fun n => 1 - 8 * zc (φ (ψ n)) i / s (ψ n)) atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (8 : ℝ))).mul ((hzc_div_s i).comp hψ_mono.tendsto_atTop)
        have hrew : (fun n => 1 - 8 * zc (φ (ψ n)) i / s (ψ n)) =
            fun n => 1 - 8 * (zc (φ (ψ n)) i / s (ψ n)) := by ext n; ring
        rw [hrew]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
      have hprod := ((hv.mul hs1).div_const 2).mul hz1
      have hsr3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hval : 2 * Real.sqrt 3 * vol B0 * (1 / Real.sqrt 3) / 2 * 1 = vol B0 := by
        field_simp [hsr3]
      rwa [hval] at hprod
    obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.mp hlow_lim (η / 4) (by positivity)
    set n := max (max N0 N1) (max N2 N3)
    have hn0 : N0 ≤ n := (le_max_left _ _).trans (le_max_left _ _)
    have hn1 : N1 ≤ n := (le_max_right _ _).trans (le_max_left _ _)
    have hn2 : N2 ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have hn3 : N3 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    have hlower : vol B0 - η / 4 < sliceVol (Bm' n) (τn n) := by
      have h1 := hN0 n hn0
      have h2 := hN3 n hn3
      rw [Real.dist_eq] at h2
      linarith [(abs_lt.mp h2).1]
    -- Upper bound: `slice0 (Bm' n) (τn n)` is inside `(dilate (1+ε) B0 \ B0) ∪ (B0 ∩ {y 0 ≤ √3/8}) ∪ (B0 ∩ {y 0 ∈ (√3/8, √3/8+δ]})`
    have hMn_le : Mn n ≤ Real.sqrt 3 / 8 + δ := by
      have := hN2 n hn2; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
    have hslice_sub : slice0 (Bm' n) (τn n) ⊆
        (dilate (1 + ε) B0 \ B0) ∪
        (B0 ∩ {y : Space d | y ⟨0, hd⟩ ≤ Real.sqrt 3 / 8}) ∪
        (B0 ∩ {y : Space d | y ⟨0, hd⟩ ∈ Ioc (Real.sqrt 3 / 8) (Real.sqrt 3 / 8 + δ)}) := by
      intro y hy
      have hy_dil : y ∈ dilate (1 + ε) B0 := by
        have hz := hN1 n hn1 hy
        obtain ⟨w, hw, hweq⟩ := hz
        rw [hBstar'_eq] at hw
        refine ⟨(split0 d w).2, hw.2, ?_⟩
        ext l
        have h1 : ((split0 d).symm (τn n, y)) l.succ = ((1 + ε) • w) l.succ :=
          congrFun hweq.symm l.succ
        rw [split0_symm_succ] at h1
        exact h1.symm
      by_cases hyB0 : y ∈ B0
      · have hy0_le : y ⟨0, hd⟩ ≤ Real.sqrt 3 / 8 + δ := (hslice_y0_le n y hy).trans hMn_le
        by_cases hy0 : y ⟨0, hd⟩ ≤ Real.sqrt 3 / 8
        · exact Or.inl (Or.inr ⟨hyB0, hy0⟩)
        · push Not at hy0; exact Or.inr ⟨hyB0, hy0, hy0_le⟩
      · exact Or.inl (Or.inl ⟨hy_dil, hyB0⟩)
    have hB0_m : MeasurableSet B0 := hB0.compact.isClosed.measurableSet
    have hdil0_comp : IsCompact (dilate (1 + ε) B0) :=
      hB0.compact.image (by fun_prop : Continuous fun y : Space d => (1 + ε) • y)
    have hvol_dil0_diff : vol (dilate (1 + ε) B0 \ B0) = ((1 + ε) ^ d - 1) * vol B0 := by
      have hsub_b0 : B0 ⊆ dilate (1 + ε) B0 := fun y hy =>
        ⟨(1 + ε)⁻¹ • y, by
          have : (1 + ε)⁻¹ • y = (1 - (1 + ε)⁻¹) • (0 : Space d) + (1 + ε)⁻¹ • y := by simp
          rw [this]; exact hB0.convex (symmBody_zero_mem hB0) hy
            (by rw [sub_nonneg, inv_le_one₀ (by linarith)]; linarith) (inv_pos.mpr (by linarith)).le (by ring),
          by dsimp only; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]⟩
      have hsum : volume B0 + volume (dilate (1 + ε) B0 \ B0) = volume (dilate (1 + ε) B0) := by
        rw [← measure_union disjoint_sdiff_self_right (hdil0_comp.isClosed.measurableSet.diff hB0_m),
          union_sdiff_cancel hsub_b0]
      have hfin : volume (dilate (1 + ε) B0 \ B0) ≠ ∞ :=
        ((measure_mono sdiff_subset).trans_lt hdil0_comp.measure_lt_top).ne
      have hvol_dil0 : vol (dilate (1 + ε) B0) = (1 + ε) ^ d * vol B0 := by
        have heq : dilate (1 + ε) B0 = (1 + ε) • B0 := by ext y; simp [dilate, Set.mem_smul_set]
        rw [vol, vol, Measure.real, Measure.real, heq, Measure.addHaar_smul, Module.finrank_fin_fun,
          abs_of_nonneg (pow_nonneg (by linarith) d), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      have hr : vol B0 + vol (dilate (1 + ε) B0 \ B0) = vol (dilate (1 + ε) B0) := by
        rw [vol, vol, vol, Measure.real, Measure.real, Measure.real,
          ← ENNReal.toReal_add hB0.compact.measure_lt_top.ne hfin, hsum]
      rw [hvol_dil0] at hr; linarith
    have hvol_le_cap : vol (B0 ∩ {y : Space d | y ⟨0, hd⟩ ≤ Real.sqrt 3 / 8}) = vol B0 - η := by
      have hdisj : Disjoint (B0 ∩ {y : Space d | y ⟨0, hd⟩ ≤ Real.sqrt 3 / 8})
          (B0 ∩ {y : Space d | Real.sqrt 3 / 8 < y ⟨0, hd⟩}) :=
        disjoint_iff.mpr (by ext y; simp; intro _ h1 _; exact h1)
      have hunion : (B0 ∩ {y : Space d | y ⟨0, hd⟩ ≤ Real.sqrt 3 / 8}) ∪
          (B0 ∩ {y : Space d | Real.sqrt 3 / 8 < y ⟨0, hd⟩}) = B0 := by
        ext y; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases le_or_gt (y ⟨0, hd⟩) (Real.sqrt 3 / 8) with h1 | h2
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, h2⟩
      have hm2 : MeasurableSet (B0 ∩ {y : Space d | Real.sqrt 3 / 8 < y ⟨0, hd⟩}) :=
        hB0_m.inter (isOpen_lt continuous_const (continuous_apply (⟨0, hd⟩ : Fin d))).measurableSet
      have hsum : volume (B0 ∩ {y : Space d | y ⟨0, hd⟩ ≤ Real.sqrt 3 / 8}) +
          volume (B0 ∩ {y : Space d | Real.sqrt 3 / 8 < y ⟨0, hd⟩}) = volume B0 := by
        rw [← measure_union hdisj hm2, hunion]
      have hfin1 : volume (B0 ∩ {y : Space d | y ⟨0, hd⟩ ≤ Real.sqrt 3 / 8}) ≠ ∞ :=
        ((measure_mono inter_subset_left).trans_lt hB0.compact.measure_lt_top).ne
      have hfin2 : volume (B0 ∩ {y : Space d | Real.sqrt 3 / 8 < y ⟨0, hd⟩}) ≠ ∞ :=
        ((measure_mono inter_subset_left).trans_lt hB0.compact.measure_lt_top).ne
      have hr : vol (B0 ∩ {y : Space d | y ⟨0, hd⟩ ≤ Real.sqrt 3 / 8}) + η = vol B0 := by
        rw [hη_def, vol, vol, vol, Measure.real, Measure.real, Measure.real,
          ← ENNReal.toReal_add hfin1 hfin2, hsum]
      linarith
    have hupper : sliceVol (Bm' n) (τn n) ≤
        vol (dilate (1 + ε) B0 \ B0) +
        vol (B0 ∩ {y : Space d | y ⟨0, hd⟩ ≤ Real.sqrt 3 / 8}) +
        vol (B0 ∩ {y : Space d | y ⟨0, hd⟩ ∈ Ioc (Real.sqrt 3 / 8) (Real.sqrt 3 / 8 + δ)}) := by
      have hfin1 : volume (dilate (1 + ε) B0 \ B0) ≠ ∞ :=
        ((measure_mono sdiff_subset).trans_lt hdil0_comp.measure_lt_top).ne
      have hfin2 : volume (B0 ∩ {y : Space d | y ⟨0, hd⟩ ≤ Real.sqrt 3 / 8}) ≠ ∞ :=
        ((measure_mono inter_subset_left).trans_lt hB0.compact.measure_lt_top).ne
      have hfin3 : volume (B0 ∩ {y : Space d | y ⟨0, hd⟩ ∈ Ioc (Real.sqrt 3 / 8) (Real.sqrt 3 / 8 + δ)}) ≠ ∞ :=
        ((measure_mono inter_subset_left).trans_lt hB0.compact.measure_lt_top).ne
      have hm : volume (slice0 (Bm' n) (τn n)) ≤
          volume ((dilate (1 + ε) B0 \ B0) ∪
            (B0 ∩ {y : Space d | y ⟨0, hd⟩ ≤ Real.sqrt 3 / 8}) ∪
            (B0 ∩ {y : Space d | y ⟨0, hd⟩ ∈ Ioc (Real.sqrt 3 / 8) (Real.sqrt 3 / 8 + δ)})) :=
        measure_mono hslice_sub
      have hle_e := hm.trans ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) (le_refl _)))
      have hreal := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩, hfin3⟩) hle_e
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hfin3,
        ENNReal.toReal_add hfin1 hfin2] at hreal
      exact hreal
    linarith
  · -- **CASE A**: no two distinct `ustar i, ustar j` are parallel, so all are pairwise orthogonal!
    push Not at hpar
    have hortho : ∀ i j : Fin (d + 1), i ≠ j → dot (ustar i) (ustar j) = 0 := fun i j hij =>
      (isotropic_dirs_parallel_or_ortho hd hBstar hBstar_iso (hustar_unit i) (hustar_unit j)
        (hBstar_u_bound i) (hBstar_u_bound j)).resolve_left (hpar i j hij)
    have hvol_cube_star : vol Bstar = (2 * Real.sqrt 3) ^ (d + 1) :=
      vol_eq_cube_of_ortho_dirs hd hBstar hBstar_iso hustar_unit hortho hBstar_u_bound
    -- `C (φ m) → (1 / 3) • 1` entrywise, hence `(C (φ m)).det → (1 / 3)^(d + 1)`
    have hC_lim : ∀ i j : Fin (d + 1),
        Tendsto (fun m => C (φ m) i j) atTop (𝓝 (((1 / 3 : ℝ) • (1 : Mat (d + 1))) i j)) := by
      intro i j
      have hrew : ∀ m, C (φ m) i j = σ (φ m) i * σ (φ m) j * dot (u (φ m) i) (u (φ m) j) := fun m => by
        rw [hu_dot (φ m) i j]; field_simp [(hσ_pos (φ m) i).ne', (hσ_pos (φ m) j).ne']
      simp_rw [hrew]
      have hdot_lim : Tendsto (fun m => dot (u (φ m) i) (u (φ m) j)) atTop
          (𝓝 (dot (ustar i) (ustar j))) := by
        unfold dot
        exact tendsto_sum_finset Finset.univ fun l _ =>
          ((continuous_apply l).continuousAt.tendsto.comp (hu_lim i)).mul
            ((continuous_apply l).continuousAt.tendsto.comp (hu_lim j))
      have hprod := (((hσ_tend i).comp hφ_mono.tendsto_atTop).mul
        ((hσ_tend j).comp hφ_mono.tendsto_atTop)).mul hdot_lim
      have hval : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) * dot (ustar i) (ustar j) =
          ((1 / 3 : ℝ) • (1 : Mat (d + 1))) i j := by
        have hsr3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
        by_cases hij : i = j
        · subst hij
          rw [dot_self, hustar_unit i, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_one]
          rw [one_div_mul_one_div, ← sq, hsr3]
        · rw [hortho i j hij, mul_zero, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
      rwa [hval] at hprod
    have hdet_lim : Tendsto (fun m => (C (φ m)).det) atTop (𝓝 ((1 / 3 : ℝ) ^ (d + 1))) := by
      have hdet_eq : ∀ M : Mat (d + 1), M.det =
          ∑ τ : Equiv.Perm (Fin (d + 1)), (Equiv.Perm.sign τ : ℝ) * ∏ i : Fin (d + 1), M (τ i) i :=
        fun M => by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      simp_rw [hdet_eq (C (φ _))]
      have hlim := tendsto_sum_finset (Finset.univ : Finset (Equiv.Perm (Fin (d + 1)))) fun τ _ =>
        (tendsto_const_nhds (x := ((Equiv.Perm.sign τ : ℤ) : ℝ))).mul
          (tendsto_prod_finset Finset.univ fun i _ => hC_lim (τ i) i)
      rw [← hdet_eq ((1 / 3 : ℝ) • (1 : Mat (d + 1))), Matrix.det_smul, Matrix.det_one,
        Fintype.card_fin, mul_one] at hlim
      exact hlim
    have hvolA_eq : ∀ m, vol (A (φ m)) = Real.sqrt (C (φ m)).det * vol (B (φ m)) := fun m => by
      have hA_img : A (φ m) = (Sframe (φ m)).symm '' B (φ m) := by
        ext x; simp [B, Set.mem_image]
      have hdet_symm : |((Sframe (φ m)).symm).det.val| = Real.sqrt (C (φ m)).det := by
        have hsymm : (Sframe (φ m)).symm =
            frameOfMat (P (φ m)) (Q (φ m)) (hPQ_spec (φ m)).2.2.1 (hPQ_spec (φ m)).2.2.2.1 := rfl
        rw [hsymm, det_frameOfMat, abs_of_pos (hPQ_spec (φ m)).2.2.2.2.2.2.1]
        exact (hPQ_spec (φ m)).2.2.2.2.2.2.2
      rw [hA_img, vol_image_frame, hdet_symm]
    have hvolA_lim : Tendsto (fun m => vol (A (φ m))) atTop (𝓝 ((2 : ℝ) ^ (d + 1))) := by
      simp_rw [hvolA_eq]
      have hprod := hdet_lim.sqrt.mul hvol_lim
      rw [hvol_cube_star] at hprod
      have hval : Real.sqrt ((1 / 3 : ℝ) ^ (d + 1)) * (2 * Real.sqrt 3) ^ (d + 1) = (2 : ℝ) ^ (d + 1) := by
        rw [← sqrt_pow_eq (by norm_num : (0 : ℝ) ≤ 1 / 3), Real.sqrt_div (by norm_num),
          Real.sqrt_one, mul_pow, ← mul_assoc, mul_comm _ ((2 : ℝ) ^ (d + 1)), mul_assoc, ← mul_pow,
          one_div_mul_cancel (Real.sqrt_pos.mpr (by norm_num)).ne', one_pow, mul_one]
      rwa [hval] at hprod
    have hmf_lim : Tendsto (fun m => missingFrac (A (φ m))) atTop (𝓝 0) := by
      have hvf : Tendsto (fun m => volFrac (A (φ m))) atTop (𝓝 1) := by
        have h := hvolA_lim.div_const ((2 : ℝ) ^ (d + 1))
        simpa [volFrac, div_self h2pos.ne'] using h
      simpa [missingFrac] using (tendsto_const_nhds (x := (1 : ℝ))).sub hvf
    have hge_ak : ak ≤ 0 := ge_of_tendsto hmf_lim (Eventually.of_forall fun m => (ha_gt (φ m)).le)
    linarith

private lemma lem_finite_trace_fixed (hL : Inputs.Goel278D_Local) (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : Set (Space k)), SymmBody A → A ⊆ cube k →
      c * (volFrac A) ^ 2 * missingFrac A ≤ missingTrace A := by
  cases k with
  | zero => omega
  | succ d =>
    cases d with
    | zero => exact lem_finite_trace_one
    | succ d' => exact lem_finite_trace_ge_two hL (d' + 1) (by omega)

/-- **Lemma 13.1 (§13 `lem:finite`, first bound).**
Given `Inputs.Goel278D_Local` (`Local`, Theorem 1.1, Zenodo 25671062), for every `r ≥ 1`
there exists `c_r > 0` depending only on `r` such that for every `1 ≤ k ≤ r` and every
origin-symmetric convex body `A ⊆ Q_k`,
`c_r * (volFrac A)^2 * missingFrac A ≤ missingTrace A`. -/
theorem lem_finite_trace (hL : Inputs.Goel278D_Local) :
    ∀ (r : ℕ), 1 ≤ r → ∃ c : ℝ, 0 < c ∧
      ∀ (k : ℕ), 1 ≤ k → k ≤ r → ∀ (A : Set (Space k)), SymmBody A → A ⊆ cube k →
        c * (volFrac A) ^ 2 * missingFrac A ≤ missingTrace A := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
    · obtain ⟨c1, hc1, h1⟩ := lem_finite_trace_fixed hL 1 (le_refl 1)
      refine ⟨c1, hc1, fun k hk1 hkr A hA hsub => ?_⟩
      have hk : k = 1 := by omega
      subst hk
      exact h1 A hA hsub
    · obtain ⟨cr, hcr, hprev⟩ := ih hrpos
      obtain ⟨cnew, hcnew, hcurr⟩ := lem_finite_trace_fixed hL (r + 1) (by omega)
      refine ⟨min cr cnew, lt_min hcr hcnew, fun k hk1 hkr A hA hsub => ?_⟩
      have hnn : 0 ≤ (volFrac A) ^ 2 * missingFrac A := by
        have hvf_nn : 0 ≤ volFrac A := div_nonneg hA.vol_pos.le (by positivity)
        have hvf_le : volFrac A ≤ 1 := by
          rw [volFrac, div_le_one (by positivity)]
          calc vol A ≤ vol (cube k) := by
                unfold vol
                exact ENNReal.toReal_mono (Witnesses.cube_symmBody k).compact.measure_lt_top.ne
                  (measure_mono hsub)
            _ = (2 : ℝ) ^ k := Witnesses.vol_cube k
        exact mul_nonneg (sq_nonneg _) (by rw [missingFrac]; linarith)
      rcases eq_or_lt_of_le hkr with rfl | hlt
      · calc min cr cnew * (volFrac A) ^ 2 * missingFrac A
            = min cr cnew * ((volFrac A) ^ 2 * missingFrac A) := by ring
          _ ≤ cnew * ((volFrac A) ^ 2 * missingFrac A) :=
              mul_le_mul_of_nonneg_right (min_le_right cr cnew) hnn
          _ = cnew * (volFrac A) ^ 2 * missingFrac A := by ring
          _ ≤ missingTrace A := hcurr A hA hsub
      · calc min cr cnew * (volFrac A) ^ 2 * missingFrac A
            = min cr cnew * ((volFrac A) ^ 2 * missingFrac A) := by ring
          _ ≤ cr * ((volFrac A) ^ 2 * missingFrac A) :=
              mul_le_mul_of_nonneg_right (min_le_left cr cnew) hnn
          _ = cr * (volFrac A) ^ 2 * missingFrac A := by ring
          _ ≤ missingTrace A := hprev k hk1 (by omega) A hA hsub

end CubeTV.Proofs.BlockFinite
