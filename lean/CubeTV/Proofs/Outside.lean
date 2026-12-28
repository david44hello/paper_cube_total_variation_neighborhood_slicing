-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.ScalarMarginals
public import CubeTV.Proofs.LinearInvariance

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Matrix
namespace CubeTV.Proofs.Outside

/-! ### Section 1: Elementary helpers, diagonal frames, and base cases (`e = 0`, `n = 1`) -/

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
    rw [le_inv_comm₀ (by norm_num) hpos] at h1
    linarith
  have h3 : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
    rw [← Real.exp_natCast_mul]; congr 1; norm_num
  rw [h3]
  calc (Real.exp (1 / 6 : ℝ)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
        pow_le_pow_left₀ (Real.exp_pos _).le h2 6
    _ < 3 := by norm_num

private lemma ae_cubeProb_mem (n : ℕ) : ∀ᵐ x ∂(cubeProb n), x ∈ cube n := by
  rw [ae_iff]; unfold cubeProb
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet]
  have h : {a : Space n | a ∉ cube n} ∩ cube n = ∅ := by ext a; simp
  rw [h, measure_empty, mul_zero]

private lemma integrable_finset_sum_local {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_local {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have ht_int : Integrable (fun x => ∑ i ∈ t, f i x) μ :=
      integrable_finset_sum_local t f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int ht_int, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Elementary Cauchy–Schwarz inequality for Bochner integrals. -/
private lemma cauchy_schwarz_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x, f x ^ 2 ∂μ) - 2 * t * (∫ x, f x * g x ∂μ) +
      (∫ x, g x ^ 2 ∂μ) := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have h1 : Integrable (fun x => t ^ 2 * f x ^ 2) μ := hf2.const_mul (t ^ 2)
    have h2 : Integrable (fun x => 2 * t * (f x * g x)) μ := hfg.const_mul (2 * t)
    have h12 : Integrable (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) μ := h1.sub h2
    have hrew : (fun x => (t * f x - g x) ^ 2) =
        fun x => (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2 := by
      ext x; ring
    rw [hrew, integral_add h12 hg2, integral_sub h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, f x * g x ∂μ
  set C := ∫ x, g x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hB
      have h := hquad ((C + 1) / (2 * B))
      rw [← hA0, mul_zero, zero_sub] at h
      have hsimp : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hB]
      linarith
    rw [hB0, zero_pow (by omega : 2 ≠ 0), ← hA0, zero_mul]
  · have h := hquad (B / A)
    have hmul : 0 ≤ A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) := mul_nonneg hApos.le h
    have hrew : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
      field_simp [hApos.ne']; ring
    linarith

/-- Every origin-symmetric convex body contains `0` in its interior. -/
private lemma symmBody_zero_mem_interior {n : ℕ} {K : Set (Space n)} (hK : SymmBody K) :
    (0 : Space n) ∈ interior K := by
  obtain ⟨x₀, hx₀⟩ := hK.interiorNonempty
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀ ⊢
  obtain ⟨r, hr, hball⟩ := hx₀
  refine ⟨r, hr, fun y hy => ?_⟩
  have h1 : x₀ + y ∈ K := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  have h2 : x₀ - y ∈ K := hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [sub_sub_cancel_left, norm_neg] using hy)
  have h3 : -(x₀ - y) ∈ K := hK.symm _ h2
  have hconv := hK.convex h1 h3 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have heq : (1 / 2 : ℝ) • (x₀ + y) + (1 / 2 : ℝ) • -(x₀ - y) = y := by
    ext i; simp; ring
  rwa [heq] at hconv

/-- The covariance matrix of the uniform law on an origin-symmetric convex body is positive definite. -/
private lemma symmBody_cov_posDef {n : ℕ} {K : Set (Space n)} (hK : SymmBody K) :
    (cov (unif K)).PosDef := by
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hvol : 0 < vol K := hK.vol_pos
  have hsym : (cov (unif K)).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, cov, Matrix.of_apply]
    congr 1; ext x; ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun v hv => ?_
  have hint_ij : ∀ i j : Fin n, Integrable (fun x : Space n => x i * x j * unif K x) := by
    intro i j
    have hfun : (fun x : Space n => x i * x j * unif K x) =
        K.indicator (fun x => x i * x j * (vol K)⁻¹) := by
      ext x; by_cases hx : x ∈ K <;> simp [unif, hx]
    rw [hfun, integrable_indicator_iff hKm]
    exact (by fun_prop : Continuous fun x : Space n => x i * x j * (vol K)⁻¹).continuousOn.integrableOn_compact
      hK.compact
  have hquad_eq : star v ⬝ᵥ (cov (unif K) *ᵥ v) =
      ∫ x : Space n, (∑ i : Fin n, v i * x i) ^ 2 * unif K x := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, cov, Matrix.of_apply,
      Finset.mul_sum]
    have hstep : ∀ i : Fin n,
        ∑ j : Fin n, v i * ((∫ x : Space n, x i * x j * unif K x) * v j) =
          ∫ x : Space n, ∑ j : Fin n, (v i * v j) * (x i * x j * unif K x) := by
      intro i
      rw [integral_finset_sum_local Finset.univ _ fun j _ => (hint_ij i j).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]; ring
    simp_rw [hstep]
    rw [← integral_finset_sum_local Finset.univ _ fun i _ =>
      integrable_finset_sum_local Finset.univ _ fun j _ => (hint_ij i j).const_mul _]
    congr 1; ext x
    rw [sq, Finset.sum_mul]
    have hsum : (∑ i : Fin n, v i * x i * ∑ j : Fin n, v j * x j) * unif K x =
        ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (x i * x j * unif K x) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    exact hsum.symm
  rw [hquad_eq]
  have hzero : (0 : Space n) ∈ interior K := symmBody_zero_mem_interior hK
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hzero
  obtain ⟨r, hr, hball⟩ := hzero
  have hex : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  let x₀ : Space n := Pi.single i₀ (r / 2)
  have hx₀_ball : x₀ ∈ Metric.ball (0 : Space n) r := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
    intro j
    by_cases h : j = i₀
    · subst h; simp only [x₀, Pi.single_eq_same, Real.norm_eq_abs, abs_of_pos (half_pos hr)]; linarith
    · simp only [x₀, Pi.single_eq_of_ne h, norm_zero]; exact hr
  have hval_ne : ∑ i : Fin n, v i * x₀ i ≠ 0 := by
    have hsum : ∑ i : Fin n, v i * x₀ i = v i₀ * (r / 2) := by
      rw [Finset.sum_eq_single i₀]
      · simp [x₀]
      · intro j _ hj; simp [x₀, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hsum]
    exact mul_ne_zero hi₀ (half_pos hr).ne'
  set δ : ℝ := (∑ i : Fin n, v i * x₀ i) ^ 2 / 2 with hδ_def
  have hδ_pos : 0 < δ := half_pos (sq_pos_of_ne_zero hval_ne)
  let U : Set (Space n) := Metric.ball (0 : Space n) r ∩
    {x : Space n | δ < (∑ i : Fin n, v i * x i) ^ 2}
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
  have hU_ne : U.Nonempty := ⟨x₀, hx₀_ball, by
    show δ < (∑ i : Fin n, v i * x₀ i) ^ 2
    rw [hδ_def]; linarith [sq_pos_of_ne_zero hval_ne]⟩
  have hU_sub : U ⊆ K := fun x hx => hball hx.1
  have hU_vol_pos : 0 < vol U := by
    have hpos : 0 < volume U := hU_open.measure_pos volume hU_ne
    have hfin : volume U < ∞ := (measure_mono hU_sub).trans_lt hK.compact.measure_lt_top
    exact ENNReal.toReal_pos hpos.ne' hfin.ne
  have hint_full : Integrable (fun x : Space n => (∑ i : Fin n, v i * x i) ^ 2 * unif K x) := by
    have hfun : (fun x : Space n => (∑ i : Fin n, v i * x i) ^ 2 * unif K x) =
        K.indicator (fun x => (∑ i : Fin n, v i * x i) ^ 2 * (vol K)⁻¹) := by
      ext x; by_cases hx : x ∈ K <;> simp [unif, hx]
    rw [hfun, integrable_indicator_iff hKm]
    exact (by fun_prop : Continuous fun x : Space n =>
      (∑ i : Fin n, v i * x i) ^ 2 * (vol K)⁻¹).continuousOn.integrableOn_compact hK.compact
  have hint_low : Integrable (U.indicator fun _ : Space n => δ * (vol K)⁻¹) := by
    rw [integrable_indicator_iff hU_open.measurableSet]
    have : IsFiniteMeasure (volume.restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hU_sub).trans_lt hK.compact.measure_lt_top⟩
    exact integrable_const _
  have hle : (∫ x : Space n, U.indicator (fun _ => δ * (vol K)⁻¹) x) ≤
      ∫ x : Space n, (∑ i : Fin n, v i * x i) ^ 2 * unif K x := by
    refine integral_mono hint_low hint_full fun x => ?_
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, unif, indicator_of_mem (hU_sub hxU)]
      exact mul_le_mul_of_nonneg_right hxU.2.le (inv_nonneg.mpr hvol.le)
    · rw [indicator_of_notMem hxU]
      exact mul_nonneg (sq_nonneg _) (hK.evenLogConcave.nonneg x)
  rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul] at hle
  have hpos_lhs : 0 < vol U * (δ * (vol K)⁻¹) := by positivity
  exact lt_of_lt_of_le hpos_lhs hle

/-- Diagonal invertible linear map `x ↦ (i ↦ d i * x i)` for `d i > 0`. -/
private def diagFrame {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) : Frame n where
  toFun x i := d i * x i
  invFun x i := (d i)⁻¹ * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp; ring
  left_inv x := by ext i; simp [(hd i).ne']
  right_inv x := by ext i; simp [(hd i).ne']

private lemma diagFrame_det {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    (diagFrame d hd).det.val = ∏ i : Fin n, d i := by
  have hmat : LinearMap.toMatrix' (diagFrame d hd).toLinearMap = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change d i * (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)) i = Matrix.diagonal d i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]
  have h1 : (diagFrame d hd).det.val = LinearMap.det (diagFrame d hd).toLinearMap :=
    LinearEquiv.coe_det (diagFrame d hd)
  rw [h1, ← LinearMap.det_toMatrix', hmat, Matrix.det_diagonal]

private lemma diagFrame_image_cube {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    (diagFrame d hd) '' cube n = {x : Space n | ∀ i : Fin n, |x i| ≤ d i} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have hyi : |y i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hy) i (mem_univ i))
    change |d i * y i| ≤ d i
    rw [abs_mul, abs_of_pos (hd i)]
    nlinarith [hd i]
  · intro hx
    refine ⟨(diagFrame d hd).symm x, ?_, (diagFrame d hd).apply_symm_apply x⟩
    rw [Witnesses.cube_eq_pi, mem_univ_pi]
    intro i
    rw [mem_Icc, ← abs_le]
    change |(d i)⁻¹ * x i| ≤ 1
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hd i)), inv_mul_le_iff₀ (hd i), mul_one]
    exact hx i

/-- Triangle inequality for `tv` on integrable densities. -/
private lemma tv_triangle {n : ℕ} {f g h : Density n}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    tv f h ≤ tv f g + tv g h := by
  unfold tv
  have h1 : Integrable (fun x => |f x - g x|) := (hf.sub hg).abs
  have h2 : Integrable (fun x => |g x - h x|) := (hg.sub hh).abs
  have h3 : Integrable (fun x => |f x - h x|) := (hf.sub hh).abs
  have hle : (∫ x, |f x - h x|) ≤ (∫ x, |f x - g x|) + (∫ x, |g x - h x|) := by
    rw [← integral_add h1 h2]
    refine integral_mono h3 (h1.add h2) fun x => ?_
    simpa [sub_add_sub_cancel] using abs_add_le (f x - g x) (g x - h x)
  linarith

private lemma integrable_unif {n : ℕ} {K : Set (Space n)} (hK : ConvexBody K) :
    Integrable (unif K) := by
  rw [unif, integrable_indicator_iff hK.compact.isClosed.measurableSet]
  exact continuousOn_const.integrableOn_compact hK.compact

/-- `|distCube (unif K₁) - distCube (unif K₂)| ≤ tv (unif K₁) (unif K₂)`. -/
private lemma distCube_abs_sub_le_tv {n : ℕ} {K₁ K₂ : Set (Space n)}
    (hK₁ : ConvexBody K₁) (hK₂ : ConvexBody K₂) :
    |distCube (unif K₁) - distCube (unif K₂)| ≤ tv (unif K₁) (unif K₂) := by
  have h1 : ∀ {P₁ P₂ : Set (Space n)}, ConvexBody P₁ → ConvexBody P₂ →
      distCube (unif P₁) ≤ distCube (unif P₂) + tv (unif P₁) (unif P₂) := by
    intro P₁ P₂ hP₁ hP₂
    have hsub : distCube (unif P₁) - tv (unif P₁) (unif P₂) ≤ distCube (unif P₂) := by
      unfold distCube
      refine le_ciInf fun A => ?_
      have hAQ : ConvexBody (A '' cube n) :=
        { compact := (Witnesses.cube_symmBody n).compact.image
            A.toLinearMap.continuous_of_finiteDimensional
          convex := (Witnesses.cube_symmBody n).convex.linear_image A.toLinearMap
          interiorNonempty := by
            obtain ⟨x₀, hx₀⟩ := (Witnesses.cube_symmBody n).interiorNonempty
            have hopen : IsOpen (A '' interior (cube n)) := by
              have heq : A '' interior (cube n) = A.symm ⁻¹' interior (cube n) := by
                ext y
                exact ⟨fun ⟨z, hz, hy⟩ => by
                  rw [mem_preimage, ← hy, A.symm_apply_apply]; exact hz,
                  fun h => ⟨A.symm y, h, A.apply_symm_apply y⟩⟩
              rw [heq]
              exact isOpen_interior.preimage A.symm.toLinearMap.continuous_of_finiteDimensional
            exact ⟨A x₀, interior_maximal (image_mono interior_subset) hopen ⟨x₀, hx₀, rfl⟩⟩ }
      have htri := tv_triangle (integrable_unif hP₁) (integrable_unif hP₂) (integrable_unif hAQ)
      have hle : ⨅ B : Frame n, tv (unif P₁) (unif (B '' cube n)) ≤
          tv (unif P₁) (unif (A '' cube n)) := by
        refine ciInf_le ⟨0, ?_⟩ A
        rintro _ ⟨B, rfl⟩
        exact div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)
      linarith
    linarith
  have hsym : tv (unif K₂) (unif K₁) = tv (unif K₁) (unif K₂) := by
    unfold tv; congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => abs_sub_comm _ _)
  rw [abs_le]
  constructor
  · linarith [h1 hK₂ hK₁, hsym]
  · linarith [h1 hK₁ hK₂]

/-- Base case `e = 0`: take `K' = cube n` and `p = 1`. -/
private lemma lem_outside_e_zero {n : ℕ} {K : Set (Space n)} (hK : SymmBody K)
    (he0 : tv (unif K) (unif (cube n)) = 0) :
    ∃ (K' : Set (Space n)) (p : ℝ),
      SymmBody K' ∧ K' ⊆ cube n ∧
      (1 / 2 : ℝ) ≤ p ∧ p ≤ 2 ∧
      missingFrac K' = 0 ∧
      missingTrace K' - 2 * missingFrac K' = p * gap (unif K) ∧
      |distCube (unif K') - distCube (unif K)| = 0 := by
  have hint_zero : (∫ x, |unif K x - unif (cube n) x|) = 0 := by
    unfold tv at he0; linarith
  have hint_abs : Integrable (fun x => |unif K x - unif (cube n) x|) :=
    ((integrable_unif hK.toConvexBody).sub (integrable_unif (Witnesses.cube_symmBody n).toConvexBody)).abs
  have hae : unif K =ᵐ[volume] unif (cube n) := by
    have h0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => abs_nonneg _) hint_abs).mp hint_zero
    filter_upwards [h0] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  have hent : entropy (unif K) = entropy (unif (cube n)) := by
    unfold entropy; congr 1
    exact integral_congr_ae (hae.mono fun x hx => by simp [hx])
  have hmean : meanVec (unif K) = meanVec (unif (cube n)) := by
    ext i; exact integral_congr_ae (hae.mono fun x hx => by simp [hx])
  have hcov : generalCov (unif K) = generalCov (unif (cube n)) := by
    ext i j; simp only [generalCov, Matrix.of_apply, hmean]
    exact integral_congr_ae (hae.mono fun x hx => by simp [hx])
  have hgap : gap (unif K) = 0 := by
    rw [gap, hent, hcov, ← gap, gap_cube]
  have hdist : distCube (unif K) = distCube (unif (cube n)) := by
    unfold distCube
    congr 1; ext A; unfold tv; congr 1
    exact integral_congr_ae (hae.mono fun x hx => by simp [hx])
  have hmt : missingTrace (cube n) = 0 := by
    unfold missingTrace missingTraceCoord
    refine Finset.sum_eq_zero fun i _ => ?_
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_cubeProb_mem n] with x hx
    simp [indicator_of_notMem (show x ∉ (cube n)ᶜ from not_not.mpr hx)]
  refine ⟨cube n, 1, Witnesses.cube_symmBody n, Subset.rfl, by norm_num, by norm_num,
    Witnesses.cube_missingFrac n, ?_, ?_⟩
  · rw [hmt, Witnesses.cube_missingFrac n, hgap]; ring
  · rw [hdist, sub_self, abs_zero]

/-- Base case `n = 1`: every origin-symmetric convex body in `ℝ^1` is a dilated unit cube. -/
private lemma lem_outside_dim_one {K : Set (Space 1)} (hK : SymmBody K) :
    ∃ (K' : Set (Space 1)) (p : ℝ),
      SymmBody K' ∧ K' ⊆ cube 1 ∧
      (1 / 2 : ℝ) ≤ p ∧ p ≤ 2 ∧
      missingFrac K' = 0 ∧
      missingTrace K' - 2 * missingFrac K' = p * gap (unif K) ∧
      |distCube (unif K') - distCube (unif K)| = 0 := by
  let S : Set ℝ := {t : ℝ | (fun _ : Fin 1 => t) ∈ K}
  have hzero : (0 : Space 1) ∈ interior K := symmBody_zero_mem_interior hK
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hzero
  obtain ⟨r₀, hr₀, hball⟩ := hzero
  have hr₀_mem : r₀ / 2 ∈ S := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr₀]
    intro i
    rw [Real.norm_eq_abs, abs_of_pos (half_pos hr₀)]
    linarith
  have hS_ne : S.Nonempty := ⟨r₀ / 2, hr₀_mem⟩
  obtain ⟨M, hM⟩ := hK.compact.isBounded.subset_closedBall 0
  have hS_bdd : BddAbove S := by
    refine ⟨M, fun t ht => ?_⟩
    have hmem := hM ht
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have h0 := norm_le_pi_norm (fun _ : Fin 1 => t) 0
    rw [Real.norm_eq_abs] at h0
    linarith [le_abs_self t]
  set r : ℝ := sSup S
  have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hr₀) (le_csSup hS_bdd hr₀_mem)
  have hS_closed : IsClosed S :=
    hK.compact.isClosed.preimage (continuous_pi fun _ => continuous_id)
  have hr_mem : r ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hmr_mem : -r ∈ S := by
    have h := hK.symm (fun _ : Fin 1 => r) hr_mem
    have heq : -(fun _ : Fin 1 => r) = (fun _ : Fin 1 => -r) := by ext i; rfl
    rwa [heq] at h
  let A : Frame 1 := diagFrame (fun _ => r) (fun _ => hr_pos)
  have hK_eq : K = A '' cube 1 := by
    rw [diagFrame_image_cube]
    ext x
    constructor
    · intro hx i
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      have hx_eq : x = (fun _ : Fin 1 => x 0) := by ext j; rw [Fin.eq_zero j]
      have h1 : x 0 ∈ S := by show (fun _ : Fin 1 => x 0) ∈ K; rwa [← hx_eq]
      have h2 : -x 0 ∈ S := by
        have h := hK.symm x hx
        have hneg_eq : -x = (fun _ : Fin 1 => -x 0) := by ext j; rw [Fin.eq_zero j]; rfl
        show (fun _ : Fin 1 => -x 0) ∈ K; rwa [← hneg_eq]
      exact abs_le.mpr ⟨by linarith [le_csSup hS_bdd h2], le_csSup hS_bdd h1⟩
    · intro hx
      have hx0 : |x 0| ≤ r := hx 0
      obtain ⟨hlo, hhi⟩ := abs_le.mp hx0
      set θ : ℝ := (x 0 + r) / (2 * r)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by positivity)
      have hθ1 : 0 ≤ 1 - θ := by
        have : θ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        linarith
      have hconv := hK.convex hmr_mem hr_mem hθ1 hθ0 (by ring)
      have heq : (1 - θ) • (fun _ : Fin 1 => -r) + θ • (fun _ : Fin 1 => r) = x := by
        ext i; rw [Fin.eq_zero i]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, θ]
        field_simp [hr_pos.ne']; ring
      rwa [heq] at hconv
  have hunif_eq : unif K = fun x => |A.det.val|⁻¹ * unif (cube 1) (A.symm x) := by
    ext x; rw [hK_eq, unif_image_frame]
  have hQ_ent_int : Integrable (fun x : Space 1 => unif (cube 1) x * Real.log (unif (cube 1) x)) := by
    have hfun : (fun x : Space 1 => unif (cube 1) x * Real.log (unif (cube 1) x)) =
        (cube 1).indicator (fun _ => (vol (cube 1))⁻¹ * Real.log (vol (cube 1))⁻¹) := by
      ext x; by_cases hx : x ∈ cube 1 <;> simp [unif, hx]
    rw [hfun, integrable_indicator_iff (Witnesses.cube_symmBody 1).compact.isClosed.measurableSet]
    exact continuousOn_const.integrableOn_compact (Witnesses.cube_symmBody 1).compact
  have hQ_cov_int : ∀ i j : Fin 1, Integrable (fun x : Space 1 => x i * x j * unif (cube 1) x) := by
    intro i j
    have hfun : (fun x : Space 1 => x i * x j * unif (cube 1) x) =
        (cube 1).indicator (fun x => x i * x j * (vol (cube 1))⁻¹) := by
      ext x; by_cases hx : x ∈ cube 1 <;> simp [unif, hx]
    rw [hfun, integrable_indicator_iff (Witnesses.cube_symmBody 1).compact.isClosed.measurableSet]
    exact (by fun_prop : Continuous fun x : Space 1 => x i * x j * (vol (cube 1))⁻¹).continuousOn.integrableOn_compact
      (Witnesses.cube_symmBody 1).compact
  have hQ_det : 0 < (cov (unif (cube 1))).det := (symmBody_cov_posDef (Witnesses.cube_symmBody 1)).det_pos
  have hgap : gap (unif K) = 0 := by
    rw [hunif_eq, linear_gap A (unif (cube 1)) (Witnesses.cube_evenLogConcave 1)
      hQ_ent_int hQ_cov_int hQ_det, gap_cube]
  have hdist : distCube (unif K) = distCube (unif (cube 1)) := by
    rw [hunif_eq, distCube_pushforward A (unif (cube 1))]
  have hmt : missingTrace (cube 1) = 0 := by
    unfold missingTrace missingTraceCoord
    refine Finset.sum_eq_zero fun i _ => ?_
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_cubeProb_mem 1] with x hx
    simp [indicator_of_notMem (show x ∉ (cube 1)ᶜ from not_not.mpr hx)]
  refine ⟨cube 1, 1, Witnesses.cube_symmBody 1, Subset.rfl, by norm_num, by norm_num,
    Witnesses.cube_missingFrac 1, ?_, ?_⟩
  · rw [hmt, Witnesses.cube_missingFrac 1, hgap]; ring
  · rw [hdist, sub_self, abs_zero]

/-- Commutativity of doubly inserting coordinates via `Fin.insertNth` for `i ≠ j`. -/
private lemma insertNth_comm_ne {m : ℕ} {i j : Fin (m + 2)} (hij : i ≠ j)
    {j' i' : Fin (m + 1)} (hj' : i.succAbove j' = j) (hi' : j.succAbove i' = i)
    (t y : ℝ) (w : Space m) :
    i.insertNth (α := fun _ => ℝ) t (j'.insertNth (α := fun _ => ℝ) y w) =
      j.insertNth (α := fun _ => ℝ) y (i'.insertNth (α := fun _ => ℝ) t w) := by
  have hsucc : ∀ k : Fin m, i.succAbove (j'.succAbove k) = j.succAbove (i'.succAbove k) := by
    intro k
    have hval : ∀ {d : ℕ} (a : Fin (d + 1)) (b : Fin d),
        (a.succAbove b).val = if b.val < a.val then b.val else b.val + 1 := by
      intro d a b
      by_cases h : b.castSucc < a
      · rw [Fin.succAbove_of_castSucc_lt a b h]
        have h' : b.val < a.val := h
        simp [h']
      · rw [Fin.succAbove_of_le_castSucc a b (le_of_not_gt h)]
        have h' : ¬ b.val < a.val := h
        simp [h']
    apply Fin.ext
    have h1 := hval i (j'.succAbove k)
    have h2 := hval j' k
    have h3 := hval j (i'.succAbove k)
    have h4 := hval i' k
    have h5 := hval i j'
    have h6 := hval j i'
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rw [hj'] at h5
    rw [hi'] at h6
    rw [h1, h3, h2, h4]
    split_ifs at h5 h6 ⊢ <;> omega
  ext k
  by_cases hki : k = i
  · subst hki
    rw [Fin.insertNth_apply_same, ← hi', Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  · by_cases hkj : k = j
    · subst hkj
      rw [← hj', Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · obtain ⟨k₁, rfl⟩ := Fin.exists_succAbove_eq hki
      have hk₁ : k₁ ≠ j' := fun h => hkj (by rw [h, hj'])
      obtain ⟨k₂, rfl⟩ := Fin.exists_succAbove_eq hk₁
      conv_rhs => rw [hsucc k₂]
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
        Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

/-! ### Section 2: Overlap bounds, 1D slice profiles, `ℓ_i`, and exponential tail -/

/-- For a symmetric convex body with `e = tv (unif K) (unif (cube n)) ≤ 1/4`, we have `a ≤ e`, `b ≤ 2e` and `v(K) ∈ [1/2, 2]`. -/
private lemma overlap_bounds {n : ℕ} {K : Set (Space n)} (hK : SymmBody K)
    (he : tv (unif K) (unif (cube n)) ≤ 1 / 4) :
    let e := tv (unif K) (unif (cube n))
    volFrac (cube n \ K) ≤ e ∧
    volFrac (K \ cube n) ≤ 2 * e ∧
    (1 / 2 : ℝ) ≤ volFrac K ∧ volFrac K ≤ 2 ∧
    volFrac (K ∩ cube n) + volFrac (cube n \ K) = 1 ∧
    volFrac (K ∩ cube n) + volFrac (K \ cube n) = volFrac K := by
  intro e
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hQm : MeasurableSet (cube n) := (Witnesses.cube_symmBody n).compact.isClosed.measurableSet
  have hKfin : volume K < ∞ := hK.compact.measure_lt_top
  have hQfin : volume (cube n) < ∞ := (Witnesses.cube_symmBody n).compact.measure_lt_top
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hQ_split : volFrac (K ∩ cube n) + volFrac (cube n \ K) = 1 := by
    have hvol : vol (K ∩ cube n) + vol (cube n \ K) = vol (cube n) := by
      unfold vol; rw [inter_comm]
      have := measure_inter_add_sdiff (cube n) hKm (μ := volume)
      have hfin1 : volume (cube n ∩ K) ≠ ∞ := ((measure_mono inter_subset_left).trans_lt hQfin).ne
      have hfin2 : volume (cube n \ K) ≠ ∞ := ((measure_mono sdiff_subset).trans_lt hQfin).ne
      rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_add hfin1 hfin2, this]
    rw [volFrac, volFrac, ← add_div, hvol, Witnesses.vol_cube, div_self h2pos.ne']
  have hK_split : volFrac (K ∩ cube n) + volFrac (K \ cube n) = volFrac K := by
    have hvol : vol (K ∩ cube n) + vol (K \ cube n) = vol K := by
      unfold vol
      have := measure_inter_add_sdiff K hQm (μ := volume)
      have hfin1 : volume (K ∩ cube n) ≠ ∞ := ((measure_mono inter_subset_left).trans_lt hKfin).ne
      have hfin2 : volume (K \ cube n) ≠ ∞ := ((measure_mono sdiff_subset).trans_lt hKfin).ne
      rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_add hfin1 hfin2, this]
    rw [volFrac, volFrac, volFrac, ← add_div, hvol]
  have hov : e = 1 - volFrac (K ∩ cube n) / max (volFrac K) 1 := by
    change tv (unif K) (unif (cube n)) = _
    rw [tv_unif_overlap hK.toConvexBody (Witnesses.cube_symmBody n).toConvexBody]
    have hmax : max (vol K) (vol (cube n)) = max (volFrac K) 1 * (2 : ℝ) ^ n := by
      rw [volFrac, Witnesses.vol_cube, max_mul_of_nonneg _ _ h2pos.le,
        div_mul_cancel₀ _ h2pos.ne', one_mul]
    rw [hmax, show vol (K ∩ cube n) = volFrac (K ∩ cube n) * (2 : ℝ) ^ n by
      rw [volFrac, div_mul_cancel₀ _ h2pos.ne']]
    have hmax_pos : 0 < max (volFrac K) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    field_simp [h2pos.ne', hmax_pos.ne']
  have hvK_pos : 0 < volFrac K := div_pos hK.vol_pos h2pos
  have hvKQ_nn : 0 ≤ volFrac (K ∩ cube n) := div_nonneg ENNReal.toReal_nonneg h2pos.le
  have ha_nn : 0 ≤ volFrac (cube n \ K) := div_nonneg ENNReal.toReal_nonneg h2pos.le
  have hb_nn : 0 ≤ volFrac (K \ cube n) := div_nonneg ENNReal.toReal_nonneg h2pos.le
  have ha_le : volFrac (cube n \ K) ≤ e := by
    have h1 : volFrac (K ∩ cube n) / max (volFrac K) 1 ≤ volFrac (K ∩ cube n) :=
      div_le_self hvKQ_nn (le_max_right _ _)
    linarith
  have hb_le : volFrac (K \ cube n) ≤ 2 * e := by
    have h1 : volFrac (K ∩ cube n) / max (volFrac K) 1 ≤ volFrac (K ∩ cube n) / volFrac K :=
      div_le_div_of_nonneg_left hvKQ_nn hvK_pos (le_max_left _ _)
    have h2 : 1 - volFrac (K ∩ cube n) / volFrac K ≤ e := by linarith
    have h3 : volFrac (K \ cube n) / volFrac K ≤ e := by
      have : 1 - volFrac (K ∩ cube n) / volFrac K = volFrac (K \ cube n) / volFrac K := by
        field_simp [hvK_pos.ne']; linarith
      linarith
    have h4 : volFrac (K \ cube n) ≤ e * volFrac K := (div_le_iff₀ hvK_pos).mp h3
    have h5 : volFrac K ≤ 1 + volFrac (K \ cube n) := by linarith
    have h6 : volFrac (K \ cube n) ≤ e * (1 + volFrac (K \ cube n)) := by
      nlinarith [show 0 ≤ e from le_trans ha_nn ha_le]
    nlinarith
  refine ⟨ha_le, hb_le, ?_, ?_, hQ_split, hK_split⟩ <;> linarith

/-- Normalized `(n - 1)`-dimensional slice volume `v_i(t)` of `K` at `x_i = t`. -/
private def sliceV {m : ℕ} (K : Set (Space (m + 2))) (i : Fin (m + 2)) (t : ℝ) : ℝ :=
  vol {y : Space (m + 1) | (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm (t, y) ∈ K} /
    (2 : ℝ) ^ (m + 1)

/-- Normalized transverse slice volume of `K` inside the transverse cube. For `|t| ≤ 1` this is the slice of `K ∩ Q_n` at `x_i = t`. -/
private def sliceQ {m : ℕ} (K : Set (Space (m + 2))) (i : Fin (m + 2)) (t : ℝ) : ℝ :=
  vol {y : Space (m + 1) | y ∈ cube (m + 1) ∧
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm (t, y) ∈ K} /
    (2 : ℝ) ^ (m + 1)

private lemma sliceV_nonneg {m : ℕ} (K : Set (Space (m + 2))) (i : Fin (m + 2)) (t : ℝ) :
    0 ≤ sliceV K i t := div_nonneg ENNReal.toReal_nonneg (by positivity)

private lemma sliceQ_nonneg {m : ℕ} (K : Set (Space (m + 2))) (i : Fin (m + 2)) (t : ℝ) :
    0 ≤ sliceQ K i t := div_nonneg ENNReal.toReal_nonneg (by positivity)

private lemma slice_measure_lt_top {m : ℕ} {K : Set (Space (m + 2))} (hK : ConvexBody K)
    (i : Fin (m + 2)) (t : ℝ) :
    volume {y : Space (m + 1) |
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm (t, y) ∈ K} < ∞ := by
  obtain ⟨M, hM⟩ := hK.compact.isBounded.subset_closedBall 0
  have hsub : {y : Space (m + 1) |
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm (t, y) ∈ K} ⊆
      Metric.closedBall (0 : Space (m + 1)) M := by
    intro y hy
    have hmem := hM hy
    rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
    have hle : ‖y‖ ≤ ‖(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm (t, y)‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
      have := norm_le_pi_norm
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm (t, y)) (i.succAbove j)
      simpa using this
    exact hle.trans hmem
  exact (measure_mono hsub).trans_lt (isCompact_closedBall (0 : Space (m + 1)) M).measure_lt_top

private lemma sliceQ_le_sliceV {m : ℕ} {K : Set (Space (m + 2))} (hK : ConvexBody K)
    (i : Fin (m + 2)) (t : ℝ) : sliceQ K i t ≤ sliceV K i t := by
  unfold sliceQ sliceV vol
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub : {y : Space (m + 1) | y ∈ cube (m + 1) ∧
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm (t, y) ∈ K} ⊆
      {y : Space (m + 1) |
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm (t, y) ∈ K} :=
    fun _ hy => hy.2
  exact ENNReal.toReal_mono (slice_measure_lt_top hK i t).ne (measure_mono hsub)

private lemma sliceQ_le_one {m : ℕ} (K : Set (Space (m + 2))) (i : Fin (m + 2)) (t : ℝ) :
    sliceQ K i t ≤ 1 := by
  unfold sliceQ vol
  rw [div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1))]
  have hsub : {y : Space (m + 1) | y ∈ cube (m + 1) ∧
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm (t, y) ∈ K} ⊆
      cube (m + 1) := fun _ hy => hy.1
  have hle : volume.real {y : Space (m + 1) | y ∈ cube (m + 1) ∧
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm (t, y) ∈ K} ≤
      vol (cube (m + 1)) := by
    unfold vol
    exact ENNReal.toReal_mono (Witnesses.cube_symmBody (m + 1)).compact.measure_lt_top.ne
      (measure_mono hsub)
  rwa [Witnesses.vol_cube] at hle

private lemma measurable_sliceV {m : ℕ} {K : Set (Space (m + 2))} (hK : ConvexBody K)
    (i : Fin (m + 2)) : Measurable (sliceV K i) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hfun : sliceV K i = fun t =>
      (∫⁻ y : Space (m + 1), K.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (t, y))).toReal /
        (2 : ℝ) ^ (m + 1) := by
    ext t
    unfold sliceV vol
    have hmeas : MeasurableSet {y : Space (m + 1) | e.symm (t, y) ∈ K} :=
      hKm.preimage (e.symm.measurable.comp measurable_prodMk_left)
    have hind : (fun y : Space (m + 1) => K.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (t, y))) =
        {y : Space (m + 1) | e.symm (t, y) ∈ K}.indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext y; by_cases hy : e.symm (t, y) ∈ K <;> simp [hy]
    rw [hind, lintegral_indicator hmeas, lintegral_one, Measure.restrict_apply_univ]
    rfl
  rw [hfun]
  exact (((measurable_const.indicator hKm).comp e.symm.measurable).lintegral_prod_right'.ennreal_toReal).div_const _

private lemma measurable_sliceQ {m : ℕ} {K : Set (Space (m + 2))} (hK : ConvexBody K)
    (i : Fin (m + 2)) : Measurable (sliceQ K i) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hQm : MeasurableSet (cube (m + 1)) := (Witnesses.cube_symmBody (m + 1)).compact.isClosed.measurableSet
  have hS : MeasurableSet {p : ℝ × Space (m + 1) | p.2 ∈ cube (m + 1) ∧ e.symm p ∈ K} :=
    (hQm.preimage measurable_snd).inter (hKm.preimage e.symm.measurable)
  have hfun : sliceQ K i = fun t =>
      (∫⁻ y : Space (m + 1), {p : ℝ × Space (m + 1) | p.2 ∈ cube (m + 1) ∧ e.symm p ∈ K}.indicator
        (fun _ => (1 : ℝ≥0∞)) (t, y)).toReal / (2 : ℝ) ^ (m + 1) := by
    ext t
    unfold sliceQ vol
    have hmeas : MeasurableSet {y : Space (m + 1) | y ∈ cube (m + 1) ∧ e.symm (t, y) ∈ K} :=
      hQm.inter (hKm.preimage (e.symm.measurable.comp measurable_prodMk_left))
    have hind : (fun y : Space (m + 1) => {p : ℝ × Space (m + 1) | p.2 ∈ cube (m + 1) ∧ e.symm p ∈ K}.indicator
        (fun _ => (1 : ℝ≥0∞)) (t, y)) =
        {y : Space (m + 1) | y ∈ cube (m + 1) ∧ e.symm (t, y) ∈ K}.indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext y; by_cases hy : y ∈ cube (m + 1) ∧ e.symm (t, y) ∈ K <;> simp [hy]
    rw [hind, lintegral_indicator hmeas, lintegral_one, Measure.restrict_apply_univ]
    rfl
  rw [hfun]
  exact ((measurable_const.indicator hS).lintegral_prod_right'.ennreal_toReal).div_const _

private lemma integrable_sliceV {m : ℕ} {K : Set (Space (m + 2))} (hK : ConvexBody K)
    (i : Fin (m + 2)) : Integrable (sliceV K i) volume := by
  refine ⟨(measurable_sliceV hK i).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : ∀ t : ℝ, ‖sliceV K i t‖ₑ = ENNReal.ofReal (sliceV K i t) := fun t =>
    Real.eNorm_eq_ofReal (sliceV_nonneg K i t)
  simp_rw [hnorm]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hKvol : volume K = ∫⁻ t : ℝ, ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * sliceV K i t) := by
    have hv1 : volume K = ∫⁻ x, K.indicator (fun _ => (1 : ℝ≥0∞)) x := by
      rw [lintegral_indicator hKm, lintegral_one, Measure.restrict_apply_univ]
    rw [hv1, ← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod,
      lintegral_prod (fun p : ℝ × Space (m + 1) => K.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm p))
        ((measurable_const.indicator hKm).comp e.symm.measurable).aemeasurable]
    refine lintegral_congr fun t => ?_
    have hms : MeasurableSet {y : Space (m + 1) | e.symm (t, y) ∈ K} :=
      hKm.preimage (e.symm.measurable.comp measurable_prodMk_left)
    have hfun : (fun y : Space (m + 1) => K.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (t, y))) =
        {y : Space (m + 1) | e.symm (t, y) ∈ K}.indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext y; by_cases hy : e.symm (t, y) ∈ K <;> simp [hy]
    rw [hfun, lintegral_indicator hms, lintegral_one, Measure.restrict_apply_univ]
    unfold sliceV vol
    rw [Measure.real, mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ (m + 1) ≠ 0),
      ENNReal.ofReal_toReal (slice_measure_lt_top hK i t).ne]
  have h2ne0 : ((2 : ℝ≥0∞) ^ (m + 1)) ≠ 0 := by positivity
  have h2ne_top : ((2 : ℝ≥0∞) ^ (m + 1)) ≠ ∞ := by simp
  have h1 : (∫⁻ t : ℝ, ENNReal.ofReal (sliceV K i t)) = ((2 : ℝ≥0∞) ^ (m + 1))⁻¹ * volume K := by
    rw [hKvol, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr h2ne0)]
    refine lintegral_congr fun t => ?_
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1)), ← mul_assoc,
      show ((2 : ℝ≥0∞) ^ (m + 1))⁻¹ * ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) = 1 by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
          ENNReal.inv_mul_cancel h2ne0 h2ne_top],
      one_mul]
  rw [h1]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr h2ne0))
    hK.compact.measure_lt_top

private lemma sliceV_even {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (i : Fin (m + 2)) (t : ℝ) : sliceV K i (-t) = sliceV K i t := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
  unfold sliceV vol
  congr 1
  have hpre : {y : Space (m + 1) | e.symm (-t, y) ∈ K} =
      Neg.neg ⁻¹' {y : Space (m + 1) | e.symm (t, y) ∈ K} := by
    ext y
    have hneg : e.symm (-t, y) = -(e.symm (t, -y)) := by
      ext k; by_cases hki : k = i
      · subst hki; simp [e]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; simp [e]
    simp only [mem_ofPred_eq, mem_preimage, hneg]
    exact ⟨fun h => by simpa using hK.symm _ h, hK.symm _⟩
  rw [hpre, Measure.real, Measure.real, Measure.measure_preimage_neg]

private lemma sliceQ_even {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (i : Fin (m + 2)) (t : ℝ) : sliceQ K i (-t) = sliceQ K i t := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
  unfold sliceQ vol
  congr 1
  have hpre : {y : Space (m + 1) | y ∈ cube (m + 1) ∧ e.symm (-t, y) ∈ K} =
      Neg.neg ⁻¹' {y : Space (m + 1) | y ∈ cube (m + 1) ∧ e.symm (t, y) ∈ K} := by
    ext y
    have hneg : e.symm (-t, y) = -(e.symm (t, -y)) := by
      ext k; by_cases hki : k = i
      · subst hki; simp [e]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; simp [e]
    have hQ := (Witnesses.cube_symmBody (m + 1)).symm
    simp only [mem_ofPred_eq, mem_preimage, hneg]
    exact ⟨fun ⟨h1, h2⟩ => ⟨hQ _ h1, by simpa using hK.symm _ h2⟩,
      fun ⟨h1, h2⟩ => ⟨by simpa using hQ _ h1, hK.symm _ h2⟩⟩
  rw [hpre, Measure.real, Measure.real, Measure.measure_preimage_neg]

private lemma sliceV_logConcave {m : ℕ} {K : Set (Space (m + 2))} (hK : ConvexBody K)
    (i : Fin (m + 2)) :
    ∀ t₁ t₂ θ : ℝ, 0 < θ → θ < 1 →
      sliceV K i t₁ ^ (1 - θ) * sliceV K i t₂ ^ θ ≤ sliceV K i ((1 - θ) * t₁ + θ * t₂) := by
  intro t₁ t₂ θ hθ0 hθ1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  set t := (1 - θ) * t₁ + θ * t₂ with ht_def
  let S : ℝ → Set (Space (m + 1)) := fun s => {y | e.symm (s, y) ∈ K}
  have hSm : ∀ s, MeasurableSet (S s) := fun s =>
    hKm.preimage (e.symm.measurable.comp measurable_prodMk_left)
  have hPL := PDE.PrekopaLeindlerProof.ennreal_vec (m + 1) h1θ (by linarith)
    (f := (S t₁).indicator (fun _ => (1 : ℝ≥0∞)))
    (g := (S t₂).indicator (fun _ => (1 : ℝ≥0∞)))
    (k := (S t).indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator (hSm t₁))
    (measurable_const.indicator (hSm t₂))
    (measurable_const.indicator (hSm t))
    (fun x y => by
      have h11 : 1 - (1 - θ) = θ := by ring
      rw [h11]
      by_cases hx : x ∈ S t₁
      · by_cases hy : y ∈ S t₂
        · have hxy : (1 - θ) • x + θ • y ∈ S t := by
            have hlin : e.symm (t, (1 - θ) • x + θ • y) =
                (1 - θ) • e.symm (t₁, x) + θ • e.symm (t₂, y) := by
              ext k; by_cases hki : k = i
              · subst hki; simp [e, ht_def]
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; simp [e]
            show e.symm (t, (1 - θ) • x + θ • y) ∈ K
            rw [hlin]
            exact hK.convex hx hy h1θ.le hθ0.le (by ring)
          simp [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hxy]
        · simp [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hθ0]
      · simp [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos h1θ])
  have h11 : 1 - (1 - θ) = θ := by ring
  rw [h11] at hPL
  simp_rw [lintegral_indicator (hSm _), lintegral_one, Measure.restrict_apply_univ] at hPL
  have htoR := ENNReal.toReal_mono (slice_measure_lt_top hK i t).ne hPL
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htoR
  unfold sliceV vol
  rw [Measure.real, Measure.real, Measure.real]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  rw [Real.div_rpow ENNReal.toReal_nonneg h2pos.le, Real.div_rpow ENNReal.toReal_nonneg h2pos.le,
    div_mul_div_comm, ← Real.rpow_add h2pos, show (1 - θ) + θ = 1 by ring, Real.rpow_one]
  exact div_le_div_of_nonneg_right htoR h2pos.le

private lemma sliceQ_logConcave {m : ℕ} {K : Set (Space (m + 2))} (hK : ConvexBody K)
    (i : Fin (m + 2)) :
    ∀ t₁ t₂ θ : ℝ, 0 < θ → θ < 1 →
      sliceQ K i t₁ ^ (1 - θ) * sliceQ K i t₂ ^ θ ≤ sliceQ K i ((1 - θ) * t₁ + θ * t₂) := by
  intro t₁ t₂ θ hθ0 hθ1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hQm : MeasurableSet (cube (m + 1)) := (Witnesses.cube_symmBody (m + 1)).compact.isClosed.measurableSet
  set t := (1 - θ) * t₁ + θ * t₂ with ht_def
  let S : ℝ → Set (Space (m + 1)) := fun s => {y | y ∈ cube (m + 1) ∧ e.symm (s, y) ∈ K}
  have hSm : ∀ s, MeasurableSet (S s) := fun s =>
    hQm.inter (hKm.preimage (e.symm.measurable.comp measurable_prodMk_left))
  have hPL := PDE.PrekopaLeindlerProof.ennreal_vec (m + 1) h1θ (by linarith)
    (f := (S t₁).indicator (fun _ => (1 : ℝ≥0∞)))
    (g := (S t₂).indicator (fun _ => (1 : ℝ≥0∞)))
    (k := (S t).indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator (hSm t₁))
    (measurable_const.indicator (hSm t₂))
    (measurable_const.indicator (hSm t))
    (fun x y => by
      have h11 : 1 - (1 - θ) = θ := by ring
      rw [h11]
      by_cases hx : x ∈ S t₁
      · by_cases hy : y ∈ S t₂
        · have hxy : (1 - θ) • x + θ • y ∈ S t := by
            have hlin : e.symm (t, (1 - θ) • x + θ • y) =
                (1 - θ) • e.symm (t₁, x) + θ • e.symm (t₂, y) := by
              ext k; by_cases hki : k = i
              · subst hki; simp [e, ht_def]
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; simp [e]
            refine ⟨(Witnesses.cube_symmBody (m + 1)).convex hx.1 hy.1 h1θ.le hθ0.le (by ring), ?_⟩
            rw [hlin]
            exact hK.convex hx.2 hy.2 h1θ.le hθ0.le (by ring)
          simp [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hxy]
        · simp [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hθ0]
      · simp [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos h1θ])
  have h11 : 1 - (1 - θ) = θ := by ring
  rw [h11] at hPL
  simp_rw [lintegral_indicator (hSm _), lintegral_one, Measure.restrict_apply_univ] at hPL
  have hsub : S t ⊆ cube (m + 1) := fun _ hy => hy.1
  have hfin : volume (S t) < ∞ :=
    (measure_mono hsub).trans_lt (Witnesses.cube_symmBody (m + 1)).compact.measure_lt_top
  have htoR := ENNReal.toReal_mono hfin.ne hPL
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htoR
  unfold sliceQ vol
  rw [Measure.real, Measure.real, Measure.real]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  rw [Real.div_rpow ENNReal.toReal_nonneg h2pos.le, Real.div_rpow ENNReal.toReal_nonneg h2pos.le,
    div_mul_div_comm, ← Real.rpow_add h2pos, show (1 - θ) + θ = 1 by ring, Real.rpow_one]
  exact div_le_div_of_nonneg_right htoR h2pos.le

/-- Any nonnegative, even, log-concave function on `ℝ` is antitone on `[0, ∞)`. -/
private lemma antitoneOn_of_even_logConcave {f : ℝ → ℝ}
    (hf0 : ∀ t, 0 ≤ f t) (heven : ∀ t, f (-t) = f t)
    (hlc : ∀ t₁ t₂ θ : ℝ, 0 < θ → θ < 1 → f t₁ ^ (1 - θ) * f t₂ ^ θ ≤ f ((1 - θ) * t₁ + θ * t₂)) :
    AntitoneOn f (Ici 0) := by
  intro s hs t ht hst
  have hs0 : 0 ≤ s := hs
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  have ht_pos : 0 < t := lt_of_le_of_lt hs0 hlt
  set θ : ℝ := (t + s) / (2 * t)
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hcomb : (1 - θ) * (-t) + θ * t = s := by
    dsimp only [θ]; field_simp [ht_pos.ne']; ring
  have h := hlc (-t) t θ hθ0 hθ1
  rw [hcomb, heven t] at h
  rcases eq_or_lt_of_le (hf0 t) with hft0 | hft_pos
  · rw [← hft0]; exact hf0 s
  · rw [← Real.rpow_add hft_pos, show (1 - θ) + θ = 1 by ring, Real.rpow_one] at h
    exact h

private lemma sliceV_antitoneOn {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (i : Fin (m + 2)) : AntitoneOn (sliceV K i) (Ici 0) :=
  antitoneOn_of_even_logConcave (sliceV_nonneg K i) (sliceV_even hK i) (sliceV_logConcave hK.toConvexBody i)

private lemma sliceQ_antitoneOn {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (i : Fin (m + 2)) : AntitoneOn (sliceQ K i) (Ici 0) :=
  antitoneOn_of_even_logConcave (sliceQ_nonneg K i) (sliceQ_even hK i) (sliceQ_logConcave hK.toConvexBody i)

/-- Fubini formula for `volFrac {x ∈ K | x i ∈ A}`. -/
private lemma volFrac_inter_coord {m : ℕ} {K : Set (Space (m + 2))} (hK : ConvexBody K)
    (i : Fin (m + 2)) {A : Set ℝ} (hA : MeasurableSet A) :
    volFrac {x ∈ K | x i ∈ A} = (1 / 2 : ℝ) * ∫ t in A, sliceV K i t := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hSm : MeasurableSet {x ∈ K | x i ∈ A} := hKm.inter (hA.preimage (continuous_apply i).measurable)
  have hlint : volume {x ∈ K | x i ∈ A} =
      ∫⁻ t in A, ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * sliceV K i t) := by
    have h1 : volume {x ∈ K | x i ∈ A} =
        ∫⁻ x : Space (m + 2), {x ∈ K | x i ∈ A}.indicator (fun _ => (1 : ℝ≥0∞)) x := by
      rw [lintegral_indicator hSm, lintegral_one, Measure.restrict_apply_univ]
    rw [h1, ← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod,
      lintegral_prod (fun p : ℝ × Space (m + 1) =>
        {x ∈ K | x i ∈ A}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm p))
        ((measurable_const.indicator hSm).comp e.symm.measurable).aemeasurable]
    have hinner : ∀ t : ℝ,
        (∫⁻ y : Space (m + 1), {x ∈ K | x i ∈ A}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (t, y))) =
          A.indicator (fun s => ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * sliceV K i s)) t := by
      intro t
      by_cases ht : t ∈ A
      · rw [indicator_of_mem ht]
        have hfun : (fun y : Space (m + 1) =>
            {x ∈ K | x i ∈ A}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (t, y))) =
            {y : Space (m + 1) | e.symm (t, y) ∈ K}.indicator (fun _ => (1 : ℝ≥0∞)) := by
          ext y
          have hti : (e.symm (t, y)) i = t := by simp [e]
          by_cases hy : e.symm (t, y) ∈ K <;> simp [hy, hti, ht]
        have hms : MeasurableSet {y : Space (m + 1) | e.symm (t, y) ∈ K} :=
          hKm.preimage (e.symm.measurable.comp measurable_prodMk_left)
        rw [hfun, lintegral_indicator hms, lintegral_one, Measure.restrict_apply_univ]
        unfold sliceV vol
        rw [Measure.real, mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ (m + 1) ≠ 0),
          ENNReal.ofReal_toReal (slice_measure_lt_top hK i t).ne]
      · rw [indicator_of_notMem ht]
        have hzero : (fun y : Space (m + 1) =>
            {x ∈ K | x i ∈ A}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (t, y))) = 0 := by
          ext y
          have hti : (e.symm (t, y)) i = t := by simp [e]
          simp [hti, ht]
        rw [hzero]; exact lintegral_zero
    simp_rw [hinner]
    rw [lintegral_indicator hA]
  have hint_eq : (∫ t in A, (2 : ℝ) ^ (m + 1) * sliceV K i t) = vol {x ∈ K | x i ∈ A} := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun t => mul_nonneg (by positivity) (sliceV_nonneg K i t))
      ((measurable_const.mul (measurable_sliceV hK i)).aestronglyMeasurable.restrict),
      ← hlint]
    rfl
  rw [integral_const_mul] at hint_eq
  unfold volFrac
  rw [← hint_eq]
  have h2pow : (2 : ℝ) ^ (m + 2) = (2 : ℝ) ^ (m + 1) * 2 := by rw [pow_succ]
  rw [h2pow]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  field_simp [h2pos.ne']

/-- Symmetric version: for `A ⊆ (0, ∞)` measurable, `volFrac {x ∈ K | |x i| ∈ A} = ∫ t in A, sliceV K i t`. -/
private lemma volFrac_inter_abs_coord {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (i : Fin (m + 2)) {A : Set ℝ} (hA : MeasurableSet A) (hApos : A ⊆ Ioi 0) :
    volFrac {x ∈ K | |x i| ∈ A} = ∫ t in A, sliceV K i t := by
  have hdisj : Disjoint A (Neg.neg ⁻¹' A) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    have h1 : 0 < t := hApos ht1
    have h2 : 0 < -t := hApos ht2
    linarith
  have hset : {x ∈ K | |x i| ∈ A} = {x ∈ K | x i ∈ A ∪ Neg.neg ⁻¹' A} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_preimage]
    constructor
    · rintro ⟨hxK, hxA⟩
      refine ⟨hxK, ?_⟩
      rcases le_total 0 (x i) with h | h
      · left; rwa [abs_of_nonneg h] at hxA
      · right; rwa [abs_of_nonpos h] at hxA
    · rintro ⟨hxK, h1 | h2⟩
      · refine ⟨hxK, ?_⟩; rwa [abs_of_pos (hApos h1)]
      · refine ⟨hxK, ?_⟩
        have hpos : 0 < -x i := hApos h2
        rwa [abs_of_neg (by linarith : x i < 0)]
  rw [hset, volFrac_inter_coord hK.toConvexBody i (hA.union (hA.preimage measurable_neg))]
  have hint_all : Integrable (sliceV K i) volume := integrable_sliceV hK.toConvexBody i
  rw [setIntegral_union hdisj (hA.preimage measurable_neg) hint_all.integrableOn hint_all.integrableOn]
  have hneg_eq : (∫ t in Neg.neg ⁻¹' A, sliceV K i t) = ∫ t in A, sliceV K i t := by
    have hmp : MeasurePreserving (fun t : ℝ => -t) volume volume := Measure.measurePreserving_neg volume
    have hemb : MeasurableEmbedding (fun t : ℝ => -t) := (MeasurableEquiv.neg ℝ).measurableEmbedding
    rw [← integral_indicator (hA.preimage measurable_neg), ← integral_indicator hA,
      ← hmp.integral_comp hemb (A.indicator (sliceV K i))]
    congr 1; ext t
    by_cases ht : -t ∈ A
    · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ Neg.neg ⁻¹' A from ht), sliceV_even hK]
    · rw [indicator_of_notMem ht, indicator_of_notMem (show t ∉ Neg.neg ⁻¹' A from ht)]
  rw [hneg_eq]; ring

/-- Fubini formula for missing mass in `{x ∈ Q \ K | |x i| ∈ A}` for `A ⊆ (0, 1]`. -/
private lemma volFrac_diff_abs_coord {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (i : Fin (m + 2)) {A : Set ℝ} (hA : MeasurableSet A) (hAsub : A ⊆ Ioc 0 1) :
    volFrac {x ∈ cube (m + 2) \ K | |x i| ∈ A} = ∫ t in A, (1 - sliceQ K i t) := by
  have hKQ : SymmBody (K ∩ cube (m + 2)) :=
    { compact := hK.compact.inter (Witnesses.cube_symmBody (m + 2)).compact
      convex := hK.convex.inter (Witnesses.cube_symmBody (m + 2)).convex
      interiorNonempty := ⟨0, by
        rw [interior_inter]
        exact ⟨symmBody_zero_mem_interior hK,
          symmBody_zero_mem_interior (Witnesses.cube_symmBody (m + 2))⟩⟩
      symm := fun x hx => ⟨hK.symm x hx.1, (Witnesses.cube_symmBody (m + 2)).symm x hx.2⟩ }
  have hv_sliceQ : ∀ t ∈ A, sliceV (K ∩ cube (m + 2)) i t = sliceQ K i t := by
    intro t ht
    unfold sliceV sliceQ
    congr 2; ext y
    have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [(hAsub ht).1], (hAsub ht).2⟩
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      rw [Witnesses.cube_eq_pi, mem_univ_pi]
      intro j
      have := (Witnesses.cube_eq_pi (m + 2) ▸ h2) (i.succAbove j) (mem_univ _)
      simpa using this
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      rw [Witnesses.cube_eq_pi, mem_univ_pi]
      intro k
      by_cases hki : k = i
      · subst hki; simpa using ht1
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        simpa using (Witnesses.cube_eq_pi (m + 1) ▸ h1) j (mem_univ j)
  have hQ_slice : ∀ t ∈ A, sliceV (cube (m + 2)) i t = 1 := by
    intro t ht
    have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [(hAsub ht).1], (hAsub ht).2⟩
    unfold sliceV
    have heq : {y : Space (m + 1) |
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm (t, y) ∈ cube (m + 2)} =
        cube (m + 1) := by
      ext y
      constructor
      · intro h
        rw [Witnesses.cube_eq_pi, mem_univ_pi]
        intro j
        have := (Witnesses.cube_eq_pi (m + 2) ▸ h) (i.succAbove j) (mem_univ _)
        simpa using this
      · intro h
        show (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm (t, y) ∈ cube (m + 2)
        rw [Witnesses.cube_eq_pi, mem_univ_pi]
        intro k
        by_cases hki : k = i
        · subst hki; simpa using ht1
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          simpa using (Witnesses.cube_eq_pi (m + 1) ▸ h) j (mem_univ j)
    rw [heq, Witnesses.vol_cube, div_self (by positivity)]
  have hApos : A ⊆ Ioi 0 := fun t ht => (hAsub ht).1
  have h1 := volFrac_inter_abs_coord (Witnesses.cube_symmBody (m + 2)) i hA hApos
  have h2 := volFrac_inter_abs_coord hKQ i hA hApos
  have hsplit : volFrac {x ∈ cube (m + 2) \ K | |x i| ∈ A} =
      volFrac {x ∈ cube (m + 2) | |x i| ∈ A} - volFrac {x ∈ K ∩ cube (m + 2) | |x i| ∈ A} := by
    have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
    have hsub0 : {x ∈ cube (m + 2) | |x i| ∈ A} ⊆ cube (m + 2) := fun _ hx => hx.1
    have hfin : volume {x ∈ cube (m + 2) | |x i| ∈ A} < ∞ :=
      (measure_mono hsub0).trans_lt (Witnesses.cube_symmBody (m + 2)).compact.measure_lt_top
    have hpart := measure_inter_add_sdiff {x ∈ cube (m + 2) | |x i| ∈ A} hKm (μ := volume)
    have hset1 : {x ∈ cube (m + 2) | |x i| ∈ A} ∩ K = {x ∈ K ∩ cube (m + 2) | |x i| ∈ A} := by
      ext x; simp [and_comm, and_left_comm]
    have hset2 : {x ∈ cube (m + 2) | |x i| ∈ A} \ K = {x ∈ cube (m + 2) \ K | |x i| ∈ A} := by
      ext x; simp [and_comm, and_left_comm]
    rw [hset1, hset2] at hpart
    have hsub1 : {x ∈ K ∩ cube (m + 2) | |x i| ∈ A} ⊆ {x ∈ cube (m + 2) | |x i| ∈ A} :=
      fun _ hx => ⟨hx.1.2, hx.2⟩
    have hsub2 : {x ∈ cube (m + 2) \ K | |x i| ∈ A} ⊆ {x ∈ cube (m + 2) | |x i| ∈ A} :=
      fun _ hx => ⟨hx.1.1, hx.2⟩
    have hfin1 : volume {x ∈ K ∩ cube (m + 2) | |x i| ∈ A} ≠ ∞ :=
      ((measure_mono hsub1).trans_lt hfin).ne
    have hfin2 : volume {x ∈ cube (m + 2) \ K | |x i| ∈ A} ≠ ∞ :=
      ((measure_mono hsub2).trans_lt hfin).ne
    have hvol_eq : vol {x ∈ K ∩ cube (m + 2) | |x i| ∈ A} +
        vol {x ∈ cube (m + 2) \ K | |x i| ∈ A} = vol {x ∈ cube (m + 2) | |x i| ∈ A} := by
      unfold vol; rw [Measure.real, Measure.real, Measure.real,
        ← ENNReal.toReal_add hfin1 hfin2, hpart]
    unfold volFrac
    rw [← sub_div, ← hvol_eq]; ring
  rw [hsplit, h1, h2]
  have hAfin : volume A < ∞ := (measure_mono hAsub).trans_lt (by simp)
  have : IsFiniteMeasure (volume.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hAfin⟩
  have hint1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) A volume := integrable_const 1
  have hintQ : IntegrableOn (sliceQ K i) A volume :=
    Integrable.of_bound (measurable_sliceQ hK.toConvexBody i).aestronglyMeasurable 1
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sliceQ_nonneg K i t)]; exact sliceQ_le_one K i t)
  rw [setIntegral_congr_fun hA hQ_slice, setIntegral_congr_fun hA hv_sliceQ, ← integral_sub hint1 hintQ]

/-- Monotonicity upper bound `sliceV K i t ≤ volFrac K / t` for `t > 0`. -/
private lemma sliceV_le_volFrac_div {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (i : Fin (m + 2)) {t : ℝ} (ht : 0 < t) :
    sliceV K i t ≤ volFrac K / t := by
  have h1 : t * sliceV K i t ≤ ∫ s in Ioc 0 t, sliceV K i s := by
    have hconst : (∫ _s in Ioc 0 t, sliceV K i t) = t * sliceV K i t := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht.le, sub_zero]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := by simp))
      (integrable_sliceV hK.toConvexBody i).integrableOn measurableSet_Ioc
      fun s hs => sliceV_antitoneOn hK i hs.1.le ht.le hs.2
  have h2 : (∫ s in Ioc 0 t, sliceV K i s) ≤ volFrac K := by
    rw [← volFrac_inter_abs_coord hK i measurableSet_Ioc (fun _ hs => hs.1)]
    unfold volFrac vol
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hsub : {x ∈ K | |x i| ∈ Ioc 0 t} ⊆ K := fun _ hx => hx.1
    exact ENNReal.toReal_mono hK.compact.measure_lt_top.ne (measure_mono hsub)
  exact (le_div_iff₀ ht).mpr (by linarith)

/-- Length `ℓ_i` of the final interval of `(0, 1)` where `sliceQ K i t < 3 / 4`. -/
private def tailLen {m : ℕ} (K : Set (Space (m + 2))) (i : Fin (m + 2)) : ℝ :=
  1 - if {t ∈ Ioo (0 : ℝ) 1 | (3 / 4 : ℝ) ≤ sliceQ K i t}.Nonempty
      then sSup {t ∈ Ioo (0 : ℝ) 1 | (3 / 4 : ℝ) ≤ sliceQ K i t}
      else 0

private lemma tailLen_mem_Icc {m : ℕ} (K : Set (Space (m + 2))) (i : Fin (m + 2)) :
    tailLen K i ∈ Icc (0 : ℝ) 1 := by
  unfold tailLen
  set S := {t ∈ Ioo (0 : ℝ) 1 | (3 / 4 : ℝ) ≤ sliceQ K i t}
  split_ifs with hS
  · have h0 : 0 ≤ sSup S := by
      obtain ⟨u, hu⟩ := hS
      exact le_trans hu.1.1.le (le_csSup ⟨1, fun _ hx => hx.1.2.le⟩ hu)
    have h1 : sSup S ≤ 1 := csSup_le hS fun _ hx => hx.1.2.le
    exact ⟨by linarith, by linarith⟩
  · norm_num

private lemma sliceQ_ge_of_lt_one_sub_tailLen {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (i : Fin (m + 2)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 - tailLen K i) :
    (3 / 4 : ℝ) ≤ sliceQ K i t := by
  set S := {s ∈ Ioo (0 : ℝ) 1 | (3 / 4 : ℝ) ≤ sliceQ K i s}
  have hr : 1 - tailLen K i = if S.Nonempty then sSup S else 0 := by
    unfold tailLen; ring
  rw [hr] at ht1
  split_ifs at ht1 with hS
  · obtain ⟨u, huS, htu⟩ := exists_lt_of_lt_csSup hS ht1
    exact le_trans huS.2 (sliceQ_antitoneOn hK i ht0.le huS.1.1.le htu.le)
  · linarith

private lemma sliceQ_lt_of_gt_one_sub_tailLen {m : ℕ} (K : Set (Space (m + 2)))
    (i : Fin (m + 2)) {t : ℝ} (ht0 : 1 - tailLen K i < t) (ht1 : t < 1) :
    sliceQ K i t < 3 / 4 := by
  set S := {s ∈ Ioo (0 : ℝ) 1 | (3 / 4 : ℝ) ≤ sliceQ K i s}
  by_contra h
  push Not at h
  have ht_pos : 0 < t := lt_of_le_of_lt (by linarith [(tailLen_mem_Icc K i).2]) ht0
  have htS : t ∈ S := ⟨⟨ht_pos, ht1⟩, h⟩
  have hS : S.Nonempty := ⟨t, htS⟩
  have hr : 1 - tailLen K i = sSup S := by
    have h1 : 1 - tailLen K i = if S.Nonempty then sSup S else 0 := by unfold tailLen; ring
    rw [h1]; split_ifs; rfl
  rw [hr] at ht0
  exact not_le_of_gt ht0 (le_csSup ⟨1, fun _ hx => hx.1.2.le⟩ htS)

/-- Sum bound `∑_i ℓ_i ≤ 32 * a` when `a ≤ 1 / 32`. -/
private lemma sum_tailLen_le {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (ha : volFrac (cube (m + 2) \ K) ≤ 1 / 32) :
    ∑ i : Fin (m + 2), tailLen K i ≤ 32 * volFrac (cube (m + 2) \ K) := by
  set a := volFrac (cube (m + 2) \ K)
  set A := ∑ i : Fin (m + 2), tailLen K i
  let E : Fin (m + 2) → Set (Space (m + 2)) :=
    fun i => {x ∈ cube (m + 2) | 1 - tailLen K i < |x i|}
  let h : Fin (m + 2) → Space (m + 2) → ℝ := fun i => (E i).indicator (fun _ => (1 : ℝ))
  let N : Space (m + 2) → ℝ := fun x => ∑ i : Fin (m + 2), h i x
  let g : Space (m + 2) → ℝ := (cube (m + 2) \ K).indicator (fun _ => (1 : ℝ))
  have hEm : ∀ i, MeasurableSet (E i) := fun i =>
    (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet.inter
      (measurableSet_lt measurable_const (continuous_abs.comp (continuous_apply i)).measurable)
  have hhm : ∀ i, Measurable (h i) := fun i => measurable_const.indicator (hEm i)
  have : IsProbabilityMeasure (cubeProb (m + 2)) := cubeProb_isProbabilityMeasure (m + 2)
  have h1d_ind : ∀ l ∈ Icc (0 : ℝ) 1,
      (∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun u => ({v : ℝ | 1 - l < |v|}).indicator (fun _ => (1 : ℝ)) u) t) =
        2 * l := by
    intro l hl
    have hfun : (fun t : ℝ => (Icc (-1 : ℝ) 1).indicator
        (fun u => ({v : ℝ | 1 - l < |v|}).indicator (fun _ => (1 : ℝ)) u) t) =
        (Ioc (1 - l) 1 ∪ Ico (-1) (-(1 - l))).indicator (fun _ => (1 : ℝ)) := by
      ext t
      by_cases h1 : t ∈ Ioc (1 - l) 1 ∪ Ico (-1) (-(1 - l))
      · rw [indicator_of_mem h1]
        rcases h1 with ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩
        · have htI : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hl.2], h1b⟩
          have htA : 1 - l < |t| := by
            have : 0 < t := lt_of_le_of_lt (by linarith [hl.2]) h1a
            rwa [abs_of_pos this]
          simp [htI, htA]
        · have htI : t ∈ Icc (-1 : ℝ) 1 := ⟨h2a, by linarith [hl.2]⟩
          have htA : 1 - l < |t| := by
            have : t < 0 := lt_of_lt_of_le h2b (by linarith [hl.2])
            rw [abs_of_neg this]; linarith
          simp [htI, htA]
      · rw [indicator_of_notMem h1]
        by_cases htI : t ∈ Icc (-1 : ℝ) 1
        · rw [indicator_of_mem htI]
          have hnot : ¬ (1 - l < |t|) := by
            intro habs
            rcases le_total 0 t with h0 | h0
            · rw [abs_of_nonneg h0] at habs
              exact h1 (Or.inl ⟨habs, htI.2⟩)
            · rw [abs_of_nonpos h0] at habs
              exact h1 (Or.inr ⟨htI.1, by linarith⟩)
          simp [hnot]
        · rw [indicator_of_notMem htI]
    have hdisj : Disjoint (Ioc (1 - l) 1) (Ico (-1) (-(1 - l))) := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      linarith [ht1.1, ht2.2, hl.2]
    rw [hfun, integral_indicator (measurableSet_Ioc.union measurableSet_Ico),
      setIntegral_union hdisj measurableSet_Ico (integrableOn_const (hs := by simp))
        (integrableOn_const (hs := by simp)),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      Real.volume_real_Ioc_of_le (by linarith [hl.1]),
      Real.volume_real_Ico_of_le (by linarith [hl.1])]
    ring
  have hh_prod_eq : ∀ (i j : Fin (m + 2)), i ≠ j →
      (∫ x, h i x * h j x ∂(cubeProb (m + 2))) = tailLen K i * tailLen K j := by
    intro i j hij
    unfold cubeProb
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      smul_eq_mul, ← integral_indicator (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet]
    let φ : Fin (m + 2) → ℝ → ℝ := fun k t =>
      (Icc (-1 : ℝ) 1).indicator (fun u =>
        if k = i then ({v : ℝ | 1 - tailLen K i < |v|}).indicator (fun _ => (1 : ℝ)) u
        else if k = j then ({v : ℝ | 1 - tailLen K j < |v|}).indicator (fun _ => (1 : ℝ)) u
        else 1) t
    have hfun : (cube (m + 2)).indicator (fun x => h i x * h j x) =
        fun x => ∏ k : Fin (m + 2), φ k (x k) := by
      ext x
      by_cases hx : x ∈ cube (m + 2)
      · rw [indicator_of_mem hx]
        have hxk : ∀ k, x k ∈ Icc (-1 : ℝ) 1 := fun k => (Witnesses.cube_eq_pi (m + 2) ▸ hx) k (mem_univ k)
        have hterm : ∀ k : Fin (m + 2), φ k (x k) =
            if k = i then h i x else if k = j then h j x else 1 := by
          intro k
          dsimp only [φ]
          rw [indicator_of_mem (hxk k)]
          by_cases hki : k = i
          · subst hki; by_cases hgt : 1 - tailLen K k < |x k| <;> simp [h, E, hx, hgt]
          · by_cases hkj : k = j
            · subst hkj; by_cases hgt : 1 - tailLen K k < |x k| <;> simp [h, E, hx, hki, hgt]
            · simp [hki, hkj]
        simp_rw [hterm]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
            if k = i then h i x else if k = j then h j x else 1) = 1 :=
          Finset.prod_eq_one fun k hk => by
            have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
            have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [hk1, hk2]
        simp [hrest, hij.symm]
      · rw [indicator_of_notMem hx]
        have hex : ∃ k : Fin (m + 2), x k ∉ Icc (-1 : ℝ) 1 := by
          by_contra hall; push Not at hall
          exact hx (Witnesses.cube_eq_pi (m + 2) ▸ fun k _ => hall k)
        obtain ⟨k, hk⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [φ, hk])).symm
    rw [hfun, show (volume : Measure (Space (m + 2))) = Measure.pi (fun _ => volume) from rfl,
      MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ => (volume : Measure ℝ))]
    have hfactor : ∀ k : Fin (m + 2), (∫ t : ℝ, φ k t) =
        2 * (if k = i then tailLen K i else if k = j then tailLen K j else 1) := by
      intro k
      by_cases hki : k = i
      · subst hki
        have : φ k = fun t => (Icc (-1 : ℝ) 1).indicator
            (fun u => ({v : ℝ | 1 - tailLen K k < |v|}).indicator (fun _ => (1 : ℝ)) u) t := by
          ext t; simp [φ]
        rw [this, h1d_ind _ (tailLen_mem_Icc K k)]; simp
      · by_cases hkj : k = j
        · subst hkj
          have : φ k = fun t => (Icc (-1 : ℝ) 1).indicator
              (fun u => ({v : ℝ | 1 - tailLen K k < |v|}).indicator (fun _ => (1 : ℝ)) u) t := by
            ext t; simp [φ, hki]
          rw [this, h1d_ind _ (tailLen_mem_Icc K k)]; simp [hki]
        · have : φ k = (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) := by
            ext t; simp [φ, hki, hkj]
          rw [this, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
            Real.volume_real_Icc]
          simp [hki, hkj]; norm_num
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ (m + 2) ≠ 0), one_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
        if k = i then tailLen K i else if k = j then tailLen K j else 1) = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
        have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hk1, hk2]
    simp [hrest, hij.symm]
  have hh_mean : ∀ i : Fin (m + 2), (∫ x, h i x ∂(cubeProb (m + 2))) = tailLen K i := by
    intro i
    unfold cubeProb
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      smul_eq_mul, ← integral_indicator (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet]
    let φ : Fin (m + 2) → ℝ → ℝ := fun k t =>
      (Icc (-1 : ℝ) 1).indicator (fun u =>
        if k = i then ({v : ℝ | 1 - tailLen K i < |v|}).indicator (fun _ => (1 : ℝ)) u else 1) t
    have hfun : (cube (m + 2)).indicator (h i) = fun x => ∏ k : Fin (m + 2), φ k (x k) := by
      ext x
      by_cases hx : x ∈ cube (m + 2)
      · rw [indicator_of_mem hx]
        have hxk : ∀ k, x k ∈ Icc (-1 : ℝ) 1 := fun k => (Witnesses.cube_eq_pi (m + 2) ▸ hx) k (mem_univ k)
        have hterm : ∀ k : Fin (m + 2), φ k (x k) = if k = i then h i x else 1 := by
          intro k; dsimp only [φ]; rw [indicator_of_mem (hxk k)]
          by_cases hki : k = i
          · subst hki; by_cases hgt : 1 - tailLen K k < |x k| <;> simp [h, E, hx, hgt]
          · simp [hki]
        simp_rw [hterm]
        simp [Finset.prod_ite_eq']
      · rw [indicator_of_notMem hx]
        have hex : ∃ k : Fin (m + 2), x k ∉ Icc (-1 : ℝ) 1 := by
          by_contra hall; push Not at hall
          exact hx (Witnesses.cube_eq_pi (m + 2) ▸ fun k _ => hall k)
        obtain ⟨k, hk⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [φ, hk])).symm
    rw [hfun, show (volume : Measure (Space (m + 2))) = Measure.pi (fun _ => volume) from rfl,
      MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ => (volume : Measure ℝ))]
    have hfactor : ∀ k : Fin (m + 2), (∫ t : ℝ, φ k t) = 2 * (if k = i then tailLen K i else 1) := by
      intro k
      by_cases hki : k = i
      · subst hki
        have : φ k = fun t => (Icc (-1 : ℝ) 1).indicator
            (fun u => ({v : ℝ | 1 - tailLen K k < |v|}).indicator (fun _ => (1 : ℝ)) u) t := by
          ext t; simp [φ]
        rw [this, h1d_ind _ (tailLen_mem_Icc K k)]; simp
      · have : φ k = (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) := by ext t; simp [φ, hki]
        rw [this, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Icc]
        simp [hki]; norm_num
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ (m + 2) ≠ 0), one_mul]
    simp [Finset.prod_ite_eq']
  have hN2_rew : (fun x => N x ^ 2) = fun x => ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), h i x * h j x := by
    ext x; simp only [N, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have hN2_le : (∫ x, N x ^ 2 ∂(cubeProb (m + 2))) ≤ A + A ^ 2 := by
    have hint_ij : ∀ i j : Fin (m + 2), Integrable (fun x => h i x * h j x) (cubeProb (m + 2)) := fun i j =>
      Integrable.of_bound ((hhm i).mul (hhm j)).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        by_cases hi : x ∈ E i <;> by_cases hj : x ∈ E j <;> simp [h, hi, hj])
    rw [hN2_rew, integral_finset_sum_local Finset.univ _ fun i _ =>
      integrable_finset_sum_local Finset.univ _ fun j _ => hint_ij i j]
    have hinner : ∀ i : Fin (m + 2), (∫ x, ∑ j : Fin (m + 2), h i x * h j x ∂(cubeProb (m + 2))) =
        tailLen K i + ∑ j ∈ Finset.univ.erase i, tailLen K i * tailLen K j := by
      intro i
      rw [integral_finset_sum_local Finset.univ _ fun j _ => hint_ij i j,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · have hsq : (fun x => h i x * h i x) = h i := by
          ext x; by_cases hx : x ∈ E i <;> simp [h, hx]
        rw [hsq, hh_mean i]
      · refine Finset.sum_congr rfl fun j hj => hh_prod_eq i j (Finset.ne_of_mem_erase hj).symm
    simp_rw [hinner, Finset.sum_add_distrib]
    have hdiag : (∑ i : Fin (m + 2), ∑ j ∈ Finset.univ.erase i, tailLen K i * tailLen K j) ≤ A ^ 2 := by
      calc ∑ i : Fin (m + 2), ∑ j ∈ Finset.univ.erase i, tailLen K i * tailLen K j
          ≤ ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), tailLen K i * tailLen K j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun j _ _ => mul_nonneg (tailLen_mem_Icc K i).1 (tailLen_mem_Icc K j).1
        _ = A ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    linarith
  have hg_meas : Measurable g :=
    measurable_const.indicator
      ((Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet.diff hK.compact.isClosed.measurableSet)
  have hNg_ge : A / 4 ≤ ∫ x, N x * g x ∂(cubeProb (m + 2)) := by
    have hrew : (fun x => N x * g x) = fun x => ∑ i : Fin (m + 2), h i x * g x := by
      ext x; simp [N, Finset.sum_mul]
    have hint_ig : ∀ i : Fin (m + 2), Integrable (fun x => h i x * g x) (cubeProb (m + 2)) := fun i =>
      Integrable.of_bound ((hhm i).mul hg_meas).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        by_cases hi : x ∈ E i <;> by_cases hg' : x ∈ cube (m + 2) \ K <;> simp [h, g, hi, hg'])
    rw [hrew, integral_finset_sum_local Finset.univ _ fun i _ => hint_ig i]
    have hcoord : ∀ i : Fin (m + 2), tailLen K i / 4 ≤ ∫ x, h i x * g x ∂(cubeProb (m + 2)) := by
      intro i
      let S_i : Set (Space (m + 2)) := {x ∈ cube (m + 2) \ K | |x i| ∈ Ioc (1 - tailLen K i) 1}
      have hset_eq : (fun x => h i x * g x) = S_i.indicator (fun _ => (1 : ℝ)) := by
        ext x
        by_cases hx : x ∈ cube (m + 2) \ K
        · have hx1 : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 2) ▸ hx.1) i (mem_univ i))
          by_cases hgt : 1 - tailLen K i < |x i|
          · have hmem : x ∈ S_i := ⟨hx, ⟨hgt, hx1⟩⟩
            have hE : x ∈ E i := ⟨hx.1, hgt⟩
            rw [indicator_of_mem hmem]; simp [h, g, hE, hx]
          · have hnot : x ∉ S_i := fun h' => hgt h'.2.1
            have hE : x ∉ E i := fun h' => hgt h'.2
            rw [indicator_of_notMem hnot]; simp [h, hE]
        · have hnot : x ∉ S_i := fun h' => hx h'.1
          rw [indicator_of_notMem hnot]; simp [g, hx]
      have hmeas_s : MeasurableSet S_i :=
        ((Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet.diff hK.compact.isClosed.measurableSet).inter
          (measurableSet_Ioc.preimage (continuous_abs.comp (continuous_apply i)).measurable)
      rw [hset_eq, integral_indicator hmeas_s, setIntegral_const, smul_eq_mul, mul_one]
      have hsubQ : S_i ⊆ cube (m + 2) := fun _ hx => hx.1.1
      have hvol_eq : (cubeProb (m + 2)).real S_i = volFrac S_i := by
        unfold cubeProb volFrac vol
        rw [Measure.real, Measure.real, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          Measure.restrict_apply hmeas_s, inter_eq_left.mpr hsubQ, ENNReal.toReal_mul,
          ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]
      rw [hvol_eq, volFrac_diff_abs_coord hK i measurableSet_Ioc
        (fun t ht => ⟨lt_of_le_of_lt (by linarith [(tailLen_mem_Icc K i).2]) ht.1, ht.2⟩)]
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hconst : (∫ _t in Ioo (1 - tailLen K i) 1, (1 / 4 : ℝ)) = tailLen K i / 4 := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith [(tailLen_mem_Icc K i).1])]
        ring
      rw [← hconst]
      have hintQ : IntegrableOn (fun t => 1 - sliceQ K i t) (Ioo (1 - tailLen K i) 1) volume := by
        have : IsFiniteMeasure (volume.restrict (Ioo (1 - tailLen K i) 1)) := ⟨by simp⟩
        exact (integrable_const 1).sub
          (Integrable.of_bound (measurable_sliceQ hK.toConvexBody i).aestronglyMeasurable 1
            (Eventually.of_forall fun t => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sliceQ_nonneg K i t)]; exact sliceQ_le_one K i t))
      exact setIntegral_mono_on (integrableOn_const (hs := by simp)) hintQ measurableSet_Ioo
        fun t ht => by linarith [sliceQ_lt_of_gt_one_sub_tailLen K i ht.1 ht.2]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcoord i
    rwa [← Finset.sum_div] at hsum
  have hg2_val : (∫ x, g x ^ 2 ∂(cubeProb (m + 2))) = a := by
    have hsq : (fun x => g x ^ 2) = g := by
      ext x; by_cases hx : x ∈ cube (m + 2) \ K <;> simp [g, hx]
    rw [hsq]
    have hms : MeasurableSet (cube (m + 2) \ K) :=
      (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet.diff hK.compact.isClosed.measurableSet
    rw [integral_indicator hms, setIntegral_const, smul_eq_mul, mul_one]
    unfold cubeProb a volFrac vol
    rw [Measure.real, Measure.real, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hms,
      inter_eq_left.mpr sdiff_subset, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]
  have hN2_int : Integrable (fun x => N x ^ 2) (cubeProb (m + 2)) := by
    rw [hN2_rew]
    exact integrable_finset_sum_local Finset.univ _ fun i _ =>
      integrable_finset_sum_local Finset.univ _ fun j _ =>
        Integrable.of_bound ((hhm i).mul (hhm j)).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
          by_cases hi : x ∈ E i <;> by_cases hj : x ∈ E j <;> simp [h, hi, hj])
  have hg2_int : Integrable (fun x => g x ^ 2) (cubeProb (m + 2)) :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      by_cases hx : x ∈ cube (m + 2) \ K <;> simp [g, hx])
  have hNg_int : Integrable (fun x => N x * g x) (cubeProb (m + 2)) := by
    have hrew : (fun x => N x * g x) = fun x => ∑ i : Fin (m + 2), h i x * g x := by
      ext x; simp [N, Finset.sum_mul]
    rw [hrew]
    exact integrable_finset_sum_local Finset.univ _ fun i _ =>
      Integrable.of_bound ((hhm i).mul hg_meas).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        by_cases hi : x ∈ E i <;> by_cases hg' : x ∈ cube (m + 2) \ K <;> simp [h, g, hi, hg'])
  have hcs := cauchy_schwarz_integral hN2_int hg2_int hNg_int
  rw [hg2_val] at hcs
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ => (tailLen_mem_Icc K i).1
  have ha_nn : 0 ≤ a := div_nonneg ENNReal.toReal_nonneg (by positivity)
  have hsq : (A / 4) ^ 2 ≤ (A + A ^ 2) * a := by
    calc (A / 4) ^ 2 ≤ (∫ x, N x * g x ∂(cubeProb (m + 2))) ^ 2 := by nlinarith
      _ ≤ (∫ x, N x ^ 2 ∂(cubeProb (m + 2))) * a := hcs
      _ ≤ (A + A ^ 2) * a := mul_le_mul_of_nonneg_right hN2_le ha_nn
  rcases eq_or_lt_of_le hA_nn with hA0 | hApos
  · rw [← hA0]; linarith
  · nlinarith

/-- Per-coordinate excess volume `b_i = v({x ∈ K | |x_i| > 1})`. -/
private def coordExcess {m : ℕ} (K : Set (Space (m + 2))) (i : Fin (m + 2)) : ℝ :=
  volFrac {x ∈ K | 1 < |x i|}

/-- Per-coordinate scale parameter `α_i = ℓ_i + 4 * b_i`. -/
private def coordAlpha {m : ℕ} (K : Set (Space (m + 2))) (i : Fin (m + 2)) : ℝ :=
  tailLen K i + 4 * coordExcess K i

private lemma coordExcess_eq_integral {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (i : Fin (m + 2)) :
    coordExcess K i = ∫ t in Ioi (1 : ℝ), sliceV K i t := by
  simpa [coordExcess] using
    volFrac_inter_abs_coord hK i measurableSet_Ioi (fun _ ht => lt_trans zero_lt_one ht)

private lemma coordExcess_nonneg {m : ℕ} (K : Set (Space (m + 2))) (i : Fin (m + 2)) :
    0 ≤ coordExcess K i := div_nonneg ENNReal.toReal_nonneg (by positivity)

private lemma coordAlpha_nonneg {m : ℕ} (K : Set (Space (m + 2))) (i : Fin (m + 2)) :
    0 ≤ coordAlpha K i :=
  add_nonneg (tailLen_mem_Icc K i).1 (mul_nonneg (by norm_num) (coordExcess_nonneg K i))

/-- If `b_i = 0`, then `sliceV K i (1 + t) = 0` for all `t > 0`. -/
private lemma sliceV_eq_zero_of_excess_zero {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (i : Fin (m + 2)) (hb0 : coordExcess K i = 0) {t : ℝ} (ht : 0 < t) :
    sliceV K i (1 + t) = 0 := by
  have hint := (integrable_sliceV hK.toConvexBody i).integrableOn (s := Ioi (1 : ℝ))
  have h1 : t * sliceV K i (1 + t) ≤ ∫ s in Ioc 1 (1 + t), sliceV K i s := by
    have hconst : (∫ _s in Ioc 1 (1 + t), sliceV K i (1 + t)) = t * sliceV K i (1 + t) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]; ring
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := by simp))
      (integrable_sliceV hK.toConvexBody i).integrableOn measurableSet_Ioc
      fun s hs => sliceV_antitoneOn hK i (show (0 : ℝ) ≤ s by linarith [hs.1])
        (show (0 : ℝ) ≤ 1 + t by linarith) hs.2
  have h2 : (∫ s in Ioc 1 (1 + t), sliceV K i s) ≤ ∫ s in Ioi (1 : ℝ), sliceV K i s :=
    setIntegral_mono_set hint (Eventually.of_forall fun s => sliceV_nonneg K i s)
      (Eventually.of_forall fun _ hs => hs.1)
  rw [← coordExcess_eq_integral hK i, hb0] at h2
  have hnn : 0 ≤ sliceV K i (1 + t) := sliceV_nonneg K i (1 + t)
  nlinarith

/-- For a symmetric convex body with `volFrac K ≤ 2`, `tailLen K i ≤ 1/2` and `b_i > 0`, we have `v_i(1 + t) ≤ 6 * exp(-t / α_i)` for `t > 0`. -/
private lemma sliceV_exp_tail {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (hvK : volFrac K ≤ 2) (i : Fin (m + 2))
    (hl : tailLen K i ≤ 1 / 2) (hb : 0 < coordExcess K i) {t : ℝ} (ht : 0 < t) :
    sliceV K i (1 + t) ≤ 6 * Real.exp (-t / coordAlpha K i) := by
  set b_i := coordExcess K i
  set l_i := tailLen K i
  set α_i := coordAlpha K i
  have hl0 : 0 ≤ l_i := (tailLen_mem_Icc K i).1
  have hα_pos : 0 < α_i := by change 0 < l_i + 4 * b_i; linarith
  have hexp1_lt3 : Real.exp 1 < 3 := exp_one_lt_three
  have hlog3_gt1 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp1_lt3
  by_cases htsmall : t ≤ 4 * b_i
  · have hratio : t / α_i ≤ 1 := (div_le_one hα_pos).mpr (by change t ≤ l_i + 4 * b_i; linarith)
    have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-t / α_i) := by
      calc (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := by
            rw [one_div]; exact inv_anti₀ (Real.exp_pos 1) hexp1_lt3.le
        _ = Real.exp (-1) := (Real.exp_neg 1).symm
        _ ≤ Real.exp (-t / α_i) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    have hv_le2 : sliceV K i (1 + t) ≤ 2 := by
      calc sliceV K i (1 + t) ≤ sliceV K i 1 :=
            sliceV_antitoneOn hK i (by norm_num) (show (0 : ℝ) ≤ 1 + t by linarith) (by linarith)
        _ ≤ volFrac K / 1 := sliceV_le_volFrac_div hK i zero_lt_one
        _ ≤ 2 := by simpa using hvK
    linarith
  push Not at htsmall
  rcases eq_or_lt_of_le (sliceV_nonneg K i (1 + t)) with hv0 | hv_pos
  · rw [← hv0]; positivity
  have hvu : sliceV K i (1 + 4 * b_i) ≤ 1 / 4 := by
    have h1 : 4 * b_i * sliceV K i (1 + 4 * b_i) ≤ ∫ s in Ioc 1 (1 + 4 * b_i), sliceV K i s := by
      have hconst : (∫ _s in Ioc 1 (1 + 4 * b_i), sliceV K i (1 + 4 * b_i)) =
          4 * b_i * sliceV K i (1 + 4 * b_i) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]; ring
      rw [← hconst]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (integrable_sliceV hK.toConvexBody i).integrableOn measurableSet_Ioc
        fun s hs => sliceV_antitoneOn hK i (show (0 : ℝ) ≤ s by linarith [hs.1])
          (show (0 : ℝ) ≤ 1 + 4 * b_i by linarith) hs.2
    have h2 : (∫ s in Ioc 1 (1 + 4 * b_i), sliceV K i s) ≤ b_i := by
      change (∫ s in Ioc 1 (1 + 4 * b_i), sliceV K i s) ≤ coordExcess K i
      rw [coordExcess_eq_integral hK i]
      exact setIntegral_mono_set (integrable_sliceV hK.toConvexBody i).integrableOn
        (Eventually.of_forall fun s => sliceV_nonneg K i s)
        (Eventually.of_forall fun _ hs => hs.1)
    nlinarith
  have hsec : ∀ δ : ℝ, 0 < δ → δ < 1 - l_i →
      Real.log (sliceV K i (1 + t)) ≤ Real.log (3 / 4) - Real.log 3 * t / (α_i + δ) := by
    intro δ hδ0 hδ1
    set s := 1 - l_i - δ
    set u := 1 + 4 * b_i
    set w := 1 + t
    have hs0 : 0 < s := by linarith
    have hsl : s < 1 - l_i := by linarith
    have hvs : (3 / 4 : ℝ) ≤ sliceV K i s :=
      le_trans (sliceQ_ge_of_lt_one_sub_tailLen hK i hs0 hsl) (sliceQ_le_sliceV hK.toConvexBody i s)
    have hsu : 0 < u - s := by
      change 0 < (1 + 4 * b_i) - (1 - l_i - δ); linarith
    have huw : u < w := by dsimp only [u, w]; linarith
    have hsw : 0 < w - s := by linarith
    set θ : ℝ := (u - s) / (w - s)
    have hθ0 : 0 < θ := div_pos hsu hsw
    have hθ1 : θ < 1 := (div_lt_one hsw).mpr (by linarith)
    have hcomb : (1 - θ) * s + θ * w = u := by
      dsimp only [θ]; field_simp [hsw.ne']; ring
    have hlc := sliceV_logConcave hK.toConvexBody i s w θ hθ0 hθ1
    rw [hcomb] at hlc
    have hpow : (3 / 4 : ℝ) ^ (1 - θ) * sliceV K i w ^ θ ≤ 1 / 4 := by
      calc (3 / 4 : ℝ) ^ (1 - θ) * sliceV K i w ^ θ
          ≤ sliceV K i s ^ (1 - θ) * sliceV K i w ^ θ :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (by norm_num) hvs (by linarith))
              (Real.rpow_nonneg hv_pos.le _)
        _ ≤ sliceV K i u := hlc
        _ ≤ 1 / 4 := hvu
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by norm_num : (0 : ℝ) < 3 / 4),
      Real.log_rpow hv_pos] at hlog
    have hlog_diff : Real.log (1 / 4 : ℝ) - Real.log (3 / 4 : ℝ) = -Real.log 3 := by
      rw [← Real.log_div (by norm_num) (by norm_num), show (1 / 4 : ℝ) / (3 / 4) = (3 : ℝ)⁻¹ by norm_num,
        Real.log_inv]
    have hstep1 : θ * Real.log (sliceV K i w) ≤ θ * Real.log (3 / 4) - Real.log 3 := by linarith
    have hstep2 : Real.log (sliceV K i w) ≤ Real.log (3 / 4) - Real.log 3 / θ := by
      have : θ * Real.log (sliceV K i w) ≤ θ * (Real.log (3 / 4) - Real.log 3 / θ) := by
        rw [mul_sub, mul_div_cancel₀ _ hθ0.ne']; exact hstep1
      exact le_of_mul_le_mul_left this hθ0
    have htheta_inv : Real.log 3 / θ = Real.log 3 * (w - s) / (u - s) := by
      dsimp only [θ]; field_simp [hsu.ne', hsw.ne']
    have hus_eq : u - s = α_i + δ := by
      change (1 + 4 * b_i) - (1 - l_i - δ) = (l_i + 4 * b_i) + δ; ring
    have hws_ge : t ≤ w - s := by dsimp only [w, s]; linarith
    have hfrac : Real.log 3 * t / (α_i + δ) ≤ Real.log 3 * (w - s) / (u - s) := by
      rw [hus_eq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hws_ge (by linarith)) (by linarith)
    linarith
  have hlog_lim : Real.log (sliceV K i (1 + t)) ≤ Real.log (3 / 4) - Real.log 3 * t / α_i := by
    let δseq : ℕ → ℝ := fun k => (1 - l_i) / ((k : ℝ) + 2)
    have hδ_tend : Tendsto δseq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrhs_tend : Tendsto (fun k : ℕ => Real.log (3 / 4) - Real.log 3 * t / (α_i + δseq k))
        atTop (𝓝 (Real.log (3 / 4) - Real.log 3 * t / α_i)) := by
      have hden : Tendsto (fun k : ℕ => α_i + δseq k) atTop (𝓝 α_i) := by
        simpa using tendsto_const_nhds.add hδ_tend
      exact tendsto_const_nhds.sub (tendsto_const_nhds.div hden hα_pos.ne')
    refine ge_of_tendsto hrhs_tend (Eventually.of_forall fun k => ?_)
    have h1l_pos : 0 < 1 - l_i := by linarith
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact hsec (δseq k) (div_pos h1l_pos (by positivity))
      ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))
  have hlog_le : Real.log (sliceV K i (1 + t)) ≤ Real.log (3 / 4) + (-t / α_i) := by
    have : t / α_i ≤ Real.log 3 * t / α_i :=
      div_le_div_of_nonneg_right (by nlinarith) hα_pos.le
    rw [neg_div]; linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log hv_pos, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 4)] at hexp
  nlinarith [Real.exp_pos (-t / α_i)]

/-! ### Section 3: Joint excesses and `∑_i α_i ≤ 72 * e` -/

/-- Embedding `(t, y, w) ∈ ℝ × ℝ × ℝ^m` into `ℝ^{m+2}` at coordinates `i` and `j` (`i ≠ j`). -/
private def embedPair {m : ℕ} (i j : Fin (m + 2)) (hij : i ≠ j)
    (t y : ℝ) (w : Space m) : Space (m + 2) :=
  i.insertNth (α := fun _ => ℝ) t
    ((Fin.exists_succAbove_eq hij.symm).choose.insertNth (α := fun _ => ℝ) y w)

private lemma embedPair_symm {m : ℕ} (i j : Fin (m + 2)) (hij : i ≠ j)
    (t y : ℝ) (w : Space m) :
    embedPair i j hij t y w = embedPair j i hij.symm y t w :=
  insertNth_comm_ne hij (Fin.exists_succAbove_eq hij.symm).choose_spec
    (Fin.exists_succAbove_eq hij).choose_spec t y w

private lemma embedPair_eq_equiv {m : ℕ} (i j : Fin (m + 2)) (hij : i ≠ j)
    (t y : ℝ) (w : Space m) :
    embedPair i j hij t y w =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm
        (t, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ)
          (Fin.exists_succAbove_eq hij.symm).choose).symm (y, w)) := rfl

private lemma embedPair_neg {m : ℕ} (i j : Fin (m + 2)) (hij : i ≠ j)
    (t y : ℝ) (w : Space m) :
    embedPair i j hij (-t) (-y) (-w) = -(embedPair i j hij t y w) := by
  let j' := (Fin.exists_succAbove_eq hij.symm).choose
  ext k
  by_cases hki : k = i
  · subst hki; simp [embedPair]
  · obtain ⟨k₁, rfl⟩ := Fin.exists_succAbove_eq hki
    by_cases hk₁ : k₁ = j'
    · subst hk₁; simp [embedPair, j']
    · obtain ⟨k₂, rfl⟩ := Fin.exists_succAbove_eq hk₁
      simp [embedPair, j']

private lemma embedPair_combo {m : ℕ} (i j : Fin (m + 2)) (hij : i ≠ j)
    (t₁ t₂ y₁ y₂ : ℝ) (w₁ w₂ : Space m) :
    embedPair i j hij ((t₁ + t₂) / 2) ((y₁ + y₂) / 2) ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) =
      (1 / 2 : ℝ) • embedPair i j hij t₁ y₁ w₁ + (1 / 2 : ℝ) • embedPair i j hij t₂ y₂ w₂ := by
  let j' := (Fin.exists_succAbove_eq hij.symm).choose
  ext k
  by_cases hki : k = i
  · subst hki; simp [embedPair]; ring
  · obtain ⟨k₁, rfl⟩ := Fin.exists_succAbove_eq hki
    by_cases hk₁ : k₁ = j'
    · subst hk₁; simp [embedPair, j']; ring
    · obtain ⟨k₂, rfl⟩ := Fin.exists_succAbove_eq hk₁
      simp [embedPair, j']

/-- Normalized `(n - 2)`-dimensional slice volume `f_{ij}(t, y)` at `x_i = t, x_j = y`. -/
private def sliceF {m : ℕ} (K : Set (Space (m + 2))) (i j : Fin (m + 2)) (hij : i ≠ j)
    (t y : ℝ) : ℝ :=
  vol {w : Space m | embedPair i j hij t y w ∈ K} / (2 : ℝ) ^ m

/-- Restricted `(n - 2)`-dimensional slice volume `g_{ij}(t, y)` with remaining coords in `Q_m`. -/
private def sliceG {m : ℕ} (K : Set (Space (m + 2))) (i j : Fin (m + 2)) (hij : i ≠ j)
    (t y : ℝ) : ℝ :=
  vol {w : Space m | w ∈ cube m ∧ embedPair i j hij t y w ∈ K} / (2 : ℝ) ^ m

private lemma sliceF_nonneg {m : ℕ} (K : Set (Space (m + 2))) (i j : Fin (m + 2)) (hij : i ≠ j)
    (t y : ℝ) : 0 ≤ sliceF K i j hij t y := div_nonneg ENNReal.toReal_nonneg (by positivity)

private lemma sliceG_nonneg {m : ℕ} (K : Set (Space (m + 2))) (i j : Fin (m + 2)) (hij : i ≠ j)
    (t y : ℝ) : 0 ≤ sliceG K i j hij t y := div_nonneg ENNReal.toReal_nonneg (by positivity)

private lemma sliceG_le_one {m : ℕ} (K : Set (Space (m + 2))) (i j : Fin (m + 2)) (hij : i ≠ j)
    (t y : ℝ) : sliceG K i j hij t y ≤ 1 := by
  unfold sliceG vol
  rw [div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  have hsub : {w : Space m | w ∈ cube m ∧ embedPair i j hij t y w ∈ K} ⊆ cube m := fun _ hw => hw.1
  have hle : volume.real {w : Space m | w ∈ cube m ∧ embedPair i j hij t y w ∈ K} ≤ vol (cube m) := by
    unfold vol
    exact ENNReal.toReal_mono (Witnesses.cube_symmBody m).compact.measure_lt_top.ne (measure_mono hsub)
  rwa [Witnesses.vol_cube] at hle

private lemma sliceF_symm {m : ℕ} (K : Set (Space (m + 2))) (i j : Fin (m + 2)) (hij : i ≠ j)
    (t y : ℝ) : sliceF K i j hij t y = sliceF K j i hij.symm y t := by
  unfold sliceF
  congr 2; ext w; simp [embedPair_symm i j hij]

private lemma sliceF_even {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (i j : Fin (m + 2)) (hij : i ≠ j) (t y : ℝ) :
    sliceF K i j hij (-t) (-y) = sliceF K i j hij t y := by
  unfold sliceF vol
  congr 1
  have hpre : {w : Space m | embedPair i j hij (-t) (-y) w ∈ K} =
      Neg.neg ⁻¹' {w : Space m | embedPair i j hij t y w ∈ K} := by
    ext w
    have h1 : embedPair i j hij (-t) (-y) w = -(embedPair i j hij t y (-w)) := by
      simpa using embedPair_neg i j hij t y (-w)
    simp only [mem_ofPred_eq, mem_preimage, h1]
    exact ⟨fun h => by simpa using hK.symm _ h, hK.symm _⟩
  rw [hpre, Measure.real, Measure.real, Measure.measure_preimage_neg]

private lemma sliceF_measure_lt_top {m : ℕ} {K : Set (Space (m + 2))} (hK : ConvexBody K)
    (i j : Fin (m + 2)) (hij : i ≠ j) (t y : ℝ) :
    volume {w : Space m | embedPair i j hij t y w ∈ K} < ∞ := by
  obtain ⟨M, hM⟩ := hK.compact.isBounded.subset_closedBall 0
  have hsub : {w : Space m | embedPair i j hij t y w ∈ K} ⊆ Metric.closedBall (0 : Space m) M := by
    intro w hw
    have hmem := hM hw
    rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
    let j' := (Fin.exists_succAbove_eq hij.symm).choose
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg (embedPair i j hij t y w))).mpr (fun k => ?_) |>.trans hmem
    have := norm_le_pi_norm (embedPair i j hij t y w) (i.succAbove (j'.succAbove k))
    have heq : (embedPair i j hij t y w) (i.succAbove (j'.succAbove k)) = w k := by
      simp [embedPair, j']
    rwa [heq] at this
  exact (measure_mono hsub).trans_lt (isCompact_closedBall (0 : Space m) M).measure_lt_top

/-- `sliceV K i s = (1 / 2) * ∫ y, sliceF K i j hij s y`. -/
private lemma sliceV_eq_integral_sliceF {m : ℕ} {K : Set (Space (m + 2))} (hK : ConvexBody K)
    (i j : Fin (m + 2)) (hij : i ≠ j) (s : ℝ) :
    sliceV K i s = (1 / 2 : ℝ) * ∫ y : ℝ, sliceF K i j hij s y := by
  let j' := (Fin.exists_succAbove_eq hij.symm).choose
  let e_i := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
  let e_j := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j'
  have hmp : MeasurePreserving e_j volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) j'
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  let S : Set (Space (m + 1)) := {u | e_i.symm (s, u) ∈ K}
  have hSm : MeasurableSet S := hKm.preimage (e_i.symm.measurable.comp measurable_prodMk_left)
  have hind_eq : ∀ y : ℝ, (fun w : Space m => S.indicator (fun _ => (1 : ℝ≥0∞)) (e_j.symm (y, w))) =
      {w : Space m | embedPair i j hij s y w ∈ K}.indicator (fun _ => (1 : ℝ≥0∞)) := by
    intro y; ext w
    have hiff : e_j.symm (y, w) ∈ S ↔ embedPair i j hij s y w ∈ K := Iff.rfl
    by_cases hw : embedPair i j hij s y w ∈ K
    · rw [indicator_of_mem (hiff.mpr hw), indicator_of_mem (show w ∈ {w | embedPair i j hij s y w ∈ K} from hw)]
    · rw [indicator_of_notMem (mt hiff.mp hw), indicator_of_notMem (show w ∉ {w | embedPair i j hij s y w ∈ K} from hw)]
  have hm_f : Measurable (fun y : ℝ => sliceF K i j hij s y) := by
    have hfun : (fun y : ℝ => sliceF K i j hij s y) = fun y =>
        (∫⁻ w : Space m, S.indicator (fun _ => (1 : ℝ≥0∞)) (e_j.symm (y, w))).toReal / (2 : ℝ) ^ m := by
      ext y; unfold sliceF vol
      have hms : MeasurableSet {w : Space m | embedPair i j hij s y w ∈ K} :=
        hSm.preimage (e_j.symm.measurable.comp measurable_prodMk_left)
      rw [hind_eq y, lintegral_indicator hms, lintegral_one, Measure.restrict_apply_univ]; rfl
    rw [hfun]
    exact (((measurable_const.indicator hSm).comp e_j.symm.measurable).lintegral_prod_right'.ennreal_toReal).div_const _
  have hlint : volume S = ∫⁻ y : ℝ, ENNReal.ofReal ((2 : ℝ) ^ m * sliceF K i j hij s y) := by
    have h1 : volume S = ∫⁻ u, S.indicator (fun _ => (1 : ℝ≥0∞)) u := by
      rw [lintegral_indicator hSm, lintegral_one, Measure.restrict_apply_univ]
    rw [h1, ← hmp.symm.lintegral_comp_emb e_j.symm.measurableEmbedding, Measure.volume_eq_prod,
      lintegral_prod (fun p : ℝ × Space m => S.indicator (fun _ => (1 : ℝ≥0∞)) (e_j.symm p))
        ((measurable_const.indicator hSm).comp e_j.symm.measurable).aemeasurable]
    refine lintegral_congr fun y => ?_
    have hms : MeasurableSet {w : Space m | embedPair i j hij s y w ∈ K} :=
      hSm.preimage (e_j.symm.measurable.comp measurable_prodMk_left)
    rw [hind_eq y, lintegral_indicator hms, lintegral_one, Measure.restrict_apply_univ]
    unfold sliceF vol
    rw [Measure.real, mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ m ≠ 0),
      ENNReal.ofReal_toReal (sliceF_measure_lt_top hK i j hij s y).ne]
  have hint_eq : (∫ y : ℝ, (2 : ℝ) ^ m * sliceF K i j hij s y) = vol S := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y => mul_nonneg (by positivity) (sliceF_nonneg K i j hij s y))
      (measurable_const.mul hm_f).aestronglyMeasurable, ← hlint]
    rfl
  rw [integral_const_mul] at hint_eq
  unfold sliceV
  change vol S / (2 : ℝ) ^ (m + 1) = _
  rw [← hint_eq, pow_succ]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  field_simp [h2pos.ne']

/-- `sliceQ K i s = (1 / 2) * ∫ y ∈ [-1, 1], sliceG K i j hij s y`. -/
private lemma sliceQ_eq_integral_sliceG {m : ℕ} {K : Set (Space (m + 2))} (hK : ConvexBody K)
    (i j : Fin (m + 2)) (hij : i ≠ j) (s : ℝ) :
    sliceQ K i s = (1 / 2 : ℝ) * ∫ y in Icc (-1 : ℝ) 1, sliceG K i j hij s y := by
  let j' := (Fin.exists_succAbove_eq hij.symm).choose
  let e_i := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
  let e_j := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j'
  have hmp : MeasurePreserving e_j volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) j'
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hQm1 : MeasurableSet (cube (m + 1)) := (Witnesses.cube_symmBody (m + 1)).compact.isClosed.measurableSet
  let S : Set (Space (m + 1)) := {u | u ∈ cube (m + 1) ∧ e_i.symm (s, u) ∈ K}
  have hSm : MeasurableSet S := hQm1.inter (hKm.preimage (e_i.symm.measurable.comp measurable_prodMk_left))
  have hmem_Q : ∀ (y : ℝ) (w : Space m), e_j.symm (y, w) ∈ cube (m + 1) ↔
      y ∈ Icc (-1 : ℝ) 1 ∧ w ∈ cube m := by
    intro y w
    constructor
    · intro h
      have h' : ∀ k : Fin (m + 1), e_j.symm (y, w) k ∈ Icc (-1 : ℝ) 1 := by
        rw [Witnesses.cube_eq_pi, mem_univ_pi] at h; exact h
      refine ⟨by simpa [e_j] using h' j', ?_⟩
      rw [Witnesses.cube_eq_pi, mem_univ_pi]
      intro k; simpa [e_j] using h' (j'.succAbove k)
    · rintro ⟨hy, hw⟩
      have hw' : ∀ k : Fin m, w k ∈ Icc (-1 : ℝ) 1 := by
        rw [Witnesses.cube_eq_pi, mem_univ_pi] at hw; exact hw
      rw [Witnesses.cube_eq_pi, mem_univ_pi]
      intro k
      by_cases hk : k = j'
      · subst hk; simpa [e_j] using hy
      · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
        simpa [e_j] using hw' k'
  have hm_g : Measurable (fun y : ℝ => sliceG K i j hij s y) := by
    have hQm : MeasurableSet (cube m) := (Witnesses.cube_symmBody m).compact.isClosed.measurableSet
    have hSp : MeasurableSet {p : ℝ × Space m | p.2 ∈ cube m ∧ embedPair i j hij s p.1 p.2 ∈ K} :=
      (hQm.preimage measurable_snd).inter
        (hKm.preimage (e_i.symm.measurable.comp (measurable_const.prodMk e_j.symm.measurable)))
    have hfun : (fun y : ℝ => sliceG K i j hij s y) = fun y =>
        (∫⁻ w : Space m, {p : ℝ × Space m | p.2 ∈ cube m ∧ embedPair i j hij s p.1 p.2 ∈ K}.indicator
          (fun _ => (1 : ℝ≥0∞)) (y, w)).toReal / (2 : ℝ) ^ m := by
      ext y; unfold sliceG vol
      have hms : MeasurableSet {w : Space m | w ∈ cube m ∧ embedPair i j hij s y w ∈ K} :=
        hQm.inter (hKm.preimage (e_i.symm.measurable.comp
          (measurable_const.prodMk (e_j.symm.measurable.comp measurable_prodMk_left))))
      have hind : (fun w : Space m =>
          {p : ℝ × Space m | p.2 ∈ cube m ∧ embedPair i j hij s p.1 p.2 ∈ K}.indicator
            (fun _ => (1 : ℝ≥0∞)) (y, w)) =
          {w : Space m | w ∈ cube m ∧ embedPair i j hij s y w ∈ K}.indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext w; by_cases hw : w ∈ cube m ∧ embedPair i j hij s y w ∈ K <;> simp [hw]
      rw [hind, lintegral_indicator hms, lintegral_one, Measure.restrict_apply_univ]; rfl
    rw [hfun]
    exact ((measurable_const.indicator hSp).lintegral_prod_right'.ennreal_toReal).div_const _
  have hlint : volume S = ∫⁻ y in Icc (-1 : ℝ) 1, ENNReal.ofReal ((2 : ℝ) ^ m * sliceG K i j hij s y) := by
    have h1 : volume S = ∫⁻ u, S.indicator (fun _ => (1 : ℝ≥0∞)) u := by
      rw [lintegral_indicator hSm, lintegral_one, Measure.restrict_apply_univ]
    rw [h1, ← hmp.symm.lintegral_comp_emb e_j.symm.measurableEmbedding, Measure.volume_eq_prod,
      lintegral_prod (fun p : ℝ × Space m => S.indicator (fun _ => (1 : ℝ≥0∞)) (e_j.symm p))
        ((measurable_const.indicator hSm).comp e_j.symm.measurable).aemeasurable]
    have hinner : ∀ y : ℝ,
        (∫⁻ w : Space m, S.indicator (fun _ => (1 : ℝ≥0∞)) (e_j.symm (y, w))) =
          (Icc (-1 : ℝ) 1).indicator (fun z => ENNReal.ofReal ((2 : ℝ) ^ m * sliceG K i j hij s z)) y := by
      intro y
      by_cases hy : y ∈ Icc (-1 : ℝ) 1
      · rw [indicator_of_mem hy]
        have hQm : MeasurableSet (cube m) := (Witnesses.cube_symmBody m).compact.isClosed.measurableSet
        have hms : MeasurableSet {w : Space m | w ∈ cube m ∧ embedPair i j hij s y w ∈ K} :=
          hQm.inter (hKm.preimage (e_i.symm.measurable.comp
            (measurable_const.prodMk (e_j.symm.measurable.comp measurable_prodMk_left))))
        have hind : (fun w : Space m => S.indicator (fun _ => (1 : ℝ≥0∞)) (e_j.symm (y, w))) =
            {w : Space m | w ∈ cube m ∧ embedPair i j hij s y w ∈ K}.indicator (fun _ => (1 : ℝ≥0∞)) := by
          ext w
          have hiff : e_j.symm (y, w) ∈ S ↔ w ∈ cube m ∧ embedPair i j hij s y w ∈ K := by
            simp only [S, mem_ofPred_eq, hmem_Q, hy, true_and, embedPair_eq_equiv, e_i, e_j, j']
          by_cases hw : w ∈ cube m ∧ embedPair i j hij s y w ∈ K
          · rw [indicator_of_mem (hiff.mpr hw), indicator_of_mem hw]
          · rw [indicator_of_notMem (mt hiff.mp hw), indicator_of_notMem hw]
        have hsub : {w : Space m | w ∈ cube m ∧ embedPair i j hij s y w ∈ K} ⊆ cube m := fun _ hw => hw.1
        have hfin : volume {w : Space m | w ∈ cube m ∧ embedPair i j hij s y w ∈ K} < ∞ :=
          (measure_mono hsub).trans_lt (Witnesses.cube_symmBody m).compact.measure_lt_top
        rw [hind, lintegral_indicator hms, lintegral_one, Measure.restrict_apply_univ]
        unfold sliceG vol
        rw [Measure.real, mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ m ≠ 0), ENNReal.ofReal_toReal hfin.ne]
      · rw [indicator_of_notMem hy]
        have hzero : (fun w : Space m => S.indicator (fun _ => (1 : ℝ≥0∞)) (e_j.symm (y, w))) = 0 := by
          ext w
          have : e_j.symm (y, w) ∉ S := fun h => hy ((hmem_Q y w).mp h.1).1
          simp [this]
        rw [hzero]; exact lintegral_zero
    simp_rw [hinner]
    rw [lintegral_indicator measurableSet_Icc]
  have hint_eq : (∫ y in Icc (-1 : ℝ) 1, (2 : ℝ) ^ m * sliceG K i j hij s y) = vol S := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y => mul_nonneg (by positivity) (sliceG_nonneg K i j hij s y))
      (measurable_const.mul hm_g).aestronglyMeasurable.restrict, ← hlint]
    rfl
  rw [integral_const_mul] at hint_eq
  unfold sliceQ
  change vol S / (2 : ℝ) ^ (m + 1) = _
  rw [← hint_eq, pow_succ]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  field_simp [h2pos.ne']

/-- Joint slice bound: `√(f_{ij}(t, y)) ≤ (8 / 3) * v_i((t + s) / 2)` for `0 < s < 1 - ℓ_i`. -/
private lemma sqrt_sliceF_le_sliceV {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (i j : Fin (m + 2)) (hij : i ≠ j) {s : ℝ} (hs0 : 0 < s) (hsl : s < 1 - tailLen K i)
    (t y : ℝ) :
    Real.sqrt (sliceF K i j hij t y) ≤ (8 / 3 : ℝ) * sliceV K i ((t + s) / 2) := by
  let j' := (Fin.exists_succAbove_eq hij.symm).choose
  let e_i := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
  let e_j := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j'
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hQm : MeasurableSet (cube m) := (Witnesses.cube_symmBody m).compact.isClosed.measurableSet
  have hpt : ∀ z : ℝ, Real.sqrt (sliceF K i j hij t y) * Real.sqrt (sliceG K i j hij s z) ≤
      sliceF K i j hij ((t + s) / 2) ((y + z) / 2) := by
    intro z
    let A : Set (Space m) := {w | embedPair i j hij t y w ∈ K}
    let B : Set (Space m) := {w | w ∈ cube m ∧ embedPair i j hij s z w ∈ K}
    let C : Set (Space m) := {w | embedPair i j hij ((t + s) / 2) ((y + z) / 2) w ∈ K}
    have hAm : MeasurableSet A :=
      hKm.preimage (e_i.symm.measurable.comp
        (measurable_const.prodMk (e_j.symm.measurable.comp measurable_prodMk_left)))
    have hBm : MeasurableSet B :=
      hQm.inter (hKm.preimage (e_i.symm.measurable.comp
        (measurable_const.prodMk (e_j.symm.measurable.comp measurable_prodMk_left))))
    have hCm : MeasurableSet C :=
      hKm.preimage (e_i.symm.measurable.comp
        (measurable_const.prodMk (e_j.symm.measurable.comp measurable_prodMk_left)))
    have hPL := PDE.PrekopaLeindlerProof.ennreal_vec m (l := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
      (f := A.indicator (fun _ => (1 : ℝ≥0∞)))
      (g := B.indicator (fun _ => (1 : ℝ≥0∞)))
      (k := C.indicator (fun _ => (1 : ℝ≥0∞)))
      (measurable_const.indicator hAm) (measurable_const.indicator hBm) (measurable_const.indicator hCm)
      (fun w₁ w₂ => by
        have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        rw [h12]
        by_cases hw₁ : w₁ ∈ A
        · by_cases hw₂ : w₂ ∈ B
          · have hmem : (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂ ∈ C := by
              show embedPair i j hij ((t + s) / 2) ((y + z) / 2) ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) ∈ K
              rw [embedPair_combo]
              exact hK.convex hw₁ hw₂.2 (by norm_num) (by norm_num) (by norm_num)
            rw [indicator_of_mem hw₁, indicator_of_mem hw₂, indicator_of_mem hmem]
            simp
          · rw [indicator_of_notMem hw₂]; simp
        · rw [indicator_of_notMem hw₁]; simp)
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12, lintegral_indicator hAm, lintegral_indicator hBm, lintegral_indicator hCm,
      lintegral_one, lintegral_one, lintegral_one,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at hPL
    have htoR := ENNReal.toReal_mono (sliceF_measure_lt_top hK.toConvexBody i j hij ((t + s) / 2) ((y + z) / 2)).ne hPL
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htoR
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    unfold sliceF sliceG vol
    rw [Measure.real, Measure.real, Measure.real, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.div_rpow ENNReal.toReal_nonneg h2pos.le, Real.div_rpow ENNReal.toReal_nonneg h2pos.le,
      div_mul_div_comm, ← Real.rpow_add h2pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    exact div_le_div_of_nonneg_right htoR h2pos.le
  have hq_ge : (3 / 2 : ℝ) ≤ ∫ z in Icc (-1 : ℝ) 1, sliceG K i j hij s z := by
    have h1 := sliceQ_ge_of_lt_one_sub_tailLen hK i hs0 hsl
    rw [sliceQ_eq_integral_sliceG hK.toConvexBody i j hij s] at h1
    linarith
  set f : ℝ → ℝ := fun u => sliceF K i j hij ((t + s) / 2) u
  have hm_f : Measurable f := by
    let S : Set (Space (m + 1)) := {u | e_i.symm ((t + s) / 2, u) ∈ K}
    have hSm : MeasurableSet S := hKm.preimage (e_i.symm.measurable.comp measurable_prodMk_left)
    have hfun : f = fun u =>
        (∫⁻ w : Space m, S.indicator (fun _ => (1 : ℝ≥0∞)) (e_j.symm (u, w))).toReal / (2 : ℝ) ^ m := by
      ext u; unfold f sliceF vol
      have hms : MeasurableSet {w : Space m | embedPair i j hij ((t + s) / 2) u w ∈ K} :=
        hSm.preimage (e_j.symm.measurable.comp measurable_prodMk_left)
      have hind : (fun w : Space m => S.indicator (fun _ => (1 : ℝ≥0∞)) (e_j.symm (u, w))) =
          {w : Space m | embedPair i j hij ((t + s) / 2) u w ∈ K}.indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext w
        have hiff : e_j.symm (u, w) ∈ S ↔ embedPair i j hij ((t + s) / 2) u w ∈ K := Iff.rfl
        by_cases hw : embedPair i j hij ((t + s) / 2) u w ∈ K
        · rw [indicator_of_mem (hiff.mpr hw), indicator_of_mem (show w ∈ {w | embedPair i j hij ((t + s) / 2) u w ∈ K} from hw)]
        · rw [indicator_of_notMem (mt hiff.mp hw), indicator_of_notMem (show w ∉ {w | embedPair i j hij ((t + s) / 2) u w ∈ K} from hw)]
      rw [hind, lintegral_indicator hms, lintegral_one, Measure.restrict_apply_univ]; rfl
    rw [hfun]
    exact (((measurable_const.indicator hSm).comp e_j.symm.measurable).lintegral_prod_right'.ennreal_toReal).div_const _
  have hm_g : Measurable (fun z : ℝ => sliceG K i j hij s z) := by
    have hSp : MeasurableSet {p : ℝ × Space m | p.2 ∈ cube m ∧ embedPair i j hij s p.1 p.2 ∈ K} :=
      (hQm.preimage measurable_snd).inter
        (hKm.preimage (e_i.symm.measurable.comp (measurable_const.prodMk e_j.symm.measurable)))
    have hfun : (fun z : ℝ => sliceG K i j hij s z) = fun z =>
        (∫⁻ w : Space m, {p : ℝ × Space m | p.2 ∈ cube m ∧ embedPair i j hij s p.1 p.2 ∈ K}.indicator
          (fun _ => (1 : ℝ≥0∞)) (z, w)).toReal / (2 : ℝ) ^ m := by
      ext z; unfold sliceG vol
      have hms : MeasurableSet {w : Space m | w ∈ cube m ∧ embedPair i j hij s z w ∈ K} :=
        hQm.inter (hKm.preimage (e_i.symm.measurable.comp
          (measurable_const.prodMk (e_j.symm.measurable.comp measurable_prodMk_left))))
      have hind : (fun w : Space m =>
          {p : ℝ × Space m | p.2 ∈ cube m ∧ embedPair i j hij s p.1 p.2 ∈ K}.indicator
            (fun _ => (1 : ℝ≥0∞)) (z, w)) =
          {w : Space m | w ∈ cube m ∧ embedPair i j hij s z w ∈ K}.indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext w; by_cases hw : w ∈ cube m ∧ embedPair i j hij s z w ∈ K <;> simp [hw]
      rw [hind, lintegral_indicator hms, lintegral_one, Measure.restrict_apply_univ]; rfl
    rw [hfun]
    exact ((measurable_const.indicator hSp).lintegral_prod_right'.ennreal_toReal).div_const _
  have hint_f : Integrable f volume := by
    refine ⟨hm_f.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∀ u : ℝ, ‖f u‖ₑ = ENNReal.ofReal (f u) := fun u =>
      Real.eNorm_eq_ofReal (sliceF_nonneg K i j hij _ u)
    simp_rw [hnorm]
    let S : Set (Space (m + 1)) := {u | e_i.symm ((t + s) / 2, u) ∈ K}
    have hSm : MeasurableSet S := hKm.preimage (e_i.symm.measurable.comp measurable_prodMk_left)
    have hmp : MeasurePreserving e_j volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) j'
    have hSvol : volume S = ∫⁻ u : ℝ, ENNReal.ofReal ((2 : ℝ) ^ m * f u) := by
      have hv1 : volume S = ∫⁻ x, S.indicator (fun _ => (1 : ℝ≥0∞)) x := by
        rw [lintegral_indicator hSm, lintegral_one, Measure.restrict_apply_univ]
      rw [hv1, ← hmp.symm.lintegral_comp_emb e_j.symm.measurableEmbedding, Measure.volume_eq_prod,
        lintegral_prod (fun p : ℝ × Space m => S.indicator (fun _ => (1 : ℝ≥0∞)) (e_j.symm p))
          ((measurable_const.indicator hSm).comp e_j.symm.measurable).aemeasurable]
      refine lintegral_congr fun u => ?_
      have hms : MeasurableSet {w : Space m | embedPair i j hij ((t + s) / 2) u w ∈ K} :=
        hSm.preimage (e_j.symm.measurable.comp measurable_prodMk_left)
      have hind : (fun w : Space m => S.indicator (fun _ => (1 : ℝ≥0∞)) (e_j.symm (u, w))) =
          {w : Space m | embedPair i j hij ((t + s) / 2) u w ∈ K}.indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext w
        have hiff : e_j.symm (u, w) ∈ S ↔ embedPair i j hij ((t + s) / 2) u w ∈ K := Iff.rfl
        by_cases hw : embedPair i j hij ((t + s) / 2) u w ∈ K
        · rw [indicator_of_mem (hiff.mpr hw), indicator_of_mem (show w ∈ {w | embedPair i j hij ((t + s) / 2) u w ∈ K} from hw)]
        · rw [indicator_of_notMem (mt hiff.mp hw), indicator_of_notMem (show w ∉ {w | embedPair i j hij ((t + s) / 2) u w ∈ K} from hw)]
      rw [hind, lintegral_indicator hms, lintegral_one, Measure.restrict_apply_univ]
      unfold f sliceF vol
      rw [Measure.real, mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ m ≠ 0),
        ENNReal.ofReal_toReal (sliceF_measure_lt_top hK.toConvexBody i j hij _ u).ne]
    have h2ne0 : ((2 : ℝ≥0∞) ^ m) ≠ 0 := by positivity
    have h2ne_top : ((2 : ℝ≥0∞) ^ m) ≠ ∞ := by simp
    have h1 : (∫⁻ u : ℝ, ENNReal.ofReal (f u)) = ((2 : ℝ≥0∞) ^ m)⁻¹ * volume S := by
      rw [hSvol, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr h2ne0)]
      refine lintegral_congr fun u => ?_
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m), ← mul_assoc,
        show ((2 : ℝ≥0∞) ^ m)⁻¹ * ENNReal.ofReal ((2 : ℝ) ^ m) = 1 by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
            ENNReal.inv_mul_cancel h2ne0 h2ne_top],
        one_mul]
    rw [h1]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr h2ne0))
      (slice_measure_lt_top hK.toConvexBody i ((t + s) / 2))
  have hint_shift : Integrable (fun z : ℝ => f ((y + z) / 2)) volume := by
    have hrew : (fun z : ℝ => f ((y + z) / 2)) = fun z => f ((1 / 2 : ℝ) * z + y / 2) := by
      ext z; congr 1; ring
    rw [hrew]
    exact (hint_f.comp_add_right (y / 2)).comp_mul_left' (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hsubst : (∫ z : ℝ, f ((y + z) / 2)) = 4 * sliceV K i ((t + s) / 2) := by
    have hrew : (fun z : ℝ => f ((y + z) / 2)) = fun z => (fun u => f (u + y / 2)) ((1 / 2 : ℝ) * z) := by
      ext z; congr 1; ring
    rw [hrew, Measure.integral_comp_mul_left (fun u => f (u + y / 2)) (1 / 2 : ℝ),
      smul_eq_mul, integral_add_right_eq_self f (y / 2),
      sliceV_eq_integral_sliceF hK.toConvexBody i j hij ((t + s) / 2)]
    have habs : |(1 / 2 : ℝ)⁻¹| = 2 := by norm_num
    rw [habs]
    change 2 * (∫ u : ℝ, f u) = 4 * ((1 / 2 : ℝ) * ∫ u : ℝ, f u)
    ring
  have hint_g : IntegrableOn (fun z => sliceG K i j hij s z) (Icc (-1 : ℝ) 1) volume := by
    have : IsFiniteMeasure (volume.restrict (Icc (-1 : ℝ) 1)) := ⟨by simp⟩
    exact Integrable.of_bound hm_g.aestronglyMeasurable 1 (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sliceG_nonneg K i j hij s z)]; exact sliceG_le_one K i j hij s z)
  have hle_int : (∫ z in Icc (-1 : ℝ) 1, Real.sqrt (sliceF K i j hij t y) * sliceG K i j hij s z) ≤
      ∫ z in Icc (-1 : ℝ) 1, f ((y + z) / 2) := by
    refine setIntegral_mono_on (hint_g.const_mul _) hint_shift.integrableOn measurableSet_Icc fun z _ => ?_
    have hgle : sliceG K i j hij s z ≤ Real.sqrt (sliceG K i j hij s z) := by
      have hg0 := sliceG_nonneg K i j hij s z
      have hg1 := sliceG_le_one K i j hij s z
      rw [Real.le_sqrt hg0 hg0]; nlinarith
    calc Real.sqrt (sliceF K i j hij t y) * sliceG K i j hij s z
        ≤ Real.sqrt (sliceF K i j hij t y) * Real.sqrt (sliceG K i j hij s z) :=
          mul_le_mul_of_nonneg_left hgle (Real.sqrt_nonneg _)
      _ ≤ f ((y + z) / 2) := hpt z
  rw [integral_const_mul] at hle_int
  have hrhs_le : (∫ z in Icc (-1 : ℝ) 1, f ((y + z) / 2)) ≤ 4 * sliceV K i ((t + s) / 2) := by
    rw [← hsubst]
    exact setIntegral_le_integral hint_shift (Eventually.of_forall fun _ => sliceF_nonneg K i j hij _ _)
  have hfinal : Real.sqrt (sliceF K i j hij t y) * (3 / 2) ≤ 4 * sliceV K i ((t + s) / 2) :=
    le_trans (mul_le_mul_of_nonneg_left hq_ge (Real.sqrt_nonneg _)) (hle_int.trans hrhs_le)
  linarith

/-- Elementary 1D exponential integral `∫_{t > 1} exp(-(t - 1) / c) dt = c` for `c > 0`. -/
private lemma integral_Ioi_exp_neg_div {c : ℝ} (hc : 0 < c) :
    (∫ t in Ioi (1 : ℝ), Real.exp (-(t - 1) / c)) = c := by
  have hderiv : ∀ t ∈ Ioi (1 : ℝ),
      HasDerivAt (fun s => -c * Real.exp (-(s - 1) / c)) (Real.exp (-(t - 1) / c)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => -(s - 1) / c) (-(1 / c)) t := by
      have ha : HasDerivAt (fun s : ℝ => -(s - 1)) (-1) t := ((hasDerivAt_id t).sub_const 1).neg
      simpa [neg_div] using ha.div_const c
    have h2 := (h1.exp).const_mul (-c)
    convert h2 using 1
    field_simp [hc.ne']
  have htend : Tendsto (fun s : ℝ => -c * Real.exp (-(s - 1) / c)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun s : ℝ => -(s - 1) / c) atTop atBot := by
      have h1 : Tendsto (fun s : ℝ => (s - 1) / c) atTop atTop :=
        (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hc
      have h2 := tendsto_neg_atTop_atBot.comp h1
      exact h2.congr fun s => by change -((s - 1) / c) = -(s - 1) / c; ring
    have h3 := (tendsto_const_nhds (x := -c)).mul (Real.tendsto_exp_atBot.comp hlin)
    simpa using h3
  have hcont : ContinuousWithinAt (fun s => -c * Real.exp (-(s - 1) / c)) (Ici 1) 1 :=
    (by fun_prop : Continuous fun s => -c * Real.exp (-(s - 1) / c)).continuousWithinAt
  have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-(t - 1) / c)) (Ioi 1) volume :=
    integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun t _ => (Real.exp_pos _).le) htend
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint_exp htend
  simpa using hval

/-- Joint excess bound: for `i ≠ j`, `v({x ∈ K | |x_i| > 1 ∧ |x_j| > 1}) ≤ 9216 * α_i * α_j`. -/
private lemma volFrac_joint_excess_le {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (hvK : volFrac K ≤ 2) (hl_all : ∀ k : Fin (m + 2), tailLen K k ≤ 1 / 4)
    (hb_all : ∀ k : Fin (m + 2), coordExcess K k ≤ 1 / 16)
    (i j : Fin (m + 2)) (hij : i ≠ j) :
    volFrac {x ∈ K | 1 < |x i| ∧ 1 < |x j|} ≤ 9216 * coordAlpha K i * coordAlpha K j := by
  rcases eq_or_lt_of_le (coordExcess_nonneg K i) with hbi0 | hbi_pos
  · have hsub1 : {x ∈ K | 1 < |x i| ∧ 1 < |x j|} ⊆ {x ∈ K | 1 < |x i|} := fun _ hx => ⟨hx.1, hx.2.1⟩
    have hsub2 : {x ∈ K | 1 < |x i|} ⊆ K := fun _ hx => hx.1
    have hfin : volume {x ∈ K | 1 < |x i|} < ∞ := (measure_mono hsub2).trans_lt hK.compact.measure_lt_top
    have hle : volFrac {x ∈ K | 1 < |x i| ∧ 1 < |x j|} ≤ coordExcess K i := by
      unfold coordExcess volFrac vol
      exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin.ne (measure_mono hsub1)) (by positivity)
    have hnn : 0 ≤ 9216 * coordAlpha K i * coordAlpha K j :=
      mul_nonneg (mul_nonneg (by norm_num) (coordAlpha_nonneg K i)) (coordAlpha_nonneg K j)
    linarith
  rcases eq_or_lt_of_le (coordExcess_nonneg K j) with hbj0 | hbj_pos
  · have hsub1 : {x ∈ K | 1 < |x i| ∧ 1 < |x j|} ⊆ {x ∈ K | 1 < |x j|} := fun _ hx => ⟨hx.1, hx.2.2⟩
    have hsub2 : {x ∈ K | 1 < |x j|} ⊆ K := fun _ hx => hx.1
    have hfin : volume {x ∈ K | 1 < |x j|} < ∞ := (measure_mono hsub2).trans_lt hK.compact.measure_lt_top
    have hle : volFrac {x ∈ K | 1 < |x i| ∧ 1 < |x j|} ≤ coordExcess K j := by
      unfold coordExcess volFrac vol
      exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin.ne (measure_mono hsub1)) (by positivity)
    have hnn : 0 ≤ 9216 * coordAlpha K i * coordAlpha K j :=
      mul_nonneg (mul_nonneg (by norm_num) (coordAlpha_nonneg K i)) (coordAlpha_nonneg K j)
    linarith
  have hsqrt_bound : ∀ (p q : Fin (m + 2)) (hpq : p ≠ q), 0 < coordExcess K p →
      ∀ (t y : ℝ), 1 < |t| →
        Real.sqrt (sliceF K p q hpq t y) ≤ 48 * Real.exp (-(|t| - 1) / (2 * coordAlpha K p)) := by
    intro p q hpq hbp t y ht
    set α_p := coordAlpha K p
    set l_p := tailLen K p
    have hα_pos : 0 < α_p := by
      change 0 < l_p + 4 * coordExcess K p
      linarith [(tailLen_mem_Icc K p).1]
    have hα_le : α_p ≤ 1 / 2 := by
      change l_p + 4 * coordExcess K p ≤ 1 / 2
      linarith [hl_all p, hb_all p]
    suffices hpos : ∀ (t' y' : ℝ), 1 < t' →
        Real.sqrt (sliceF K p q hpq t' y') ≤ 48 * Real.exp (-(t' - 1) / (2 * α_p)) by
      rcases le_total 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0] at ht ⊢; exact hpos t y ht
      · rw [abs_of_nonpos ht0] at ht ⊢
        rw [← sliceF_even hK p q hpq t y]
        exact hpos (-t) (-y) ht
    intro t' y' ht'
    have hexp1_lt3 : Real.exp 1 < 3 := exp_one_lt_three
    by_cases hsmall : t' - 1 ≤ 2 * α_p
    · set s : ℝ := (1 - l_p) / 2
      have hs0 : 0 < s := by dsimp only [s]; linarith [hl_all p]
      have hsl : s < 1 - l_p := by dsimp only [s]; linarith [hl_all p]
      have h1 := sqrt_sliceF_le_sliceV hK p q hpq hs0 hsl t' y'
      have hmid : (1 / 2 : ℝ) ≤ (t' + s) / 2 := by dsimp only [s]; linarith [hl_all p]
      have hv_le4 : sliceV K p ((t' + s) / 2) ≤ 4 := by
        calc sliceV K p ((t' + s) / 2) ≤ sliceV K p (1 / 2) :=
              sliceV_antitoneOn hK p (by norm_num) (show (0 : ℝ) ≤ (t' + s) / 2 by linarith) hmid
          _ ≤ volFrac K / (1 / 2) := sliceV_le_volFrac_div hK p (by norm_num)
          _ ≤ 4 := by linarith
      have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-(t' - 1) / (2 * α_p)) := by
        have hrat : (t' - 1) / (2 * α_p) ≤ 1 := (div_le_one (by positivity)).mpr hsmall
        calc (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := by
              rw [one_div]; exact inv_anti₀ (Real.exp_pos 1) hexp1_lt3.le
          _ = Real.exp (-1) := (Real.exp_neg 1).symm
          _ ≤ Real.exp (-(t' - 1) / (2 * α_p)) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
      linarith
    · push Not at hsmall
      set s : ℝ := 1 - l_p - α_p / 2
      have hs0 : 0 < s := by dsimp only [s]; linarith [hl_all p, hα_le]
      have hsl : s < 1 - l_p := by dsimp only [s]; linarith
      have h1 := sqrt_sliceF_le_sliceV hK p q hpq hs0 hsl t' y'
      set u : ℝ := (t' + s) / 2 - 1
      have hu_pos : 0 < u := by
        have : l_p ≤ α_p := by
          change l_p ≤ l_p + 4 * coordExcess K p; linarith [coordExcess_nonneg K p]
        dsimp only [u, s]; linarith
      have hts_eq : (t' + s) / 2 = 1 + u := by ring
      rw [hts_eq] at h1
      have htail := sliceV_exp_tail hK hvK p (by linarith [hl_all p]) hbp hu_pos
      have hexp_le : Real.exp (-u / α_p) ≤ 3 * Real.exp (-(t' - 1) / (2 * α_p)) := by
        have hu_ge : (t' - 1) / 2 - (3 / 4 : ℝ) * α_p ≤ u := by
          have : l_p ≤ α_p := by
            change l_p ≤ l_p + 4 * coordExcess K p; linarith [coordExcess_nonneg K p]
          dsimp only [u, s]; linarith
        have harg : -u / α_p ≤ 1 + (-(t' - 1) / (2 * α_p)) := by
          have hdiv : -u / α_p ≤ -((t' - 1) / 2 - (3 / 4 : ℝ) * α_p) / α_p :=
            div_le_div_of_nonneg_right (by linarith) hα_pos.le
          have hrew : -((t' - 1) / 2 - (3 / 4 : ℝ) * α_p) / α_p =
              3 / 4 + (-(t' - 1) / (2 * α_p)) := by
            field_simp [hα_pos.ne']; ring
          linarith
        calc Real.exp (-u / α_p) ≤ Real.exp (1 + (-(t' - 1) / (2 * α_p))) := Real.exp_le_exp.mpr harg
          _ = Real.exp 1 * Real.exp (-(t' - 1) / (2 * α_p)) := Real.exp_add _ _
          _ ≤ 3 * Real.exp (-(t' - 1) / (2 * α_p)) :=
              mul_le_mul_of_nonneg_right hexp1_lt3.le (Real.exp_pos _).le
      linarith
  set α_i := coordAlpha K i
  set α_j := coordAlpha K j
  have hαi_pos : 0 < α_i := by
    change 0 < tailLen K i + 4 * coordExcess K i; linarith [(tailLen_mem_Icc K i).1]
  have hαj_pos : 0 < α_j := by
    change 0 < tailLen K j + 4 * coordExcess K j; linarith [(tailLen_mem_Icc K j).1]
  have hf_pt : ∀ t y : ℝ, 1 < |t| → 1 < |y| →
      sliceF K i j hij t y ≤
        48 ^ 2 * Real.exp (-(|t| - 1) / (2 * α_i)) * Real.exp (-(|y| - 1) / (2 * α_j)) := by
    intro t y ht hy
    have h1 := hsqrt_bound i j hij hbi_pos t y ht
    have h2 := hsqrt_bound j i hij.symm hbj_pos y t hy
    rw [← sliceF_symm K i j hij t y] at h2
    have hmul := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    rw [Real.mul_self_sqrt (sliceF_nonneg K i j hij t y)] at hmul
    linarith
  have h1d_exp : ∀ c : ℝ, 0 < c →
      (∫⁻ t in {t : ℝ | 1 < |t|}, ENNReal.ofReal (Real.exp (-(|t| - 1) / c))) =
        ENNReal.ofReal (2 * c) := by
    intro c hc
    have hIoi : (∫ t in Ioi (1 : ℝ), Real.exp (-(t - 1) / c)) = c := integral_Ioi_exp_neg_div hc
    have hIoi_l : (∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-(t - 1) / c))) = ENNReal.ofReal c := by
      have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-(t - 1) / c)) (Ioi 1) volume :=
        Integrable.of_integral_ne_zero (by rw [hIoi]; exact hc.ne')
      rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (Eventually.of_forall fun _ => (Real.exp_pos _).le), hIoi]
    have hsplit_set : {t : ℝ | 1 < |t|} = Ioi (1 : ℝ) ∪ Iio (-1 : ℝ) := by
      ext t; simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio]
      constructor
      · intro h; rcases lt_or_ge t 0 with h0 | h0
        · right; rw [abs_of_neg h0] at h; linarith
        · left; rwa [abs_of_nonneg h0] at h
      · rintro (h | h)
        · rwa [abs_of_pos (by linarith)]
        · rw [abs_of_neg (by linarith)]; linarith
    have hdisj : Disjoint (Ioi (1 : ℝ)) (Iio (-1 : ℝ)) := by
      rw [Set.disjoint_left]; intro t h1 h2; linarith [mem_Ioi.mp h1, mem_Iio.mp h2]
    rw [hsplit_set, lintegral_union measurableSet_Iio hdisj]
    have hpos_part : (∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-(|t| - 1) / c))) = ENNReal.ofReal c := by
      rw [← hIoi_l]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [abs_of_pos (lt_trans zero_lt_one ht)]
    have hneg_part : (∫⁻ t in Iio (-1 : ℝ), ENNReal.ofReal (Real.exp (-(|t| - 1) / c))) = ENNReal.ofReal c := by
      have hmp : MeasurePreserving (fun t : ℝ => -t) volume volume := Measure.measurePreserving_neg volume
      have hemb : MeasurableEmbedding (fun t : ℝ => -t) := (MeasurableEquiv.neg ℝ).measurableEmbedding
      rw [← lintegral_indicator measurableSet_Iio, ← hIoi_l, ← lintegral_indicator measurableSet_Ioi,
        ← hmp.lintegral_comp_emb hemb]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Ioi (1 : ℝ)
      · have hnt : -t ∈ Iio (-1 : ℝ) := by simp [mem_Iio]; linarith [mem_Ioi.mp ht]
        rw [indicator_of_mem ht, indicator_of_mem hnt, abs_neg, abs_of_pos (lt_trans zero_lt_one ht)]
      · have hnt : -t ∉ Iio (-1 : ℝ) := by simp [mem_Iio, mem_Ioi] at ht ⊢; linarith
        rw [indicator_of_notMem ht, indicator_of_notMem hnt]
    rw [hpos_part, hneg_part, ← ENNReal.ofReal_add hc.le hc.le, two_mul]
  -- Two-step Tonelli via e_i then e_j
  let j' := (Fin.exists_succAbove_eq hij.symm).choose
  have hj' : i.succAbove j' = j := (Fin.exists_succAbove_eq hij.symm).choose_spec
  let e_i := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
  let e_j := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j'
  have hmp_i : MeasurePreserving e_i volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  have hmp_j : MeasurePreserving e_j volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) j'
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  let T : Set ℝ := {t : ℝ | 1 < |t|}
  have hTm : MeasurableSet T := measurableSet_lt measurable_const continuous_abs.measurable
  let E : Set (Space (m + 2)) := {x ∈ K | 1 < |x i| ∧ 1 < |x j|}
  have hEm : MeasurableSet E :=
    hKm.inter ((hTm.preimage (continuous_apply i).measurable).inter
      (hTm.preimage (continuous_apply j).measurable))
  have hvol_le : volume E ≤ ENNReal.ofReal ((2 : ℝ) ^ m * 48 ^ 2 * (4 * α_i) * (4 * α_j)) := by
    have h1 : volume E = ∫⁻ x, E.indicator (fun _ => (1 : ℝ≥0∞)) x := by
      rw [lintegral_indicator hEm, lintegral_one, Measure.restrict_apply_univ]
    rw [h1, ← hmp_i.symm.lintegral_comp_emb e_i.symm.measurableEmbedding, Measure.volume_eq_prod,
      lintegral_prod (fun p : ℝ × Space (m + 1) => E.indicator (fun _ => (1 : ℝ≥0∞)) (e_i.symm p))
        ((measurable_const.indicator hEm).comp e_i.symm.measurable).aemeasurable]
    have hinner1 : ∀ t : ℝ,
        (∫⁻ u : Space (m + 1), E.indicator (fun _ => (1 : ℝ≥0∞)) (e_i.symm (t, u))) ≤
          T.indicator (fun t => ENNReal.ofReal ((2 : ℝ) ^ m * 48 ^ 2 * (4 * α_j)) *
            ENNReal.ofReal (Real.exp (-(|t| - 1) / (2 * α_i)))) t := by
      intro t
      rw [← hmp_j.symm.lintegral_comp_emb e_j.symm.measurableEmbedding, Measure.volume_eq_prod,
        lintegral_prod (fun q : ℝ × Space m =>
          E.indicator (fun _ => (1 : ℝ≥0∞)) (e_i.symm (t, e_j.symm q)))
          (((measurable_const.indicator hEm).comp
            (e_i.symm.measurable.comp measurable_prodMk_left)).comp e_j.symm.measurable).aemeasurable]
      by_cases ht : t ∈ T
      · rw [indicator_of_mem ht]
        have hinner2 : ∀ y : ℝ,
            (∫⁻ w : Space m, E.indicator (fun _ => (1 : ℝ≥0∞)) (e_i.symm (t, e_j.symm (y, w)))) ≤
              T.indicator (fun y => ENNReal.ofReal ((2 : ℝ) ^ m * 48 ^ 2 *
                Real.exp (-(|t| - 1) / (2 * α_i))) *
                ENNReal.ofReal (Real.exp (-(|y| - 1) / (2 * α_j)))) y := by
          intro y
          by_cases hy : y ∈ T
          · rw [indicator_of_mem hy]
            have hmem_iff : ∀ w : Space m, e_i.symm (t, e_j.symm (y, w)) ∈ E ↔
                embedPair i j hij t y w ∈ K := by
              intro w
              have heq : e_i.symm (t, e_j.symm (y, w)) = embedPair i j hij t y w := rfl
              rw [heq]
              have hci : (embedPair i j hij t y w) i = t := by simp [embedPair]
              have hcj : (embedPair i j hij t y w) j = y := by
                rw [embedPair_symm]; simp [embedPair]
              simp [E, hci, hcj, show 1 < |t| from ht, show 1 < |y| from hy]
            have hms : MeasurableSet {w : Space m | embedPair i j hij t y w ∈ K} :=
              hKm.preimage (e_i.symm.measurable.comp
                (measurable_const.prodMk (e_j.symm.measurable.comp measurable_prodMk_left)))
            have hfun : (fun w : Space m => E.indicator (fun _ => (1 : ℝ≥0∞)) (e_i.symm (t, e_j.symm (y, w)))) =
                {w : Space m | embedPair i j hij t y w ∈ K}.indicator (fun _ => (1 : ℝ≥0∞)) := by
              ext w; by_cases hw : embedPair i j hij t y w ∈ K
              · rw [indicator_of_mem ((hmem_iff w).mpr hw),
                  indicator_of_mem (show w ∈ {w | embedPair i j hij t y w ∈ K} from hw)]
              · rw [indicator_of_notMem (mt (hmem_iff w).mp hw),
                  indicator_of_notMem (show w ∉ {w | embedPair i j hij t y w ∈ K} from hw)]
            rw [hfun, lintegral_indicator hms, lintegral_one, Measure.restrict_apply_univ,
              ← ENNReal.ofReal_toReal (sliceF_measure_lt_top hK.toConvexBody i j hij t y).ne,
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hv : (volume {w : Space m | embedPair i j hij t y w ∈ K}).toReal =
                (2 : ℝ) ^ m * sliceF K i j hij t y := by
              unfold sliceF vol
              rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ m ≠ 0)]
              rfl
            rw [hv]
            have hpt' := hf_pt t y ht hy
            nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
          · rw [indicator_of_notMem hy]
            have hzero : (fun w : Space m =>
                E.indicator (fun _ => (1 : ℝ≥0∞)) (e_i.symm (t, e_j.symm (y, w)))) = 0 := by
              ext w
              have heq : e_i.symm (t, e_j.symm (y, w)) = embedPair i j hij t y w := rfl
              have hcj : (e_i.symm (t, e_j.symm (y, w))) j = y := by
                rw [heq, embedPair_symm]; simp [embedPair]
              have : e_i.symm (t, e_j.symm (y, w)) ∉ E := fun h => hy (by simpa [T, hcj] using h.2.2)
              simp [this]
            exact le_of_eq (by rw [hzero]; exact lintegral_zero)
        calc (∫⁻ y : ℝ, ∫⁻ w : Space m, E.indicator (fun _ => (1 : ℝ≥0∞)) (e_i.symm (t, e_j.symm (y, w))))
            ≤ ∫⁻ y : ℝ, T.indicator (fun y => ENNReal.ofReal ((2 : ℝ) ^ m * 48 ^ 2 *
                Real.exp (-(|t| - 1) / (2 * α_i))) *
                ENNReal.ofReal (Real.exp (-(|y| - 1) / (2 * α_j)))) y := lintegral_mono hinner2
          _ = ENNReal.ofReal ((2 : ℝ) ^ m * 48 ^ 2 * Real.exp (-(|t| - 1) / (2 * α_i))) *
                ∫⁻ y in T, ENNReal.ofReal (Real.exp (-(|y| - 1) / (2 * α_j))) := by
              rw [lintegral_indicator hTm, lintegral_const_mul _ (by fun_prop)]
          _ = ENNReal.ofReal ((2 : ℝ) ^ m * 48 ^ 2 * Real.exp (-(|t| - 1) / (2 * α_i))) *
                ENNReal.ofReal (2 * (2 * α_j)) := by rw [h1d_exp (2 * α_j) (by positivity)]
          _ = ENNReal.ofReal ((2 : ℝ) ^ m * 48 ^ 2 * (4 * α_j)) *
                ENNReal.ofReal (Real.exp (-(|t| - 1) / (2 * α_i))) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
      · rw [indicator_of_notMem ht]
        have hzero : (fun y : ℝ => ∫⁻ w : Space m,
            E.indicator (fun _ => (1 : ℝ≥0∞)) (e_i.symm (t, e_j.symm (y, w)))) = 0 := by
          ext y
          have hz : (fun w : Space m =>
              E.indicator (fun _ => (1 : ℝ≥0∞)) (e_i.symm (t, e_j.symm (y, w)))) = 0 := by
            ext w
            have heq : e_i.symm (t, e_j.symm (y, w)) = embedPair i j hij t y w := rfl
            have hci : (e_i.symm (t, e_j.symm (y, w))) i = t := by rw [heq]; simp [embedPair]
            have : e_i.symm (t, e_j.symm (y, w)) ∉ E := fun h => ht (by simpa [T, hci] using h.2.1)
            simp [this]
          rw [hz]; exact lintegral_zero
        exact le_of_eq (by rw [hzero]; exact lintegral_zero)
    calc (∫⁻ t : ℝ, ∫⁻ u : Space (m + 1), E.indicator (fun _ => (1 : ℝ≥0∞)) (e_i.symm (t, u)))
        ≤ ∫⁻ t : ℝ, T.indicator (fun t => ENNReal.ofReal ((2 : ℝ) ^ m * 48 ^ 2 * (4 * α_j)) *
            ENNReal.ofReal (Real.exp (-(|t| - 1) / (2 * α_i)))) t := lintegral_mono hinner1
      _ = ENNReal.ofReal ((2 : ℝ) ^ m * 48 ^ 2 * (4 * α_j)) *
            ∫⁻ t in T, ENNReal.ofReal (Real.exp (-(|t| - 1) / (2 * α_i))) := by
          rw [lintegral_indicator hTm, lintegral_const_mul _ (by fun_prop)]
      _ = ENNReal.ofReal ((2 : ℝ) ^ m * 48 ^ 2 * (4 * α_j)) * ENNReal.ofReal (2 * (2 * α_i)) := by
          rw [h1d_exp (2 * α_i) (by positivity)]
      _ = ENNReal.ofReal ((2 : ℝ) ^ m * 48 ^ 2 * (4 * α_i) * (4 * α_j)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
  rw [ENNReal.toReal_ofReal (by positivity)] at htoR
  unfold volFrac vol
  change (volume E).toReal / (2 : ℝ) ^ (m + 2) ≤ _
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 2))]
  calc (volume E).toReal ≤ (2 : ℝ) ^ m * 48 ^ 2 * (4 * α_i) * (4 * α_j) := htoR
    _ = 9216 * α_i * α_j * (2 : ℝ) ^ (m + 2) := by rw [pow_add]; ring

private lemma quad_absorb {A B₀ b e : ℝ}
    (he0 : 0 ≤ e) (he : e ≤ 1 / 2000000)
    (hA0 : 0 ≤ A) (hA : A ≤ 32 * e)
    (hb0 : 0 ≤ b) (hb : b ≤ 2 * e) (hB0 : 0 ≤ B₀)
    (hineq : B₀ ^ 2 ≤ (B₀ + 9216 * (A + 4 * B₀) ^ 2) * b) : B₀ ≤ 10 * e := by
  have hsq_exp : (A + 4 * B₀) ^ 2 ≤ 2 * A ^ 2 + 32 * B₀ ^ 2 := by nlinarith [sq_nonneg (A - 4 * B₀)]
  have h1 : B₀ ^ 2 ≤ b * B₀ + 18432 * b * A ^ 2 + 294912 * b * B₀ ^ 2 := by nlinarith
  have h2 : 294912 * b ≤ 1 / 2 := by linarith
  have h3 : 294912 * b * B₀ ^ 2 ≤ (1 / 2) * B₀ ^ 2 := by nlinarith [sq_nonneg B₀]
  have h4 : b * B₀ ≤ (1 / 4) * B₀ ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (B₀ / 2 - b)]
  have h5 : A ^ 2 ≤ 1024 * e ^ 2 := by nlinarith
  have h6 : 18432 * b * A ^ 2 ≤ 20 * e ^ 2 := by
    have h7 : b * A ^ 2 ≤ (2 * e) * (1024 * e ^ 2) :=
      mul_le_mul hb h5 (sq_nonneg A) (by linarith)
    have h8 : e ^ 3 ≤ (1 / 2000000 : ℝ) * e ^ 2 := by nlinarith [sq_nonneg e]
    nlinarith
  have h9 : b ^ 2 ≤ 4 * e ^ 2 := by nlinarith
  have h10 : B₀ ^ 2 ≤ (10 * e) ^ 2 := by nlinarith
  nlinarith

/-- Total scale sum bound: `∑_i α_i ≤ 72 * e` when `e ≤ 1 / 2000000`. -/
private lemma sum_coordAlpha_le {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (he : tv (unif K) (unif (cube (m + 2))) ≤ 1 / 2000000) :
    ∑ i : Fin (m + 2), coordAlpha K i ≤ 72 * tv (unif K) (unif (cube (m + 2))) := by
  set e := tv (unif K) (unif (cube (m + 2)))
  obtain ⟨ha_le, hb_le, _, hvK_le, _, _⟩ := overlap_bounds hK (by linarith)
  have he_nn : 0 ≤ e := div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)
  have hA_le : ∑ i : Fin (m + 2), tailLen K i ≤ 32 * e :=
    (sum_tailLen_le hK (by linarith)).trans (by linarith)
  have hl_all : ∀ k : Fin (m + 2), tailLen K k ≤ 1 / 4 := fun k => by
    have hk : tailLen K k ≤ ∑ i : Fin (m + 2), tailLen K i :=
      Finset.single_le_sum (fun i _ => (tailLen_mem_Icc K i).1) (Finset.mem_univ k)
    linarith
  have hb_all : ∀ k : Fin (m + 2), coordExcess K k ≤ 1 / 16 := fun k => by
    have hsub : {x ∈ K | 1 < |x k|} ⊆ K \ cube (m + 2) := by
      intro x ⟨hxK, hxk⟩
      refine ⟨hxK, fun hxQ => ?_⟩
      have := abs_le.mpr ((Witnesses.cube_eq_pi (m + 2) ▸ hxQ) k (mem_univ k))
      linarith
    have hfin : volume (K \ cube (m + 2)) < ∞ :=
      (measure_mono sdiff_subset).trans_lt hK.compact.measure_lt_top
    have hle : coordExcess K k ≤ volFrac (K \ cube (m + 2)) := by
      unfold coordExcess volFrac vol
      exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin.ne (measure_mono hsub)) (by positivity)
    linarith
  set A := ∑ i : Fin (m + 2), tailLen K i
  set B₀ := ∑ i : Fin (m + 2), coordExcess K i
  set b := volFrac (K \ cube (m + 2))
  let μ : Measure (Space (m + 2)) := ((2 : ℝ≥0∞) ^ (m + 2))⁻¹ • volume.restrict K
  have h2ne0 : ((2 : ℝ≥0∞) ^ (m + 2)) ≠ 0 := by positivity
  have : IsFiniteMeasure μ := by
    constructor
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr h2ne0))
      hK.compact.measure_lt_top
  have hμ_real : ∀ {S : Set (Space (m + 2))}, MeasurableSet S → S ⊆ K → μ.real S = volFrac S := by
    intro S hSm hSK
    unfold μ volFrac vol
    rw [Measure.real, Measure.real, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply hSm, inter_eq_left.mpr hSK, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]
  let E : Fin (m + 2) → Set (Space (m + 2)) := fun i => {x ∈ K | 1 < |x i|}
  have hEm : ∀ i, MeasurableSet (E i) := fun i =>
    hK.compact.isClosed.measurableSet.inter
      (measurableSet_lt measurable_const (continuous_abs.comp (continuous_apply i)).measurable)
  let h : Fin (m + 2) → Space (m + 2) → ℝ := fun i => (E i).indicator (fun _ => (1 : ℝ))
  have hhm : ∀ i, Measurable (h i) := fun i => measurable_const.indicator (hEm i)
  let M : Space (m + 2) → ℝ := fun x => ∑ i : Fin (m + 2), h i x
  let g : Space (m + 2) → ℝ := (K \ cube (m + 2)).indicator (fun _ => (1 : ℝ))
  have hgm : Measurable g :=
    measurable_const.indicator
      (hK.compact.isClosed.measurableSet.diff (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet)
  have hMg_eq : (∫ x, M x * g x ∂μ) = B₀ := by
    have hrew : (fun x => M x * g x) = fun x => ∑ i : Fin (m + 2), h i x := by
      ext x; simp only [M, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hx : x ∈ E i
      · have hxKQ : x ∈ K \ cube (m + 2) := by
          refine ⟨hx.1, fun hxQ => ?_⟩
          have := abs_le.mpr ((Witnesses.cube_eq_pi (m + 2) ▸ hxQ) i (mem_univ i))
          linarith [hx.2]
        simp [h, g, hx, hxKQ]
      · simp [h, hx]
    rw [hrew, integral_finset_sum_local Finset.univ _ fun i _ =>
      Integrable.of_bound (hhm i).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        by_cases hx : x ∈ E i <;> simp [h, hx])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator (hEm i), setIntegral_const, smul_eq_mul, mul_one,
      hμ_real (hEm i) (fun _ hx => hx.1)]
    rfl
  have hg2_eq : (∫ x, g x ^ 2 ∂μ) = b := by
    have hsq : (fun x => g x ^ 2) = g := by
      ext x; by_cases hx : x ∈ K \ cube (m + 2) <;> simp [g, hx]
    rw [hsq, integral_indicator
      (hK.compact.isClosed.measurableSet.diff (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet),
      setIntegral_const, smul_eq_mul, mul_one,
      hμ_real (hK.compact.isClosed.measurableSet.diff
        (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet) sdiff_subset]
  have hM2_rew : (fun x => M x ^ 2) = fun x => ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), h i x * h j x := by
    ext x; simp only [M, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have hM2_le : (∫ x, M x ^ 2 ∂μ) ≤ B₀ + 9216 * (A + 4 * B₀) ^ 2 := by
    have hint_ij : ∀ i j : Fin (m + 2), Integrable (fun x => h i x * h j x) μ := fun i j =>
      Integrable.of_bound ((hhm i).mul (hhm j)).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        by_cases hi : x ∈ E i <;> by_cases hj : x ∈ E j <;> simp [h, hi, hj])
    rw [hM2_rew, integral_finset_sum_local Finset.univ _ fun i _ =>
      integrable_finset_sum_local Finset.univ _ fun j _ => hint_ij i j]
    have hinner : ∀ i : Fin (m + 2),
        (∫ x, ∑ j : Fin (m + 2), h i x * h j x ∂μ) ≤
          coordExcess K i + ∑ j ∈ Finset.univ.erase i, 9216 * coordAlpha K i * coordAlpha K j := by
      intro i
      rw [integral_finset_sum_local Finset.univ _ fun j _ => hint_ij i j,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      refine add_le_add ?_ (Finset.sum_le_sum fun j hj => ?_)
      · have hsq : (fun x => h i x * h i x) = h i := by
          ext x; by_cases hx : x ∈ E i <;> simp [h, hx]
        rw [hsq, integral_indicator (hEm i), setIntegral_const, smul_eq_mul, mul_one,
          hμ_real (hEm i) (fun _ hx => hx.1)]
        rfl
      · have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        have hprod : (fun x => h i x * h j x) = (E i ∩ E j).indicator (fun _ => (1 : ℝ)) := by
          ext x; by_cases hi : x ∈ E i <;> by_cases hj' : x ∈ E j <;> simp [h, hi, hj']
        have hset : E i ∩ E j = {x ∈ K | 1 < |x i| ∧ 1 < |x j|} := by
          ext x; simp [E, and_assoc, and_left_comm]
        rw [hprod, integral_indicator ((hEm i).inter (hEm j)), setIntegral_const, smul_eq_mul, mul_one,
          hμ_real ((hEm i).inter (hEm j)) (fun _ hx => hx.1.1), hset]
        exact volFrac_joint_excess_le hK hvK_le hl_all hb_all i j hij
    calc (∑ i : Fin (m + 2), ∫ x, ∑ j : Fin (m + 2), h i x * h j x ∂μ)
        ≤ ∑ i : Fin (m + 2), (coordExcess K i +
            ∑ j ∈ Finset.univ.erase i, 9216 * coordAlpha K i * coordAlpha K j) :=
          Finset.sum_le_sum fun i _ => hinner i
      _ = B₀ + ∑ i : Fin (m + 2), ∑ j ∈ Finset.univ.erase i, 9216 * coordAlpha K i * coordAlpha K j := by
          rw [Finset.sum_add_distrib]
      _ ≤ B₀ + ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), 9216 * coordAlpha K i * coordAlpha K j := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ =>
              mul_nonneg (mul_nonneg (by norm_num) (coordAlpha_nonneg K i)) (coordAlpha_nonneg K j))
      _ = B₀ + 9216 * (∑ i : Fin (m + 2), coordAlpha K i) ^ 2 := by
          congr 1
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = B₀ + 9216 * (A + 4 * B₀) ^ 2 := by
          have hsum_α : ∑ i : Fin (m + 2), coordAlpha K i = A + 4 * B₀ := by
            simp only [coordAlpha, Finset.sum_add_distrib, ← Finset.mul_sum, A, B₀]
          rw [hsum_α]
  have hM2_int : Integrable (fun x => M x ^ 2) μ := by
    rw [hM2_rew]
    exact integrable_finset_sum_local Finset.univ _ fun i _ =>
      integrable_finset_sum_local Finset.univ _ fun j _ =>
        Integrable.of_bound ((hhm i).mul (hhm j)).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
          by_cases hi : x ∈ E i <;> by_cases hj : x ∈ E j <;> simp [h, hi, hj])
  have hg2_int : Integrable (fun x => g x ^ 2) μ :=
    Integrable.of_bound (hgm.pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      by_cases hx : x ∈ K \ cube (m + 2) <;> simp [g, hx])
  have hMg_int : Integrable (fun x => M x * g x) μ := by
    have hrew : (fun x => M x * g x) = fun x => ∑ i : Fin (m + 2), h i x * g x := by
      ext x; simp [M, Finset.sum_mul]
    rw [hrew]
    exact integrable_finset_sum_local Finset.univ _ fun i _ =>
      Integrable.of_bound ((hhm i).mul hgm).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        by_cases hi : x ∈ E i <;> by_cases hg' : x ∈ K \ cube (m + 2) <;> simp [h, g, hi, hg'])
  have hcs := cauchy_schwarz_integral hM2_int hg2_int hMg_int
  rw [hMg_eq, hg2_eq] at hcs
  have hb_nn : 0 ≤ b := div_nonneg ENNReal.toReal_nonneg (by positivity)
  have hB₀_nn : 0 ≤ B₀ := Finset.sum_nonneg fun i _ => coordExcess_nonneg K i
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ => (tailLen_mem_Icc K i).1
  have hineq : B₀ ^ 2 ≤ (B₀ + 9216 * (A + 4 * B₀) ^ 2) * b :=
    hcs.trans (mul_le_mul_of_nonneg_right hM2_le hb_nn)
  have hB₀_le : B₀ ≤ 10 * e := quad_absorb he_nn he hA_nn hA_le hb_nn hb_le hB₀_nn hineq
  have hsum_α : ∑ i : Fin (m + 2), coordAlpha K i = A + 4 * B₀ := by
    simp only [coordAlpha, Finset.sum_add_distrib, ← Finset.mul_sum, A, B₀]
  linarith

/-! ### Section 4: Successive boxes `Q(s)` and exterior volume & trace bounds -/

private def scaleVec {m : ℕ} (K : Set (Space (m + 2))) (s : ℝ) : Fin (m + 2) → ℝ :=
  fun i => 1 + s * coordAlpha K i

private lemma one_le_scaleVec {m : ℕ} (K : Set (Space (m + 2))) {s : ℝ} (hs : 0 ≤ s)
    (i : Fin (m + 2)) : 1 ≤ scaleVec K s i := by
  unfold scaleVec; linarith [mul_nonneg hs (coordAlpha_nonneg K i)]

private lemma scaleVec_pos {m : ℕ} (K : Set (Space (m + 2))) {s : ℝ} (hs : 0 ≤ s)
    (i : Fin (m + 2)) : 0 < scaleVec K s i :=
  lt_of_lt_of_le zero_lt_one (one_le_scaleVec K hs i)

private def boxFrame {m : ℕ} (K : Set (Space (m + 2))) (s : ℝ) (hs : 0 ≤ s) : Frame (m + 2) :=
  diagFrame (scaleVec K s) (scaleVec_pos K hs)

private def scaledBox {m : ℕ} (K : Set (Space (m + 2))) (s : ℝ) : Set (Space (m + 2)) :=
  {x : Space (m + 2) | ∀ i : Fin (m + 2), |x i| ≤ 1 + s * coordAlpha K i}

private lemma boxFrame_image_cube {m : ℕ} (K : Set (Space (m + 2))) {s : ℝ} (hs : 0 ≤ s) :
    (boxFrame K s hs) '' cube (m + 2) = scaledBox K s :=
  diagFrame_image_cube (scaleVec K s) (scaleVec_pos K hs)

private lemma measurableSet_scaledBox {m : ℕ} (K : Set (Space (m + 2))) (s : ℝ) :
    MeasurableSet (scaledBox K s) := by
  have hrew : scaledBox K s = ⋂ i : Fin (m + 2), {x : Space (m + 2) | |x i| ≤ 1 + s * coordAlpha K i} := by
    ext x; simp [scaledBox]
  rw [hrew]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (continuous_abs.comp (continuous_apply i)).measurable measurable_const

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a t)
    have h2 : 1 ≤ ∏ i ∈ t, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hale : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have htle : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hale htle ht0 (ha0.trans hale)

private lemma frame_symm_det_abs {n : ℕ} (A : Frame n) :
    |A.symm.det.val| = |A.det.val|⁻¹ := by
  have h1 : A.symm.det.val = (A.det.val)⁻¹ := by
    rw [LinearEquiv.det_symm, map_inv, Units.val_inv_eq_inv_val]
  rw [h1, abs_inv]

/-- Product bound `∏ (1 + u_i) ≤ exp (∑ u_i)` for `u_i ≥ 0`. -/
private lemma prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    ∏ i ∈ s, (1 + u i) ≤ Real.exp (∑ i ∈ s, u i) := by
  rw [Real.exp_sum]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ u a := hu a (Finset.mem_insert_self a t)
    have h1 : 1 + u a ≤ Real.exp (u a) := by linarith [Real.add_one_le_exp (u a)]
    have h2 : 0 ≤ ∏ i ∈ t, (1 + u i) := Finset.prod_nonneg fun i hi => by
      linarith [hu i (Finset.mem_insert_of_mem hi)]
    exact mul_le_mul h1 (ih fun i hi => hu i (Finset.mem_insert_of_mem hi)) h2 (Real.exp_pos _).le

/-- Exterior volume bound: `v(K \ Q(R)) ≤ 432 * e * exp(-R)`. -/
private lemma volFrac_outside_scaledBox_le {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (he : tv (unif K) (unif (cube (m + 2))) ≤ 1 / 2000000) {R : ℝ} (hR : 1 ≤ R) :
    volFrac (K \ scaledBox K R) ≤ 432 * tv (unif K) (unif (cube (m + 2))) * Real.exp (-R) := by
  set e := tv (unif K) (unif (cube (m + 2)))
  obtain ⟨ha_le, _, _, hvK_le, _, _⟩ := overlap_bounds hK (by linarith)
  have hsum_α : ∑ i : Fin (m + 2), coordAlpha K i ≤ 72 * e := sum_coordAlpha_le hK he
  have hA_le : ∑ i : Fin (m + 2), tailLen K i ≤ 32 * e :=
    (sum_tailLen_le hK (by linarith)).trans (by linarith)
  have hl_all : ∀ i : Fin (m + 2), tailLen K i ≤ 1 / 2 := fun i => by
    have := Finset.single_le_sum (fun j _ => (tailLen_mem_Icc K j).1) (Finset.mem_univ i)
    linarith
  have hcov : K \ scaledBox K R ⊆ ⋃ i : Fin (m + 2), {x ∈ K | 1 + R * coordAlpha K i < |x i|} := by
    intro x ⟨hxK, hxQ⟩
    simp only [scaledBox, mem_ofPred_eq, not_forall, not_le] at hxQ
    obtain ⟨i, hi⟩ := hxQ
    exact mem_iUnion.mpr ⟨i, hxK, hi⟩
  have hvol_sum : volFrac (K \ scaledBox K R) ≤
      ∑ i : Fin (m + 2), volFrac {x ∈ K | 1 + R * coordAlpha K i < |x i|} := by
    have hfin : ∀ i : Fin (m + 2), volume {x ∈ K | 1 + R * coordAlpha K i < |x i|} ≠ ∞ := fun i => by
      have hsub : {x ∈ K | 1 + R * coordAlpha K i < |x i|} ⊆ K := fun _ hx => hx.1
      exact ((measure_mono hsub).trans_lt hK.compact.measure_lt_top).ne
    have h1 : volume (K \ scaledBox K R) ≤ ∑ i : Fin (m + 2), volume {x ∈ K | 1 + R * coordAlpha K i < |x i|} :=
      (measure_mono hcov).trans (measure_iUnion_fintype_le _ _)
    have hsum_fin : (∑ i : Fin (m + 2), volume {x ∈ K | 1 + R * coordAlpha K i < |x i|}) ≠ ∞ :=
      ENNReal.sum_ne_top.mpr fun i _ => hfin i
    have htoR := ENNReal.toReal_mono hsum_fin h1
    rw [ENNReal.toReal_sum fun i _ => hfin i] at htoR
    unfold volFrac vol
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right htoR (by positivity)
  have hcoord : ∀ i : Fin (m + 2),
      volFrac {x ∈ K | 1 + R * coordAlpha K i < |x i|} ≤ 6 * coordAlpha K i * Real.exp (-R) := by
    intro i
    have hpos_sub : Ioi (1 + R * coordAlpha K i) ⊆ Ioi (0 : ℝ) := fun t ht => by
      show (0 : ℝ) < t
      have : 0 ≤ R * coordAlpha K i := mul_nonneg (by linarith) (coordAlpha_nonneg K i)
      linarith [mem_Ioi.mp ht]
    have hvf := volFrac_inter_abs_coord hK i measurableSet_Ioi hpos_sub
    change volFrac {x ∈ K | |x i| ∈ Ioi (1 + R * coordAlpha K i)} ≤ _
    rw [hvf]
    rcases eq_or_lt_of_le (coordExcess_nonneg K i) with hbi0 | hbi_pos
    · have hzero : (∫ t in Ioi (1 + R * coordAlpha K i), sliceV K i t) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        have ht1 : 0 < t - 1 := by
          have : 0 ≤ R * coordAlpha K i := mul_nonneg (by linarith) (coordAlpha_nonneg K i)
          linarith [mem_Ioi.mp ht]
        have hrew : t = 1 + (t - 1) := by ring
        rw [hrew]
        exact sliceV_eq_zero_of_excess_zero hK i hbi0.symm ht1
      rw [hzero]
      exact mul_nonneg (mul_nonneg (by norm_num) (coordAlpha_nonneg K i)) (Real.exp_pos _).le
    · set α_i := coordAlpha K i
      have hα_pos : 0 < α_i := by
        change 0 < tailLen K i + 4 * coordExcess K i; linarith [(tailLen_mem_Icc K i).1]
      have htail_int : (∫ t in Ioi (1 + R * α_i), Real.exp (-(t - (1 + R * α_i)) / α_i)) = α_i := by
        have h1 : (∫ t in Ioi (1 + R * α_i), Real.exp (-(t - (1 + R * α_i)) / α_i)) =
            ∫ u in Ioi (1 : ℝ), Real.exp (-(u - 1) / α_i) := by
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
          have hshift := integral_add_right_eq_self (μ := (volume : Measure ℝ))
            (fun u : ℝ => (Ioi (1 + R * α_i)).indicator (fun t => Real.exp (-(t - (1 + R * α_i)) / α_i)) u)
            (R * α_i)
          rw [← hshift]
          congr 1; ext u
          by_cases hu : 1 < u
          · have hmem : u + R * α_i ∈ Ioi (1 + R * α_i) := by simp [mem_Ioi]; linarith
            rw [indicator_of_mem hmem, indicator_of_mem (show u ∈ Ioi (1 : ℝ) from hu)]
            congr 2; ring
          · have hnot : u + R * α_i ∉ Ioi (1 + R * α_i) := by simp [mem_Ioi]; linarith
            rw [indicator_of_notMem hnot, indicator_of_notMem (show u ∉ Ioi (1 : ℝ) from hu)]
        rw [h1, integral_Ioi_exp_neg_div hα_pos]
      have hint_rhs : IntegrableOn (fun t : ℝ => (6 * Real.exp (-R)) * Real.exp (-(t - (1 + R * α_i)) / α_i))
          (Ioi (1 + R * α_i)) volume := by
        have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(t - (1 + R * α_i)) / α_i))
            (Ioi (1 + R * α_i)) volume :=
          Integrable.of_integral_ne_zero (by rw [htail_int]; exact hα_pos.ne')
        exact h1.const_mul _
      have hle : (∫ t in Ioi (1 + R * α_i), sliceV K i t) ≤
          ∫ t in Ioi (1 + R * α_i), (6 * Real.exp (-R)) * Real.exp (-(t - (1 + R * α_i)) / α_i) := by
        refine setIntegral_mono_on (integrable_sliceV hK.toConvexBody i).integrableOn hint_rhs
          measurableSet_Ioi fun t ht => ?_
        have ht1 : 0 < t - 1 := by
          have : 0 ≤ R * α_i := mul_nonneg (by linarith) hα_pos.le
          linarith [mem_Ioi.mp ht]
        have hstep := sliceV_exp_tail hK hvK_le i (hl_all i) hbi_pos ht1
        have hrew : 1 + (t - 1) = t := by ring
        rw [hrew] at hstep
        change sliceV K i t ≤ 6 * Real.exp (-(t - 1) / α_i) at hstep
        refine hstep.trans_eq ?_
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        field_simp [hα_pos.ne']; ring
      rw [integral_const_mul, htail_int] at hle
      linarith
  calc volFrac (K \ scaledBox K R)
      ≤ ∑ i : Fin (m + 2), volFrac {x ∈ K | 1 + R * coordAlpha K i < |x i|} := hvol_sum
    _ ≤ ∑ i : Fin (m + 2), 6 * coordAlpha K i * Real.exp (-R) := Finset.sum_le_sum fun i _ => hcoord i
    _ = 6 * (∑ i : Fin (m + 2), coordAlpha K i) * Real.exp (-R) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 432 * e * Real.exp (-R) := by
        have := mul_le_mul_of_nonneg_right hsum_α (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (Real.exp_pos (-R)).le)
        linarith

/-- Single-slice trace bound using `ScalarMarginals` (`cube_logConcave_trace_lower` +
`cube_bounded_first_moment`). -/
private lemma slice_totalScore_bound {m : ℕ} {C_sc C_fm : ℝ}
    (hC_sc : 0 < C_sc) (hC_fm : 0 < C_fm)
    (hlogc : ∀ (n : ℕ), 1 ≤ n → ∀ (f : Space n → ℝ),
      (∀ x ∈ cube n, 0 ≤ f x) → Measurable f →
      (∀ x ∈ cube n, ∀ y ∈ cube n, ∀ t : ℝ, 0 < t → t < 1 →
        f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)) →
      Integrable f (cubeProb n) → 0 < (∫ x, f x ∂(cubeProb n)) →
      -C_sc * (∑ i : Fin n, (∫ x, x i * f x ∂(cubeProb n)) ^ 2) /
        (∫ x, f x ∂(cubeProb n)) ≤ -(∫ x, totalScore x * f x ∂(cubeProb n)))
    (hfirst : ∀ (n : ℕ), 1 ≤ n → ∀ (h : Space n → ℝ),
      Measurable h → (∀ x ∈ cube n, 0 ≤ h x ∧ h x ≤ 1) →
      let b : ℝ := ∫ x, h x ∂(cubeProb n)
      0 < b → ∑ i : Fin n, (∫ x, x i * h x ∂(cubeProb n)) ^ 2 ≤
        (C_fm * b * Real.sqrt (Real.log (Real.exp 1 / b))) ^ 2)
    {l : Fin (m + 1) → ℝ} (hl : ∀ j, 1 ≤ l j)
    {D : Set (Space (m + 1))} (hD_comp : IsCompact D) (hD_conv : Convex ℝ D)
    (hD_sub : D ⊆ {y : Space (m + 1) | ∀ j, |y j| ≤ l j}) :
    let V : ℝ := ∏ j : Fin (m + 1), l j
    let q : ℝ := (vol D / (2 : ℝ) ^ (m + 1)) / V
    (∫ y in D, totalScore y) / (2 : ℝ) ^ (m + 1) ≤
      (4 * C_sc * C_fm ^ 2 + 3 * ∑ j : Fin (m + 1), ((l j) ^ 2 - 1)) * V * Real.sqrt q := by
  intro V q
  have hl_pos : ∀ j, 0 < l j := fun j => lt_of_lt_of_le zero_lt_one (hl j)
  have hV_ge1 : 1 ≤ V := one_le_prod_real Finset.univ l fun j _ => hl j
  have hV_pos : 0 < V := lt_of_lt_of_le zero_lt_one hV_ge1
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  have hq_nn : 0 ≤ q := div_nonneg (div_nonneg ENNReal.toReal_nonneg h2pos.le) hV_pos.le
  have hcoef_nn : 0 ≤ 4 * C_sc * C_fm ^ 2 + 3 * ∑ j : Fin (m + 1), ((l j) ^ 2 - 1) := by
    have hsum_nn : 0 ≤ ∑ j : Fin (m + 1), ((l j) ^ 2 - 1) :=
      Finset.sum_nonneg fun j _ => by nlinarith [hl j]
    positivity
  rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
  · have hvol0 : vol D = 0 := by
      have : vol D / (2 : ℝ) ^ (m + 1) = 0 :=
        (div_eq_zero_iff.mp hq0.symm).resolve_right hV_pos.ne'
      exact (div_eq_zero_iff.mp this).resolve_right h2pos.ne'
    have hmeas0 : volume D = 0 := by
      unfold vol at hvol0
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hvol0
      exact hvol0.resolve_right hD_comp.measure_lt_top.ne
    rw [setIntegral_measure_zero _ hmeas0, zero_div]
    exact mul_nonneg (mul_nonneg hcoef_nn hV_pos.le) (Real.sqrt_nonneg _)
  -- Main case: q > 0
  let T : Frame (m + 1) := diagFrame l hl_pos
  have hT_det : T.det.val = V := diagFrame_det l hl_pos
  have hT_abs : |T.det.val| = V := by rw [hT_det, abs_of_pos hV_pos]
  let U : Set (Space (m + 1)) := T.symm '' D
  have hU_sub : U ⊆ cube (m + 1) := by
    rintro u ⟨y, hyD, rfl⟩
    have hyB : y ∈ T '' cube (m + 1) := by rw [diagFrame_image_cube]; exact hD_sub hyD
    obtain ⟨w, hw, rfl⟩ := hyB
    simpa using hw
  have hU_comp : IsCompact U := hD_comp.image T.symm.toLinearMap.continuous_of_finiteDimensional
  have hU_meas : MeasurableSet U := hU_comp.isClosed.measurableSet
  have hU_conv : Convex ℝ U := hD_conv.linear_image T.symm.toLinearMap
  have hvolU : vol U = V⁻¹ * vol D := by
    rw [vol_image_frame T.symm D, frame_symm_det_abs T, hT_abs]
  let f : Space (m + 1) → ℝ := U.indicator (fun _ => (1 : ℝ))
  have hfm : Measurable f := measurable_const.indicator hU_meas
  have : IsProbabilityMeasure (cubeProb (m + 1)) := cubeProb_isProbabilityMeasure (m + 1)
  have hf_int : Integrable f (cubeProb (m + 1)) :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (Eventually.of_forall fun u => by
      by_cases hu : u ∈ U <;> simp [f, hu])
  have hf_mass : (∫ u, f u ∂(cubeProb (m + 1))) = q := by
    rw [integral_indicator hU_meas, setIntegral_const, smul_eq_mul, mul_one]
    unfold cubeProb
    rw [Measure.real, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply hU_meas, inter_eq_left.mpr hU_sub,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    change ((2 : ℝ) ^ (m + 1))⁻¹ * vol U = q
    rw [hvolU]; dsimp only [q]; field_simp [hV_pos.ne', h2pos.ne']
  have hq_le1 : q ≤ 1 := by
    rw [← hf_mass]
    calc (∫ u, f u ∂(cubeProb (m + 1))) ≤ ∫ _u, (1 : ℝ) ∂(cubeProb (m + 1)) :=
          integral_mono hf_int (integrable_const 1) fun u => by by_cases hu : u ∈ U <;> simp [f, hu]
      _ = 1 := by simp
  -- Change of variables ∫_D totalScore y = V * ∫_U totalScore (T u)
  have hchg : (∫ y in D, totalScore y) / (2 : ℝ) ^ (m + 1) =
      V * ∫ u, totalScore (T u) * f u ∂(cubeProb (m + 1)) := by
    have h1 : (∫ y in D, totalScore y) = V * ∫ u in U, totalScore (T u) := by
      rw [← integral_indicator hD_comp.isClosed.measurableSet, ← integral_indicator hU_meas]
      have hcomp := integral_comp_symm T (fun u => U.indicator (fun u => totalScore (T u)) u)
      rw [hT_abs] at hcomp
      rw [← hcomp]
      congr 1; ext y
      have hiff : T.symm y ∈ U ↔ y ∈ D :=
        ⟨fun ⟨z, hz, heq⟩ => by
          have : z = y := T.symm.injective heq; rwa [← this],
         fun hy => ⟨y, hy, rfl⟩⟩
      by_cases hy : y ∈ D
      · rw [indicator_of_mem hy, indicator_of_mem (hiff.mpr hy), T.apply_symm_apply]
      · rw [indicator_of_notMem hy, indicator_of_notMem (mt hiff.mp hy)]
    rw [h1]
    have h2 : (∫ u, totalScore (T u) * f u ∂(cubeProb (m + 1))) =
        (∫ u in U, totalScore (T u)) / (2 : ℝ) ^ (m + 1) := by
      have hrew : (fun u => totalScore (T u) * f u) = U.indicator (fun u => totalScore (T u)) := by
        ext u; by_cases hu : u ∈ U <;> simp [f, hu]
      rw [hrew, integral_indicator hU_meas, cubeProb, Measure.restrict_smul,
        Measure.restrict_restrict hU_meas, inter_eq_left.mpr hU_sub,
        integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [h2]; ring
  -- Pointwise comparison on cube (m + 1): totalScore (T u) ≤ totalScore u + 3 * ∑ ((l j)^2 - 1)
  have hpt_score : ∀ u ∈ cube (m + 1),
      totalScore (T u) * f u ≤ (totalScore u + 3 * ∑ j : Fin (m + 1), ((l j) ^ 2 - 1)) * f u := by
    intro u hu
    have hf0 : 0 ≤ f u := by by_cases h : u ∈ U <;> simp [f, h]
    refine mul_le_mul_of_nonneg_right ?_ hf0
    unfold totalScore coordScore
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have huj : |u j| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 1) ▸ hu) j (mem_univ j))
    have huj2 : (u j) ^ 2 ≤ 1 := by nlinarith [sq_abs (u j), abs_nonneg (u j)]
    have hlj2 : 0 ≤ (l j) ^ 2 - 1 := by nlinarith [hl j]
    change 3 * (l j * u j) ^ 2 - 1 ≤ 3 * (u j) ^ 2 - 1 + 3 * ((l j) ^ 2 - 1)
    nlinarith
  have htot_cont : Continuous (totalScore (n := m + 1)) := by unfold totalScore coordScore; fun_prop
  have htotT_cont : Continuous (fun u : Space (m + 1) => totalScore (T u)) :=
    htot_cont.comp T.toLinearMap.continuous_of_finiteDimensional
  have h2ne0_e : ((2 : ℝ≥0∞) ^ (m + 1)) ≠ 0 := by positivity
  have hint_totT : Integrable (fun u => totalScore (T u) * f u) (cubeProb (m + 1)) := by
    have hrew : (fun u => totalScore (T u) * f u) = U.indicator (fun u => totalScore (T u)) := by
      ext u; by_cases hu : u ∈ U <;> simp [f, hu]
    rw [hrew, integrable_indicator_iff hU_meas, IntegrableOn, cubeProb, Measure.restrict_smul,
      Measure.restrict_restrict hU_meas, inter_eq_left.mpr hU_sub]
    exact (htotT_cont.continuousOn.integrableOn_compact hU_comp).smul_measure
      (ENNReal.inv_ne_top.mpr h2ne0_e)
  have hint_tot : Integrable (fun u => totalScore u * f u) (cubeProb (m + 1)) := by
    have hrew : (fun u => totalScore u * f u) = U.indicator totalScore := by
      ext u; by_cases hu : u ∈ U <;> simp [f, hu]
    rw [hrew, integrable_indicator_iff hU_meas, IntegrableOn, cubeProb, Measure.restrict_smul,
      Measure.restrict_restrict hU_meas, inter_eq_left.mpr hU_sub]
    exact (htot_cont.continuousOn.integrableOn_compact hU_comp).smul_measure
      (ENNReal.inv_ne_top.mpr h2ne0_e)
  set S_l := 3 * ∑ j : Fin (m + 1), ((l j) ^ 2 - 1)
  have hint_rhs : Integrable (fun u => (totalScore u + S_l) * f u) (cubeProb (m + 1)) := by
    have hrew : (fun u => (totalScore u + S_l) * f u) = fun u => totalScore u * f u + S_l * f u := by
      ext u; ring
    rw [hrew]; exact hint_tot.add (hf_int.const_mul S_l)
  have hstep1 : (∫ u, totalScore (T u) * f u ∂(cubeProb (m + 1))) ≤
      (∫ u, totalScore u * f u ∂(cubeProb (m + 1))) + S_l * q := by
    have hmono := integral_mono_ae hint_totT hint_rhs ((ae_cubeProb_mem (m + 1)).mono hpt_score)
    have hrew : (fun u => (totalScore u + S_l) * f u) = fun u => totalScore u * f u + S_l * f u := by
      ext u; ring
    rw [hrew, integral_add hint_tot (hf_int.const_mul S_l), integral_const_mul, hf_mass] at hmono
    exact hmono
  -- Apply cube_logConcave_trace_lower + cube_bounded_first_moment to f
  have hf_lc : ∀ x ∈ cube (m + 1), ∀ y ∈ cube (m + 1), ∀ t : ℝ, 0 < t → t < 1 →
      f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y) := by
    intro x _ y _ t ht0 ht1
    by_cases hx : x ∈ U
    · by_cases hy : y ∈ U
      · have hxy : (1 - t) • x + t • y ∈ U := hU_conv hx hy (by linarith) ht0.le (by ring)
        simp [f, hx, hy, hxy]
      · simp [f, hy, Real.zero_rpow ht0.ne']
        by_cases hxy : (1 - t) • x + t • y ∈ U <;> simp [hxy]
    · simp [f, hx, Real.zero_rpow (sub_pos.mpr ht1).ne']
      by_cases hxy : (1 - t) • x + t • y ∈ U <;> simp [hxy]
  have h1 := hlogc (m + 1) (by omega) f
    (fun u _ => by by_cases hu : u ∈ U <;> simp [f, hu]) hfm hf_lc hf_int (by rwa [hf_mass])
  have h2 := hfirst (m + 1) (by omega) f hfm
    (fun u _ => by by_cases hu : u ∈ U <;> simp [f, hu]) (by rwa [hf_mass])
  rw [hf_mass] at h1 h2
  have hscore_le : (∫ u, totalScore u * f u ∂(cubeProb (m + 1))) ≤
      C_sc * C_fm ^ 2 * (q * Real.log (Real.exp 1 / q)) := by
    have h1' : (∫ u, totalScore u * f u ∂(cubeProb (m + 1))) ≤
        C_sc * (∑ j : Fin (m + 1), (∫ u, u j * f u ∂(cubeProb (m + 1))) ^ 2) / q := by
      have : -(-C_sc * (∑ j : Fin (m + 1), (∫ u, u j * f u ∂(cubeProb (m + 1))) ^ 2) / q) =
          C_sc * (∑ j : Fin (m + 1), (∫ u, u j * f u ∂(cubeProb (m + 1))) ^ 2) / q := by ring
      linarith
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 / q) := by
      rw [Real.log_div (Real.exp_pos 1).ne' hq_pos.ne', Real.log_exp]
      linarith [Real.log_nonpos hq_pos.le hq_le1]
    calc (∫ u, totalScore u * f u ∂(cubeProb (m + 1)))
        ≤ C_sc * (C_fm * q * Real.sqrt (Real.log (Real.exp 1 / q))) ^ 2 / q := by
          refine h1'.trans ?_
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC_sc.le) hq_pos.le
      _ = C_sc * C_fm ^ 2 * (q * Real.log (Real.exp 1 / q)) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hlog_nn]
          field_simp [hq_pos.ne']
  have hqlog_le : q * Real.log (Real.exp 1 / q) ≤ 4 * Real.sqrt q := by
    have harg_pos : 0 < Real.exp 1 / q := div_pos (Real.exp_pos 1) hq_pos
    have hlog_le : Real.log (Real.exp 1 / q) ≤ 4 / Real.sqrt q := by
      have hsq : Real.exp 1 / q = Real.sqrt (Real.exp 1 / q) ^ 2 := (Real.sq_sqrt harg_pos.le).symm
      rw [hsq, Real.log_pow, Nat.cast_ofNat]
      have h1 : Real.log (Real.sqrt (Real.exp 1 / q)) ≤ Real.sqrt (Real.exp 1 / q) := by
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr harg_pos)]
      have h2 : Real.sqrt (Real.exp 1 / q) = Real.sqrt (Real.exp 1) / Real.sqrt q :=
        Real.sqrt_div (Real.exp_pos 1).le q
      have h3 : Real.sqrt (Real.exp 1) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith [exp_one_lt_three]
      have h4 : Real.sqrt (Real.exp 1) / Real.sqrt q ≤ 2 / Real.sqrt q :=
        div_le_div_of_nonneg_right h3 (Real.sqrt_nonneg q)
      have h5 : 2 * (2 / Real.sqrt q) = 4 / Real.sqrt q := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_le hq_pos.le
    have hq_sq : q = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hq_pos.le).symm
    have hsimp : q * (4 / Real.sqrt q) = 4 * Real.sqrt q := by
      calc q * (4 / Real.sqrt q) = (Real.sqrt q * Real.sqrt q) * (4 / Real.sqrt q) := by rw [← hq_sq]
        _ = 4 * Real.sqrt q := by field_simp [(Real.sqrt_pos.mpr hq_pos).ne']
    linarith
  have hq_le_sqrt : q ≤ Real.sqrt q := by
    rw [Real.le_sqrt hq_pos.le hq_pos.le]; nlinarith
  have hS_l_nn : 0 ≤ S_l := mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => by nlinarith [hl j])
  rw [hchg]
  have hinner_le : (∫ u, totalScore (T u) * f u ∂(cubeProb (m + 1))) ≤
      (4 * C_sc * C_fm ^ 2 + S_l) * Real.sqrt q := by
    calc (∫ u, totalScore (T u) * f u ∂(cubeProb (m + 1)))
        ≤ C_sc * C_fm ^ 2 * (q * Real.log (Real.exp 1 / q)) + S_l * q := by linarith
      _ ≤ C_sc * C_fm ^ 2 * (4 * Real.sqrt q) + S_l * Real.sqrt q :=
          add_le_add (mul_le_mul_of_nonneg_left hqlog_le (by positivity))
            (mul_le_mul_of_nonneg_left hq_le_sqrt hS_l_nn)
      _ = (4 * C_sc * C_fm ^ 2 + S_l) * Real.sqrt q := by ring
  have hmul := mul_le_mul_of_nonneg_left hinner_le hV_pos.le
  linarith

set_option maxHeartbeats 600000 in
/-- Exterior trace bound via finite shell decomposition and `ScalarMarginals`. -/
private lemma integral_totalScore_outside_le {m : ℕ} {C_sc C_fm : ℝ}
    (hC_sc : 0 < C_sc) (hC_fm : 0 < C_fm)
    (hlogc : ∀ (n : ℕ), 1 ≤ n → ∀ (f : Space n → ℝ),
      (∀ x ∈ cube n, 0 ≤ f x) → Measurable f →
      (∀ x ∈ cube n, ∀ y ∈ cube n, ∀ t : ℝ, 0 < t → t < 1 →
        f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)) →
      Integrable f (cubeProb n) → 0 < (∫ x, f x ∂(cubeProb n)) →
      -C_sc * (∑ i : Fin n, (∫ x, x i * f x ∂(cubeProb n)) ^ 2) /
        (∫ x, f x ∂(cubeProb n)) ≤ -(∫ x, totalScore x * f x ∂(cubeProb n)))
    (hfirst : ∀ (n : ℕ), 1 ≤ n → ∀ (h : Space n → ℝ),
      Measurable h → (∀ x ∈ cube n, 0 ≤ h x ∧ h x ≤ 1) →
      let b : ℝ := ∫ x, h x ∂(cubeProb n)
      0 < b → ∑ i : Fin n, (∫ x, x i * h x ∂(cubeProb n)) ^ 2 ≤
        (C_fm * b * Real.sqrt (Real.log (Real.exp 1 / b))) ^ 2)
    {K : Set (Space (m + 2))} (hK : SymmBody K)
    (he : tv (unif K) (unif (cube (m + 2))) ≤ 1 / 2000000) {R : ℝ} (hR : 1 ≤ R) :
    (∫ x in K \ scaledBox K R, totalScore x) / (2 : ℝ) ^ (m + 2) ≤
      (5 * 72 * 512 * 3 * (4 * C_sc * C_fm ^ 2 + 21)) *
        tv (unif K) (unif (cube (m + 2))) * Real.exp (-R / 4) := by
  set e := tv (unif K) (unif (cube (m + 2)))
  set K₀ : ℝ := 4 * C_sc * C_fm ^ 2 + 21
  have hK₀_pos : 0 < K₀ := by positivity
  obtain ⟨ha_le, _, _, hvK_le, _, _⟩ := overlap_bounds hK (by linarith)
  have he_nn : 0 ≤ e := div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)
  have hsum_α : ∑ i : Fin (m + 2), coordAlpha K i ≤ 72 * e := sum_coordAlpha_le hK he
  have hA_le : ∑ i : Fin (m + 2), tailLen K i ≤ 32 * e :=
    (sum_tailLen_le hK (by linarith)).trans (by linarith)
  have hl_all : ∀ i : Fin (m + 2), tailLen K i ≤ 1 / 2 := fun i => by
    have := Finset.single_le_sum (fun j _ => (tailLen_mem_Icc K j).1) (Finset.mem_univ i)
    linarith
  have hα_le1 : ∀ i : Fin (m + 2), coordAlpha K i ≤ 1 := fun i => by
    have := Finset.single_le_sum (fun j _ => coordAlpha_nonneg K j) (Finset.mem_univ i)
    linarith
  have htot_cont : Continuous (totalScore (n := m + 2)) := by unfold totalScore coordScore; fun_prop
  have htot_intK : IntegrableOn totalScore K volume :=
    htot_cont.continuousOn.integrableOn_compact hK.compact
  -- Null set Z₀ of points exceeding 1 on some zero-excess coordinate
  let Z₀ : Set (Space (m + 2)) :=
    ⋃ i ∈ Finset.univ.filter (fun i => coordExcess K i = 0), {x ∈ K | 1 < |x i|}
  have hZ₀_null : volume Z₀ = 0 := by
    refine measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun i hi => ?_
    have hb0 : coordExcess K i = 0 := (Finset.mem_filter.mp hi).2
    have hvol0 : vol {x ∈ K | 1 < |x i|} = 0 := by
      unfold coordExcess volFrac at hb0
      exact (div_eq_zero_iff.mp hb0).resolve_right (by positivity)
    have hsub : {x ∈ K | 1 < |x i|} ⊆ K := fun _ hx => hx.1
    have hfin : volume {x ∈ K | 1 < |x i|} < ∞ :=
      (measure_mono hsub).trans_lt hK.compact.measure_lt_top
    unfold vol at hvol0
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hvol0
    exact hvol0.resolve_right hfin.ne
  -- Choose finite N covering K \ Z₀ by shells Q(R + k + 1) \ Q(R + k)
  obtain ⟨M_K, hM_K⟩ := hK.compact.isBounded.subset_closedBall 0
  let N : ℕ := Finset.univ.sup fun i : Fin (m + 2) =>
    if 0 < coordAlpha K i then Nat.ceil (max M_K 0 / coordAlpha K i) + 1 else 0
  let Shell : ℕ → Set (Space (m + 2)) := fun k =>
    K ∩ (scaledBox K (R + (k : ℝ) + 1) \ scaledBox K (R + (k : ℝ)))
  have hShell_meas : ∀ k, MeasurableSet (Shell k) := fun k =>
    hK.compact.isClosed.measurableSet.inter
      ((measurableSet_scaledBox K _).diff (measurableSet_scaledBox K _))
  have hShell_sub : ∀ k, Shell k ⊆ K \ scaledBox K R := by
    intro k x ⟨hxK, _, hxnot⟩
    refine ⟨hxK, fun hxR => hxnot fun i => ?_⟩
    have := hxR i
    have hα := coordAlpha_nonneg K i
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hShell_disj : PairwiseDisjoint (Finset.range N : Set ℕ) Shell := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk_le : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact hx2.2.2 fun i => by
        have := hx1.2.1 i
        have hα := coordAlpha_nonneg K i
        nlinarith
    · have hk_le : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      exact hx1.2.2 fun i => by
        have := hx2.2.1 i
        have hα := coordAlpha_nonneg K i
        nlinarith
  have hcov_ae : (K \ scaledBox K R : Set (Space (m + 2))) =ᵐ[volume]
      ⋃ k ∈ Finset.range N, Shell k := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun x ⟨⟨hxK, hxnotR⟩, hxnotU⟩ => ?_) hZ₀_null
      by_contra hxnotZ
      -- Show x ∈ scaledBox K (R + N)
      have hxN : x ∈ scaledBox K (R + (N : ℝ)) := by
        intro i
        rcases eq_or_lt_of_le (coordAlpha_nonneg K i) with hα0 | hα_pos
        · have hb0 : coordExcess K i = 0 := by
            have h1 : tailLen K i + 4 * coordExcess K i = 0 := hα0.symm
            linarith [(tailLen_mem_Icc K i).1, coordExcess_nonneg K i]
          have hle1 : |x i| ≤ 1 := by
            by_contra hgt; push Not at hgt
            exact hxnotZ (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hb0⟩) ⟨hxK, hgt⟩)
          rw [← hα0]; linarith
        · have hxi_le : |x i| ≤ M_K := by
            have hmem := hM_K hxK
            rw [Metric.mem_closedBall, dist_zero_right] at hmem
            have h1 := norm_le_pi_norm x i
            rw [Real.norm_eq_abs] at h1
            exact h1.trans hmem
          have hN_ge : Nat.ceil (max M_K 0 / coordAlpha K i) + 1 ≤ N := by
            have hsup : (if 0 < coordAlpha K i then Nat.ceil (max M_K 0 / coordAlpha K i) + 1 else 0) ≤ N :=
              Finset.le_sup (f := fun j : Fin (m + 2) =>
                if 0 < coordAlpha K j then Nat.ceil (max M_K 0 / coordAlpha K j) + 1 else 0)
                (Finset.mem_univ i)
            split_ifs at hsup with h'
            · exact hsup
            · exact absurd hα_pos h'
          have hN_real : max M_K 0 / coordAlpha K i ≤ (N : ℝ) := by
            have h1 : max M_K 0 / coordAlpha K i ≤ (Nat.ceil (max M_K 0 / coordAlpha K i) : ℝ) :=
              Nat.le_ceil _
            have h2 : (Nat.ceil (max M_K 0 / coordAlpha K i) : ℝ) ≤ (N : ℝ) := by
              exact_mod_cast (le_trans (Nat.le_succ _) hN_ge)
            linarith
          have hM_le : max M_K 0 ≤ (N : ℝ) * coordAlpha K i := (div_le_iff₀ hα_pos).mp hN_real
          have : M_K ≤ max M_K 0 := le_max_left _ _
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ R) hα_pos.le]
      -- Find minimal k ≤ N with x ∈ scaledBox K (R + k)
      have hex_k : ∃ k : ℕ, x ∈ scaledBox K (R + (k : ℝ)) := ⟨N, hxN⟩
      let k₀ := Nat.find hex_k
      have hk₀_mem : x ∈ scaledBox K (R + (k₀ : ℝ)) := Nat.find_spec hex_k
      have hk₀_ne0 : k₀ ≠ 0 := by
        intro h0; rw [h0, Nat.cast_zero, add_zero] at hk₀_mem; exact hxnotR hk₀_mem
      have hk₀_leN : k₀ ≤ N := Nat.find_le hxN
      obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_ne0
      have hk_ltN : k < N := Nat.lt_of_succ_le (hk_eq ▸ hk₀_leN)
      have hk_lt : k < k₀ := by rw [hk_eq]; exact Nat.lt_succ_self k
      have hk_not : x ∉ scaledBox K (R + (k : ℝ)) := Nat.find_min hex_k hk_lt
      have hxShell : x ∈ Shell k := by
        refine ⟨hxK, ?_, hk_not⟩
        rw [hk_eq] at hk₀_mem
        convert hk₀_mem using 2; push_cast; ring
      exact hxnotU (mem_biUnion (Finset.mem_range.mpr hk_ltN) hxShell)
    · have hemp : (⋃ k ∈ Finset.range N, Shell k) \ (K \ scaledBox K R) = ∅ := by
        ext x
        simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false]
        rintro ⟨hxU, hnot⟩
        rw [mem_iUnion₂] at hxU
        obtain ⟨k, _, hxk⟩ := hxU
        exact hnot (hShell_sub k hxk)
      rw [hemp, measure_empty]
  have hsum_shells : (∫ x in K \ scaledBox K R, totalScore x) =
      ∑ k ∈ Finset.range N, ∫ x in Shell k, totalScore x := by
    rw [setIntegral_congr_set hcov_ae,
      integral_biUnion_finset (Finset.range N) (fun k _ => hShell_meas k) hShell_disj
        (fun k _ => htot_intK.mono_set (fun _ hx => hx.1))]
  -- Bound each shell Shell k (with s = R + k ≥ 1)
  have hshell_bound : ∀ k : ℕ,
      (∫ x in Shell k, totalScore x) / (2 : ℝ) ^ (m + 2) ≤
        (72 * 512 * 3 * K₀) * e * Real.exp (-(R + (k : ℝ)) / 4) := by
    intro k
    set s : ℝ := R + (k : ℝ)
    have hs1 : 1 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) k]
    let Part : Fin (m + 2) → Set (Space (m + 2)) := fun i =>
      {x ∈ K | (∀ j : Fin (m + 2), j < i → |x j| ≤ 1 + s * coordAlpha K j) ∧
        1 + s * coordAlpha K i < |x i| ∧ |x i| ≤ 1 + (s + 1) * coordAlpha K i ∧
        (∀ j : Fin (m + 2), i < j → |x j| ≤ 1 + (s + 1) * coordAlpha K j)}
    have hPart_meas : ∀ i : Fin (m + 2), MeasurableSet (Part i) := by
      intro i
      have h1 : MeasurableSet {x : Space (m + 2) | ∀ j : Fin (m + 2), j < i → |x j| ≤ 1 + s * coordAlpha K j} := by
        have hrew : {x : Space (m + 2) | ∀ j : Fin (m + 2), j < i → |x j| ≤ 1 + s * coordAlpha K j} =
            ⋂ j : Fin (m + 2), ⋂ (_ : j < i), {x : Space (m + 2) | |x j| ≤ 1 + s * coordAlpha K j} := by
          ext x; simp
        rw [hrew]
        exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          measurableSet_le (continuous_abs.comp (continuous_apply j)).measurable measurable_const
      have h2 : MeasurableSet {x : Space (m + 2) | 1 + s * coordAlpha K i < |x i|} :=
        measurableSet_lt measurable_const (continuous_abs.comp (continuous_apply i)).measurable
      have h3 : MeasurableSet {x : Space (m + 2) | |x i| ≤ 1 + (s + 1) * coordAlpha K i} :=
        measurableSet_le (continuous_abs.comp (continuous_apply i)).measurable measurable_const
      have h4 : MeasurableSet {x : Space (m + 2) | ∀ j : Fin (m + 2), i < j → |x j| ≤ 1 + (s + 1) * coordAlpha K j} := by
        have hrew : {x : Space (m + 2) | ∀ j : Fin (m + 2), i < j → |x j| ≤ 1 + (s + 1) * coordAlpha K j} =
            ⋂ j : Fin (m + 2), ⋂ (_ : i < j), {x : Space (m + 2) | |x j| ≤ 1 + (s + 1) * coordAlpha K j} := by
          ext x; simp
        rw [hrew]
        exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          measurableSet_le (continuous_abs.comp (continuous_apply j)).measurable measurable_const
      exact hK.compact.isClosed.measurableSet.inter (h1.inter (h2.inter (h3.inter h4)))
    have hPart_disj : PairwiseDisjoint ((Finset.univ : Finset (Fin (m + 2))) : Set (Fin (m + 2))) Part := by
      intro i₁ _ i₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hx1.2.2.1, hx2.2.1 i₁ hlt]
      · linarith [hx2.2.2.1, hx1.2.1 i₂ hgt]
    have hPart_union : Shell k = ⋃ i ∈ (Finset.univ : Finset (Fin (m + 2))), Part i := by
      ext x
      simp only [Shell, mem_inter_iff, Set.mem_sdiff, mem_iUnion, Finset.mem_univ, exists_prop, true_and]
      constructor
      · rintro ⟨hxK, hxhi, hxlo⟩
        let F := Finset.univ.filter fun j : Fin (m + 2) => 1 + s * coordAlpha K j < |x j|
        have hex : F.Nonempty := by
          simp only [scaledBox, mem_ofPred_eq, not_forall, not_le] at hxlo
          obtain ⟨j, hj⟩ := hxlo
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        let i := F.min' hex
        have hi_mem := Finset.min'_mem F hex
        have hi_gt : 1 + s * coordAlpha K i < |x i| := (Finset.mem_filter.mp hi_mem).2
        refine ⟨i, hxK, fun j hj => ?_, hi_gt, hxhi i, fun j _ => hxhi j⟩
        by_contra hgt; push Not at hgt
        have hle : i ≤ j := Finset.min'_le F j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩)
        exact not_lt_of_ge hle hj
      · rintro ⟨i, hxK, hlt, hgt, hle, hgt'⟩
        refine ⟨hxK, fun j => ?_, fun hall => not_lt_of_ge (hall i) hgt⟩
        rcases lt_trichotomy j i with hj | rfl | hj
        · exact (hlt j hj).trans (by linarith [coordAlpha_nonneg K j])
        · exact hle
        · exact hgt' j hj
    have hsum_parts : (∫ x in Shell k, totalScore x) =
        ∑ i : Fin (m + 2), ∫ x in Part i, totalScore x := by
      rw [hPart_union, integral_biUnion_finset Finset.univ (fun i _ => hPart_meas i) hPart_disj
        (fun i _ => htot_intK.mono_set (fun _ hx => hx.1))]
    -- Bound each Part i
    have hpart_bound : ∀ i : Fin (m + 2),
        (∫ x in Part i, totalScore x) / (2 : ℝ) ^ (m + 2) ≤
          coordAlpha K i * (512 * 3 * K₀) * Real.exp (-s / 4) := by
      intro i
      rcases eq_or_lt_of_le (coordExcess_nonneg K i) with hbi0 | hbi_pos
      · have hsub : Part i ⊆ {x ∈ K | 1 < |x i|} := fun x hx =>
          ⟨hx.1, lt_of_le_of_lt (by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s) (coordAlpha_nonneg K i)]) hx.2.2.1⟩
        have hvol0 : vol {x ∈ K | 1 < |x i|} = 0 := by
          have hb0 : coordExcess K i = 0 := hbi0.symm
          unfold coordExcess volFrac at hb0
          exact (div_eq_zero_iff.mp hb0).resolve_right (by positivity)
        have hsub' : {x ∈ K | 1 < |x i|} ⊆ K := fun _ hx => hx.1
        have hfin : volume {x ∈ K | 1 < |x i|} < ∞ :=
          (measure_mono hsub').trans_lt hK.compact.measure_lt_top
        have hnull0 : volume {x ∈ K | 1 < |x i|} = 0 := by
          unfold vol at hvol0
          rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hvol0
          exact hvol0.resolve_right hfin.ne
        have hnull : volume (Part i) = 0 := measure_mono_null hsub hnull0
        rw [setIntegral_measure_zero _ hnull, zero_div]
        exact mul_nonneg (mul_nonneg (coordAlpha_nonneg K i) (by positivity)) (Real.exp_pos _).le
      -- Case b_i > 0: slice Part i along coordinate i
      set α_i := coordAlpha K i
      have hα_pos : 0 < α_i := by
        change 0 < tailLen K i + 4 * coordExcess K i; linarith [(tailLen_mem_Icc K i).1]
      let e_i := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
      have hmp_i : MeasurePreserving e_i volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
      let l : Fin (m + 1) → ℝ := fun j =>
        if i.succAbove j < i then 1 + s * coordAlpha K (i.succAbove j)
        else 1 + (s + 1) * coordAlpha K (i.succAbove j)
      have hl_ge1 : ∀ j, 1 ≤ l j := fun j => by
        dsimp only [l]; split_ifs <;>
          linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s) (coordAlpha_nonneg K (i.succAbove j)),
            coordAlpha_nonneg K (i.succAbove j)]
      let B : Set (Space (m + 1)) := {y | ∀ j, |y j| ≤ l j}
      let I_i : Set ℝ := {t : ℝ | 1 + s * α_i < |t| ∧ |t| ≤ 1 + (s + 1) * α_i}
      have hIi_meas : MeasurableSet I_i :=
        (measurableSet_lt measurable_const continuous_abs.measurable).inter
          (measurableSet_le continuous_abs.measurable measurable_const)
      have hIi_vol : volume.real I_i = 2 * α_i := by
        have hsplit : I_i = Ioc (1 + s * α_i) (1 + (s + 1) * α_i) ∪
            Ico (-(1 + (s + 1) * α_i)) (-(1 + s * α_i)) := by
          ext t
          simp only [I_i, mem_ofPred_eq, mem_union, mem_Ioc, mem_Ico]
          have hpos1 : 0 < 1 + s * α_i := by nlinarith
          constructor
          · rintro ⟨h1, h2⟩
            rcases le_total 0 t with ht0 | ht0
            · left; rw [abs_of_nonneg ht0] at h1 h2; exact ⟨h1, h2⟩
            · right; rw [abs_of_nonpos ht0] at h1 h2; exact ⟨by linarith, by linarith⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · rw [abs_of_pos (by linarith)]; exact ⟨h1, h2⟩
            · rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
        have hdisj : Disjoint (Ioc (1 + s * α_i) (1 + (s + 1) * α_i))
            (Ico (-(1 + (s + 1) * α_i)) (-(1 + s * α_i))) := by
          rw [Set.disjoint_left]; intro t h1 h2; nlinarith [h1.1, h2.2]
        rw [hsplit, Measure.real, measure_union hdisj measurableSet_Ico,
          ENNReal.toReal_add measure_Ioc_lt_top.ne measure_Ico_lt_top.ne]
        change volume.real (Ioc (1 + s * α_i) (1 + (s + 1) * α_i)) +
          volume.real (Ico (-(1 + (s + 1) * α_i)) (-(1 + s * α_i))) = 2 * α_i
        rw [Real.volume_real_Ioc_of_le (by linarith), Real.volume_real_Ico_of_le (by linarith)]
        ring
      have hB_comp : IsCompact B := by
        have hB_eq : B = diagFrame l (fun j => lt_of_lt_of_le zero_lt_one (hl_ge1 j)) '' cube (m + 1) :=
          (diagFrame_image_cube l _).symm
        rw [hB_eq]
        exact (Witnesses.cube_symmBody (m + 1)).compact.image
          (diagFrame l _).toLinearMap.continuous_of_finiteDimensional
      have hB_conv : Convex ℝ B := by
        have hB_eq : B = diagFrame l (fun j => lt_of_lt_of_le zero_lt_one (hl_ge1 j)) '' cube (m + 1) :=
          (diagFrame_image_cube l _).symm
        rw [hB_eq]
        exact (Witnesses.cube_symmBody (m + 1)).convex.linear_image (diagFrame l _).toLinearMap
      -- Fubini on Part i via e_i
      have hmem_Part : ∀ (t : ℝ) (y : Space (m + 1)),
          e_i.symm (t, y) ∈ Part i ↔ t ∈ I_i ∧ y ∈ B ∧ e_i.symm (t, y) ∈ K := by
        intro t y
        constructor
        · rintro ⟨hxK, hlt, hgt, hle, hgt'⟩
          refine ⟨⟨by simpa [e_i] using hgt, by simpa [e_i] using hle⟩, fun j => ?_, hxK⟩
          dsimp only [l]
          split_ifs with hj
          · simpa [e_i] using hlt (i.succAbove j) hj
          · have hne : i.succAbove j ≠ i := Fin.succAbove_ne i j
            have hgtj : i < i.succAbove j := lt_of_le_of_ne (le_of_not_gt hj) hne.symm
            simpa [e_i] using hgt' (i.succAbove j) hgtj
        · rintro ⟨⟨hgt, hle⟩, hyB, hxK⟩
          refine ⟨hxK, fun k hk => ?_, by simpa [e_i] using hgt, by simpa [e_i] using hle, fun k hk => ?_⟩
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk.ne
            have := hyB j; dsimp only [l] at this; split_ifs at this with h'
            · simpa [e_i] using this
            · exact absurd hk h'
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk.ne'
            have := hyB j; dsimp only [l] at this; split_ifs at this with hlt'
            · exact absurd (lt_trans hk hlt') (lt_irrefl _)
            · simpa [e_i] using this
      have hscore_split : ∀ (t : ℝ) (y : Space (m + 1)),
          totalScore (e_i.symm (t, y)) = (3 * t ^ 2 - 1) + totalScore y := by
        intro t y
        unfold totalScore coordScore
        rw [Fin.sum_univ_succAbove _ i]
        simp [e_i]
      have hint_prod : Integrable (fun p : ℝ × Space (m + 1) =>
          (Part i).indicator totalScore (e_i.symm p)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        have h1 : Integrable ((Part i).indicator totalScore) volume :=
          (integrable_indicator_iff (hPart_meas i)).mpr (htot_intK.mono_set fun _ hx => hx.1)
        exact (hmp_i.symm.integrable_comp_emb e_i.symm.measurableEmbedding).mpr h1
      have hFub : (∫ x in Part i, totalScore x) =
          ∫ t in I_i, ∫ y in B ∩ {y : Space (m + 1) | e_i.symm (t, y) ∈ K},
            ((3 * t ^ 2 - 1) + totalScore y) := by
        rw [← integral_indicator (hPart_meas i),
          ← hmp_i.symm.integral_comp e_i.symm.measurableEmbedding ((Part i).indicator totalScore),
          Measure.volume_eq_prod, integral_prod _ hint_prod]
        have hinner : ∀ t : ℝ,
            (∫ y : Space (m + 1), (Part i).indicator totalScore (e_i.symm (t, y))) =
              I_i.indicator (fun t => ∫ y in B ∩ {y : Space (m + 1) | e_i.symm (t, y) ∈ K},
                ((3 * t ^ 2 - 1) + totalScore y)) t := by
          intro t
          by_cases ht : t ∈ I_i
          · rw [indicator_of_mem ht]
            have hDm : MeasurableSet (B ∩ {y : Space (m + 1) | e_i.symm (t, y) ∈ K}) :=
              hB_comp.isClosed.measurableSet.inter
                (hK.compact.isClosed.measurableSet.preimage
                  (e_i.symm.measurable.comp measurable_prodMk_left))
            rw [← integral_indicator hDm]
            congr 1; ext y
            by_cases hy : y ∈ B ∩ {y : Space (m + 1) | e_i.symm (t, y) ∈ K}
            · rw [indicator_of_mem ((hmem_Part t y).mpr ⟨ht, hy.1, hy.2⟩), indicator_of_mem hy,
                hscore_split]
            · rw [indicator_of_notMem (fun h => hy ⟨((hmem_Part t y).mp h).2.1, ((hmem_Part t y).mp h).2.2⟩),
                indicator_of_notMem hy]
          · rw [indicator_of_notMem ht]
            have hzero : (fun y : Space (m + 1) => (Part i).indicator totalScore (e_i.symm (t, y))) = 0 := by
              ext y; rw [indicator_of_notMem (fun h => ht ((hmem_Part t y).mp h).1)]; rfl
            rw [hzero]; simp
        simp_rw [hinner]
        rw [integral_indicator hIi_meas]
      -- Bound the inner slice integral for each t ∈ I_i
      set V : ℝ := ∏ j : Fin (m + 1), l j
      have hV_ge1 : 1 ≤ V := one_le_prod_real Finset.univ l fun j _ => hl_ge1 j
      have hV_pos : 0 < V := lt_of_lt_of_le zero_lt_one hV_ge1
      have hV_ub : V ≤ Real.exp (72 * (s + 1) * e) := by
        have h1 : V ≤ ∏ k : Fin (m + 2), (1 + (s + 1) * coordAlpha K k) := by
          calc V = ∏ j : Fin (m + 1), l j := rfl
            _ ≤ ∏ j : Fin (m + 1), (1 + (s + 1) * coordAlpha K (i.succAbove j)) :=
                prod_le_prod_real Finset.univ _ _ (fun j _ => by linarith [hl_ge1 j]) fun j _ => by
                  dsimp only [l]; split_ifs <;> nlinarith [coordAlpha_nonneg K (i.succAbove j)]
            _ ≤ (1 + (s + 1) * coordAlpha K i) *
                  ∏ j : Fin (m + 1), (1 + (s + 1) * coordAlpha K (i.succAbove j)) := by
                have hprod_nn : 0 ≤ ∏ j : Fin (m + 1), (1 + (s + 1) * coordAlpha K (i.succAbove j)) :=
                  Finset.prod_nonneg fun j _ => by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s + 1) (coordAlpha_nonneg K (i.succAbove j))]
                have hfac : 1 ≤ 1 + (s + 1) * coordAlpha K i := by
                  linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s + 1) (coordAlpha_nonneg K i)]
                nlinarith
            _ = ∏ k : Fin (m + 2), (1 + (s + 1) * coordAlpha K k) :=
                (Fin.prod_univ_succAbove (fun k : Fin (m + 2) => 1 + (s + 1) * coordAlpha K k) i).symm
        calc V ≤ ∏ k : Fin (m + 2), (1 + (s + 1) * coordAlpha K k) := h1
          _ ≤ Real.exp (∑ k : Fin (m + 2), (s + 1) * coordAlpha K k) :=
              prod_one_add_le_exp_sum Finset.univ _ fun k _ =>
                mul_nonneg (by linarith) (coordAlpha_nonneg K k)
          _ = Real.exp ((s + 1) * ∑ k : Fin (m + 2), coordAlpha K k) := by rw [← Finset.mul_sum]
          _ ≤ Real.exp (72 * (s + 1) * e) := Real.exp_le_exp.mpr (by nlinarith)
      have hSl_ub : 3 * ∑ j : Fin (m + 1), ((l j) ^ 2 - 1) ≤ 9 * (s + 1) ^ 2 := by
        have hterm : ∀ j : Fin (m + 1), (l j) ^ 2 - 1 ≤ 3 * (s + 1) ^ 2 * coordAlpha K (i.succAbove j) := by
          intro j
          have hlj_ub : l j ≤ 1 + (s + 1) * coordAlpha K (i.succAbove j) := by
            dsimp only [l]; split_ifs <;> linarith [coordAlpha_nonneg K (i.succAbove j)]
          have hlj_nn : 0 ≤ l j := by linarith [hl_ge1 j]
          have hαj := coordAlpha_nonneg K (i.succAbove j)
          have hαj1 := hα_le1 (i.succAbove j)
          have hsum_le : l j + 1 ≤ 3 * (s + 1) := by nlinarith
          have hdiff_le : l j - 1 ≤ (s + 1) * coordAlpha K (i.succAbove j) := by linarith
          have hfact : (l j) ^ 2 - 1 = (l j - 1) * (l j + 1) := by ring
          rw [hfact]
          have h1 : (l j - 1) * (l j + 1) ≤ ((s + 1) * coordAlpha K (i.succAbove j)) * (3 * (s + 1)) :=
            mul_le_mul hdiff_le hsum_le (by linarith) (mul_nonneg (by linarith) hαj)
          linarith
        have hsum1 : ∑ j : Fin (m + 1), ((l j) ^ 2 - 1) ≤
            3 * (s + 1) ^ 2 * ∑ j : Fin (m + 1), coordAlpha K (i.succAbove j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ => hterm j
        have hsum2 : ∑ j : Fin (m + 1), coordAlpha K (i.succAbove j) ≤ 72 * e := by
          have : ∑ j : Fin (m + 1), coordAlpha K (i.succAbove j) ≤ ∑ k : Fin (m + 2), coordAlpha K k := by
            rw [Fin.sum_univ_succAbove _ i]; linarith [coordAlpha_nonneg K i]
          linarith
        have h72e : 72 * e ≤ 1 := by linarith
        nlinarith [sq_nonneg (s + 1)]
      have hslice_pt : ∀ t ∈ I_i,
          (∫ y in B ∩ {y : Space (m + 1) | e_i.symm (t, y) ∈ K}, ((3 * t ^ 2 - 1) + totalScore y)) /
            (2 : ℝ) ^ (m + 1) ≤ (512 * 3 * K₀) * Real.exp (-s / 4) := by
        intro t ht
        let D : Set (Space (m + 1)) := B ∩ {y : Space (m + 1) | e_i.symm (t, y) ∈ K}
        have hcont_ei : Continuous (fun y : Space (m + 1) => e_i.symm (t, y)) := by
          refine continuous_pi fun r => ?_
          by_cases hri : r = i
          · subst hri; simpa [e_i] using continuous_const
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hri
            simpa [e_i] using continuous_apply j
        have hD_closed : IsClosed D :=
          hB_comp.isClosed.inter (hK.compact.isClosed.preimage hcont_ei)
        have hD_comp : IsCompact D := hB_comp.of_isClosed_subset hD_closed inter_subset_left
        have hD_conv : Convex ℝ D := by
          refine hB_conv.inter fun y₁ hy₁ y₂ hy₂ a b ha hb hab => ?_
          show e_i.symm (t, a • y₁ + b • y₂) ∈ K
          have hlin : e_i.symm (t, a • y₁ + b • y₂) = a • e_i.symm (t, y₁) + b • e_i.symm (t, y₂) := by
            ext r; by_cases hri : r = i
            · subst hri; simp [e_i]; rw [← add_mul, hab, one_mul]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hri; simp [e_i]
          rw [hlin]; exact hK.convex hy₁ hy₂ ha hb hab
        set q : ℝ := (vol D / (2 : ℝ) ^ (m + 1)) / V
        have hq_nn : 0 ≤ q := div_nonneg (div_nonneg ENNReal.toReal_nonneg (by positivity)) hV_pos.le
        have hq_le1 : q ≤ 1 := by
          have hvolB : vol B = V * (2 : ℝ) ^ (m + 1) := by
            have hB_eq : B = diagFrame l (fun j => lt_of_lt_of_le zero_lt_one (hl_ge1 j)) '' cube (m + 1) :=
              (diagFrame_image_cube l _).symm
            rw [hB_eq, vol_image_frame, diagFrame_det, abs_of_pos hV_pos, Witnesses.vol_cube]
          have hD_leB : vol D ≤ vol B :=
            ENNReal.toReal_mono hB_comp.measure_lt_top.ne (measure_mono inter_subset_left)
          dsimp only [q]
          rw [div_le_one hV_pos, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1))]
          linarith
        have hVq_le : V * q ≤ 6 * Real.exp (-s) := by
          have hVq_eq : V * q = vol D / (2 : ℝ) ^ (m + 1) := by
            dsimp only [q]; field_simp [hV_pos.ne']
          rw [hVq_eq]
          have hle_v : vol D / (2 : ℝ) ^ (m + 1) ≤ sliceV K i |t| := by
            have hev : sliceV K i |t| = sliceV K i t := by
              rcases le_total 0 t with h0 | h0
              · rw [abs_of_nonneg h0]
              · rw [abs_of_nonpos h0, sliceV_even hK]
            rw [hev]; unfold sliceV vol
            exact div_le_div_of_nonneg_right
              (ENNReal.toReal_mono (slice_measure_lt_top hK.toConvexBody i t).ne
                (measure_mono inter_subset_right)) (by positivity)
          have ht_gt : 0 < |t| - 1 := by nlinarith [ht.1]
          have htail := sliceV_exp_tail hK hvK_le i (hl_all i) hbi_pos ht_gt
          have hrew : 1 + (|t| - 1) = |t| := by ring
          rw [hrew] at htail
          have harg : -(|t| - 1) / α_i ≤ -s := by
            rw [neg_div, neg_le_neg_iff, le_div_iff₀ hα_pos]; linarith [ht.1]
          exact hle_v.trans (htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)))
        have htot_D := slice_totalScore_bound hC_sc hC_fm hlogc hfirst hl_ge1 hD_comp hD_conv inter_subset_left
        have hsplit_int : (∫ y in D, ((3 * t ^ 2 - 1) + totalScore y)) / (2 : ℝ) ^ (m + 1) =
            (3 * t ^ 2 - 1) * (V * q) + (∫ y in D, totalScore y) / (2 : ℝ) ^ (m + 1) := by
          have htot_cont' : Continuous (totalScore (n := m + 1)) := by unfold totalScore coordScore; fun_prop
          rw [integral_add (continuousOn_const.integrableOn_compact hD_comp)
              (htot_cont'.continuousOn.integrableOn_compact hD_comp),
            setIntegral_const, smul_eq_mul, add_div]
          congr 1
          change (vol D * (3 * t ^ 2 - 1)) / (2 : ℝ) ^ (m + 1) = (3 * t ^ 2 - 1) * (V * q)
          dsimp only [q]; field_simp [hV_pos.ne']
        have ht_bound : 3 * t ^ 2 - 1 ≤ 12 * (s + 1) ^ 2 := by
          have habs : |t| ≤ 2 * (s + 1) := by
            have := ht.2
            have := hα_le1 i
            nlinarith
          have hsq : t ^ 2 ≤ 4 * (s + 1) ^ 2 := by
            rw [← sq_abs t]; nlinarith [abs_nonneg t]
          linarith
        have hq_le_sqrt : q ≤ Real.sqrt q := by
          rw [Real.le_sqrt hq_nn hq_nn]; nlinarith
        have hcomb1 : (∫ y in D, ((3 * t ^ 2 - 1) + totalScore y)) / (2 : ℝ) ^ (m + 1) ≤
            K₀ * (s + 1) ^ 2 * (V * Real.sqrt q) := by
          rw [hsplit_int]
          have h1 : (3 * t ^ 2 - 1) * (V * q) ≤ 12 * (s + 1) ^ 2 * (V * Real.sqrt q) := by
            calc (3 * t ^ 2 - 1) * (V * q) ≤ (12 * (s + 1) ^ 2) * (V * q) :=
                  mul_le_mul_of_nonneg_right ht_bound (mul_nonneg hV_pos.le hq_nn)
              _ ≤ (12 * (s + 1) ^ 2) * (V * Real.sqrt q) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_le_sqrt hV_pos.le) (by positivity)
          have h2 : (4 * C_sc * C_fm ^ 2 + 3 * ∑ j : Fin (m + 1), ((l j) ^ 2 - 1)) ≤
              (4 * C_sc * C_fm ^ 2 + 9) * (s + 1) ^ 2 := by
            have hs12 : 1 ≤ (s + 1) ^ 2 := by nlinarith
            nlinarith [mul_nonneg hC_sc.le (sq_nonneg C_fm)]
          have h3 : (∫ y in D, totalScore y) / (2 : ℝ) ^ (m + 1) ≤
              (4 * C_sc * C_fm ^ 2 + 9) * (s + 1) ^ 2 * (V * Real.sqrt q) := by
            calc (∫ y in D, totalScore y) / (2 : ℝ) ^ (m + 1)
                ≤ (4 * C_sc * C_fm ^ 2 + 3 * ∑ j : Fin (m + 1), ((l j) ^ 2 - 1)) * (V * Real.sqrt q) := by
                  linarith [htot_D]
              _ ≤ (4 * C_sc * C_fm ^ 2 + 9) * (s + 1) ^ 2 * (V * Real.sqrt q) :=
                  mul_le_mul_of_nonneg_right h2 (mul_nonneg hV_pos.le (Real.sqrt_nonneg q))
          have hK₀_eq : 12 * (s + 1) ^ 2 * (V * Real.sqrt q) +
              (4 * C_sc * C_fm ^ 2 + 9) * (s + 1) ^ 2 * (V * Real.sqrt q) =
              K₀ * (s + 1) ^ 2 * (V * Real.sqrt q) := by dsimp only [K₀]; ring
          linarith
        -- Bound V * √q = √V * √(V * q) ≤ 3 * exp(36 * (s + 1) * e - s / 2)
        have hVsqrt : V * Real.sqrt q ≤ 3 * Real.exp (-(3 / 8 : ℝ) * s) := by
          have hrew : V * Real.sqrt q = Real.sqrt V * Real.sqrt (V * q) := by
            rw [Real.sqrt_mul hV_pos.le, ← mul_assoc, Real.mul_self_sqrt hV_pos.le]
          rw [hrew]
          have hsqV : Real.sqrt V ≤ Real.exp (36 * (s + 1) * e) := by
            calc Real.sqrt V ≤ Real.sqrt (Real.exp (72 * (s + 1) * e)) := Real.sqrt_le_sqrt hV_ub
              _ = Real.exp (36 * (s + 1) * e) := by
                  rw [← Real.exp_half]; congr 1; ring
          have hsqVq : Real.sqrt (V * q) ≤ 3 * Real.exp (-s / 2) := by
            calc Real.sqrt (V * q) ≤ Real.sqrt (6 * Real.exp (-s)) := Real.sqrt_le_sqrt hVq_le
              _ = Real.sqrt 6 * Real.sqrt (Real.exp (-s)) := Real.sqrt_mul (by norm_num) _
              _ = Real.sqrt 6 * Real.exp (-s / 2) := by rw [← Real.exp_half]
              _ ≤ 3 * Real.exp (-s / 2) := by
                  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                  rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have hprod := mul_le_mul hsqV hsqVq (Real.sqrt_nonneg _) (Real.exp_pos _).le
          calc Real.sqrt V * Real.sqrt (V * q)
              ≤ Real.exp (36 * (s + 1) * e) * (3 * Real.exp (-s / 2)) := hprod
            _ = 3 * Real.exp (36 * (s + 1) * e + -s / 2) := by rw [Real.exp_add]; ring
            _ ≤ 3 * Real.exp (-(3 / 8 : ℝ) * s) := by
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
                have : 36 * (s + 1) * e ≤ (1 / 8 : ℝ) * s := by nlinarith
                linarith
        -- Absorb (s + 1)^2 ≤ 512 * exp(s / 8)
        have hpoly : (s + 1) ^ 2 ≤ 512 * Real.exp (s / 8) := by
          have hexp_ge : 1 + s / 16 ≤ Real.exp (s / 16) := by linarith [Real.add_one_le_exp (s / 16)]
          have hsq : (1 + s / 16) ^ 2 ≤ Real.exp (s / 8) := by
            have h1 : (1 + s / 16) ^ 2 ≤ (Real.exp (s / 16)) ^ 2 := by nlinarith
            have h2 : (Real.exp (s / 16)) ^ 2 = Real.exp (s / 8) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            linarith
          nlinarith
        calc (∫ y in D, ((3 * t ^ 2 - 1) + totalScore y)) / (2 : ℝ) ^ (m + 1)
            ≤ K₀ * (s + 1) ^ 2 * (V * Real.sqrt q) := hcomb1
          _ ≤ K₀ * (512 * Real.exp (s / 8)) * (3 * Real.exp (-(3 / 8 : ℝ) * s)) := by
              have h1 := mul_le_mul_of_nonneg_left hVsqrt (by positivity : 0 ≤ K₀ * (s + 1) ^ 2)
              have h2 := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpoly hK₀_pos.le) (by positivity : 0 ≤ 3 * Real.exp (-(3 / 8 : ℝ) * s))
              exact h1.trans h2
          _ = (512 * 3 * K₀) * Real.exp (-s / 4) := by
              have hexp_eq : Real.exp (s / 8) * Real.exp (-(3 / 8 : ℝ) * s) = Real.exp (-s / 4) := by
                rw [← Real.exp_add]; congr 1; ring
              calc K₀ * (512 * Real.exp (s / 8)) * (3 * Real.exp (-(3 / 8 : ℝ) * s))
                  = (512 * 3 * K₀) * (Real.exp (s / 8) * Real.exp (-(3 / 8 : ℝ) * s)) := by ring
                _ = (512 * 3 * K₀) * Real.exp (-s / 4) := by rw [hexp_eq]
      -- Integrate hslice_pt over t ∈ I_i
      rw [hFub]
      have h2pow : (2 : ℝ) ^ (m + 2) = (2 : ℝ) ^ (m + 1) * 2 := by rw [pow_succ]
      rw [h2pow, ← div_div, ← integral_div]
      have hint_lhs : IntegrableOn (fun t : ℝ =>
          (∫ y in B ∩ {y : Space (m + 1) | e_i.symm (t, y) ∈ K}, ((3 * t ^ 2 - 1) + totalScore y)) /
            (2 : ℝ) ^ (m + 1)) I_i volume := by
        have h1 : Integrable (fun t : ℝ =>
            ∫ y : Space (m + 1), (Part i).indicator totalScore (e_i.symm (t, y))) volume :=
          hint_prod.integral_prod_left
        have hcongr : IntegrableOn (fun t : ℝ =>
            ∫ y in B ∩ {y : Space (m + 1) | e_i.symm (t, y) ∈ K}, ((3 * t ^ 2 - 1) + totalScore y))
            I_i volume := by
          refine h1.integrableOn.congr_fun (fun t ht => ?_) hIi_meas
          have hDm : MeasurableSet (B ∩ {y : Space (m + 1) | e_i.symm (t, y) ∈ K}) :=
            hB_comp.isClosed.measurableSet.inter
              (hK.compact.isClosed.measurableSet.preimage
                (e_i.symm.measurable.comp measurable_prodMk_left))
          rw [← integral_indicator hDm]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only
          by_cases hy : y ∈ B ∩ {y : Space (m + 1) | e_i.symm (t, y) ∈ K}
          · rw [indicator_of_mem ((hmem_Part t y).mpr ⟨ht, hy.1, hy.2⟩), indicator_of_mem hy,
              hscore_split]
          · rw [indicator_of_notMem (fun h => hy ⟨((hmem_Part t y).mp h).2.1, ((hmem_Part t y).mp h).2.2⟩),
              indicator_of_notMem hy]
        exact hcongr.div_const _
      have hIi_fin : volume I_i < ∞ := by
        have hsub : I_i ⊆ Icc (-(1 + (s + 1) * α_i)) (1 + (s + 1) * α_i) := fun t ht =>
          abs_le.mp ht.2
        exact (measure_mono hsub).trans_lt measure_Icc_lt_top
      have hle_int := setIntegral_mono_on hint_lhs
        (integrableOn_const (hs := hIi_fin.ne)) hIi_meas hslice_pt
      rw [setIntegral_const, smul_eq_mul, hIi_vol] at hle_int
      have hdiv2 := div_le_div_of_nonneg_right hle_int (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    rw [hsum_parts, Finset.sum_div]
    calc (∑ i : Fin (m + 2), (∫ x in Part i, totalScore x) / (2 : ℝ) ^ (m + 2))
        ≤ ∑ i : Fin (m + 2), coordAlpha K i * (512 * 3 * K₀) * Real.exp (-s / 4) :=
          Finset.sum_le_sum fun i _ => hpart_bound i
      _ = (∑ i : Fin (m + 2), coordAlpha K i) * (512 * 3 * K₀) * Real.exp (-s / 4) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ (72 * 512 * 3 * K₀) * e * Real.exp (-s / 4) := by
          have := mul_le_mul_of_nonneg_right hsum_α
            (mul_nonneg (by positivity : 0 ≤ 512 * 3 * K₀) (Real.exp_pos (-s / 4)).le)
          linarith
  -- Sum over k ∈ Finset.range N via geometric series
  rw [hsum_shells, Finset.sum_div]
  have hgeom : (∑ k ∈ Finset.range N, Real.exp (-(R + (k : ℝ)) / 4)) ≤ 5 * Real.exp (-R / 4) := by
    have hrew : ∀ k : ℕ, Real.exp (-(R + (k : ℝ)) / 4) =
        Real.exp (-R / 4) * (Real.exp (-(1 / 4 : ℝ))) ^ k := by
      intro k
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1; ring
    simp_rw [hrew, ← Finset.mul_sum]
    set q : ℝ := Real.exp (-(1 / 4 : ℝ))
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_le : q ≤ 4 / 5 := by
      have h1 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
      dsimp only [q]
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hq_lt1 : q < 1 := by linarith
    have hsum_le : (∑ k ∈ Finset.range N, q ^ k) ≤ 5 := by
      rw [geom_sum_eq hq_lt1.ne]
      have hnum : q ^ N - 1 ≥ -1 := by linarith [pow_nonneg hq_pos.le N]
      have hden : q - 1 ≤ -(1 / 5 : ℝ) := by linarith
      have h1 : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [h1, div_le_iff₀ (by linarith : 0 < 1 - q)]
      nlinarith [pow_nonneg hq_pos.le N]
    have := mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos (-R / 4)).le
    linarith
  calc (∑ k ∈ Finset.range N, (∫ x in Shell k, totalScore x) / (2 : ℝ) ^ (m + 2))
      ≤ ∑ k ∈ Finset.range N, (72 * 512 * 3 * K₀) * e * Real.exp (-(R + (k : ℝ)) / 4) :=
        Finset.sum_le_sum fun k _ => hshell_bound k
    _ = (72 * 512 * 3 * K₀) * e * ∑ k ∈ Finset.range N, Real.exp (-(R + (k : ℝ)) / 4) := by
        rw [← Finset.mul_sum]
    _ ≤ (72 * 512 * 3 * K₀) * e * (5 * Real.exp (-R / 4)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (5 * 72 * 512 * 3 * K₀) * e * Real.exp (-R / 4) := by ring

/-! ### Section 5: Diagonal rescaling and proof of `lem_outside` -/

set_option maxHeartbeats 600000 in
/-- **Lemma 7.1 (§7 `lem:outside`).**
There exist absolute constants `ε₀, c, C > 0` such that for every `n ≥ 1`, every
origin-symmetric convex body `K ⊆ ℝ^n`, writing `e = tv (unif K) (unif (cube n))`, and
every `R ≥ 1` with `R * e ≤ ε₀`, there exist a symmetric convex body `K' ⊆ cube n`
and `p ∈ [1/2, 2]` such that:
1. `missingFrac K' ≤ C * R * e`,
2. `missingTrace K' - 2 * missingFrac K' ≤ p * gap (unif K) + C * e * Real.exp (-c * R)`,
3. `|distCube (unif K') - distCube (unif K)| ≤ C * e * Real.exp (-c * R)`. -/
theorem lem_outside :
    ∃ ε₀ c C : ℝ, 0 < ε₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), SymmBody K →
        let e : ℝ := tv (unif K) (unif (cube n))
        ∀ (R : ℝ), 1 ≤ R → R * e ≤ ε₀ →
        ∃ (K' : Set (Space n)) (p : ℝ),
          SymmBody K' ∧ K' ⊆ cube n ∧
          (1 / 2 : ℝ) ≤ p ∧ p ≤ 2 ∧
          missingFrac K' ≤ C * R * e ∧
          missingTrace K' - 2 * missingFrac K' ≤ p * gap (unif K) + C * e * Real.exp (-c * R) ∧
          |distCube (unif K') - distCube (unif K)| ≤ C * e * Real.exp (-c * R) := by
  obtain ⟨C_sc, hC_sc, hlogc⟩ := ScalarMarginals.cube_logConcave_trace_lower
  obtain ⟨C_fm, hC_fm, hfirst⟩ := ScalarMarginals.cube_bounded_first_moment
  set K₀ : ℝ := 4 * C_sc * C_fm ^ 2 + 21
  set C_tr : ℝ := 5 * 72 * 512 * 3 * K₀
  set C : ℝ := max 1000 C_tr
  refine ⟨1 / 2000000, 1 / 4, C, by norm_num, by norm_num, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro n hn K hK e R hR hRe
  have he_nn : 0 ≤ e := div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  -- Base case 1: e = 0
  rcases eq_or_lt_of_le he_nn with he0 | he_pos
  · obtain ⟨K', p, hK', hsub, hp1, hp2, hmf, hmt, hdist⟩ := lem_outside_e_zero hK he0.symm
    exact ⟨K', p, hK', hsub, hp1, hp2, by rw [hmf, ← he0]; simp,
      by rw [hmt, ← he0]; simp, by rw [hdist, ← he0]; simp⟩
  -- Base case 2: n = 1
  rcases eq_or_lt_of_le hn with rfl | hn2
  · obtain ⟨K', p, hK', hsub, hp1, hp2, hmf, hmt, hdist⟩ := lem_outside_dim_one hK
    refine ⟨K', p, hK', hsub, hp1, hp2, ?_, ?_, ?_⟩
    · rw [hmf]; positivity
    · rw [hmt]; linarith [show 0 ≤ C * e * Real.exp (-(1 / 4 : ℝ) * R) by positivity]
    · rw [hdist]; positivity
  -- Main case: n = m + 2, e > 0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have he_le : e ≤ 1 / 2000000 := by nlinarith
  obtain ⟨ha_le, hb_le, hvK_lo, hvK_hi, hQ_split, hK_split⟩ := overlap_bounds hK (by linarith)
  have hsum_α : ∑ i : Fin (m + 2), coordAlpha K i ≤ 72 * e := sum_coordAlpha_le hK he_le
  -- Diagonal rescaling L = boxFrame K R
  let L : Frame (m + 2) := boxFrame K R (by linarith)
  have hdet_eq : L.det.val = ∏ i : Fin (m + 2), (1 + R * coordAlpha K i) :=
    diagFrame_det (scaleVec K R) (scaleVec_pos K (by linarith))
  have hdet_ge1 : 1 ≤ L.det.val := by
    rw [hdet_eq]
    exact one_le_prod_real Finset.univ _ fun i _ => one_le_scaleVec K (by linarith) i
  have hdet_pos : 0 < L.det.val := lt_of_lt_of_le zero_lt_one hdet_ge1
  have hdet_le : L.det.val ≤ 1 + 144 * R * e := by
    rw [hdet_eq]
    have h1 : (∏ i : Fin (m + 2), (1 + R * coordAlpha K i)) ≤ Real.exp (72 * R * e) := by
      calc (∏ i : Fin (m + 2), (1 + R * coordAlpha K i))
          ≤ Real.exp (∑ i : Fin (m + 2), R * coordAlpha K i) :=
            prod_one_add_le_exp_sum Finset.univ _ fun i _ =>
              mul_nonneg (by linarith) (coordAlpha_nonneg K i)
        _ = Real.exp (R * ∑ i : Fin (m + 2), coordAlpha K i) := by rw [← Finset.mul_sum]
        _ ≤ Real.exp (72 * R * e) := Real.exp_le_exp.mpr (by nlinarith)
    set u := 72 * R * e
    have hu0 : 0 ≤ u := by positivity
    have hu12 : u ≤ 1 / 2 := by dsimp only [u]; linarith
    have hexp_ub : Real.exp u ≤ 1 + 2 * u := by
      have hneg : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      rw [Real.exp_neg, le_inv_comm₀ (by linarith) (Real.exp_pos u)] at hneg
      have h2 : (1 - u)⁻¹ ≤ 1 + 2 * u := by
        rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - u)]
        nlinarith
      exact hneg.trans h2
    linarith
  let Kt : Set (Space (m + 2)) := L.symm '' K
  let K' : Set (Space (m + 2)) := Kt ∩ cube (m + 2)
  set p : ℝ := volFrac Kt
  have hKt_symm : SymmBody Kt :=
    { compact := hK.compact.image L.symm.toLinearMap.continuous_of_finiteDimensional
      convex := hK.convex.linear_image L.symm.toLinearMap
      interiorNonempty := ⟨0, by
        have hopen : IsOpen (L.symm '' interior K) := by
          have heq : L.symm '' interior K = L ⁻¹' interior K := by
            ext y; exact ⟨fun ⟨z, hz, hy⟩ => by rw [mem_preimage, ← hy, L.apply_symm_apply]; exact hz,
              fun h => ⟨L y, h, L.symm_apply_apply y⟩⟩
          rw [heq]; exact isOpen_interior.preimage L.toLinearMap.continuous_of_finiteDimensional
        exact interior_maximal (image_mono interior_subset) hopen
          ⟨0, symmBody_zero_mem_interior hK, map_zero L.symm⟩⟩
      symm := by rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, hK.symm x hx, map_neg L.symm x⟩ }
  have hK'_symm : SymmBody K' :=
    { compact := hKt_symm.compact.inter (Witnesses.cube_symmBody (m + 2)).compact
      convex := hKt_symm.convex.inter (Witnesses.cube_symmBody (m + 2)).convex
      interiorNonempty := ⟨0, by
        rw [interior_inter]
        exact ⟨symmBody_zero_mem_interior hKt_symm,
          symmBody_zero_mem_interior (Witnesses.cube_symmBody (m + 2))⟩⟩
      symm := fun x hx => ⟨hKt_symm.symm x hx.1, (Witnesses.cube_symmBody (m + 2)).symm x hx.2⟩ }
  have hLsymm_det : |L.symm.det.val| = (L.det.val)⁻¹ := by
    rw [frame_symm_det_abs L, abs_of_pos hdet_pos]
  have hp_eq : p = volFrac K / L.det.val := by
    dsimp only [p]; unfold volFrac
    rw [vol_image_frame L.symm K, hLsymm_det]; ring
  have hp_lo : (1 / 2 : ℝ) ≤ p := by
    rw [hp_eq, le_div_iff₀ hdet_pos]
    have hdet_32 : L.det.val ≤ 3 / 2 := by linarith
    have hb_nn : 0 ≤ volFrac (K \ cube (m + 2)) := div_nonneg ENNReal.toReal_nonneg (by positivity)
    have hvK_ge : 3 / 4 ≤ volFrac K := by linarith
    nlinarith
  have hp_hi : p ≤ 2 := by
    rw [hp_eq, div_le_iff₀ hdet_pos]; nlinarith
  -- Exterior volume b' = v(K̃ \ Q)
  set b' : ℝ := volFrac (Kt \ cube (m + 2))
  have hKt_diff_eq : Kt \ cube (m + 2) = L.symm '' (K \ scaledBox K R) := by
    ext x
    have hQ : x ∈ cube (m + 2) ↔ L x ∈ scaledBox K R := by
      rw [← boxFrame_image_cube K (by linarith : (0 : ℝ) ≤ R)]
      exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ => by rwa [← L.injective hxy]⟩
    constructor
    · rintro ⟨⟨y, hyK, rfl⟩, hxnotQ⟩
      refine ⟨y, ⟨hyK, fun hyB => hxnotQ (hQ.mpr (by simpa using hyB))⟩, rfl⟩
    · rintro ⟨y, ⟨hyK, hyB⟩, rfl⟩
      exact ⟨⟨y, hyK, rfl⟩, fun h => hyB (by simpa using hQ.mp h)⟩
  have hb'_eq : b' = volFrac (K \ scaledBox K R) / L.det.val := by
    dsimp only [b']; unfold volFrac
    rw [hKt_diff_eq, vol_image_frame L.symm, hLsymm_det]; ring
  have hb'_nn : 0 ≤ b' := div_nonneg ENNReal.toReal_nonneg (by positivity)
  have hb'_le : b' ≤ 432 * e * Real.exp (-R) := by
    rw [hb'_eq]
    exact (div_le_div_of_nonneg_right (volFrac_outside_scaledBox_le hK he_le hR) hdet_pos.le).trans
      (div_le_self (by positivity) hdet_ge1)
  have hKt_split : volFrac K' + b' = p := by
    have hvol : vol K' + vol (Kt \ cube (m + 2)) = vol Kt := by
      unfold vol
      have hQm : MeasurableSet (cube (m + 2)) := (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet
      have hpart := measure_inter_add_sdiff Kt hQm (μ := volume)
      have hfin1 : volume K' ≠ ∞ := ((measure_mono inter_subset_left).trans_lt hKt_symm.compact.measure_lt_top).ne
      have hfin2 : volume (Kt \ cube (m + 2)) ≠ ∞ :=
        ((measure_mono sdiff_subset).trans_lt hKt_symm.compact.measure_lt_top).ne
      rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_add hfin1 hfin2, hpart]
    dsimp only [b', p]; unfold volFrac; rw [← add_div, hvol]
  -- Conclusion 1: missingFrac K' ≤ C * R * e
  have hmf_eq : missingFrac K' = 1 - p + b' := by unfold missingFrac; linarith
  have hmf_le : missingFrac K' ≤ C * R * e := by
    have h1p : 1 - p ≤ 145 * R * e := by
      rw [hp_eq]
      have h1 : 1 - volFrac K / L.det.val = (L.det.val - volFrac K) / L.det.val := by
        field_simp [hdet_pos.ne']
      rw [h1, div_le_iff₀ hdet_pos]
      have ha_nn : 0 ≤ volFrac (cube (m + 2) \ K) := div_nonneg ENNReal.toReal_nonneg (by positivity)
      have hb_nn : 0 ≤ volFrac (K \ cube (m + 2)) := div_nonneg ENNReal.toReal_nonneg (by positivity)
      have hdiff : L.det.val - volFrac K ≤ 145 * R * e := by nlinarith
      nlinarith
    have hb'_Re : b' ≤ 432 * R * e := by
      have hexp1 : Real.exp (-R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
    have hC_ge : (1000 : ℝ) ≤ C := le_max_left _ _
    nlinarith
  -- Conclusion 3: |distCube (unif K') - distCube (unif K)| ≤ C * e * exp(-R/4)
  have hdist_le : |distCube (unif K') - distCube (unif K)| ≤ C * e * Real.exp (-(1 / 4 : ℝ) * R) := by
    have hunif_Kt : unif Kt = fun x => |L.symm.det.val|⁻¹ * unif K (L x) := by
      ext x; simpa using unif_image_frame L.symm K x
    have hdist_eq : distCube (unif Kt) = distCube (unif K) := by
      rw [hunif_Kt]; simpa using distCube_pushforward L.symm (unif K)
    rw [← hdist_eq]
    have htri := distCube_abs_sub_le_tv hK'_symm.toConvexBody hKt_symm.toConvexBody
    have htv_eq : tv (unif K') (unif Kt) = b' / p := by
      rw [tv_unif_overlap hK'_symm.toConvexBody hKt_symm.toConvexBody,
        inter_eq_left.mpr inter_subset_left]
      have hle : vol K' ≤ vol Kt :=
        ENNReal.toReal_mono hKt_symm.compact.measure_lt_top.ne (measure_mono inter_subset_left)
      rw [max_eq_right hle]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
      have hv_eq : vol K' / vol Kt = volFrac K' / p := by
        dsimp only [p]; unfold volFrac; field_simp [h2pos.ne', hKt_symm.vol_pos.ne']
      rw [hv_eq]
      have hp_pos : 0 < p := by linarith
      field_simp [hp_pos.ne']; linarith
    have hexp_le : Real.exp (-R) ≤ Real.exp (-(1 / 4 : ℝ) * R) := Real.exp_le_exp.mpr (by linarith)
    have hbp_le : b' / p ≤ 864 * e * Real.exp (-(1 / 4 : ℝ) * R) := by
      rw [div_le_iff₀ (by linarith : 0 < p)]
      have : b' ≤ 432 * e * Real.exp (-(1 / 4 : ℝ) * R) :=
        hb'_le.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      nlinarith [Real.exp_pos (-(1 / 4 : ℝ) * R)]
    have hC_ge : (1000 : ℝ) ≤ C := le_max_left _ _
    have : 864 * e * Real.exp (-(1 / 4 : ℝ) * R) ≤ C * e * Real.exp (-(1 / 4 : ℝ) * R) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
    linarith
  -- Conclusion 2: missingTrace K' - 2 * missingFrac K' ≤ p * gap (unif K) + C * e * exp(-R/4)
  have hgap_le : missingTrace K' - 2 * missingFrac K' ≤
      p * gap (unif K) + C * e * Real.exp (-(1 / 4 : ℝ) * R) := by
    have hunif_Kt : unif Kt = fun x => |L.symm.det.val|⁻¹ * unif K (L x) := by
      ext x; simpa using unif_image_frame L.symm K x
    have hK_ent_int : Integrable (fun x : Space (m + 2) => unif K x * Real.log (unif K x)) := by
      have hfun : (fun x : Space (m + 2) => unif K x * Real.log (unif K x)) =
          K.indicator (fun _ => (vol K)⁻¹ * Real.log (vol K)⁻¹) := by
        ext x; by_cases hx : x ∈ K <;> simp [unif, hx]
      rw [hfun, integrable_indicator_iff hK.compact.isClosed.measurableSet]
      exact continuousOn_const.integrableOn_compact hK.compact
    have hK_cov_int : ∀ i j : Fin (m + 2), Integrable (fun x : Space (m + 2) => x i * x j * unif K x) := by
      intro i j
      have hfun : (fun x : Space (m + 2) => x i * x j * unif K x) =
          K.indicator (fun x => x i * x j * (vol K)⁻¹) := by
        ext x; by_cases hx : x ∈ K <;> simp [unif, hx]
      rw [hfun, integrable_indicator_iff hK.compact.isClosed.measurableSet]
      exact (by fun_prop : Continuous fun x : Space (m + 2) => x i * x j * (vol K)⁻¹).continuousOn.integrableOn_compact
        hK.compact
    have hgap_eq : gap (unif Kt) = gap (unif K) := by
      rw [hunif_Kt]
      exact linear_gap L.symm (unif K) hK.evenLogConcave hK_ent_int hK_cov_int
        (symmBody_cov_posDef hK).det_pos
    -- Express gap (unif Kt) = 2 * log p - log det (3 • cov (unif Kt))
    let M : Mat (m + 2) := (3 : ℝ) • cov (unif Kt)
    have hM_pd : M.PosDef := by
      have hcov_pd := symmBody_cov_posDef hKt_symm
      have hM_herm : M.IsHermitian := by
        ext i j
        simp only [M, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
        have := congrFun (congrFun hcov_pd.isHermitian i) j
        simp only [Matrix.conjTranspose_apply, star_trivial] at this
        rw [this]
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm fun v hv => ?_
      have h1 : star v ⬝ᵥ (M *ᵥ v) = 3 * (star v ⬝ᵥ (cov (unif Kt) *ᵥ v)) := by
        dsimp only [M]; rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [h1]
      exact mul_pos (by norm_num) (hcov_pd.dotProduct_mulVec_pos hv)
    have hgap_Kt : gap (unif Kt) = 2 * Real.log p - Real.log M.det := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
      have hp_pos : 0 < p := by linarith
      have hent : entropy (unif Kt) = Real.log p + ((m + 2 : ℕ) : ℝ) * Real.log 2 := by
        rw [hKt_symm.toConvexBody.entropy_unif,
          show vol Kt = p * (2 : ℝ) ^ (m + 2) by dsimp only [p]; unfold volFrac; field_simp [h2pos.ne'],
          Real.log_mul hp_pos.ne' h2pos.ne', Real.log_pow]
      have hdetM : Real.log M.det = ((m + 2 : ℕ) : ℝ) * Real.log 3 + Real.log (cov (unif Kt)).det := by
        dsimp only [M]
        rw [Matrix.det_smul, Fintype.card_fin,
          Real.log_mul (by positivity) (symmBody_cov_posDef hKt_symm).det_pos.ne', Real.log_pow]
      have hlog12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
        have h12 : (12 : ℝ) = (2 : ℝ) ^ 2 * 3 := by norm_num
        rw [h12, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; rfl
      rw [gap, generalCov_eq_cov_of_even hKt_symm.evenLogConcave.even, hent, hlog12]
      linarith
    have hlogM_le : Real.log M.det ≤ M.trace - ((m + 2 : ℕ) : ℝ) := log_det_le_trace_sub_n hM_pd
    have htrM_eq : M.trace - ((m + 2 : ℕ) : ℝ) =
        ((∫ x in Kt, totalScore x) / (2 : ℝ) ^ (m + 2)) / p := by
      have hvolKt_pos : 0 < vol Kt := hKt_symm.vol_pos
      have hM_tr : M.trace = (3 * ∫ x in Kt, sqNorm x) / vol Kt := by
        dsimp only [M]
        rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace]
        simp only [Matrix.diag_apply, cov, Matrix.of_apply]
        have hterm : ∀ i : Fin (m + 2),
            (∫ x : Space (m + 2), x i * x i * unif Kt x) = (∫ x in Kt, (x i) ^ 2) / vol Kt := by
          intro i
          have hfun : (fun x : Space (m + 2) => x i * x i * unif Kt x) =
              Kt.indicator (fun x => (x i) ^ 2 * (vol Kt)⁻¹) := by
            ext x; by_cases hx : x ∈ Kt <;> simp [unif, hx, sq]
          rw [hfun, integral_indicator hKt_symm.compact.isClosed.measurableSet, integral_mul_const,
            div_eq_mul_inv]
        simp_rw [hterm, ← Finset.sum_div, ← mul_div_assoc]
        congr 2
        unfold sqNorm
        rw [integral_finset_sum_local Finset.univ (fun i x => (x i) ^ 2) fun i _ =>
          ((continuous_apply i).pow 2).continuousOn.integrableOn_compact hKt_symm.compact]
      have htot_Kt : (∫ x in Kt, totalScore x) = 3 * (∫ x in Kt, sqNorm x) - ((m + 2 : ℕ) : ℝ) * vol Kt := by
        have hfun : (totalScore (n := m + 2)) = fun x => 3 * sqNorm x - ((m + 2 : ℕ) : ℝ) := by
          ext x; simp [totalScore, coordScore, sqNorm, Finset.sum_sub_distrib, Finset.mul_sum]
        have hsq_cont : Continuous (sqNorm (n := m + 2)) := by unfold sqNorm; fun_prop
        rw [hfun, integral_sub ((hsq_cont.continuousOn.integrableOn_compact hKt_symm.compact).const_mul 3)
          (continuousOn_const.integrableOn_compact hKt_symm.compact),
          integral_const_mul, setIntegral_const, smul_eq_mul]
        unfold vol; ring
      rw [hM_tr, htot_Kt]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
      have hp_pos : 0 < p := by linarith
      dsimp only [p]; unfold volFrac
      field_simp [hvolKt_pos.ne', h2pos.ne']
    -- Split ∫_Kt totalScore = ∫_K' totalScore + ∫_{Kt \ Q} totalScore
    have htot_cont : Continuous (totalScore (n := m + 2)) := by unfold totalScore coordScore; fun_prop
    have htot_split : (∫ x in Kt, totalScore x) =
        (∫ x in K', totalScore x) + (∫ x in Kt \ cube (m + 2), totalScore x) := by
      have hQm : MeasurableSet (cube (m + 2)) := (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet
      have hdisj : Disjoint K' (Kt \ cube (m + 2)) := by
        rw [Set.disjoint_left]; intro x hx1 hx2; exact hx2.2 hx1.2
      have hunion : K' ∪ (Kt \ cube (m + 2)) = Kt := inter_union_sdiff Kt (cube (m + 2))
      rw [← setIntegral_union hdisj (hKt_symm.compact.isClosed.measurableSet.diff hQm)
        (htot_cont.continuousOn.integrableOn_compact hK'_symm.compact)
        ((htot_cont.continuousOn.integrableOn_compact hKt_symm.compact).mono_set sdiff_subset), hunion]
    -- Identify -(∫_K' totalScore) / 2^(m+2) = missingTrace K'
    have hmt_K' : -(∫ x in K', totalScore x) / (2 : ℝ) ^ (m + 2) = missingTrace K' := by
      rw [missingTrace_eq_volFrac_mul hK'_symm.toConvexBody inter_subset_right]
      have htot_K' : (∫ x in K', totalScore x) = 3 * (∫ x in K', sqNorm x) - ((m + 2 : ℕ) : ℝ) * vol K' := by
        have hfun : (totalScore (n := m + 2)) = fun x => 3 * sqNorm x - ((m + 2 : ℕ) : ℝ) := by
          ext x; simp [totalScore, coordScore, sqNorm, Finset.sum_sub_distrib, Finset.mul_sum]
        have hsq_cont : Continuous (sqNorm (n := m + 2)) := by unfold sqNorm; fun_prop
        rw [hfun, integral_sub ((hsq_cont.continuousOn.integrableOn_compact hK'_symm.compact).const_mul 3)
          (continuousOn_const.integrableOn_compact hK'_symm.compact),
          integral_const_mul, setIntegral_const, smul_eq_mul]
        unfold vol; ring
      have hmean : meanSqRadius K' = (∫ x in K', sqNorm x) / vol K' := by
        rw [meanSqRadius]
        have hfun : (fun x => sqNorm x * unif K' x) = K'.indicator (fun x => sqNorm x * (vol K')⁻¹) := by
          ext x; by_cases hx : x ∈ K' <;> simp [unif, hx]
        rw [hfun, integral_indicator hK'_symm.compact.isClosed.measurableSet, integral_mul_const, div_eq_mul_inv]
      rw [htot_K', hmean, volFrac]
      have hvolK'_pos : 0 < vol K' := hK'_symm.vol_pos
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
      field_simp [hvolK'_pos.ne', h2pos.ne']
      ring
    -- Bound (∫_{Kt \ Q} totalScore) / 2^(m+2) ≤ C_tr * e * exp(-R/4)
    have hext_Kt : (∫ x in Kt \ cube (m + 2), totalScore x) / (2 : ℝ) ^ (m + 2) ≤
        C_tr * e * Real.exp (-(1 / 4 : ℝ) * R) := by
      have hchg : (∫ x in Kt \ cube (m + 2), totalScore x) =
          (L.det.val)⁻¹ * ∫ y in K \ scaledBox K R, totalScore (L.symm y) := by
        have hms1 : MeasurableSet (Kt \ cube (m + 2)) :=
          hKt_symm.compact.isClosed.measurableSet.diff (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet
        have hms2 : MeasurableSet (K \ scaledBox K R) :=
          hK.compact.isClosed.measurableSet.diff (measurableSet_scaledBox K R)
        rw [← integral_indicator hms1, ← integral_indicator hms2]
        have hcomp := integral_comp_symm L ((Kt \ cube (m + 2)).indicator totalScore)
        rw [abs_of_pos hdet_pos] at hcomp
        have hfun : (fun y : Space (m + 2) => (Kt \ cube (m + 2)).indicator totalScore (L.symm y)) =
            (K \ scaledBox K R).indicator (fun y => totalScore (L.symm y)) := by
          ext y
          have hiff : L.symm y ∈ Kt \ cube (m + 2) ↔ y ∈ K \ scaledBox K R := by
            rw [hKt_diff_eq]
            exact ⟨fun ⟨z, hz, heq⟩ => by rwa [← L.symm.injective heq], fun hy => ⟨y, hy, rfl⟩⟩
          by_cases hy : y ∈ K \ scaledBox K R
          · rw [indicator_of_mem (hiff.mpr hy), indicator_of_mem hy]
          · rw [indicator_of_notMem (mt hiff.mp hy), indicator_of_notMem hy]
        rw [hfun] at hcomp
        rw [hcomp, inv_mul_cancel_left₀ hdet_pos.ne']
      have hpt_le : ∀ y : Space (m + 2), totalScore (L.symm y) ≤ totalScore y := by
        intro y
        unfold totalScore coordScore
        refine Finset.sum_le_sum fun i _ => ?_
        have hd_ge1 : 1 ≤ scaleVec K R i := one_le_scaleVec K (by linarith) i
        have hd_pos : 0 < scaleVec K R i := scaleVec_pos K (by linarith) i
        have hinv : ((scaleVec K R i)⁻¹) ^ 2 ≤ 1 := by
          have h1 : (scaleVec K R i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd_ge1
          nlinarith [inv_nonneg.mpr hd_pos.le]
        change 3 * ((scaleVec K R i)⁻¹ * y i) ^ 2 - 1 ≤ 3 * (y i) ^ 2 - 1
        rw [mul_pow]
        nlinarith [sq_nonneg (y i)]
      have hms2 : MeasurableSet (K \ scaledBox K R) :=
        hK.compact.isClosed.measurableSet.diff (measurableSet_scaledBox K R)
      have hint_L : IntegrableOn (fun y => totalScore (L.symm y)) (K \ scaledBox K R) volume :=
        ((htot_cont.comp L.symm.toLinearMap.continuous_of_finiteDimensional).continuousOn.integrableOn_compact
          hK.compact).mono_set sdiff_subset
      have hint_R : IntegrableOn totalScore (K \ scaledBox K R) volume :=
        (htot_cont.continuousOn.integrableOn_compact hK.compact).mono_set sdiff_subset
      have hmono := setIntegral_mono_on hint_L hint_R hms2 fun y _ => hpt_le y
      have hbound := integral_totalScore_outside_le hC_sc hC_fm hlogc hfirst hK he_le hR
      have harg : -R / 4 = -(1 / 4 : ℝ) * R := by ring
      rw [harg] at hbound
      rw [hchg]
      have hstep : (L.det.val)⁻¹ * (∫ y in K \ scaledBox K R, totalScore (L.symm y)) / (2 : ℝ) ^ (m + 2) ≤
          (L.det.val)⁻¹ * (C_tr * e * Real.exp (-(1 / 4 : ℝ) * R)) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          ((div_le_div_of_nonneg_right hmono (by positivity)).trans hbound)
          (inv_nonneg.mpr hdet_pos.le)
      have hinv_le1 : (L.det.val)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hdet_ge1
      exact hstep.trans (by nlinarith [show 0 ≤ C_tr * e * Real.exp (-(1 / 4 : ℝ) * R) by positivity])
    -- Put everything together using p * log p ≥ p - 1 ≥ -missingFrac K'
    have hp_pos : 0 < p := by linarith
    have hplogp : p - 1 ≤ p * Real.log p := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp_pos)
      rw [Real.log_inv] at h
      have hmul := mul_le_mul_of_nonneg_left h hp_pos.le
      rw [mul_sub, mul_inv_cancel₀ hp_pos.ne', mul_one, mul_neg] at hmul
      linarith
    have hp_gap : 2 * p * Real.log p - (∫ x in Kt, totalScore x) / (2 : ℝ) ^ (m + 2) ≤ p * gap (unif K) := by
      rw [← hgap_eq, hgap_Kt]
      have h1 : 2 * Real.log p - ((∫ x in Kt, totalScore x) / (2 : ℝ) ^ (m + 2)) / p ≤
          2 * Real.log p - Real.log M.det := by linarith [hlogM_le, htrM_eq]
      have hmul := mul_le_mul_of_nonneg_left h1 hp_pos.le
      have hrew : p * (2 * Real.log p - ((∫ x in Kt, totalScore x) / (2 : ℝ) ^ (m + 2)) / p) =
          2 * p * Real.log p - (∫ x in Kt, totalScore x) / (2 : ℝ) ^ (m + 2) := by
        field_simp [hp_pos.ne']
      linarith
    have hCtr_le : C_tr * e * Real.exp (-(1 / 4 : ℝ) * R) ≤ C * e * Real.exp (-(1 / 4 : ℝ) * R) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) he_nn) (Real.exp_pos _).le
    rw [htot_split, add_div] at hp_gap
    have hneg_K' : -(∫ x in K', totalScore x) / (2 : ℝ) ^ (m + 2) =
        -((∫ x in K', totalScore x) / (2 : ℝ) ^ (m + 2)) := neg_div _ _
    linarith
  exact ⟨K', p, hK'_symm, inter_subset_right, hp_lo, hp_hi, hmf_le, hgap_le, hdist_le⟩

end CubeTV.Proofs.Outside
