-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.AffineFit
public import CubeTV.Proofs.Outside

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Matrix
namespace CubeTV.Proofs.RowFitBody

/-! ### Section 1: Elementary helpers, covariance posDef, cube linear forms, and `tv`/`distCube` -/

private lemma ae_cubeProb_mem (n : ℕ) : ∀ᵐ x ∂(cubeProb n), x ∈ cube n := by
  rw [ae_iff]; unfold cubeProb
  rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet]
  have h : {a : Space n | a ∉ cube n} ∩ cube n = ∅ := by ext a; simp
  rw [h, measure_empty, smul_zero]

private lemma integrable_finset_sum_local {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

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

private lemma integrable_unif {n : ℕ} {K : Set (Space n)} (hK : ConvexBody K) :
    Integrable (unif K) := by
  rw [unif, integrable_indicator_iff hK.compact.isClosed.measurableSet]
  exact continuousOn_const.integrableOn_compact hK.compact

private lemma convexBody_image_frame {n : ℕ} {K : Set (Space n)} (hK : ConvexBody K)
    (A : Frame n) : ConvexBody (A '' K) :=
  { compact := hK.compact.image A.toLinearMap.continuous_of_finiteDimensional
    convex := hK.convex.linear_image A.toLinearMap
    interiorNonempty := by
      obtain ⟨x₀, hx₀⟩ := hK.interiorNonempty
      have hopen : IsOpen (A '' interior K) := by
        have heq : A '' interior K = A.symm ⁻¹' interior K := by
          ext y
          exact ⟨fun ⟨z, hz, hy⟩ => by rw [mem_preimage, ← hy, A.symm_apply_apply]; exact hz,
            fun h => ⟨A.symm y, h, A.apply_symm_apply y⟩⟩
        rw [heq]
        exact isOpen_interior.preimage A.symm.toLinearMap.continuous_of_finiteDimensional
      exact ⟨A x₀, interior_maximal (image_mono interior_subset) hopen ⟨x₀, hx₀, rfl⟩⟩ }

private lemma symmBody_image_frame {n : ℕ} {K : Set (Space n)} (hK : SymmBody K)
    (A : Frame n) : SymmBody (A '' K) :=
  { toConvexBody := convexBody_image_frame hK.toConvexBody A
    symm := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨-y, hK.symm y hy, map_neg A y⟩ }

private lemma tv_nonneg {n : ℕ} (f g : Density n) : 0 ≤ tv f g :=
  div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)

private lemma tv_symm {n : ℕ} (f g : Density n) : tv f g = tv g f := by
  unfold tv; congr 1
  exact integral_congr_ae (Eventually.of_forall fun x => abs_sub_comm _ _)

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

private lemma distCube_bddBelow {n : ℕ} (f : Density n) :
    BddBelow (Set.range fun A : Frame n => tv f (unif (A '' cube n))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨A, rfl⟩
  exact tv_nonneg f _

private lemma distCube_nonneg {n : ℕ} (f : Density n) : 0 ≤ distCube f := by
  unfold distCube
  refine le_ciInf fun A => tv_nonneg f _

private lemma distCube_le_tv {n : ℕ} (f : Density n) (A : Frame n) :
    distCube f ≤ tv f (unif (A '' cube n)) :=
  ciInf_le (distCube_bddBelow f) A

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
    exact (by fun_prop : Continuous fun x : Space n =>
      x i * x j * (vol K)⁻¹).continuousOn.integrableOn_compact hK.compact
  have hquad_eq : star v ⬝ᵥ (cov (unif K) *ᵥ v) =
      ∫ x : Space n, (∑ i : Fin n, v i * x i) ^ 2 * unif K x := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, cov, Matrix.of_apply, Finset.mul_sum]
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
    by_contra h; push Not at h; exact hv (funext h)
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
    rw [hsum]; exact mul_ne_zero hi₀ (half_pos hr).ne'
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
  have hpos_lhs : 0 < vol U * (δ * (vol K)⁻¹) := mul_pos hU_vol_pos (mul_pos hδ_pos (inv_pos.mpr hvol))
  exact lt_of_lt_of_le hpos_lhs hle

/-! ### Cube linear-form moments and Paley–Zygmund inequality -/

private lemma integral_cubeProb_prod_pow {n : ℕ} (k : Fin n → ℕ) :
    (∫ x : Space n, (∏ i : Fin n, (x i) ^ (k i)) ∂(cubeProb n)) =
      ∏ i : Fin n, (∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun s : ℝ => s ^ (k i) / 2) t) := by
  have hQm : MeasurableSet (cube n) := (Witnesses.cube_symmBody n).compact.isClosed.measurableSet
  rw [cubeProb, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, smul_eq_mul, ← integral_indicator hQm]
  rw [← integral_const_mul]
  have hfun : (fun x : Space n => ((2 : ℝ) ^ n)⁻¹ * (cube n).indicator
      (fun x : Space n => ∏ i : Fin n, (x i) ^ (k i)) x) =
      fun x : Space n => ∏ i : Fin n,
        (Icc (-1 : ℝ) 1).indicator (fun s : ℝ => s ^ (k i) / 2) (x i) := by
    ext x
    by_cases hx : x ∈ cube n
    · have hxk : ∀ i : Fin n, x i ∈ Icc (-1 : ℝ) 1 := by
        rw [Witnesses.cube_eq_pi, mem_univ_pi] at hx; exact hx
      simp only [indicator_of_mem hx, indicator_of_mem (hxk _)]
      simp_rw [div_eq_mul_inv]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        inv_pow, mul_comm]
    · have hx' : ¬ ∀ i : Fin n, x i ∈ Icc (-1 : ℝ) 1 := by
        rwa [Witnesses.cube_eq_pi, mem_univ_pi] at hx
      obtain ⟨i, hi⟩ := not_forall.mp hx'
      rw [indicator_of_notMem hx, mul_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  rw [hfun]
  exact MeasureTheory.integral_fintype_prod_eq_prod
    (fun i t => (Icc (-1 : ℝ) 1).indicator (fun s : ℝ => s ^ (k i) / 2) t)

private lemma integral_Icc_pow_half (m : ℕ) :
    (∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun s : ℝ => s ^ m / 2) t) =
      if Even m then (1 : ℝ) / ((m : ℝ) + 1) else 0 := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, integral_pow]
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hev : Even m := ⟨r, hr⟩
    rw [if_pos hev]
    have hpow : (-1 : ℝ) ^ (m + 1) = -1 := by
      rw [hr, show r + r + 1 = 2 * r + 1 by omega, pow_add, pow_mul]
      norm_num
    rw [one_pow, hpow]
    have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]; ring
  · have hodd : ¬ Even m := by
      rw [Nat.not_even_iff_odd]; exact ⟨r, hr⟩
    rw [if_neg hodd]
    have hpow : (-1 : ℝ) ^ (m + 1) = 1 := by
      rw [hr, show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]
      norm_num
    rw [one_pow, hpow]; ring

private lemma integrable_continuous_cubeProb {n : ℕ} {g : Space n → ℝ} (hg : Continuous g) :
    Integrable g (cubeProb n) := by
  rw [cubeProb]
  exact (hg.continuousOn.integrableOn_compact (Witnesses.cube_symmBody n).compact).smul_measure
    (by simp)

private lemma integral_cubeProb_coord_mul {n : ℕ} (i j : Fin n) :
    (∫ x : Space n, x i * x j ∂(cubeProb n)) = if i = j then 1 / 3 else 0 := by
  by_cases hij : i = j
  · subst hij
    have hfun : (fun x : Space n => x i * x i) =
        fun x => ∏ r : Fin n, (x r) ^ (if r = i then 2 else 0) := by
      ext x; simp [Finset.prod_ite_eq', sq]
    rw [if_pos rfl, hfun, integral_cubeProb_prod_pow]
    simp_rw [integral_Icc_pow_half]
    have hprod : (∏ r : Fin n, if Even (if r = i then 2 else 0)
        then (1 : ℝ) / ((((if r = i then 2 else 0) : ℕ) : ℝ) + 1) else 0) =
        ∏ r : Fin n, if r = i then (1 / 3 : ℝ) else 1 := by
      refine Finset.prod_congr rfl fun r _ => ?_
      by_cases hr : r = i
      · subst hr; simp; norm_num
      · simp [hr]
    rw [hprod, Finset.prod_ite_eq']; simp
  · have hfun : (fun x : Space n => x i * x j) =
        fun x => ∏ r : Fin n, (x r) ^ (if r = i then 1 else if r = j then 1 else 0) := by
      ext x
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
      have hrest : ∏ r ∈ (Finset.univ.erase i).erase j,
          (x r) ^ (if r = i then 1 else if r = j then 1 else 0) = 1 := by
        refine Finset.prod_eq_one fun r hr => ?_
        simp only [Finset.mem_erase] at hr
        simp [hr.2.1, hr.1]
      rw [hrest]; simp [Ne.symm hij]
    rw [if_neg hij, hfun, integral_cubeProb_prod_pow]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [integral_Icc_pow_half]; simp

private lemma integral_cubeProb_coord_four {n : ℕ} (i j k l : Fin n) :
    (∫ x : Space n, x i * x j * x k * x l ∂(cubeProb n)) =
      if i = j ∧ j = k ∧ k = l then (1 / 5 : ℝ)
      else if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 / 9 : ℝ)
      else 0 := by
  let deg : Fin n → ℕ := fun r =>
    (if r = i then 1 else 0) + (if r = j then 1 else 0) +
    (if r = k then 1 else 0) + (if r = l then 1 else 0)
  have hfun : (fun x : Space n => x i * x j * x k * x l) =
      fun x => ∏ r : Fin n, (x r) ^ (deg r) := by
    ext x
    simp only [deg, pow_add, pow_one, pow_zero]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have h1 : ∀ a : Fin n, (∏ r : Fin n, (x r) ^ (if r = a then 1 else 0)) = x a := by
      intro a
      rw [Finset.prod_eq_single a]
      · simp
      · intro r _ hra; simp [hra]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [h1 i, h1 j, h1 k, h1 l]
  rw [hfun, integral_cubeProb_prod_pow]
  simp_rw [integral_Icc_pow_half]
  by_cases h4 : i = j ∧ j = k ∧ k = l
  · obtain ⟨rfl, rfl, rfl⟩ := h4
    rw [if_pos ⟨rfl, rfl, rfl⟩]
    have hprod : (∏ r : Fin n, if Even (deg r) then (1 : ℝ) / ((deg r : ℝ) + 1) else 0) =
        ∏ r : Fin n, if r = i then (1 / 5 : ℝ) else 1 := by
      refine Finset.prod_congr rfl fun r _ => ?_
      by_cases hr : r = i
      · subst hr; simp only [deg, ↓reduceIte]
        have hev : Even (1 + 1 + 1 + 1 : ℕ) := ⟨2, by omega⟩
        rw [if_pos hev]; norm_num
      · simp [deg, hr]
    rw [hprod, Finset.prod_ite_eq']; simp
  · rw [if_neg h4]
    by_cases h2 : (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
    · rw [if_pos h2]
      have hpair : ∃ a b : Fin n, a ≠ b ∧ ∀ r : Fin n, deg r = if r = a ∨ r = b then 2 else 0 := by
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hik : i ≠ k := fun h => h4 ⟨rfl, h, rfl⟩
          refine ⟨i, k, hik, fun r => ?_⟩
          by_cases hri : r = i <;> by_cases hrk : r = k
          · exact absurd (hri.symm.trans hrk) hik
          · subst hri; simp [deg, hik]
          · subst hrk; simp [deg, Ne.symm hik]
          · simp [deg, hri, hrk]
        · have hij : i ≠ j := fun h => h4 ⟨h, h.symm, h⟩
          refine ⟨i, j, hij, fun r => ?_⟩
          by_cases hri : r = i <;> by_cases hrj : r = j
          · exact absurd (hri.symm.trans hrj) hij
          · subst hri; simp [deg, hij]
          · subst hrj; simp [deg, Ne.symm hij]
          · simp [deg, hri, hrj]
        · have hij : i ≠ j := fun h => h4 ⟨h, rfl, h.symm⟩
          refine ⟨i, j, hij, fun r => ?_⟩
          by_cases hri : r = i <;> by_cases hrj : r = j
          · exact absurd (hri.symm.trans hrj) hij
          · subst hri; simp [deg, hij]
          · subst hrj; simp [deg, Ne.symm hij]
          · simp [deg, hri, hrj]
      obtain ⟨a, b, hab, hdeg⟩ := hpair
      have hprod : (∏ r : Fin n, if Even (deg r) then (1 : ℝ) / ((deg r : ℝ) + 1) else 0) =
          ∏ r : Fin n, if r = a ∨ r = b then (1 / 3 : ℝ) else 1 := by
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [hdeg r]
        by_cases hr : r = a ∨ r = b
        · simp [hr, show Even 2 by decide]; norm_num
        · simp [hr, show Even 0 by decide]
      rw [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase a) _ hb_mem]
      have hrest : ∏ r ∈ (Finset.univ.erase a).erase b, (if r = a ∨ r = b then (1 / 3 : ℝ) else 1) = 1 := by
        refine Finset.prod_eq_one fun r hr => ?_
        simp only [Finset.mem_erase] at hr
        simp [hr.2.1, hr.1]
      rw [hrest]; simp; norm_num
    · rw [if_neg h2]
      have hodd : ∃ r : Fin n, ¬ Even (deg r) := by
        by_contra hall
        push Not at hall
        have hi := hall i
        have hj := hall j
        have hk := hall k
        have hl := hall l
        simp only [deg] at hi hj hk hl
        by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hil : i = l <;>
          by_cases hjk : j = k <;> by_cases hjl : j = l <;> by_cases hkl : k = l
        all_goals
          try exact h4 ⟨hij, hjk, hkl⟩
          try exact h2 (Or.inl ⟨hij, hkl⟩)
          try exact h2 (Or.inr (Or.inl ⟨hik, hjl⟩))
          try exact h2 (Or.inr (Or.inr ⟨hil, hjk⟩))
          try (subst_vars; simp at hi hj hk hl)
          try (simp [hij, hik, hil, hjk, hjl, hkl, Ne.symm] at hi hj hk hl)
          try (exfalso; grind)
      obtain ⟨r, hr⟩ := hodd
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by rw [if_neg hr])

private lemma linear_form_sq_moment_cube {n : ℕ} (v : Space n) :
    (∫ x : Space n, (∑ i : Fin n, v i * x i) ^ 2 ∂(cubeProb n)) = sqNorm v / 3 := by
  have hfun : (fun x : Space n => (∑ i : Fin n, v i * x i) ^ 2) =
      fun x => ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (x i * x j) := by
    ext x; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfun, integral_finset_sum_local Finset.univ _ fun i _ =>
    integrable_finset_sum_local Finset.univ _ fun j _ =>
      integrable_continuous_cubeProb (by fun_prop)]
  have hstep : ∀ i : Fin n, (∫ x : Space n, ∑ j : Fin n, (v i * v j) * (x i * x j) ∂(cubeProb n)) =
      (v i) ^ 2 / 3 := by
    intro i
    rw [integral_finset_sum_local Finset.univ _ fun j _ =>
      integrable_continuous_cubeProb (by fun_prop)]
    have hterm : ∀ j : Fin n,
        (∫ x : Space n, (v i * v j) * (x i * x j) ∂(cubeProb n)) =
          if j = i then (v i) ^ 2 / 3 else 0 := by
      intro j
      rw [integral_const_mul, integral_cubeProb_coord_mul]
      by_cases hji : j = i
      · subst hji; simp [sq]; ring
      · simp [hji, Ne.symm hji]
    simp_rw [hterm]
    simp
  simp_rw [hstep]
  rw [← Finset.sum_div]; rfl

private lemma linear_form_fourth_moment_cube {n : ℕ} (v : Space n) :
    (∫ x : Space n, (∑ i : Fin n, v i * x i) ^ 4 ∂(cubeProb n)) ≤ (sqNorm v) ^ 2 / 3 := by
  have hfun : (fun x : Space n => (∑ i : Fin n, v i * x i) ^ 4) =
      fun x => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (v i * v j * v k * v l) * (x i * x j * x k * x l) := by
    ext x
    calc (∑ i : Fin n, v i * x i) ^ 4
        = (∑ i : Fin n, v i * x i) * ((∑ j : Fin n, v j * x j) *
            ((∑ k : Fin n, v k * x k) * (∑ l : Fin n, v l * x l))) := by ring
      _ = ∑ i : Fin n, (v i * x i) * ((∑ j : Fin n, v j * x j) *
            ((∑ k : Fin n, v k * x k) * (∑ l : Fin n, v l * x l))) := Finset.sum_mul _ _ _
      _ = ∑ i : Fin n, ∑ j : Fin n, (v i * x i) * ((v j * x j) *
            ((∑ k : Fin n, v k * x k) * (∑ l : Fin n, v l * x l))) :=
            Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (v i * x i) * ((v j * x j) *
            ((v k * x k) * (∑ l : Fin n, v l * x l))) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (v i * v j * v k * v l) * (x i * x j * x k * x l) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => by
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun l _ => by ring
  rw [hfun]
  rw [integral_finset_sum_local Finset.univ _ fun i _ =>
    integrable_finset_sum_local Finset.univ _ fun j _ =>
      integrable_finset_sum_local Finset.univ _ fun k _ =>
        integrable_finset_sum_local Finset.univ _ fun l _ =>
          integrable_continuous_cubeProb (by fun_prop)]
  have hstep : ∀ i : Fin n,
      (∫ x : Space n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (v i * v j * v k * v l) * (x i * x j * x k * x l) ∂(cubeProb n)) =
        ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (v i * v j * v k * v l) * (∫ x : Space n, x i * x j * x k * x l ∂(cubeProb n)) := by
    intro i
    rw [integral_finset_sum_local Finset.univ _ fun j _ =>
      integrable_finset_sum_local Finset.univ _ fun k _ =>
        integrable_finset_sum_local Finset.univ _ fun l _ =>
          integrable_continuous_cubeProb (by fun_prop)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum_local Finset.univ _ fun k _ =>
      integrable_finset_sum_local Finset.univ _ fun l _ =>
        integrable_continuous_cubeProb (by fun_prop)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finset_sum_local Finset.univ _ fun l _ =>
      integrable_continuous_cubeProb (by fun_prop)]
    refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _
  simp_rw [hstep, integral_cubeProb_coord_four]
  -- Compare termwise against (1/9) * (1_{i=j,k=l} + 1_{i=k,j=l} + 1_{i=l,j=k})
  have hterm : ∀ i j k l : Fin n,
      (v i * v j * v k * v l) *
        (if i = j ∧ j = k ∧ k = l then (1 / 5 : ℝ)
         else if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 / 9 : ℝ)
         else 0) ≤
      (1 / 9 : ℝ) *
        ((if i = j ∧ k = l then (v i) ^ 2 * (v k) ^ 2 else 0) +
         (if i = k ∧ j = l then (v i) ^ 2 * (v j) ^ 2 else 0) +
         (if i = l ∧ j = k then (v i) ^ 2 * (v j) ^ 2 else 0)) := by
    intro i j k l
    by_cases h4 : i = j ∧ j = k ∧ k = l
    · obtain ⟨rfl, rfl, rfl⟩ := h4
      simp only [and_self, ↓reduceIte]
      have hnn : 0 ≤ (v i) ^ 4 := by positivity
      have heq1 : v i * v i * v i * v i = (v i) ^ 4 := by ring
      have heq2 : (v i) ^ 2 * (v i) ^ 2 = (v i) ^ 4 := by ring
      rw [heq1, heq2]; linarith
    · rw [if_neg h4]
      by_cases h2 : (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
      · rw [if_pos h2]
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hne : i ≠ k := fun h => h4 ⟨rfl, h, rfl⟩
          simp only [and_self, ↓reduceIte, hne, false_and, Ne.symm hne, and_false, add_zero]
          have : v i * v i * v k * v k = (v i) ^ 2 * (v k) ^ 2 := by ring
          rw [this]; ring_nf; exact le_rfl
        · have hne : i ≠ j := fun h => h4 ⟨h, h.symm, h⟩
          simp only [and_self, ↓reduceIte, hne, false_and, Ne.symm hne, and_false, zero_add, add_zero]
          have : v i * v j * v i * v j = (v i) ^ 2 * (v j) ^ 2 := by ring
          rw [this]; ring_nf; exact le_rfl
        · have hne : i ≠ j := fun h => h4 ⟨h, rfl, h.symm⟩
          simp only [and_self, ↓reduceIte, hne, false_and, Ne.symm hne, and_false, zero_add]
          have : v i * v j * v j * v i = (v i) ^ 2 * (v j) ^ 2 := by ring
          rw [this]; ring_nf; exact le_rfl
      · rw [if_neg h2, mul_zero]
        have h1 : ¬ (i = j ∧ k = l) := fun h => h2 (Or.inl h)
        have h3 : ¬ (i = k ∧ j = l) := fun h => h2 (Or.inr (Or.inl h))
        have h5 : ¬ (i = l ∧ j = k) := fun h => h2 (Or.inr (Or.inr h))
        simp [h1, h3, h5]
  calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (v i * v j * v k * v l) *
          (if i = j ∧ j = k ∧ k = l then (1 / 5 : ℝ)
           else if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 / 9 : ℝ)
           else 0)
      ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (1 / 9 : ℝ) *
            ((if i = j ∧ k = l then (v i) ^ 2 * (v k) ^ 2 else 0) +
             (if i = k ∧ j = l then (v i) ^ 2 * (v j) ^ 2 else 0) +
             (if i = l ∧ j = k then (v i) ^ 2 * (v j) ^ 2 else 0)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm i j k l
    _ = (sqNorm v) ^ 2 / 3 := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
        have hs1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            if i = j ∧ k = l then (v i) ^ 2 * (v k) ^ 2 else 0) = (sqNorm v) ^ 2 := by
          have hinner : ∀ i : Fin n, (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              if i = j ∧ k = l then (v i) ^ 2 * (v k) ^ 2 else 0) = (v i) ^ 2 * sqNorm v := by
            intro i
            have h1 : ∀ j : Fin n, (∑ k : Fin n, ∑ l : Fin n,
                if i = j ∧ k = l then (v i) ^ 2 * (v k) ^ 2 else 0) =
                if j = i then (v i) ^ 2 * sqNorm v else 0 := by
              intro j
              by_cases hji : j = i
              · subst hji; simp [sqNorm, Finset.mul_sum]
              · simp [hji, Ne.symm hji]
            simp_rw [h1]; simp
          simp_rw [hinner, ← Finset.sum_mul]
          rw [sq]; rfl
        have hs2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            if i = k ∧ j = l then (v i) ^ 2 * (v j) ^ 2 else 0) = (sqNorm v) ^ 2 := by
          have hinner : ∀ i j : Fin n, (∑ k : Fin n, ∑ l : Fin n,
              if i = k ∧ j = l then (v i) ^ 2 * (v j) ^ 2 else 0) = (v i) ^ 2 * (v j) ^ 2 := by
            intro i j
            have h1 : ∀ k : Fin n, (∑ l : Fin n,
                if i = k ∧ j = l then (v i) ^ 2 * (v j) ^ 2 else 0) =
                if k = i then (v i) ^ 2 * (v j) ^ 2 else 0 := by
              intro k
              by_cases hki : k = i
              · subst hki; simp
              · simp [hki, Ne.symm hki]
            simp_rw [h1]; simp
          simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
          rw [sq]; rfl
        have hs3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            if i = l ∧ j = k then (v i) ^ 2 * (v j) ^ 2 else 0) = (sqNorm v) ^ 2 := by
          have hinner : ∀ i j : Fin n, (∑ k : Fin n, ∑ l : Fin n,
              if i = l ∧ j = k then (v i) ^ 2 * (v j) ^ 2 else 0) = (v i) ^ 2 * (v j) ^ 2 := by
            intro i j
            have h1 : ∀ k : Fin n, (∑ l : Fin n,
                if i = l ∧ j = k then (v i) ^ 2 * (v j) ^ 2 else 0) =
                if k = j then (v i) ^ 2 * (v j) ^ 2 else 0 := by
              intro k
              by_cases hkj : k = j
              · subst hkj; simp
              · simp [hkj, Ne.symm hkj]
            simp_rw [h1]; simp
          simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
          rw [sq]; rfl
        rw [hs1, hs2, hs3]; ring

/-- Paley–Zygmund lower bound for linear forms on the unit cube `Q_n`. -/
private lemma linear_form_paley_zygmund_cube {n : ℕ} (v : Space n) :
    (1 / 12 : ℝ) ≤ (cubeProb n).real {x : Space n | sqNorm v / 6 ≤ (∑ i : Fin n, v i * x i) ^ 2} := by
  haveI := cubeProb_isProbabilityMeasure n
  set S : ℝ := sqNorm v
  set Z : Space n → ℝ := fun x => (∑ i : Fin n, v i * x i) ^ 2
  set E : Set (Space n) := {x : Space n | S / 6 ≤ Z x}
  have hZ_cont : Continuous Z := by unfold Z; fun_prop
  have hEm : MeasurableSet E := measurableSet_le measurable_const hZ_cont.measurable
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases eq_or_lt_of_le hS_nn with hS0 | hSpos
  · have hE_univ : E = Set.univ := by
      ext x; simp only [E, mem_setOf_eq, mem_univ, iff_true, ← hS0, zero_div]
      exact sq_nonneg _
    rw [hE_univ, Measure.real, measure_univ, ENNReal.toReal_one]; norm_num
  have hZ_int : Integrable Z (cubeProb n) := integrable_continuous_cubeProb hZ_cont
  have hZ2_int : Integrable (fun x => Z x ^ 2) (cubeProb n) :=
    integrable_continuous_cubeProb (hZ_cont.pow 2)
  have hEZ : (∫ x, Z x ∂(cubeProb n)) = S / 3 := linear_form_sq_moment_cube v
  have hEZ2 : (∫ x, Z x ^ 2 ∂(cubeProb n)) ≤ S ^ 2 / 3 := by
    have hrew : (fun x : Space n => Z x ^ 2) = fun x => (∑ i : Fin n, v i * x i) ^ 4 := by
      ext x; simp only [Z]; ring
    rw [hrew]; exact linear_form_fourth_moment_cube v
  have hsplit : (∫ x, Z x ∂(cubeProb n)) =
      (∫ x, Eᶜ.indicator Z x ∂(cubeProb n)) + (∫ x, E.indicator Z x ∂(cubeProb n)) := by
    rw [← integral_add (hZ_int.indicator hEm.compl) (hZ_int.indicator hEm)]
    congr 1; ext x; by_cases hx : x ∈ E <;> simp [hx]
  have hlow : (∫ x, Eᶜ.indicator Z x ∂(cubeProb n)) ≤ S / 6 := by
    calc (∫ x, Eᶜ.indicator Z x ∂(cubeProb n))
        ≤ ∫ _x, (S / 6 : ℝ) ∂(cubeProb n) := by
          refine integral_mono (hZ_int.indicator hEm.compl) (integrable_const _) fun x => ?_
          by_cases hx : x ∈ Eᶜ
          · rw [indicator_of_mem hx]; exact le_of_not_ge hx
          · rw [indicator_of_notMem hx]; positivity
      _ = S / 6 := by simp
  have hhi_cs : (∫ x, E.indicator Z x ∂(cubeProb n)) ^ 2 ≤
      (cubeProb n).real E * (∫ x, Z x ^ 2 ∂(cubeProb n)) := by
    have hmul_eq : (fun x => E.indicator Z x) =
        fun x => E.indicator (fun _ => (1 : ℝ)) x * Z x := by
      ext x; by_cases hx : x ∈ E <;> simp [hx]
    have h1_int : Integrable (fun x => (E.indicator (fun _ => (1 : ℝ)) x) ^ 2) (cubeProb n) := by
      have heq : (fun x => (E.indicator (fun _ => (1 : ℝ)) x) ^ 2) =
          E.indicator (fun _ => (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ E <;> simp [hx]
      rw [heq]; exact (integrable_const 1).indicator hEm
    have hcs := cauchy_schwarz_integral h1_int hZ2_int (by
      rw [← hmul_eq]; exact hZ_int.indicator hEm)
    rw [← hmul_eq] at hcs
    have h1_val : (∫ x, (E.indicator (fun _ => (1 : ℝ)) x) ^ 2 ∂(cubeProb n)) = (cubeProb n).real E := by
      have heq : (fun x => (E.indicator (fun _ => (1 : ℝ)) x) ^ 2) =
          E.indicator (fun _ => (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ E <;> simp [hx]
      rw [heq, integral_indicator hEm, setIntegral_const, smul_eq_mul, mul_one]
    rwa [h1_val] at hcs
  have hhi_ge : S / 6 ≤ ∫ x, E.indicator Z x ∂(cubeProb n) := by linarith
  have hsq : (S / 6) ^ 2 ≤ (cubeProb n).real E * (S ^ 2 / 3) := by
    calc (S / 6) ^ 2 ≤ (∫ x, E.indicator Z x ∂(cubeProb n)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hhi_ge 2
      _ ≤ (cubeProb n).real E * (∫ x, Z x ^ 2 ∂(cubeProb n)) := hhi_cs
      _ ≤ (cubeProb n).real E * (S ^ 2 / 3) :=
          mul_le_mul_of_nonneg_left hEZ2 ENNReal.toReal_nonneg
  nlinarith [sq_pos_of_pos hSpos]

/-! ### Section 2: Zero-distance compactness characterization -/

private lemma frame_apply_eq_matrix_mulVec {n : ℕ} (A : Frame n) (x : Space n) (i : Fin n) :
    A x i = ∑ j : Fin n, LinearMap.toMatrix' A.toLinearMap i j * x j := by
  have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hM : A (Pi.single j (1 : ℝ)) i = LinearMap.toMatrix' A.toLinearMap i j := by
    change A.toLinearMap (Pi.single j 1) i = LinearMap.toMatrix' A.toLinearMap i j
    rw [LinearMap.toMatrix'_apply]
  rw [hM, mul_comm]

private lemma law_unif_frame_cube_real {n : ℕ} (A : Frame n) (E : Set (Space n))
    (hEm : MeasurableSet E) :
    (law (unif (A '' cube n))).real E = (cubeProb n).real (A ⁻¹' E) := by
  have hAQ : ConvexBody (A '' cube n) := convexBody_image_frame (Witnesses.cube_symmBody n).toConvexBody A
  have hAQm : MeasurableSet (A '' cube n) := hAQ.compact.isClosed.measurableSet
  have hQm : MeasurableSet (cube n) := (Witnesses.cube_symmBody n).compact.isClosed.measurableSet
  have hvolQ : vol (cube n) = (2 : ℝ) ^ n := Witnesses.vol_cube n
  have h1 : (law (unif (A '' cube n))).real E = ∫ y in E, unif (A '' cube n) y := by
    rw [Measure.real, law, withDensity_apply _ hEm]
    exact (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y => by
        by_cases hy : y ∈ A '' cube n <;> simp [unif, hy, hAQ.vol_pos.le])
      ((measurable_const.indicator hAQm).aestronglyMeasurable.restrict)).symm
  rw [h1, ← integral_indicator hEm]
  have hrew : (fun y : Space n => E.indicator (unif (A '' cube n)) y) =
      fun y => |A.det.val|⁻¹ * (A ⁻¹' E).indicator (unif (cube n)) (A.symm y) := by
    ext y
    have hmem : y ∈ E ↔ A.symm y ∈ A ⁻¹' E := by simp [mem_preimage]
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy, indicator_of_mem (hmem.mp hy), unif_image_frame]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.mpr hy), mul_zero]
  rw [hrew, integral_const_mul, integral_comp_symm A, ← mul_assoc,
    inv_mul_cancel₀ (abs_ne_zero.mpr A.det.ne_zero), one_mul]
  have hpre_m : MeasurableSet (A ⁻¹' E) :=
    hEm.preimage A.toLinearMap.continuous_of_finiteDimensional.measurable
  have hfun2 : (fun x : Space n => (A ⁻¹' E).indicator (unif (cube n)) x) =
      ((A ⁻¹' E) ∩ cube n).indicator (fun _ => ((2 : ℝ) ^ n)⁻¹) := by
    ext x
    by_cases h1 : x ∈ A ⁻¹' E <;> by_cases h2 : x ∈ cube n <;> simp [unif, h1, h2, hvolQ]
  rw [hfun2, integral_indicator (hpre_m.inter hQm), setIntegral_const, smul_eq_mul]
  unfold Measure.real cubeProb
  rw [smul_apply, Measure.restrict_apply' hQm, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, mul_comm]

private lemma tendsto_finset_sum_local {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ → ℝ) (a : ι → ℝ) (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun j => ∑ i ∈ s, f i j) atTop (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert b t hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self b t)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod_local {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ → ℝ) (a : ι → ℝ) (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun j => ∏ i ∈ s, f i j) atTop (𝓝 (∏ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert b t hb ih =>
    simp_rw [Finset.prod_insert hb]
    exact (h b (Finset.mem_insert_self b t)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_det_of_entries {n : ℕ} (N : ℕ → Mat n) (N₀ : Mat n)
    (h : ∀ k l : Fin n, Tendsto (fun j => N j k l) atTop (𝓝 (N₀ k l))) :
    Tendsto (fun j => (N j).det) atTop (𝓝 N₀.det) := by
  have hrew : ∀ M : Mat n, M.det =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M (σ i) i := by
    intro M
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  simp_rw [hrew]
  refine tendsto_finset_sum_local Finset.univ _ _ fun σ _ => ?_
  have hprod : Tendsto (fun j => ∏ i : Fin n, N j (σ i) i) atTop
      (𝓝 (∏ i : Fin n, N₀ (σ i) i)) :=
    tendsto_finset_prod_local Finset.univ _ _ fun i _ => h (σ i) i
  exact hprod.const_mul _

/-- **Zero-distance compactness characterization (end of §8).**
For every `n ≥ 1` and every `EvenLogConcave` density `f` on `ℝ^n`,
`distCube f = 0 ↔ uniformImage f`. -/
theorem distCube_eq_zero_iff_uniformImage {n : ℕ} (hn : 1 ≤ n) {f : Density n}
    (hf : EvenLogConcave f) :
    distCube f = 0 ↔ uniformImage f := by
  constructor
  · intro hdist
    have hf_int : Integrable f := by
      by_contra h
      have h0 : (∫ x, f x) = 0 := integral_undef h
      linarith [hf.mass]
    -- Choose sequence of frames A j with tv(f, unif(A j '' Q_n)) < 1 / (j + 1)
    have hexA : ∀ j : ℕ, ∃ A : Frame n, tv f (unif (A '' cube n)) < 1 / ((j : ℝ) + 1) := by
      intro j
      have hlt : distCube f < 1 / ((j : ℝ) + 1) := by rw [hdist]; positivity
      unfold distCube at hlt
      exact exists_lt_of_ciInf_lt hlt
    choose A hA using hexA
    let M : ℕ → Mat n := fun j => LinearMap.toMatrix' (A j).toLinearMap
    -- Step 1: Uniform bound on all entries M j k l
    have hrow_bdd : ∀ k : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, sqNorm (fun l => M j k l) ≤ C := by
      intro k
      -- Tightness of f along coordinate k
      have htight : ∃ R : ℝ, 0 < R ∧
          (law f).real {y : Space n | R ^ 2 ≤ (y k) ^ 2} < 1 / 24 := by
        have htend : Tendsto (fun m : ℕ =>
            ∫ y : Space n, {y : Space n | ((m : ℝ) + 1) ^ 2 ≤ (y k) ^ 2}.indicator f y)
            atTop (𝓝 (∫ _y : Space n, (0 : ℝ))) := by
          refine tendsto_integral_of_dominated_convergence f ?_ hf_int ?_ ?_
          · intro m
            exact hf.measurable.aestronglyMeasurable.indicator
              (measurableSet_le measurable_const ((continuous_apply k).pow 2).measurable)
          · intro m
            exact Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs]
              by_cases hy : ((m : ℝ) + 1) ^ 2 ≤ (y k) ^ 2
              · rw [indicator_of_mem hy, abs_of_nonneg (hf.nonneg y)]
              · rw [indicator_of_notMem hy, abs_zero]; exact hf.nonneg y
          · refine Eventually.of_forall fun y => ?_
            refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |y k| + 1) fun m hm => ?_
            have hlt : |y k| < (m : ℝ) + 1 := by
              have h1 : |y k| ≤ (Nat.ceil |y k| : ℝ) := Nat.le_ceil _
              have h2 : (Nat.ceil |y k| : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
              linarith
            have hnot : ¬ ((m : ℝ) + 1) ^ 2 ≤ (y k) ^ 2 := by
              rw [not_le, ← sq_abs]
              exact sq_lt_sq' (by linarith [abs_nonneg (y k)]) hlt
            rw [indicator_of_notMem hnot]
        simp only [integral_zero] at htend
        obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 24))).exists
        refine ⟨(m : ℝ) + 1, by positivity, ?_⟩
        have hEm : MeasurableSet {y : Space n | ((m : ℝ) + 1) ^ 2 ≤ (y k) ^ 2} :=
          measurableSet_le measurable_const ((continuous_apply k).pow 2).measurable
        have hlaw_eq : (law f).real {y : Space n | ((m : ℝ) + 1) ^ 2 ≤ (y k) ^ 2} =
            ∫ y : Space n, {y : Space n | ((m : ℝ) + 1) ^ 2 ≤ (y k) ^ 2}.indicator f y := by
          rw [Measure.real, law, withDensity_apply _ hEm, integral_indicator hEm]
          exact (integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall hf.nonneg) hf.measurable.aestronglyMeasurable.restrict).symm
        rwa [hlaw_eq]
      obtain ⟨R, hRpos, hR⟩ := htight
      have hlarge : ∀ j : ℕ, 24 ≤ j → sqNorm (fun l => M j k l) ≤ 6 * R ^ 2 := by
        intro j hj
        by_contra hgt
        push Not at hgt
        set E : Set (Space n) := {y : Space n | R ^ 2 ≤ (y k) ^ 2}
        have hEm : MeasurableSet E :=
          measurableSet_le measurable_const ((continuous_apply k).pow 2).measurable
        have hPZ := linear_form_paley_zygmund_cube (fun l => M j k l)
        have hsub : {x : Space n | sqNorm (fun l => M j k l) / 6 ≤
            (∑ l : Fin n, M j k l * x l) ^ 2} ⊆ A j ⁻¹' E := by
          intro x hx
          show R ^ 2 ≤ ((A j x) k) ^ 2
          rw [frame_apply_eq_matrix_mulVec (A j) x k]
          have : R ^ 2 ≤ sqNorm (fun l => M j k l) / 6 := by linarith
          exact this.trans hx
        have hAQ : ConvexBody (A j '' cube n) :=
          convexBody_image_frame (Witnesses.cube_symmBody n).toConvexBody (A j)
        have hprob_ge : (1 / 12 : ℝ) ≤ (law (unif (A j '' cube n))).real E := by
          rw [law_unif_frame_cube_real (A j) E hEm]
          haveI := cubeProb_isProbabilityMeasure n
          exact hPZ.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
        have htv_eq : tvMeas (law f) (law (unif (A j '' cube n))) =
            tv f (unif (A j '' cube n)) := by
          have hAQ_symm : SymmBody (A j '' cube n) :=
            symmBody_image_frame (Witnesses.cube_symmBody n) (A j)
          exact tvMeas_law_eq_tv hf.nonneg hAQ_symm.evenLogConcave.nonneg
            hf.measurable hAQ_symm.evenLogConcave.measurable
            hf_int (integrable_unif hAQ) hf.mass hAQ_symm.evenLogConcave.mass
        have hdiff_le : |(law f).real E - (law (unif (A j '' cube n))).real E| ≤
            tv f (unif (A j '' cube n)) := by
          rw [← htv_eq, tvMeas]
          have hlaw_f_le1 : ∀ S : Set (Space n), MeasurableSet S → (law f).real S ≤ 1 := by
            intro S hS
            have hEq : (law f).real S = ∫ x in S, f x := by
              rw [Measure.real, law, withDensity_apply _ hS]
              exact (integral_eq_lintegral_of_nonneg_ae
                (Eventually.of_forall hf.nonneg) hf.measurable.aestronglyMeasurable.restrict).symm
            rw [hEq, ← integral_indicator hS]
            calc (∫ x, S.indicator f x) ≤ ∫ x, f x :=
                  integral_mono (hf_int.indicator hS) hf_int fun x => by
                    by_cases hx : x ∈ S <;> simp [hx, hf.nonneg x]
              _ = 1 := hf.mass
          have hbdd : BddAbove (Set.range fun S : Set (Space n) =>
              ⨆ (_ : MeasurableSet S), |(law f).real S - (law (unif (A j '' cube n))).real S|) := by
            refine ⟨2, ?_⟩
            rintro _ ⟨S, rfl⟩
            dsimp only
            by_cases hS : MeasurableSet S
            · rw [ciSup_pos hS]
              have h1 : (law f).real S ≤ 1 := hlaw_f_le1 S hS
              have h1nn : 0 ≤ (law f).real S := ENNReal.toReal_nonneg
              have h2 : (law (unif (A j '' cube n))).real S ≤ 1 := by
                rw [law_unif_frame_cube_real (A j) S hS]
                have := cubeProb_isProbabilityMeasure n
                exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
              have h2nn : 0 ≤ (law (unif (A j '' cube n))).real S := ENNReal.toReal_nonneg
              rw [abs_le]; constructor <;> linarith
            · rw [ciSup_neg hS, Real.sSup_empty]; norm_num
          exact le_trans (by rw [ciSup_pos hEm]) (le_ciSup hbdd E)
        have hAj_lt : tv f (unif (A j '' cube n)) < 1 / 24 := by
          have hj' : (24 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
          calc tv f (unif (A j '' cube n)) < 1 / ((j : ℝ) + 1) := hA j
            _ ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        have hsub_le := (abs_le.mp hdiff_le).1
        linarith
      let C : ℝ := max (6 * R ^ 2) ((Finset.range 24).sup' ⟨0, by simp⟩
        fun j => sqNorm (fun l => M j k l))
      refine ⟨C, le_trans (by positivity) (le_max_left _ _), fun j => ?_⟩
      by_cases hj : j < 24
      · exact le_trans (Finset.le_sup' (fun j => sqNorm (fun l => M j k l)) (Finset.mem_range.mpr hj))
          (le_max_right _ _)
      · exact le_trans (hlarge j (Nat.le_of_not_lt hj)) (le_max_left _ _)
    choose Ck hCk_nn hCk using hrow_bdd
    let B : ℝ := Real.sqrt (∑ k : Fin n, Ck k) + 1
    have hB_pos : 0 < B := by positivity
    have hM_entry_bdd : ∀ j : ℕ, ∀ k l : Fin n, |M j k l| ≤ B := by
      intro j k l
      have h1 : (M j k l) ^ 2 ≤ sqNorm (fun r => M j k r) :=
        Finset.single_le_sum (fun r _ => sq_nonneg _) (Finset.mem_univ l)
      have h2 : (M j k l) ^ 2 ≤ ∑ r : Fin n, Ck r :=
        h1.trans ((hCk k j).trans (Finset.single_le_sum (fun r _ => hCk_nn r) (Finset.mem_univ k)))
      have h3 : |M j k l| ≤ Real.sqrt (∑ r : Fin n, Ck r) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2
      linarith
    -- Step 2: Compact subsequence M (φ j) → M₀
    let Kmat : Set (Fin n → Fin n → ℝ) :=
      Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Icc (-B) B
    have hKmat_comp : IsCompact Kmat :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    let Mfn : ℕ → (Fin n → Fin n → ℝ) := fun j k l => M j k l
    have hM_mem : ∀ j : ℕ, Mfn j ∈ Kmat := fun j _ _ _ _ => abs_le.mp (hM_entry_bdd j _ _)
    obtain ⟨M₀fn, -, φ, hφ_mono, hφ_tend_fn⟩ := hKmat_comp.tendsto_subseq hM_mem
    let M₀ : Mat n := Matrix.of M₀fn
    have hφ_tend : Tendsto (fun j => M (φ j)) atTop (𝓝 M₀) := hφ_tend_fn
    have hM_tend_entry : ∀ k l : Fin n, Tendsto (fun j => M (φ j) k l) atTop (𝓝 (M₀ k l)) := by
      intro k l
      exact ((continuous_apply l).comp (continuous_apply k)).continuousAt.tendsto.comp hφ_tend
    -- Step 3: M₀.det ≠ 0
    have hM₀_det : M₀.det ≠ 0 := by
      intro hdet0
      have hdetT : M₀.transpose.det = 0 := by rwa [Matrix.det_transpose]
      obtain ⟨u, hu_ne, hu_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
      have hu_orth : ∀ x : Space n, ∑ k : Fin n, u k * (∑ l : Fin n, M₀ k l * x l) = 0 := by
        intro x
        calc ∑ k : Fin n, u k * (∑ l : Fin n, M₀ k l * x l)
            = ∑ l : Fin n, (∑ k : Fin n, M₀.transpose l k * u k) * x l := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by
                rw [Matrix.transpose_apply]; ring
          _ = ∑ l : Fin n, (M₀.transpose *ᵥ u) l * x l := rfl
          _ = 0 := by simp [hu_ker]
      -- For every ε > 0, (law f).real {|u · y| ≤ ε} = 1
      have hslab : ∀ ε : ℝ, 0 < ε →
          (law f).real {y : Space n | |∑ k : Fin n, u k * y k| ≤ ε} = 1 := by
        intro ε hε
        set Sε : Set (Space n) := {y : Space n | |∑ k : Fin n, u k * y k| ≤ ε}
        have hSεm : MeasurableSet Sε :=
          measurableSet_le (by fun_prop : Continuous fun y : Space n =>
            |∑ k : Fin n, u k * y k|).measurable measurable_const
        have hle1 : (law f).real Sε ≤ 1 := by
          have hEq : (law f).real Sε = ∫ x in Sε, f x := by
            rw [Measure.real, law, withDensity_apply _ hSεm]
            exact (integral_eq_lintegral_of_nonneg_ae
              (Eventually.of_forall hf.nonneg) hf.measurable.aestronglyMeasurable.restrict).symm
          rw [hEq, ← integral_indicator hSεm]
          calc (∫ x, Sε.indicator f x) ≤ ∫ x, f x :=
                integral_mono (hf_int.indicator hSεm) hf_int fun x => by
                  by_cases hx : x ∈ Sε <;> simp [hx, hf.nonneg x]
            _ = 1 := hf.mass
        have hge1 : 1 ≤ (law f).real Sε := by
          -- Show ∑ k, |u k| * ∑ l, |M (φ j) k l - M₀ k l| → 0
          have herr_tend : Tendsto (fun j => ∑ k : Fin n, |u k| *
              ∑ l : Fin n, |M (φ j) k l - M₀ k l|) atTop (𝓝 0) := by
            have h0 : (0 : ℝ) = ∑ k : Fin n, |u k| * ∑ l : Fin n, (0 : ℝ) := by simp
            rw [h0]
            refine tendsto_finset_sum_local Finset.univ _ _ fun k _ => Tendsto.const_mul _ ?_
            refine tendsto_finset_sum_local Finset.univ _ _ fun l _ => ?_
            have hsub := (hM_tend_entry k l).sub_const (M₀ k l)
            rw [sub_self] at hsub
            simpa [abs_zero] using hsub.abs
          refine le_of_forall_pos_le_add fun δ hδ => ?_
          obtain ⟨J₁, hJ₁⟩ := (herr_tend.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
          have hinv_tend : Tendsto (fun j : ℕ => (1 : ℝ) / ((φ j : ℝ) + 1)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            exact h1.comp hφ_mono.tendsto_atTop
          obtain ⟨J₂, hJ₂⟩ := (hinv_tend.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
          let j := max J₁ J₂
          have hj1 : ∑ k : Fin n, |u k| * ∑ l : Fin n, |M (φ j) k l - M₀ k l| < ε :=
            hJ₁ j (le_max_left _ _)
          have hj2 : 1 / ((φ j : ℝ) + 1) < δ := hJ₂ j (le_max_right _ _)
          have hsub_cube : cube n ⊆ A (φ j) ⁻¹' Sε := by
            intro x hx
            show |∑ k : Fin n, u k * (A (φ j) x) k| ≤ ε
            have hxk : ∀ l : Fin n, |x l| ≤ 1 := fun l =>
              abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) l (mem_univ l))
            have hdiff : ∑ k : Fin n, u k * (A (φ j) x) k =
                ∑ k : Fin n, u k * ∑ l : Fin n, (M (φ j) k l - M₀ k l) * x l := by
              have h1 : ∑ k : Fin n, u k * (A (φ j) x) k =
                  ∑ k : Fin n, u k * (∑ l : Fin n, M (φ j) k l * x l) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [frame_apply_eq_matrix_mulVec]
              rw [h1, ← sub_zero (∑ k : Fin n, u k * ∑ l : Fin n, M (φ j) k l * x l),
                ← hu_orth x, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← mul_sub, ← Finset.sum_sub_distrib]
              congr 1; refine Finset.sum_congr rfl fun l _ => by ring
            rw [hdiff]
            calc |∑ k : Fin n, u k * ∑ l : Fin n, (M (φ j) k l - M₀ k l) * x l|
                ≤ ∑ k : Fin n, |u k * ∑ l : Fin n, (M (φ j) k l - M₀ k l) * x l| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ k : Fin n, |u k| * ∑ l : Fin n, |M (φ j) k l - M₀ k l| := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  rw [abs_mul]
                  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  calc |∑ l : Fin n, (M (φ j) k l - M₀ k l) * x l|
                      ≤ ∑ l : Fin n, |(M (φ j) k l - M₀ k l) * x l| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ l : Fin n, |M (φ j) k l - M₀ k l| := by
                        refine Finset.sum_le_sum fun l _ => ?_
                        rw [abs_mul]
                        exact mul_le_of_le_one_right (abs_nonneg _) (hxk l)
              _ ≤ ε := hj1.le
          have hprob1 : (law (unif (A (φ j) '' cube n))).real Sε = 1 := by
            rw [law_unif_frame_cube_real (A (φ j)) Sε hSεm]
            haveI := cubeProb_isProbabilityMeasure n
            apply le_antisymm
            · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
            · have hQ1 : (cubeProb n).real (cube n) = 1 := by
                rw [Measure.real, cubeProb, smul_apply,
                  Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
                  inter_self, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
                  ENNReal.toReal_pow, ENNReal.toReal_ofNat]
                have hvc : (volume (cube n)).toReal = (2 : ℝ) ^ n := Witnesses.vol_cube n
                rw [hvc, inv_mul_cancel₀ (by positivity)]
              rw [← hQ1]
              exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_cube)
          have hAQ : ConvexBody (A (φ j) '' cube n) :=
            convexBody_image_frame (Witnesses.cube_symmBody n).toConvexBody (A (φ j))
          have hAQ_symm : SymmBody (A (φ j) '' cube n) :=
            symmBody_image_frame (Witnesses.cube_symmBody n) (A (φ j))
          have htv_eq : tvMeas (law f) (law (unif (A (φ j) '' cube n))) =
              tv f (unif (A (φ j) '' cube n)) :=
            tvMeas_law_eq_tv hf.nonneg hAQ_symm.evenLogConcave.nonneg
              hf.measurable hAQ_symm.evenLogConcave.measurable
              hf_int (integrable_unif hAQ) hf.mass hAQ_symm.evenLogConcave.mass
          have hdiff_le : |(law f).real Sε - (law (unif (A (φ j) '' cube n))).real Sε| ≤
              tv f (unif (A (φ j) '' cube n)) := by
            rw [← htv_eq, tvMeas]
            have hlaw_f_le1 : ∀ S : Set (Space n), MeasurableSet S → (law f).real S ≤ 1 := by
              intro S hS
              have hEq : (law f).real S = ∫ x in S, f x := by
                rw [Measure.real, law, withDensity_apply _ hS]
                exact (integral_eq_lintegral_of_nonneg_ae
                  (Eventually.of_forall hf.nonneg) hf.measurable.aestronglyMeasurable.restrict).symm
              rw [hEq, ← integral_indicator hS]
              calc (∫ x, S.indicator f x) ≤ ∫ x, f x :=
                    integral_mono (hf_int.indicator hS) hf_int fun x => by
                      by_cases hx : x ∈ S <;> simp [hx, hf.nonneg x]
                _ = 1 := hf.mass
            have hbdd : BddAbove (Set.range fun S : Set (Space n) =>
                ⨆ (_ : MeasurableSet S),
                  |(law f).real S - (law (unif (A (φ j) '' cube n))).real S|) := by
              refine ⟨2, ?_⟩
              rintro _ ⟨S, rfl⟩
              dsimp only
              by_cases hS : MeasurableSet S
              · rw [ciSup_pos hS]
                have h1 : (law f).real S ≤ 1 := hlaw_f_le1 S hS
                have h1nn : 0 ≤ (law f).real S := ENNReal.toReal_nonneg
                have h2 : (law (unif (A (φ j) '' cube n))).real S ≤ 1 := by
                  rw [law_unif_frame_cube_real (A (φ j)) S hS]
                  have := cubeProb_isProbabilityMeasure n
                  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
                have h2nn : 0 ≤ (law (unif (A (φ j) '' cube n))).real S := ENNReal.toReal_nonneg
                rw [abs_le]; constructor <;> linarith
              · rw [ciSup_neg hS, Real.sSup_empty]; norm_num
            exact le_trans (by rw [ciSup_pos hSεm]) (le_ciSup hbdd Sε)
          have hsub_le := (abs_le.mp hdiff_le).1
          linarith [hA (φ j)]
        exact le_antisymm hle1 hge1
      -- Let ε = 1/(m+1) → 0: integral over hyperplane {u · y = 0} is 1, contradicting volume = 0!
      let H : Set (Space n) := {y : Space n | ∑ k : Fin n, u k * y k = 0}
      have hH_tend : Tendsto (fun m : ℕ =>
          ∫ y : Space n, {y : Space n | |∑ k : Fin n, u k * y k| ≤ 1 / ((m : ℝ) + 1)}.indicator f y)
          atTop (𝓝 (∫ y : Space n, H.indicator f y)) := by
        refine tendsto_integral_of_dominated_convergence f ?_ hf_int ?_ ?_
        · intro m
          exact hf.measurable.aestronglyMeasurable.indicator
            (measurableSet_le (by fun_prop : Continuous fun y : Space n =>
              |∑ k : Fin n, u k * y k|).measurable measurable_const)
        · intro m
          exact Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs]
            by_cases hy : |∑ k : Fin n, u k * y k| ≤ 1 / ((m : ℝ) + 1)
            · rw [indicator_of_mem hy, abs_of_nonneg (hf.nonneg y)]
            · rw [indicator_of_notMem hy, abs_zero]; exact hf.nonneg y
        · refine Eventually.of_forall fun y => ?_
          by_cases hy : y ∈ H
          · have h0 : |∑ k : Fin n, u k * y k| = 0 := by simp [H] at hy; simp [hy]
            have hev : ∀ m : ℕ, {y : Space n | |∑ k : Fin n, u k * y k| ≤ 1 / ((m : ℝ) + 1)}.indicator f y =
                H.indicator f y := fun m => by
              rw [indicator_of_mem (show |∑ k : Fin n, u k * y k| ≤ 1 / ((m : ℝ) + 1) by
                rw [h0]; positivity), indicator_of_mem hy]
            simp_rw [hev]; exact tendsto_const_nhds
          · have hpos : 0 < |∑ k : Fin n, u k * y k| := abs_pos.mpr hy
            have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            obtain ⟨M₁, hM₁⟩ := (hinv.eventually (gt_mem_nhds hpos)).exists_forall_of_atTop
            refine tendsto_atTop_of_eventually_const (i₀ := M₁) fun m hm => ?_
            rw [indicator_of_notMem (not_le.mpr (hM₁ m hm)), indicator_of_notMem hy]
      have hconst1 : ∀ m : ℕ,
          (∫ y : Space n, {y : Space n | |∑ k : Fin n, u k * y k| ≤ 1 / ((m : ℝ) + 1)}.indicator f y) = 1 := by
        intro m
        have hEm : MeasurableSet {y : Space n | |∑ k : Fin n, u k * y k| ≤ 1 / ((m : ℝ) + 1)} :=
          measurableSet_le (by fun_prop : Continuous fun y : Space n =>
            |∑ k : Fin n, u k * y k|).measurable measurable_const
        have hlaw_eq : (law f).real {y : Space n | |∑ k : Fin n, u k * y k| ≤ 1 / ((m : ℝ) + 1)} =
            ∫ y : Space n, {y : Space n | |∑ k : Fin n, u k * y k| ≤ 1 / ((m : ℝ) + 1)}.indicator f y := by
          rw [Measure.real, law, withDensity_apply _ hEm, integral_indicator hEm]
          exact (integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall hf.nonneg) hf.measurable.aestronglyMeasurable.restrict).symm
        rw [← hlaw_eq]
        exact hslab (1 / ((m : ℝ) + 1)) (by positivity)
      simp_rw [hconst1] at hH_tend
      have hH_eq1 : (∫ y : Space n, H.indicator f y) = 1 :=
        tendsto_nhds_unique hH_tend tendsto_const_nhds
      -- But H is the kernel of a nonzero linear functional, so volume H = 0
      let ψ : Space n →ₗ[ℝ] ℝ :=
        { toFun := fun y => ∑ k : Fin n, u k * y k
          map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c x => by simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring }
      have hker_ne_top : LinearMap.ker ψ ≠ ⊤ := by
        intro htop
        have hu_mem : u ∈ LinearMap.ker ψ := by rw [htop]; trivial
        have hsum0 : ∑ k : Fin n, (u k) ^ 2 = 0 := by
          simpa [ψ, sq] using hu_mem
        have hu0 : u = 0 := by
          ext k
          have hk : (u k) ^ 2 ≤ 0 := by
            rw [← hsum0]
            exact Finset.single_le_sum (fun r _ => sq_nonneg _) (Finset.mem_univ k)
          simp only [Pi.zero_apply]
          nlinarith [sq_nonneg (u k)]
        exact hu_ne hu0
      have hH_null : volume H = 0 := by
        change volume (LinearMap.ker ψ : Set (Space n)) = 0
        exact Measure.addHaar_submodule volume (LinearMap.ker ψ) hker_ne_top
      have hH_eq0 : (∫ y : Space n, H.indicator f y) = 0 := by
        rw [integral_indicator (by
          exact measurableSet_eq_fun (by fun_prop : Continuous fun y : Space n =>
            ∑ k : Fin n, u k * y k).measurable measurable_const)]
        simp [setIntegral_measure_zero _ hH_null]
      linarith
    -- Step 4: Construct invertible frame A₀ from M₀ and show unif(A (φ j) '' Q_n) → unif(A₀ '' Q_n) in L¹
    have hM₀_unit : IsUnit M₀.det := isUnit_iff_ne_zero.mpr hM₀_det
    let A₀ : Frame n :=
      LinearEquiv.ofLinear (Matrix.toLin' M₀) (Matrix.toLin' M₀⁻¹)
        (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv M₀ hM₀_unit, Matrix.toLin'_one])
        (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul M₀ hM₀_unit, Matrix.toLin'_one])
    have hA₀_mat : LinearMap.toMatrix' A₀.toLinearMap = M₀ := by
      ext k l
      rw [LinearMap.toMatrix'_apply]
      change (Matrix.toLin' M₀ (Pi.single l (1 : ℝ))) k = M₀ k l
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hA₀_det : A₀.det.val = M₀.det := by
      rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix', hA₀_mat]
    have hdet_tend : Tendsto (fun j => (M (φ j)).det) atTop (𝓝 M₀.det) :=
      tendsto_det_of_entries (fun j => M (φ j)) M₀ hM_tend_entry
    have hadj_tend_entry : ∀ k l : Fin n,
        Tendsto (fun j => (M (φ j)).adjugate k l) atTop (𝓝 (M₀.adjugate k l)) := by
      intro k l
      simp_rw [Matrix.adjugate_apply]
      refine tendsto_det_of_entries
        (fun j => (M (φ j)).updateRow l (Pi.single k (1 : ℝ)))
        (M₀.updateRow l (Pi.single k (1 : ℝ))) fun r c => ?_
      by_cases hrl : r = l
      · subst hrl; simp [Matrix.updateRow_self, tendsto_const_nhds]
      · simp [Matrix.updateRow_ne hrl]; exact hM_tend_entry r c
    have hinv_tend_entry : ∀ k l : Fin n,
        Tendsto (fun j => (M (φ j))⁻¹ k l) atTop (𝓝 (M₀⁻¹ k l)) := by
      intro k l
      have hrew : ∀ N : Mat n, N⁻¹ k l = N.det⁻¹ * N.adjugate k l := fun N => by
        rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
      simp_rw [hrew]
      exact (hdet_tend.inv₀ hM₀_det).mul (hadj_tend_entry k l)
    have hsymm_tend : ∀ y : Space n, Tendsto (fun j => (A (φ j)).symm y) atTop (𝓝 (A₀.symm y)) := by
      intro y
      have hAj_symm : ∀ j, (A (φ j)).symm y = (M (φ j))⁻¹ *ᵥ y := by
        intro j
        have hdetj : IsUnit (M (φ j)).det := by
          rw [isUnit_iff_ne_zero]
          have : (M (φ j)).det = (A (φ j)).det.val := by
            dsimp only [M]; rw [LinearMap.det_toMatrix', ← LinearEquiv.coe_det]
          rw [this]; exact (A (φ j)).det.ne_zero
        apply (A (φ j)).injective
        rw [LinearEquiv.apply_symm_apply]
        ext k
        rw [frame_apply_eq_matrix_mulVec]
        symm
        change (M (φ j) *ᵥ ((M (φ j))⁻¹ *ᵥ y)) k = y k
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetj, Matrix.one_mulVec]
      simp_rw [hAj_symm]
      change Tendsto (fun j => (M (φ j))⁻¹ *ᵥ y) atTop (𝓝 (M₀⁻¹ *ᵥ y))
      refine tendsto_pi_nhds.mpr fun k => ?_
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finset_sum_local Finset.univ _ _ fun l _ =>
        (hinv_tend_entry k l).mul_const (y l)
    -- Dominated convergence for |unif(A (φ j) '' Q_n) - unif(A₀ '' Q_n)| → 0
    have hvol_tend : Tendsto (fun j => (vol (A (φ j) '' cube n))⁻¹) atTop
        (𝓝 (vol (A₀ '' cube n))⁻¹) := by
      have hvol_eq : ∀ (F : Frame n), vol (F '' cube n) = |F.det.val| * (2 : ℝ) ^ n := fun F => by
        rw [vol_image_frame, Witnesses.vol_cube]
      have hdetj_eq : ∀ j, (A (φ j)).det.val = (M (φ j)).det := fun j => by
        dsimp only [M]; rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix']
      simp_rw [hvol_eq, hdetj_eq, hA₀_det]
      exact ((hdet_tend.abs.mul_const ((2 : ℝ) ^ n)).inv₀
        (mul_ne_zero (abs_ne_zero.mpr hM₀_det) (by positivity)))
    have hvol_pos : 0 < vol (A₀ '' cube n) :=
      (convexBody_image_frame (Witnesses.cube_symmBody n).toConvexBody A₀).vol_pos
    obtain ⟨J₀, hJ₀⟩ := (hvol_tend.eventually
      (gt_mem_nhds (show (vol (A₀ '' cube n))⁻¹ < 2 * (vol (A₀ '' cube n))⁻¹ by
        have := inv_pos.mpr hvol_pos; linarith))).exists_forall_of_atTop
    let R₀ : ℝ := (n : ℝ) * B + 1
    let bound : Space n → ℝ :=
      (Metric.closedBall (0 : Space n) R₀).indicator (fun _ => 3 * (vol (A₀ '' cube n))⁻¹)
    have hbound_int : Integrable bound := by
      rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
      exact continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
    have hsub_ball : ∀ j : ℕ, A (φ j) '' cube n ⊆ Metric.closedBall (0 : Space n) R₀ := by
      rintro j _ ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      intro k
      rw [Real.norm_eq_abs, frame_apply_eq_matrix_mulVec]
      have hxk : ∀ l : Fin n, |x l| ≤ 1 := fun l =>
        abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) l (mem_univ l))
      calc |∑ l : Fin n, M (φ j) k l * x l|
          ≤ ∑ l : Fin n, |M (φ j) k l * x l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin n, B := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (hxk l)).trans (hM_entry_bdd (φ j) k l)
        _ = (n : ℝ) * B := by simp [Finset.sum_const]
        _ ≤ R₀ := by linarith
    have hA₀_sub_ball : A₀ '' cube n ⊆ Metric.closedBall (0 : Space n) R₀ := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      intro k
      rw [Real.norm_eq_abs]
      have hM₀_le : ∀ l : Fin n, |M₀ k l| ≤ B := fun l => by
        have hlim := (hM_tend_entry k l).abs
        exact le_of_tendsto hlim (Eventually.of_forall fun j => hM_entry_bdd (φ j) k l)
      have hxk : ∀ l : Fin n, |x l| ≤ 1 := fun l =>
        abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) l (mem_univ l))
      change |∑ l : Fin n, M₀ k l * x l| ≤ R₀
      calc |∑ l : Fin n, M₀ k l * x l|
          ≤ ∑ l : Fin n, |M₀ k l * x l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin n, B := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (hxk l)).trans (hM₀_le l)
        _ = (n : ℝ) * B := by simp [Finset.sum_const]
        _ ≤ R₀ := by linarith
    have hL1_tend : Tendsto (fun j : ℕ =>
        ∫ y : Space n, |unif (A (φ (j + J₀)) '' cube n) y - unif (A₀ '' cube n) y|)
        atTop (𝓝 (∫ _y : Space n, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
      · intro j
        have h1 : Measurable (unif (A (φ (j + J₀)) '' cube n)) :=
          measurable_const.indicator
            (convexBody_image_frame (Witnesses.cube_symmBody n).toConvexBody _).compact.isClosed.measurableSet
        have h2 : Measurable (unif (A₀ '' cube n)) :=
          measurable_const.indicator
            (convexBody_image_frame (Witnesses.cube_symmBody n).toConvexBody _).compact.isClosed.measurableSet
        exact (continuous_abs.measurable.comp (h1.sub h2)).aestronglyMeasurable
      · intro j
        refine Eventually.of_forall fun y => ?_
        rw [Real.norm_eq_abs, abs_abs]
        by_cases hy : y ∈ Metric.closedBall (0 : Space n) R₀
        · rw [show bound y = 3 * (vol (A₀ '' cube n))⁻¹ by simp [bound, hy]]
          have h1 : 0 ≤ unif (A (φ (j + J₀)) '' cube n) y := by
            by_cases h : y ∈ A (φ (j + J₀)) '' cube n
            · simp [unif, h, (convexBody_image_frame (Witnesses.cube_symmBody n).toConvexBody _).vol_pos.le]
            · simp [unif, h]
          have h2 : 0 ≤ unif (A₀ '' cube n) y := by
            by_cases h : y ∈ A₀ '' cube n <;> simp [unif, h, hvol_pos.le]
          have h1u : unif (A (φ (j + J₀)) '' cube n) y ≤ 2 * (vol (A₀ '' cube n))⁻¹ := by
            by_cases h : y ∈ A (φ (j + J₀)) '' cube n
            · simp only [unif, indicator_of_mem h]
              exact (hJ₀ (j + J₀) (Nat.le_add_left J₀ j)).le
            · simp [unif, h]; positivity
          have h2u : unif (A₀ '' cube n) y ≤ (vol (A₀ '' cube n))⁻¹ := by
            by_cases h : y ∈ A₀ '' cube n <;> simp [unif, h, hvol_pos.le]
          rw [abs_le]; constructor <;> linarith
        · have hnot1 : y ∉ A (φ (j + J₀)) '' cube n := fun h => hy (hsub_ball _ h)
          have hnot2 : y ∉ A₀ '' cube n := fun h => hy (hA₀_sub_ball h)
          simp [unif, bound, hy, hnot1, hnot2]
      · have hfr_null : volume (frontier (A₀ '' cube n)) = 0 :=
          ((Witnesses.cube_symmBody n).convex.linear_image A₀.toLinearMap).addHaar_frontier volume
        filter_upwards [compl_mem_ae_iff.mpr hfr_null] with y hy
        have hAQ₀_closed : IsClosed (A₀ '' cube n) :=
          (convexBody_image_frame (Witnesses.cube_symmBody n).toConvexBody A₀).compact.isClosed
        by_cases hy_mem : y ∈ A₀ '' cube n
        · have hy_int : y ∈ interior (A₀ '' cube n) := by
            by_contra hni
            exact hy ⟨subset_closure hy_mem, hni⟩
          have hsymm_int : A₀.symm y ∈ interior (cube n) := by
            have hopen2 : IsOpen (A₀ ⁻¹' interior (A₀ '' cube n)) :=
              isOpen_interior.preimage A₀.toLinearMap.continuous_of_finiteDimensional
            have hsub2 : A₀ ⁻¹' interior (A₀ '' cube n) ⊆ cube n := by
              intro z hz
              have hmem : A₀ z ∈ A₀ '' cube n := interior_subset hz
              obtain ⟨w, hw, hEq⟩ := hmem
              rwa [A₀.injective hEq] at hw
            exact interior_maximal hsub2 hopen2 (by simpa [mem_preimage] using hy_int)
          have hev_mem : ∀ᶠ j in atTop, y ∈ A (φ (j + J₀)) '' cube n := by
            have ht := (hsymm_tend y).comp (tendsto_add_atTop_nat J₀)
            filter_upwards [ht.eventually (isOpen_interior.mem_nhds hsymm_int)] with j hj
            exact ⟨(A (φ (j + J₀))).symm y, interior_subset hj, LinearEquiv.apply_symm_apply _ y⟩
          have hval : Tendsto (fun j => unif (A (φ (j + J₀)) '' cube n) y) atTop
              (𝓝 (unif (A₀ '' cube n) y)) := by
            have ht := hvol_tend.comp (tendsto_add_atTop_nat J₀)
            rw [show unif (A₀ '' cube n) y = (vol (A₀ '' cube n))⁻¹ by simp [unif, hy_mem]]
            refine ht.congr' ?_
            filter_upwards [hev_mem] with j hj
            simp [unif, hj]
          simpa [sub_self, abs_zero] using (hval.sub_const (unif (A₀ '' cube n) y)).abs
        · have hsymm_out : A₀.symm y ∉ cube n := fun h =>
            hy_mem ⟨A₀.symm y, h, A₀.apply_symm_apply y⟩
          have hopen_compl : IsOpen (cube n)ᶜ :=
            (Witnesses.cube_symmBody n).compact.isClosed.isOpen_compl
          have hev_out : ∀ᶠ j in atTop, y ∉ A (φ (j + J₀)) '' cube n := by
            have ht := (hsymm_tend y).comp (tendsto_add_atTop_nat J₀)
            filter_upwards [ht.eventually (hopen_compl.mem_nhds hsymm_out)] with j hj
            rintro ⟨z, hz, hEq⟩
            have hEq' : (A (φ (j + J₀))).symm y = z := by rw [← hEq, LinearEquiv.symm_apply_apply]
            have hj' : (A (φ (j + J₀))).symm y ∉ cube n := hj
            exact hj' (hEq' ▸ hz)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev_out] with j hj
          simp [unif, hy_mem, hj]
    simp only [integral_zero] at hL1_tend
    have htv_A₀_zero : tv f (unif (A₀ '' cube n)) = 0 := by
      apply le_antisymm _ (tv_nonneg _ _)
      have htv_tend : Tendsto (fun j : ℕ =>
          tv f (unif (A (φ (j + J₀)) '' cube n)) +
          tv (unif (A (φ (j + J₀)) '' cube n)) (unif (A₀ '' cube n))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun j : ℕ => tv f (unif (A (φ (j + J₀)) '' cube n))) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ => tv_nonneg _ _) (fun j => (hA (φ (j + J₀))).le) ?_
          have ht : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          exact ht.comp (hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat J₀))
        have h2 : Tendsto (fun j : ℕ =>
            tv (unif (A (φ (j + J₀)) '' cube n)) (unif (A₀ '' cube n))) atTop (𝓝 0) := by
          unfold tv
          simpa using hL1_tend.div_const 2
        simpa using h1.add h2
      exact ge_of_tendsto' htv_tend fun j =>
        tv_triangle hf_int
          (integrable_unif (convexBody_image_frame (Witnesses.cube_symmBody n).toConvexBody _))
          (integrable_unif (convexBody_image_frame (Witnesses.cube_symmBody n).toConvexBody A₀))
    have hint_zero : (∫ y : Space n, |f y - unif (A₀ '' cube n) y|) = 0 := by
      unfold tv at htv_A₀_zero; linarith
    have hint_abs : Integrable (fun y : Space n => |f y - unif (A₀ '' cube n) y|) :=
      (hf_int.sub (integrable_unif (convexBody_image_frame (Witnesses.cube_symmBody n).toConvexBody A₀))).abs
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => abs_nonneg _) hint_abs).mp hint_zero
    refine ⟨A₀, ?_⟩
    filter_upwards [hae] with y hy
    exact sub_eq_zero.mp (abs_eq_zero.mp hy)
  · rintro ⟨A, hAe⟩
    apply le_antisymm _ (distCube_nonneg f)
    have htv0 : tv f (unif (A '' cube n)) = 0 := by
      unfold tv
      have h0 : (∫ y : Space n, |f y - unif (A '' cube n) y|) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hAe] with y hy
        simp [hy]
      rw [h0, zero_div]
    exact (distCube_le_tv f A).trans htv0.le

private lemma convexBody_subset_closure_interior {n : ℕ} {K : Set (Space n)} (hK : ConvexBody K) :
    K ⊆ closure (interior K) := by
  obtain ⟨x₀, hx₀⟩ := hK.interiorNonempty
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀
  obtain ⟨r, hr, hball⟩ := hx₀
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hex : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t * dist x₀ x < ε := by
    let t := min (1 / 2) (ε / (2 * (dist x₀ x + 1)))
    refine ⟨t, lt_min (by norm_num) (div_pos hε (by positivity)),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
    have ht_le : t ≤ ε / (2 * (dist x₀ x + 1)) := min_le_right _ _
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have h1 : t * (dist x₀ x + 1) ≤ ε / 2 := by
      calc t * (dist x₀ x + 1) ≤ (ε / (2 * (dist x₀ x + 1))) * (dist x₀ x + 1) :=
            mul_le_mul_of_nonneg_right ht_le (by positivity)
        _ = ε / 2 := by field_simp [show dist x₀ x + 1 ≠ 0 by positivity]
    nlinarith
  obtain ⟨t, ht0, ht1, htd⟩ := hex
  let z : Space n := (1 - t) • x + t • x₀
  have hz_int : z ∈ interior K := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨t * r, mul_pos ht0 hr, fun y hy => ?_⟩
    let w : Space n := x₀ + t⁻¹ • (y - z)
    have hw : w ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht0)]
      rw [Metric.mem_ball, dist_eq_norm] at hy
      rw [inv_mul_lt_iff₀ ht0]; exact hy
    have heq : (1 - t) • x + t • w = y := by
      ext i; simp only [w, z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [ht0.ne']; ring
    rw [← heq]
    exact hK.convex hx hw (by linarith) ht0.le (by ring)
  refine ⟨z, hz_int, ?_⟩
  rw [dist_eq_norm]
  have hxz : x - z = t • (x - x₀) := by ext i; simp [z]; ring
  rw [hxz, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ← dist_eq_norm, dist_comm]
  exact htd

private lemma convexBody_subset_of_sdiff_null {n : ℕ} {K P : Set (Space n)}
    (hK : ConvexBody K) (hP : ConvexBody P) (hnull : volume (K \ P) = 0) :
    K ⊆ P := by
  have hint_sub : interior K ⊆ P := by
    intro x hx
    by_contra hxP
    have hopen : IsOpen (interior K ∩ Pᶜ) := isOpen_interior.inter hP.compact.isClosed.isOpen_compl
    have hpos : 0 < volume (interior K ∩ Pᶜ) := hopen.measure_pos volume ⟨x, hx, hxP⟩
    have hle : volume (interior K ∩ Pᶜ) ≤ volume (K \ P) :=
      measure_mono fun y hy => ⟨interior_subset hy.1, hy.2⟩
    rw [hnull] at hle
    exact not_lt_of_ge hle hpos
  exact (convexBody_subset_closure_interior hK).trans
    (closure_minimal hint_sub hP.compact.isClosed)

theorem distCube_unif_eq_zero_iff_parallelotope {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)}
    (hK : SymmBody K) :
    distCube (unif K) = 0 ↔ parallelotope K := by
  rw [distCube_eq_zero_iff_uniformImage hn hK.evenLogConcave]
  constructor
  · rintro ⟨A, hAe⟩
    let P : Set (Space n) := A '' cube n
    have hP : ConvexBody P := convexBody_image_frame (Witnesses.cube_symmBody n).toConvexBody A
    have hKP : volume (K \ P) = 0 := by
      refine measure_mono_null (fun x hx => ?_) hAe
      show unif K x ≠ unif P x
      simp [unif, hx.1, hx.2, hK.vol_pos.ne']
    have hPK : volume (P \ K) = 0 := by
      refine measure_mono_null (fun x hx => ?_) hAe
      show unif K x ≠ unif P x
      simp [unif, hx.1, hx.2, hP.vol_pos.ne'.symm]
    exact ⟨A, Subset.antisymm
      (convexBody_subset_of_sdiff_null hK.toConvexBody hP hKP)
      (convexBody_subset_of_sdiff_null hP hK.toConvexBody hPK)⟩
  · rintro ⟨A, rfl⟩
    exact ⟨A, EventuallyEq.rfl⟩

/-! ### Section 3A: Frobenius norm, determinant derivative, and `log det (I + B) = tr B + O(‖B‖_F²)` -/

private def frobSq {n : ℕ} (B : Mat n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2

private lemma frobSq_nonneg {n : ℕ} (B : Mat n) : 0 ≤ frobSq B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma finset_cauchy_schwarz {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s a b
  exact h

private lemma mulVec_sqNorm_le_frobSq {n : ℕ} (B : Mat n) (v : Space n) :
    sqNorm (B *ᵥ v) ≤ frobSq B * sqNorm v := by
  unfold sqNorm frobSq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [Matrix.mulVec, dotProduct] using finset_cauchy_schwarz Finset.univ (fun j => B i j) v

private lemma trace_mul_abs_le_frob {n : ℕ} (M N : Mat n) :
    |Matrix.trace (M * N)| ≤ Real.sqrt (frobSq M) * Real.sqrt (frobSq N) := by
  rw [← Real.sqrt_mul (frobSq_nonneg M)]
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have htr : Matrix.trace (M * N) = ∑ p : Fin n × Fin n, M p.1 p.2 * N p.2 p.1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
  rw [htr]
  have hcs := finset_cauchy_schwarz (Finset.univ : Finset (Fin n × Fin n))
    (fun p => M p.1 p.2) (fun p => N p.2 p.1)
  have h1 : (∑ p : Fin n × Fin n, (M p.1 p.2) ^ 2) = frobSq M := by
    rw [Fintype.sum_prod_type]; rfl
  have h2 : (∑ p : Fin n × Fin n, (N p.2 p.1) ^ 2) = frobSq N := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
  rwa [h1, h2] at hcs

private lemma sqNorm_one_add_smul_ge {n : ℕ} {B : Mat n} (hB : frobSq B ≤ 1 / 16)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (v : Space n) :
    (1 / 2 : ℝ) * sqNorm v ≤ sqNorm ((1 + t • B) *ᵥ v) := by
  have hBv : sqNorm (B *ᵥ v) ≤ (1 / 16) * sqNorm v := by
    calc sqNorm (B *ᵥ v) ≤ frobSq B * sqNorm v := mulVec_sqNorm_le_frobSq B v
      _ ≤ (1 / 16) * sqNorm v := mul_le_mul_of_nonneg_right hB
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsq_nn : 0 ≤ sqNorm v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcross : |∑ i : Fin n, v i * (B *ᵥ v) i| ≤ (1 / 4) * sqNorm v := by
    have hcs := finset_cauchy_schwarz Finset.univ v (B *ᵥ v)
    have h1 : (∑ i : Fin n, v i * (B *ᵥ v) i) ^ 2 ≤ ((1 / 4) * sqNorm v) ^ 2 := by
      have hle : sqNorm v * sqNorm (B *ᵥ v) ≤ sqNorm v * ((1 / 16) * sqNorm v) :=
        mul_le_mul_of_nonneg_left hBv hsq_nn
      calc (∑ i : Fin n, v i * (B *ᵥ v) i) ^ 2 ≤ sqNorm v * sqNorm (B *ᵥ v) := hcs
        _ ≤ sqNorm v * ((1 / 16) * sqNorm v) := hle
        _ = ((1 / 4) * sqNorm v) ^ 2 := by ring
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / 4) * sqNorm v)]
    exact Real.sqrt_le_sqrt h1
  have hexp : sqNorm ((1 + t • B) *ᵥ v) =
      sqNorm v + 2 * t * (∑ i : Fin n, v i * (B *ᵥ v) i) + t ^ 2 * sqNorm (B *ᵥ v) := by
    unfold sqNorm
    have hpt : ∀ i : Fin n, ((1 + t • B) *ᵥ v) i ^ 2 =
        (v i) ^ 2 + 2 * t * (v i * (B *ᵥ v) i) + t ^ 2 * ((B *ᵥ v) i) ^ 2 := by
      intro i
      have h1 : ((1 + t • B) *ᵥ v) i = v i + t * (B *ᵥ v) i := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [h1]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]
  have h1 : -((1 / 4) * sqNorm v) ≤ ∑ i : Fin n, v i * (B *ᵥ v) i := (abs_le.mp hcross).1
  have h2 : 0 ≤ t ^ 2 * sqNorm (B *ᵥ v) :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h3 : -(2 * t * ((1 / 4) * sqNorm v)) ≤ 2 * t * (∑ i : Fin n, v i * (B *ᵥ v) i) := by
    nlinarith
  have h4 : 2 * t * ((1 / 4) * sqNorm v) ≤ (1 / 2) * sqNorm v := by nlinarith
  linarith

private lemma det_one_add_smul_ne_zero {n : ℕ} {B : Mat n} (hB : frobSq B ≤ 1 / 16)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (1 + t • B).det ≠ 0 := by
  intro hdet0
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hge := sqNorm_one_add_smul_ge hB ht0 ht1 v
  rw [hv_ker] at hge
  have h0 : sqNorm (0 : Space n) = 0 := by simp [sqNorm]
  rw [h0] at hge
  have hv_pos : 0 < sqNorm v := by
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv_ne (funext h)
    obtain ⟨i, hi⟩ := hex
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  linarith

private lemma det_one_add_smul_pos {n : ℕ} {B : Mat n} (hB : frobSq B ≤ 1 / 16)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 < (1 + t • B).det := by
  by_contra hle
  push Not at hle
  have hlt : (1 + t • B).det < 0 := lt_of_le_of_ne hle (det_one_add_smul_ne_zero hB ht0 ht1)
  let f : ℝ → ℝ := fun s => (1 + s • B).det
  have hf_cont : Continuous f := by
    have hrew : f = fun s => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, ((1 : Mat n) (σ i) i + s * B (σ i) i) := by
      ext s; dsimp only [f]; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Units.smul_def, zsmul_eq_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hrew]; fun_prop
  have h0 : (0 : ℝ) ∈ Icc (f t) (f 0) := ⟨hlt.le, by simp [f]⟩
  have hIVT := intermediate_value_Icc' ht0 hf_cont.continuousOn h0
  obtain ⟨c, hc, hfc⟩ := hIVT
  exact det_one_add_smul_ne_zero hB hc.1 (hc.2.trans ht1) hfc

private lemma frobSq_inv_mul_le {n : ℕ} {B : Mat n} (hB : frobSq B ≤ 1 / 16)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    frobSq ((1 + t • B)⁻¹ * B) ≤ 2 * frobSq B := by
  have hunit : IsUnit (1 + t • B).det :=
    isUnit_iff_ne_zero.mpr (det_one_add_smul_ne_zero hB ht0 ht1)
  have hcol : ∀ j : Fin n,
      sqNorm (fun i => ((1 + t • B)⁻¹ * B) i j) ≤ 2 * sqNorm (fun i => B i j) := by
    intro j
    let v : Space n := fun i => ((1 + t • B)⁻¹ * B) i j
    have hmul : (1 + t • B) *ᵥ v = fun i => B i j := by
      ext i
      have hv_eq : v = (1 + t • B)⁻¹ *ᵥ (fun k => B k j) := by
        ext k; simp [v, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hv_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have hge := sqNorm_one_add_smul_ge hB ht0 ht1 v
    rw [hmul] at hge
    linarith
  have hswap : ∀ M : Mat n, frobSq M = ∑ j : Fin n, sqNorm (fun i => M i j) := fun M => by
    unfold frobSq sqNorm; exact Finset.sum_comm
  rw [hswap, hswap, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hcol j

private lemma hasDerivAt_finset_prod_at_zero {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℝ) :
    HasDerivAt (fun h : ℝ => ∏ i ∈ s, (1 + h * c i)) (∑ i ∈ s, c i) 0 := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a t ha ih =>
    simp_rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha_d : HasDerivAt (fun h : ℝ => 1 + h * c a) (c a) 0 := by
      have h1 : HasDerivAt (fun h : ℝ => h * c a) (1 * c a) 0 := (hasDerivAt_id 0).mul_const (c a)
      simpa using h1.const_add 1
    have hmul : HasDerivAt (fun h : ℝ => (1 + h * c a) * ∏ i ∈ t, (1 + h * c i))
        (c a * (∏ i ∈ t, (1 + (0 : ℝ) * c i)) + (1 + (0 : ℝ) * c a) * ∑ i ∈ t, c i) 0 :=
      ha_d.mul ih
    have hval1 : 1 + (0 : ℝ) * c a = 1 := by ring
    have hval2 : (∏ i ∈ t, (1 + (0 : ℝ) * c i)) = 1 := by simp
    rwa [hval1, hval2, mul_one, one_mul] at hmul

private lemma hasDerivAt_finset_sum_local {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_det_one_add_smul_zero {n : ℕ} (C : Mat n) :
    HasDerivAt (fun h : ℝ => Matrix.det (1 + h • C)) (Matrix.trace C) 0 := by
  have hrew : (fun h : ℝ => Matrix.det (1 + h • C)) =
      fun h => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, ((1 : Mat n) (σ i) i + h * C (σ i) i) := by
    ext h; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hrew]
  have htr_eq : Matrix.trace C =
      ∑ σ : Equiv.Perm (Fin n), if σ = 1 then Matrix.trace C else 0 := by simp
  rw [htr_eq]
  refine hasDerivAt_finset_sum_local Finset.univ _ _ 0 fun σ _ => ?_
  by_cases hσ : σ = 1
  · subst hσ
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, ↓reduceIte]
    have hfun : (fun h : ℝ => ∏ i : Fin n, ((1 : Mat n) ((1 : Equiv.Perm (Fin n)) i) i + h * C ((1 : Equiv.Perm (Fin n)) i) i)) =
        fun h => ∏ i : Fin n, (1 + h * C i i) := by
      ext h; refine Finset.prod_congr rfl fun i _ => by simp [Matrix.one_apply]
    rw [hfun]
    exact hasDerivAt_finset_prod_at_zero Finset.univ (fun i => C i i)
  · simp only [hσ, ↓reduceIte]
    have htwo : ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ σ i₁ ≠ i₁ ∧ σ i₂ ≠ i₂ := by
      have hex1 : ∃ i₁ : Fin n, σ i₁ ≠ i₁ := by
        by_contra hall; push Not at hall
        exact hσ (Equiv.ext hall)
      obtain ⟨i₁, hi₁⟩ := hex1
      refine ⟨i₁, σ i₁, hi₁.symm, hi₁, fun h => hi₁ (σ.injective h)⟩
    obtain ⟨i₁, i₂, hne12, hmv1, hmv2⟩ := htwo
    let rest : ℝ → ℝ := fun h =>
      ∏ i ∈ (Finset.univ.erase i₁).erase i₂, ((1 : Mat n) (σ i) i + h * C (σ i) i)
    have hrest_cont : Continuous rest := by unfold rest; fun_prop
    have hprod_eq : (fun h : ℝ => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin n, ((1 : Mat n) (σ i) i + h * C (σ i) i)) =
        fun h => h * (h * (((Equiv.Perm.sign σ : ℤ) : ℝ) * C (σ i₁) i₁ * C (σ i₂) i₂ * rest h)) := by
      ext h
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁)]
      have hi2_mem : i₂ ∈ Finset.univ.erase i₁ :=
        Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ i₂⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hi2_mem]
      rw [Matrix.one_apply_ne hmv1, Matrix.one_apply_ne hmv2, zero_add, zero_add]
      dsimp only [rest]; ring
    rw [hprod_eq]
    have hg_cont : ContinuousAt (fun h : ℝ =>
        h * (((Equiv.Perm.sign σ : ℤ) : ℝ) * C (σ i₁) i₁ * C (σ i₂) i₂ * rest h)) 0 :=
      (continuous_id.mul (continuous_const.mul hrest_cont)).continuousAt
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hsimp : (fun t : ℝ => t⁻¹ • ((0 + t) * ((0 + t) * (((Equiv.Perm.sign σ : ℤ) : ℝ) *
        C (σ i₁) i₁ * C (σ i₂) i₂ * rest (0 + t))) - 0 * (0 * (((Equiv.Perm.sign σ : ℤ) : ℝ) *
        C (σ i₁) i₁ * C (σ i₂) i₂ * rest 0)))) =ᶠ[𝓝[≠] 0]
        fun t : ℝ => t * (((Equiv.Perm.sign σ : ℤ) : ℝ) * C (σ i₁) i₁ * C (σ i₂) i₂ * rest t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [zero_add, smul_eq_mul, zero_mul, sub_zero]
      field_simp [ht]
    rw [tendsto_congr' hsimp]
    have hlim : Tendsto (fun t : ℝ => t * (((Equiv.Perm.sign σ : ℤ) : ℝ) *
        C (σ i₁) i₁ * C (σ i₂) i₂ * rest t)) (𝓝 0) (𝓝 0) := by
      simpa using hg_cont.tendsto
    exact hlim.mono_left nhdsWithin_le_nhds

private lemma abs_log_det_one_add_sub_trace_le {n : ℕ} {B : Mat n} (hB : frobSq B ≤ 1 / 16) :
    0 < (1 + B).det ∧ |Real.log (1 + B).det - Matrix.trace B| ≤ 2 * frobSq B := by
  have hdet_pos : 0 < (1 + B).det := by
    simpa using det_one_add_smul_pos hB (t := 1) zero_le_one le_rfl
  refine ⟨hdet_pos, ?_⟩
  let φ : ℝ → ℝ := fun t => Real.log (1 + t • B).det - t * Matrix.trace B
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (Matrix.trace ((1 + t • B)⁻¹ * B) - Matrix.trace B) t := by
    intro t ht
    have ht_pos : 0 < (1 + t • B).det := det_one_add_smul_pos hB ht.1 ht.2
    have ht_unit : IsUnit (1 + t • B).det := isUnit_iff_ne_zero.mpr ht_pos.ne'
    let C : Mat n := (1 + t • B)⁻¹ * B
    have hdet_shift : (fun s : ℝ => (1 + s • B).det) =
        fun s => (1 + t • B).det * (1 + (s - t) • C).det := by
      ext s
      rw [← Matrix.det_mul]
      congr 1
      rw [mul_add, mul_one, Matrix.mul_smul, show (1 + t • B) * C = B by
        dsimp only [C]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ht_unit, Matrix.one_mul]]
      ext i j; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    let sub_t : ℝ → ℝ := fun s => s - t
    have hd_sub : HasDerivAt sub_t 1 t := (hasDerivAt_id t).sub_const t
    have hd0 : HasDerivAt (fun h : ℝ => (1 + h • C).det) (Matrix.trace C) (sub_t t) := by
      simpa [sub_t, sub_self] using hasDerivAt_det_one_add_smul_zero C
    have hd_comp : HasDerivAt (fun s : ℝ => (1 + (s - t) • C).det) (Matrix.trace C * 1) t :=
      hd0.comp t hd_sub
    have hd_det : HasDerivAt (fun s : ℝ => (1 + s • B).det)
        ((1 + t • B).det * Matrix.trace C) t := by
      rw [hdet_shift]
      simpa using hd_comp.const_mul (1 + t • B).det
    have hd_log : HasDerivAt (fun s : ℝ => Real.log (1 + s • B).det) (Matrix.trace C) t := by
      have h1 := hd_det.log ht_pos.ne'
      have heq : (1 + t • B).det * Matrix.trace C / (1 + t • B).det = Matrix.trace C := by
        field_simp [ht_pos.ne']
      rwa [heq] at h1
    have hd_lin : HasDerivAt (fun s : ℝ => s * Matrix.trace B) (Matrix.trace B) t := by
      simpa using (hasDerivAt_id t).mul_const (Matrix.trace B)
    exact hd_log.sub hd_lin
  have hcont : ContinuousOn φ (Icc 0 1) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun t => Matrix.trace ((1 + t • B)⁻¹ * B) - Matrix.trace B)
    zero_lt_one hcont (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = Real.log (1 + B).det - Matrix.trace B := by simp [φ]
  rw [hφ1, hφ0, sub_zero, sub_zero, div_one] at hslope
  rw [← hslope]
  have hc_unit : IsUnit (1 + c • B).det :=
    isUnit_iff_ne_zero.mpr (det_one_add_smul_ne_zero hB hc.1.le hc.2.le)
  have hdiff_mat : (1 + c • B)⁻¹ * B - B = -(c • (((1 + c • B)⁻¹ * B) * B)) := by
    have hmul : (1 + c • B) * ((1 + c • B)⁻¹ * B - B) =
        (1 + c • B) * (-(c • (((1 + c • B)⁻¹ * B) * B))) := by
      rw [mul_sub, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hc_unit, Matrix.one_mul,
        add_mul, one_mul, Matrix.smul_mul, mul_neg, Matrix.mul_smul, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hc_unit, Matrix.one_mul]
      abel
    have := congrArg (fun X => (1 + c • B)⁻¹ * X) hmul
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hc_unit, Matrix.one_mul] at this
    exact this
  have htr_eq : Matrix.trace ((1 + c • B)⁻¹ * B) - Matrix.trace B =
      -c * Matrix.trace (((1 + c • B)⁻¹ * B) * B) := by
    rw [← Matrix.trace_sub, hdiff_mat, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]; ring
  rw [htr_eq, abs_mul, abs_neg, abs_of_pos hc.1]
  have htr_bd := trace_mul_abs_le_frob ((1 + c • B)⁻¹ * B) B
  have hinv_bd := frobSq_inv_mul_le hB hc.1.le hc.2.le
  have hsqrt_bd : Real.sqrt (frobSq ((1 + c • B)⁻¹ * B)) ≤ 2 * Real.sqrt (frobSq B) := by
    calc Real.sqrt (frobSq ((1 + c • B)⁻¹ * B))
        ≤ Real.sqrt (4 * frobSq B) := Real.sqrt_le_sqrt (by linarith [frobSq_nonneg B])
      _ = Real.sqrt 4 * Real.sqrt (frobSq B) := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (frobSq B) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc c * |Matrix.trace (((1 + c • B)⁻¹ * B) * B)|
      ≤ 1 * (Real.sqrt (frobSq ((1 + c • B)⁻¹ * B)) * Real.sqrt (frobSq B)) :=
        mul_le_mul hc.2.le htr_bd (abs_nonneg _) zero_le_one
    _ ≤ (2 * Real.sqrt (frobSq B)) * Real.sqrt (frobSq B) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right hsqrt_bd (Real.sqrt_nonneg _)
    _ = 2 * frobSq B := by
        rw [mul_assoc, Real.mul_self_sqrt (frobSq_nonneg B)]

/-! ### Section 3B: Affine `L¹` norm controls coefficient norm on `Q_m` -/

private lemma integral_neg_cubeProb {m : ℕ} (g : Space m → ℝ) :
    (∫ y : Space m, g (-y) ∂(cubeProb m)) = ∫ y : Space m, g y ∂(cubeProb m) := by
  have hQm : MeasurableSet (cube m) := (Witnesses.cube_symmBody m).compact.isClosed.measurableSet
  have hnegQ : ∀ y : Space m, -y ∈ cube m ↔ y ∈ cube m := fun y =>
    ⟨fun h => by simpa using (Witnesses.cube_symmBody m).symm (-y) h,
     (Witnesses.cube_symmBody m).symm y⟩
  rw [cubeProb, integral_smul_measure, integral_smul_measure]
  congr 1
  rw [← integral_indicator hQm, ← integral_indicator hQm]
  have hfun : (fun y : Space m => (cube m).indicator (fun z => g (-z)) y) =
      fun y => (cube m).indicator g (-y) := by
    ext y
    by_cases hy : y ∈ cube m
    · rw [indicator_of_mem hy, indicator_of_mem ((hnegQ y).mpr hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt (hnegQ y).mp hy)]
  rw [hfun]
  exact MeasureTheory.integral_neg_eq_self ((cube m).indicator g) volume

private lemma integral_cubeProb_linear_zero {m : ℕ} (β : Space m) :
    (∫ y : Space m, ∑ k : Fin m, β k * y k ∂(cubeProb m)) = 0 := by
  have hneg := integral_neg_cubeProb (fun y : Space m => ∑ k : Fin m, β k * y k)
  have hodd : (fun y : Space m => ∑ k : Fin m, β k * (-y) k) =
      fun y => -(∑ k : Fin m, β k * y k) := by
    ext y; simp [Pi.neg_apply, Finset.sum_neg_distrib]
  rw [hodd, integral_neg] at hneg
  linarith

private lemma affine_coeff_le_L1_cube {m : ℕ} (d₀ : ℝ) (β : Space m) :
    |d₀| + Real.sqrt (sqNorm β) ≤ 31 * ∫ y : Space m, |d₀ + ∑ k : Fin m, β k * y k| ∂(cubeProb m) := by
  haveI := cubeProb_isProbabilityMeasure m
  set P : Space m → ℝ := fun y => d₀ + ∑ k : Fin m, β k * y k
  have hP_cont : Continuous P := by unfold P; fun_prop
  have hP_int : Integrable (fun y => |P y|) (cubeProb m) :=
    integrable_continuous_cubeProb hP_cont.abs
  have hPneg_int : Integrable (fun y => |P (-y)|) (cubeProb m) :=
    integrable_continuous_cubeProb (hP_cont.comp continuous_neg).abs
  have hPneg_eq : (∫ y : Space m, |P (-y)| ∂(cubeProb m)) = ∫ y : Space m, |P y| ∂(cubeProb m) :=
    integral_neg_cubeProb (fun y => |P y|)
  have havg_int : Integrable (fun y : Space m => (|P y| + |P (-y)|) / 2) (cubeProb m) :=
    (hP_int.add hPneg_int).div_const 2
  have havg_eq : (∫ y : Space m, (|P y| + |P (-y)|) / 2 ∂(cubeProb m)) =
      ∫ y : Space m, |P y| ∂(cubeProb m) := by
    rw [integral_div, integral_add hP_int hPneg_int, hPneg_eq]; ring
  have hd0_le : |d₀| ≤ ∫ y : Space m, |P y| ∂(cubeProb m) := by
    have hpt : ∀ y : Space m, |d₀| ≤ (|P y| + |P (-y)|) / 2 := by
      intro y
      have heq : 2 * d₀ = P y + P (-y) := by
        simp only [P, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; ring
      have habs : 2 * |d₀| ≤ |P y| + |P (-y)| := by
        calc 2 * |d₀| = |2 * d₀| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ = |P y + P (-y)| := by rw [heq]
          _ ≤ |P y| + |P (-y)| := abs_add_le _ _
      linarith
    have hint := integral_mono (integrable_const |d₀|) havg_int hpt
    rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
      havg_eq] at hint
    exact hint
  have hlin_le : (∫ y : Space m, |∑ k : Fin m, β k * y k| ∂(cubeProb m)) ≤
      ∫ y : Space m, |P y| ∂(cubeProb m) := by
    have hpt : ∀ y : Space m, |∑ k : Fin m, β k * y k| ≤ (|P y| + |P (-y)|) / 2 := by
      intro y
      have heq : 2 * (∑ k : Fin m, β k * y k) = P y - P (-y) := by
        simp only [P, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; ring
      have habs : 2 * |∑ k : Fin m, β k * y k| ≤ |P y| + |P (-y)| := by
        calc 2 * |∑ k : Fin m, β k * y k| = |2 * (∑ k : Fin m, β k * y k)| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ = |P y - P (-y)| := by rw [heq]
          _ ≤ |P y| + |P (-y)| := abs_sub _ _
      linarith
    have hint := integral_mono (integrable_continuous_cubeProb (by fun_prop)) havg_int hpt
    rwa [havg_eq] at hint
  have hβ_le : Real.sqrt (sqNorm β) ≤ 30 * ∫ y : Space m, |∑ k : Fin m, β k * y k| ∂(cubeProb m) := by
    set E : Set (Space m) := {y : Space m | sqNorm β / 6 ≤ (∑ k : Fin m, β k * y k) ^ 2}
    have hEm : MeasurableSet E :=
      measurableSet_le measurable_const (by fun_prop : Continuous fun y : Space m =>
        (∑ k : Fin m, β k * y k) ^ 2).measurable
    have hPZ := linear_form_paley_zygmund_cube β
    have hS_nn : 0 ≤ sqNorm β := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hpt : ∀ y : Space m,
        E.indicator (fun _ => Real.sqrt (sqNorm β / 6)) y ≤ |∑ k : Fin m, β k * y k| := by
      intro y
      by_cases hy : y ∈ E
      · rw [indicator_of_mem hy, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hy
      · rw [indicator_of_notMem hy]; exact abs_nonneg _
    have hmarkov := integral_mono ((integrable_const _).indicator hEm)
      (integrable_continuous_cubeProb (by fun_prop)) hpt
    rw [integral_indicator hEm, setIntegral_const, smul_eq_mul] at hmarkov
    have h1 : (1 / 12 : ℝ) * Real.sqrt (sqNorm β / 6) ≤
        ∫ y : Space m, |∑ k : Fin m, β k * y k| ∂(cubeProb m) :=
      (mul_le_mul_of_nonneg_right hPZ (Real.sqrt_nonneg _)).trans hmarkov
    have hsqrt6 : Real.sqrt (sqNorm β / 6) = Real.sqrt (sqNorm β) / Real.sqrt 6 :=
      Real.sqrt_div hS_nn 6
    have h6lt : Real.sqrt 6 ≤ 5 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsqrt6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    rw [hsqrt6] at h1
    have h2 : Real.sqrt (sqNorm β) ≤ 12 * Real.sqrt 6 *
        ∫ y : Space m, |∑ k : Fin m, β k * y k| ∂(cubeProb m) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 12 * Real.sqrt 6 by positivity)
      have hrew : 12 * Real.sqrt 6 * ((1 / 12 : ℝ) * (Real.sqrt (sqNorm β) / Real.sqrt 6)) =
          Real.sqrt (sqNorm β) := by field_simp [hsqrt6_pos.ne']
      linarith
    have hint_nn : 0 ≤ ∫ y : Space m, |∑ k : Fin m, β k * y k| ∂(cubeProb m) :=
      integral_nonneg fun _ => abs_nonneg _
    nlinarith
  linarith

/-! ### Section 3C: Diagonal frames, symmetric slices, and base cases (`a = 0`, `n = 1`) -/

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
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix', hmat, Matrix.det_diagonal]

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

private lemma unif_entropy_integrable {n : ℕ} {K : Set (Space n)} (hK : ConvexBody K) :
    Integrable (fun x : Space n => unif K x * Real.log (unif K x)) := by
  have hfun : (fun x : Space n => unif K x * Real.log (unif K x)) =
      K.indicator (fun _ => (vol K)⁻¹ * Real.log (vol K)⁻¹) := by
    ext x; by_cases hx : x ∈ K <;> simp [unif, hx]
  rw [hfun, integrable_indicator_iff hK.compact.isClosed.measurableSet]
  exact continuousOn_const.integrableOn_compact hK.compact

private lemma unif_cov_integrable {n : ℕ} {K : Set (Space n)} (hK : ConvexBody K) :
    ∀ i j : Fin n, Integrable (fun x : Space n => x i * x j * unif K x) := by
  intro i j
  have hfun : (fun x : Space n => x i * x j * unif K x) =
      K.indicator (fun x => x i * x j * (vol K)⁻¹) := by
    ext x; by_cases hx : x ∈ K <;> simp [unif, hx]
  rw [hfun, integrable_indicator_iff hK.compact.isClosed.measurableSet]
  exact (by fun_prop : Continuous fun x : Space n =>
    x i * x j * (vol K)⁻¹).continuousOn.integrableOn_compact hK.compact

private lemma cubeProb_real_eq {n : ℕ} {S : Set (Space n)} (hS : S ⊆ cube n) :
    (cubeProb n).real S = vol S / (2 : ℝ) ^ n := by
  unfold Measure.real cubeProb vol
  rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
    inter_eq_left.mpr hS, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]
  rfl

private lemma volFrac_eq_cubeProb {n : ℕ} {S : Set (Space n)} (hS : S ⊆ cube n) :
    volFrac S = (cubeProb n).real S := by
  rw [volFrac, cubeProb_real_eq hS]

private lemma missingFrac_eq_cubeProb {n : ℕ} {S : Set (Space n)} (hSm : MeasurableSet S)
    (hS : S ⊆ cube n) :
    missingFrac S = (cubeProb n).real Sᶜ := by
  have := cubeProb_isProbabilityMeasure n
  rw [missingFrac, volFrac_eq_cubeProb hS]
  unfold Measure.real
  rw [prob_compl_eq_one_sub hSm, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]

private lemma missingFrac_nonneg {n : ℕ} {K : Set (Space n)} (hsub : K ⊆ cube n) :
    0 ≤ missingFrac K := by
  unfold missingFrac volFrac
  have hle : vol K ≤ vol (cube n) :=
    ENNReal.toReal_mono (Witnesses.cube_symmBody n).compact.measure_lt_top.ne (measure_mono hsub)
  rw [Witnesses.vol_cube] at hle
  have : vol K / (2 : ℝ) ^ n ≤ 1 := (div_le_one (by positivity)).mpr hle
  linarith

private lemma lem_rows_zero {n : ℕ} {K : Set (Space n)} (hK : SymmBody K) (hsub : K ⊆ cube n)
    (ha0 : missingFrac K = 0) :
    K = cube n ∧ distCube (unif K) = 0 ∧ missingTrace K = 0 := by
  have hvol_eq : vol K = vol (cube n) := by
    unfold missingFrac volFrac at ha0
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [Witnesses.vol_cube]
    have : vol K / (2 : ℝ) ^ n = 1 := by linarith
    exact (div_eq_one_iff_eq h2pos.ne').mp this
  have hsdiff_null : volume (cube n \ K) = 0 := by
    have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
    have hQfin : volume (cube n) < ∞ := (Witnesses.cube_symmBody n).compact.measure_lt_top
    have hsplit := measure_inter_add_sdiff (cube n) hKm (μ := volume)
    rw [inter_eq_right.mpr hsub] at hsplit
    have hKfin : volume K ≠ ∞ := hK.compact.measure_lt_top.ne
    have hDfin : volume (cube n \ K) ≠ ∞ := ((measure_mono sdiff_subset).trans_lt hQfin).ne
    have htoR : vol K + (volume (cube n \ K)).toReal = vol (cube n) := by
      unfold vol Measure.real; rw [← ENNReal.toReal_add hKfin hDfin, hsplit]
    have h0 : (volume (cube n \ K)).toReal = 0 := by linarith
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hDfin
  have hKeq : K = cube n :=
    Subset.antisymm hsub
      (convexBody_subset_of_sdiff_null (Witnesses.cube_symmBody n).toConvexBody hK.toConvexBody hsdiff_null)
  have hdist0 : distCube (unif K) = 0 := by
    rw [hKeq]
    apply le_antisymm _ (distCube_nonneg _)
    have hle := distCube_le_tv (unif (cube n)) (LinearEquiv.refl ℝ (Space n))
    have htv0 : tv (unif (cube n)) (unif (LinearEquiv.refl ℝ (Space n) '' cube n)) = 0 := by
      have himg : (LinearEquiv.refl ℝ (Space n) : Frame n) '' cube n = cube n := by ext x; simp
      rw [himg]; simp [tv]
    linarith
  have hmt0 : missingTrace K = 0 := by
    rw [hKeq]; unfold missingTrace missingTraceCoord
    refine Finset.sum_eq_zero fun i _ => ?_
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_cubeProb_mem n] with x hx
    simp [indicator_of_notMem (show x ∉ (cube n)ᶜ from not_not.mpr hx)]
  exact ⟨hKeq, hdist0, hmt0⟩

private lemma lem_rows_dim_one {K : Set (Space 1)} (hK : SymmBody K) (hsub : K ⊆ cube 1) :
    distCube (unif K) = 0 ∧
    2 * missingFrac K - 3 * (missingFrac K) ^ ((9 : ℝ) / 8) ≤ missingTrace K := by
  let S : Set ℝ := {t : ℝ | (fun _ : Fin 1 => t) ∈ K}
  have hzero : (0 : Space 1) ∈ interior K := symmBody_zero_mem_interior hK
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hzero
  obtain ⟨r₀, hr₀, hball⟩ := hzero
  have hr₀_mem : r₀ / 2 ∈ S := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr₀]
    intro i; rw [Real.norm_eq_abs, abs_of_pos (half_pos hr₀)]; linarith
  have hS_bdd : BddAbove S := ⟨1, fun t ht => by
    have h1 := (Witnesses.cube_eq_pi 1 ▸ hsub ht) 0 (mem_univ 0)
    exact h1.2⟩
  set p : ℝ := sSup S
  have hp_pos : 0 < p := lt_of_lt_of_le (half_pos hr₀) (le_csSup hS_bdd hr₀_mem)
  have hp_le1 : p ≤ 1 := csSup_le ⟨r₀ / 2, hr₀_mem⟩ (fun t ht => ((Witnesses.cube_eq_pi 1 ▸ hsub ht) 0 (mem_univ 0)).2)
  have hS_closed : IsClosed S :=
    hK.compact.isClosed.preimage (continuous_pi fun _ => continuous_id)
  have hp_mem : p ∈ S := hS_closed.csSup_mem ⟨r₀ / 2, hr₀_mem⟩ hS_bdd
  have hmp_mem : -p ∈ S := by
    have h := hK.symm (fun _ : Fin 1 => p) hp_mem
    have heq : -(fun _ : Fin 1 => p) = (fun _ : Fin 1 => -p) := by ext i; rfl
    rwa [heq] at h
  let A : Frame 1 := diagFrame (fun _ => p) (fun _ => hp_pos)
  have hK_eq : K = A '' cube 1 := by
    rw [diagFrame_image_cube]
    ext x; constructor
    · intro hx i
      have hi0 : i = 0 := Fin.eq_zero i; subst hi0
      have hx_eq : x = (fun _ : Fin 1 => x 0) := by ext j; rw [Fin.eq_zero j]
      have h1 : x 0 ∈ S := by show (fun _ : Fin 1 => x 0) ∈ K; rwa [← hx_eq]
      have h2 : -x 0 ∈ S := by
        have h := hK.symm x hx
        have heq : -x = (fun _ : Fin 1 => -x 0) := by ext j; rw [Fin.eq_zero j]; rfl
        show (fun _ : Fin 1 => -x 0) ∈ K; rwa [← heq]
      exact abs_le.mpr ⟨by linarith [le_csSup hS_bdd h2], le_csSup hS_bdd h1⟩
    · intro hx
      obtain ⟨hlo, hhi⟩ := abs_le.mp (hx 0)
      set θ : ℝ := (x 0 + p) / (2 * p)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by positivity)
      have hθ1 : 0 ≤ 1 - θ := by
        have : θ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith); linarith
      have hconv := hK.convex hmp_mem hp_mem hθ1 hθ0 (by ring)
      have heq : (1 - θ) • (fun _ : Fin 1 => -p) + θ • (fun _ : Fin 1 => p) = x := by
        ext i; rw [Fin.eq_zero i]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, θ]
        field_simp [hp_pos.ne']; ring
      rwa [heq] at hconv
  have hdist0 : distCube (unif K) = 0 :=
    (distCube_unif_eq_zero_iff_parallelotope le_rfl hK).mpr ⟨A, hK_eq⟩
  have hvf : volFrac K = p := by
    rw [volFrac, hK_eq, vol_image_frame, diagFrame_det, Witnesses.vol_cube]
    simp [abs_of_pos hp_pos]
  have hmf : missingFrac K = 1 - p := by rw [missingFrac, hvf]
  have hmean : meanSqRadius K = p ^ 2 / 3 := by
    have hunif_eq : unif K = fun x => |A.det.val|⁻¹ * unif (cube 1) (A.symm x) := by
      ext x; rw [hK_eq, unif_image_frame]
    have hcov_eq := linear_cov A (unif (cube 1)) (unif_cov_integrable (Witnesses.cube_symmBody 1).toConvexBody)
    have h00 : cov (unif K) 0 0 = p ^ 2 / 3 := by
      rw [hunif_eq, hcov_eq, cov_cube]
      have hM : LinearMap.toMatrix' A.toLinearMap = Matrix.diagonal (fun _ : Fin 1 => p) := by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, LinearMap.toMatrix'_apply]; simp [A, diagFrame]
      rw [hM]; simp [Matrix.mul_apply, Matrix.diagonal]; ring
    rw [meanSqRadius]
    have hrew : (fun x : Space 1 => sqNorm x * unif K x) = fun x => x 0 * x 0 * unif K x := by
      ext x; simp [sqNorm, sq]
    rw [hrew]
    simpa [cov] using h00
  have hmt : missingTrace K = p * (1 - p ^ 2) := by
    rw [missingTrace_eq_volFrac_mul hK.toConvexBody hsub, hvf, hmean]
    push_cast; ring
  refine ⟨hdist0, ?_⟩
  set a : ℝ := missingFrac K
  have ha_nn : 0 ≤ a := by rw [hmf]; linarith
  have ha_le1 : a ≤ 1 := by rw [hmf]; linarith
  have hmt_a : missingTrace K = 2 * a - 3 * a ^ 2 + a ^ 3 := by
    rw [hmt, show p = 1 - a by linarith [hmf]]; ring
  have ha2_le : a ^ 2 ≤ a ^ ((9 : ℝ) / 8) := by
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · rw [← ha0]; norm_num
    · rw [show a ^ 2 = a ^ (2 : ℝ) by norm_cast]
      exact Real.rpow_le_rpow_of_exponent_ge ha_pos ha_le1 (by norm_num)
  nlinarith [pow_nonneg ha_nn 3]

/-! ### Section 3D: Symmetric coordinate slices `sliceQ` and trim counting bound -/

private def sliceQ {m : ℕ} (K : Set (Space (m + 2))) (i : Fin (m + 2)) (t : ℝ) : ℝ :=
  vol {y : Space (m + 1) |
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm (t, y) ∈ K} /
    (2 : ℝ) ^ (m + 1)

private lemma sliceQ_nonneg {m : ℕ} (K : Set (Space (m + 2))) (i : Fin (m + 2)) (t : ℝ) :
    0 ≤ sliceQ K i t := div_nonneg ENNReal.toReal_nonneg (by positivity)

private lemma sliceQ_le_one {m : ℕ} {K : Set (Space (m + 2))} (hsub : K ⊆ cube (m + 2))
    (i : Fin (m + 2)) (t : ℝ) : sliceQ K i t ≤ 1 := by
  unfold sliceQ vol
  rw [div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1))]
  have hsubQ : {y : Space (m + 1) |
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm (t, y) ∈ K} ⊆
      cube (m + 1) := by
    intro y hy
    have hQ := hsub hy
    rw [Witnesses.cube_eq_pi, mem_univ_pi] at hQ ⊢
    intro k
    simpa using hQ (i.succAbove k)
  have hle : volume.real {y : Space (m + 1) |
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm (t, y) ∈ K} ≤
      vol (cube (m + 1)) := by
    unfold vol
    exact ENNReal.toReal_mono (Witnesses.cube_symmBody (m + 1)).compact.measure_lt_top.ne
      (measure_mono hsubQ)
  rwa [Witnesses.vol_cube] at hle

private def succAboveEquiv {m : ℕ} (i : Fin (m + 1)) : Fin m ≃ {j : Fin (m + 1) // j ≠ i} :=
  Equiv.ofBijective (fun j => ⟨i.succAbove j, i.succAbove_ne j⟩)
    ⟨fun a b hab => i.succAbove_right_injective (congrArg Subtype.val hab),
     fun ⟨k, hk⟩ => by
       obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
       exact ⟨j, rfl⟩⟩

private lemma sliceQ_eq_one_sub_condMissingProb {m : ℕ} (K : Set (Space (m + 2)))
    (i : Fin (m + 2)) (t : ℝ) :
    sliceQ K i t = 1 - condMissingProb K i t := by
  unfold sliceQ condMissingProb vol
  have hsub_eq : m + 2 - 1 = m + 1 := by omega
  rw [hsub_eq, sub_sub_cancel]
  congr 1
  let e_sub : ({j : Fin (m + 2) // j ≠ i} → ℝ) ≃ᵐ Space (m + 1) :=
    { toFun := fun z j => z (succAboveEquiv i j)
      invFun := fun y k => y ((succAboveEquiv i).symm k)
      left_inv := fun z => by ext k; simp
      right_inv := fun y => by ext j; simp
      measurable_toFun := by dsimp; fun_prop
      measurable_invFun := by dsimp; fun_prop }
  have hmp : MeasurePreserving e_sub volume volume := by
    refine ⟨e_sub.measurable, ?_⟩
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply e_sub.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e_sub ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun k : {j : Fin (m + 2) // j ≠ i} => s ((succAboveEquiv i).symm k)) := by
      ext z; simp only [mem_preimage, mem_univ_pi, e_sub, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      constructor
      · intro h k; simpa using h ((succAboveEquiv i).symm k)
      · intro h j; simpa using h (succAboveEquiv i j)
    rw [hpre, show (volume : Measure ({j : Fin (m + 2) // j ≠ i} → ℝ)) =
        Measure.pi (fun _ => volume) from rfl, Measure.pi_pi]
    exact Fintype.prod_equiv (succAboveEquiv i).symm _ _ fun _ => rfl
  have hpre : e_sub ⁻¹' {y : Space (m + 1) |
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (t, y) ∈ K} = coordSlice K i t := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, coordSlice]
    have heq : (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (t, e_sub z) =
        insertCoord i t z := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [insertCoord]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        simp only [insertCoord, hki, ↓reduceDIte, MeasurableEquiv.piFinSuccAbove_symm_apply]
        change (Fin.insertNth (α := fun _ => ℝ) i t (e_sub z)) (i.succAbove j) =
          z ⟨i.succAbove j, hki⟩
        rw [Fin.insertNth_apply_succAbove]
        rfl
    rw [heq]
  unfold Measure.real
  rw [← hpre, hmp.measure_preimage_equiv]

private lemma sliceQ_even {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (i : Fin (m + 2)) (t : ℝ) : sliceQ K i (-t) = sliceQ K i t := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
  unfold sliceQ vol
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

private lemma sliceQ_logConcave {m : ℕ} {K : Set (Space (m + 2))} (hK : ConvexBody K)
    (hsub : K ⊆ cube (m + 2)) (i : Fin (m + 2)) :
    ∀ t₁ t₂ θ : ℝ, 0 < θ → θ < 1 →
      sliceQ K i t₁ ^ (1 - θ) * sliceQ K i t₂ ^ θ ≤ sliceQ K i ((1 - θ) * t₁ + θ * t₂) := by
  intro t₁ t₂ θ hθ0 hθ1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  set t := (1 - θ) * t₁ + θ * t₂ with ht_def
  let S : ℝ → Set (Space (m + 1)) := fun s => {y | e.symm (s, y) ∈ K}
  have hSm : ∀ s, MeasurableSet (S s) := fun s =>
    hKm.preimage (e.symm.measurable.comp measurable_prodMk_left)
  have hSfin : ∀ s, volume (S s) < ∞ := fun s => by
    have hsubQ : S s ⊆ cube (m + 1) := fun y hy => by
      have hQ := hsub hy
      rw [Witnesses.cube_eq_pi, mem_univ_pi] at hQ ⊢
      intro k; simpa [e] using hQ (i.succAbove k)
    exact (measure_mono hsubQ).trans_lt (Witnesses.cube_symmBody (m + 1)).compact.measure_lt_top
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
  have htoR := ENNReal.toReal_mono (hSfin t).ne hPL
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htoR
  unfold sliceQ vol
  rw [Measure.real, Measure.real, Measure.real]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  rw [Real.div_rpow ENNReal.toReal_nonneg h2pos.le, Real.div_rpow ENNReal.toReal_nonneg h2pos.le,
    div_mul_div_comm, ← Real.rpow_add h2pos, show (1 - θ) + θ = 1 by ring, Real.rpow_one]
  exact div_le_div_of_nonneg_right htoR h2pos.le

private lemma sliceQ_antitone_nonneg {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (hsub : K ⊆ cube (m + 2)) (i : Fin (m + 2)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    sliceQ K i t ≤ sliceQ K i s := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  have ht_pos : 0 < t := lt_of_le_of_lt hs hlt
  set θ : ℝ := (t - s) / (2 * t)
  have hθ0 : 0 < θ := div_pos (by linarith) (by positivity)
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hcomb : (1 - θ) * t + θ * (-t) = s := by
    dsimp only [θ]; field_simp [ht_pos.ne']; ring
  have hlc := sliceQ_logConcave hK.toConvexBody hsub i t (-t) θ hθ0 hθ1
  rw [hcomb, sliceQ_even hK i t] at hlc
  rcases eq_or_lt_of_le (sliceQ_nonneg K i t) with h0 | hpos
  · rw [← h0]; exact sliceQ_nonneg K i s
  · rw [← Real.rpow_add hpos, show (1 - θ) + θ = 1 by ring, Real.rpow_one] at hlc
    exact hlc

private lemma measurable_sliceQ {m : ℕ} {K : Set (Space (m + 2))} (hK : ConvexBody K)
    (i : Fin (m + 2)) : Measurable (sliceQ K i) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hfun : sliceQ K i = fun t =>
      (∫⁻ y : Space (m + 1), K.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (t, y))).toReal /
        (2 : ℝ) ^ (m + 1) := by
    ext t; unfold sliceQ vol
    have hms : MeasurableSet {y : Space (m + 1) | e.symm (t, y) ∈ K} :=
      hKm.preimage (e.symm.measurable.comp measurable_prodMk_left)
    have hind : (fun y : Space (m + 1) => K.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (t, y))) =
        {y : Space (m + 1) | e.symm (t, y) ∈ K}.indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext y; by_cases hy : e.symm (t, y) ∈ K <;> simp [hy]
    rw [hind, lintegral_indicator hms, lintegral_one, Measure.restrict_apply_univ]; rfl
  rw [hfun]
  exact (((measurable_const.indicator hKm).comp e.symm.measurable).lintegral_prod_right'.ennreal_toReal).div_const _

private lemma integral_sliceQ_on_set {m : ℕ} {K : Set (Space (m + 2))} (hK : ConvexBody K)
    (hsub : K ⊆ cube (m + 2)) (i : Fin (m + 2)) (I : Set ℝ) (hIm : MeasurableSet I)
    (hIsub : I ⊆ Icc (-1 : ℝ) 1) :
    (cubeProb (m + 2)).real ({x : Space (m + 2) | x i ∈ I} ∩ K) =
      (∫ t in I, sliceQ K i t) / 2 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hSsub : {x : Space (m + 2) | x i ∈ I} ∩ K ⊆ cube (m + 2) := inter_subset_right.trans hsub
  rw [cubeProb_real_eq hSsub]
  have hvol_eq : volume ({x : Space (m + 2) | x i ∈ I} ∩ K) =
      ∫⁻ t in I, ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * sliceQ K i t) := by
    have hSm : MeasurableSet ({x : Space (m + 2) | x i ∈ I} ∩ K) :=
      (hIm.preimage (continuous_apply i).measurable).inter hKm
    have hv1 : volume ({x : Space (m + 2) | x i ∈ I} ∩ K) =
        ∫⁻ x, ({x : Space (m + 2) | x i ∈ I} ∩ K).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      rw [lintegral_indicator hSm, lintegral_one, Measure.restrict_apply_univ]
    rw [hv1, ← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod,
      lintegral_prod (fun p : ℝ × Space (m + 1) =>
        ({x : Space (m + 2) | x i ∈ I} ∩ K).indicator (fun _ => (1 : ℝ≥0∞)) (e.symm p))
        ((measurable_const.indicator hSm).comp e.symm.measurable).aemeasurable,
      ← lintegral_indicator hIm]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ I
    · rw [indicator_of_mem ht]
      have hms : MeasurableSet {y : Space (m + 1) | e.symm (t, y) ∈ K} :=
        hKm.preimage (e.symm.measurable.comp measurable_prodMk_left)
      have hfun : (fun y : Space (m + 1) =>
          ({x : Space (m + 2) | x i ∈ I} ∩ K).indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (t, y))) =
          {y : Space (m + 1) | e.symm (t, y) ∈ K}.indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext y
        have hti : e.symm (t, y) i = t := by simp [e]
        by_cases hy : e.symm (t, y) ∈ K <;> simp [hti, ht, hy]
      rw [hfun, lintegral_indicator hms, lintegral_one, Measure.restrict_apply_univ]
      have hfin : volume {y : Space (m + 1) | e.symm (t, y) ∈ K} < ∞ := by
        have hsubQ : {y : Space (m + 1) | e.symm (t, y) ∈ K} ⊆ cube (m + 1) := fun y hy => by
          have hQ := hsub hy; rw [Witnesses.cube_eq_pi, mem_univ_pi] at hQ ⊢
          intro k; simpa [e] using hQ (i.succAbove k)
        exact (measure_mono hsubQ).trans_lt (Witnesses.cube_symmBody (m + 1)).compact.measure_lt_top
      unfold sliceQ vol
      rw [Measure.real, mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ (m + 1) ≠ 0),
        ENNReal.ofReal_toReal hfin.ne]
    · rw [indicator_of_notMem ht]
      have hfun : (fun y : Space (m + 1) =>
          ({x : Space (m + 2) | x i ∈ I} ∩ K).indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (t, y))) =
          fun _ => 0 := by
        ext y
        have hti : e.symm (t, y) i = t := by simp [e]
        simp [hti, ht]
      rw [hfun, lintegral_zero]
  have hint_slice : IntegrableOn (sliceQ K i) I volume := by
    haveI : IsFiniteMeasure (volume.restrict I) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hIsub).trans_lt (by simp)⟩
    exact Integrable.of_bound (measurable_sliceQ hK i).aestronglyMeasurable 1
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sliceQ_nonneg K i t)]; exact sliceQ_le_one hsub i t)
  have htoR : vol ({x : Space (m + 2) | x i ∈ I} ∩ K) =
      (2 : ℝ) ^ (m + 1) * ∫ t in I, sliceQ K i t := by
    unfold vol; rw [Measure.real, hvol_eq]
    have h1 : (∫ t in I, (2 : ℝ) ^ (m + 1) * sliceQ K i t) =
        (∫⁻ t in I, ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * sliceQ K i t)).toReal :=
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun t => mul_nonneg (by positivity) (sliceQ_nonneg K i t))
        ((measurable_sliceQ hK i).const_mul ((2 : ℝ) ^ (m + 1))).aestronglyMeasurable.restrict
    rw [← h1, integral_const_mul]
  rw [htoR, pow_succ]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  field_simp [h2pos.ne']; ring

private lemma integral_sliceQ_compl_on_set {m : ℕ} {K : Set (Space (m + 2))} (hK : ConvexBody K)
    (hsub : K ⊆ cube (m + 2)) (i : Fin (m + 2)) (I : Set ℝ) (hIm : MeasurableSet I)
    (hIsub : I ⊆ Icc (-1 : ℝ) 1) :
    (cubeProb (m + 2)).real ({x : Space (m + 2) | x i ∈ I} ∩ Kᶜ) =
      (∫ t in I, (1 - sliceQ K i t)) / 2 := by
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hEm : MeasurableSet {x : Space (m + 2) | x i ∈ I} :=
    hIm.preimage (continuous_apply i).measurable
  have hE_vol : (cubeProb (m + 2)).real {x : Space (m + 2) | x i ∈ I} = volume.real I / 2 := by
    have h := integral_sliceQ_on_set (Witnesses.cube_symmBody (m + 2)).toConvexBody Subset.rfl i I hIm hIsub
    have hQ_slice : ∀ t ∈ I, sliceQ (cube (m + 2)) i t = 1 := by
      intro t ht
      unfold sliceQ vol
      have heq : {y : Space (m + 1) |
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm (t, y) ∈ cube (m + 2)} =
          cube (m + 1) := by
        ext y; simp only [mem_ofPred_eq, Witnesses.cube_eq_pi, mem_univ_pi]
        constructor
        · intro h k; simpa using h (i.succAbove k)
        · intro h r
          by_cases hri : r = i
          · subst hri; simpa using hIsub ht
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri; simpa using h k
      rw [heq, show volume.real (cube (m + 1)) = vol (cube (m + 1)) from rfl, Witnesses.vol_cube,
        div_self (by positivity)]
    have hEq_prob : (cubeProb (m + 2)).real ({x : Space (m + 2) | x i ∈ I} ∩ cube (m + 2)) =
        (cubeProb (m + 2)).real {x : Space (m + 2) | x i ∈ I} := by
      unfold Measure.real cubeProb
      rw [smul_apply, smul_apply,
        Measure.restrict_apply' (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet,
        Measure.restrict_apply' (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet,
        inter_assoc, inter_self]
    rw [hEq_prob] at h
    rw [h, setIntegral_congr_fun hIm hQ_slice, setIntegral_const, smul_eq_mul, mul_one]
  have hsplit : (cubeProb (m + 2)).real {x : Space (m + 2) | x i ∈ I} =
      (cubeProb (m + 2)).real ({x : Space (m + 2) | x i ∈ I} ∩ K) +
      (cubeProb (m + 2)).real ({x : Space (m + 2) | x i ∈ I} ∩ Kᶜ) := by
    have hunion : {x : Space (m + 2) | x i ∈ I} =
        ({x : Space (m + 2) | x i ∈ I} ∩ K) ∪ ({x : Space (m + 2) | x i ∈ I} ∩ Kᶜ) := by
      ext x; by_cases hx : x ∈ K <;> simp [hx]
    have hdisj : Disjoint ({x : Space (m + 2) | x i ∈ I} ∩ K)
        ({x : Space (m + 2) | x i ∈ I} ∩ Kᶜ) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    conv_lhs => rw [hunion]
    exact measureReal_union hdisj (hEm.inter hKm.compl)
  have hint_slice : IntegrableOn (sliceQ K i) I volume := by
    haveI : IsFiniteMeasure (volume.restrict I) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hIsub).trans_lt (by simp)⟩
    exact Integrable.of_bound (measurable_sliceQ hK i).aestronglyMeasurable 1
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sliceQ_nonneg K i t)]; exact sliceQ_le_one hsub i t)
  have hIfin : volume I ≠ ∞ := ((measure_mono hIsub).trans_lt (by simp)).ne
  rw [integral_sub (integrableOn_const hIfin) hint_slice, setIntegral_const, smul_eq_mul,
    mul_one, sub_div]
  have hKint := integral_sliceQ_on_set hK hsub i I hIm hIsub
  linarith

private lemma volFrac_le_sliceQ_zero {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (hsub : K ⊆ cube (m + 2)) (i : Fin (m + 2)) :
    volFrac K ≤ sliceQ K i 0 := by
  have h := integral_sliceQ_on_set hK.toConvexBody hsub i (Icc (-1 : ℝ) 1) measurableSet_Icc Subset.rfl
  have hinter : {x : Space (m + 2) | x i ∈ Icc (-1 : ℝ) 1} ∩ K = K := by
    refine inter_eq_right.mpr fun x hx => (Witnesses.cube_eq_pi (m + 2) ▸ hsub hx) i (mem_univ i)
  rw [hinter, ← volFrac_eq_cubeProb hsub] at h
  have hle : (∫ t in Icc (-1 : ℝ) 1, sliceQ K i t) ≤ ∫ _t in Icc (-1 : ℝ) 1, sliceQ K i 0 := by
    have hint : IntegrableOn (sliceQ K i) (Icc (-1 : ℝ) 1) volume := by
      haveI : IsFiniteMeasure (volume.restrict (Icc (-1 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ]; simp⟩
      exact Integrable.of_bound (measurable_sliceQ hK.toConvexBody i).aestronglyMeasurable 1
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sliceQ_nonneg K i t)]; exact sliceQ_le_one hsub i t)
    refine setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Icc fun t _ => ?_
    rcases le_total 0 t with ht | ht
    · exact sliceQ_antitone_nonneg hK hsub i le_rfl ht
    · rw [← sliceQ_even hK i t]
      exact sliceQ_antitone_nonneg hK hsub i le_rfl (by linarith)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
    max_eq_left (by norm_num : (0 : ℝ) ≤ 1 - -1)] at hle
  linarith

/-! ### Section 3E: Symmetric trim counting, inner box `K'`, and first-strip height functions -/

private lemma prod_le_one_local {ι : Type*} [DecidableEq ι] (t : Finset ι) (s : ι → ℝ)
    (hs0 : ∀ i ∈ t, 0 ≤ s i) (hs1 : ∀ i ∈ t, s i ≤ 1) :
    ∏ i ∈ t, s i ≤ 1 := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := hs0 a (Finset.mem_insert_self a u)
    have ha1 := hs1 a (Finset.mem_insert_self a u)
    have hu0 : 0 ≤ ∏ i ∈ u, s i := Finset.prod_nonneg fun i hi => hs0 i (Finset.mem_insert_of_mem hi)
    have hu1 := ih (fun i hi => hs0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hs1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma one_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (t : Finset ι) (s : ι → ℝ)
    (hs0 : ∀ i ∈ t, 0 ≤ s i) (hs1 : ∀ i ∈ t, s i ≤ 1) :
    1 - ∏ i ∈ t, s i ≤ ∑ i ∈ t, (1 - s i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ s a := hs0 a (Finset.mem_insert_self a u)
    have ha1 : s a ≤ 1 := hs1 a (Finset.mem_insert_self a u)
    have hu0 : 0 ≤ ∏ i ∈ u, s i := Finset.prod_nonneg fun i hi => hs0 i (Finset.mem_insert_of_mem hi)
    have hu1 : ∏ i ∈ u, s i ≤ 1 := prod_le_one_local u s
      (fun i hi => hs0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hs1 i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hs0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hs1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma cubeProb_real_abs_gt {m : ℕ} (i : Fin (m + 2)) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (cubeProb (m + 2)).real {x : Space (m + 2) | β < |x i|} = 1 - β := by
  have hS : {x : Space (m + 2) | β < |x i|} ∩ cube (m + 2) =
      {x : Space (m + 2) | x i ∈ Ioc β 1 ∪ Ico (-1 : ℝ) (-β)} ∩ cube (m + 2) := by
    ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_union, mem_Ioc, mem_Ico]
    constructor
    · rintro ⟨hx, hQ⟩
      have hxi := (Witnesses.cube_eq_pi (m + 2) ▸ hQ) i (mem_univ i)
      refine ⟨?_, hQ⟩
      rcases lt_abs.mp hx with h | h
      · exact Or.inl ⟨h, hxi.2⟩
      · exact Or.inr ⟨hxi.1, by linarith⟩
    · rintro ⟨hx, hQ⟩
      refine ⟨?_, hQ⟩
      rcases hx with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact lt_of_lt_of_le h1 (le_abs_self _)
      · exact lt_of_lt_of_le (by linarith : β < -x i) (neg_le_abs _)
  have hEq : (cubeProb (m + 2)).real {x : Space (m + 2) | β < |x i|} =
      (cubeProb (m + 2)).real ({x : Space (m + 2) | x i ∈ Ioc β 1 ∪ Ico (-1 : ℝ) (-β)} ∩ cube (m + 2)) := by
    unfold Measure.real cubeProb
    rw [smul_apply, smul_apply,
      Measure.restrict_apply' (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet,
      Measure.restrict_apply' (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet,
      inter_assoc, inter_self, hS]
  rw [hEq, integral_sliceQ_on_set (Witnesses.cube_symmBody (m + 2)).toConvexBody Subset.rfl i
    (Ioc β 1 ∪ Ico (-1 : ℝ) (-β)) (measurableSet_Ioc.union measurableSet_Ico)
    (union_subset (fun t ht => ⟨by linarith [ht.1], ht.2⟩) (fun t ht => ⟨ht.1, by linarith [ht.2]⟩))]
  have hQ1 : ∀ t ∈ Ioc β 1 ∪ Ico (-1 : ℝ) (-β), sliceQ (cube (m + 2)) i t = 1 := by
    intro t ht
    unfold sliceQ vol
    have hI : t ∈ Icc (-1 : ℝ) 1 := by
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    have heq : {y : Space (m + 1) |
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm (t, y) ∈ cube (m + 2)} =
        cube (m + 1) := by
      ext y; simp only [mem_ofPred_eq, Witnesses.cube_eq_pi, mem_univ_pi]
      constructor
      · intro h k; simpa using h (i.succAbove k)
      · intro h r
        by_cases hri : r = i
        · subst hri; simpa using hI
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri; simpa using h k
    rw [heq, show volume.real (cube (m + 1)) = vol (cube (m + 1)) from rfl, Witnesses.vol_cube,
      div_self (by positivity)]
  rw [setIntegral_congr_fun (measurableSet_Ioc.union measurableSet_Ico) hQ1,
    setIntegral_const, smul_eq_mul, mul_one]
  have hdisj : Disjoint (Ioc β 1) (Ico (-1 : ℝ) (-β)) :=
    Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.1, h2.2]
  rw [measureReal_union hdisj measurableSet_Ico, Real.volume_real_Ioc, Real.volume_real_Ico,
    max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

private lemma cubeProb_real_abs_gt_inter {m : ℕ} {i j : Fin (m + 2)} (hij : i ≠ j)
    {βi βj : ℝ} (hi0 : 0 ≤ βi) (hi1 : βi ≤ 1) (hj0 : 0 ≤ βj) (hj1 : βj ≤ 1) :
    (cubeProb (m + 2)).real ({x : Space (m + 2) | βi < |x i|} ∩ {x : Space (m + 2) | βj < |x j|}) =
      (1 - βi) * (1 - βj) := by
  have hQm : MeasurableSet (cube (m + 2)) :=
    (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet
  have hEim : MeasurableSet {x : Space (m + 2) | βi < |x i|} :=
    measurableSet_lt measurable_const (continuous_abs.comp (continuous_apply i)).measurable
  have hEjm : MeasurableSet {x : Space (m + 2) | βj < |x j|} :=
    measurableSet_lt measurable_const (continuous_abs.comp (continuous_apply j)).measurable
  have hprob : (cubeProb (m + 2)).real
      ({x : Space (m + 2) | βi < |x i|} ∩ {x : Space (m + 2) | βj < |x j|}) =
      ∫ x : Space (m + 2),
        ∏ r : Fin (m + 2),
          (Icc (-1 : ℝ) 1).indicator (fun t =>
            (if r = i then if βi < |t| then (1 : ℝ) else 0
             else if r = j then if βj < |t| then 1 else 0 else 1) / 2) (x r) := by
    have h1 : (cubeProb (m + 2)).real
        ({x : Space (m + 2) | βi < |x i|} ∩ {x : Space (m + 2) | βj < |x j|}) =
        ∫ x : Space (m + 2),
          ({x : Space (m + 2) | βi < |x i|} ∩ {x : Space (m + 2) | βj < |x j|}).indicator
            (fun _ => (1 : ℝ)) x ∂(cubeProb (m + 2)) := by
      rw [integral_indicator (hEim.inter hEjm), setIntegral_const, smul_eq_mul, mul_one]
    rw [h1, cubeProb, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, smul_eq_mul, ← integral_indicator hQm, ← integral_const_mul]
    congr 1; ext x
    by_cases hxQ : x ∈ cube (m + 2)
    · have hxr : ∀ r, x r ∈ Icc (-1 : ℝ) 1 := fun r =>
        (Witnesses.cube_eq_pi (m + 2) ▸ hxQ) r (mem_univ r)
      simp_rw [indicator_of_mem (hxr _), div_eq_mul_inv]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        inv_pow, mul_comm _ (((2 : ℝ) ^ (m + 2))⁻¹), indicator_of_mem hxQ]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
      have hrest : ∏ r ∈ (Finset.univ.erase i).erase j,
          (if r = i then if βi < |x r| then (1 : ℝ) else 0
           else if r = j then if βj < |x r| then 1 else 0 else 1) = 1 := by
        refine Finset.prod_eq_one fun r hr => ?_
        simp only [Finset.mem_erase] at hr; simp [hr.2.1, hr.1]
      rw [hrest, mul_one]
      by_cases hxi : βi < |x i| <;> by_cases hxj : βj < |x j| <;> simp [hxi, hxj, Ne.symm hij]
    · rw [indicator_of_notMem hxQ, mul_zero]
      have hx' : ¬ ∀ r, x r ∈ Icc (-1 : ℝ) 1 := by
        rwa [Witnesses.cube_eq_pi, mem_univ_pi] at hxQ
      obtain ⟨r, hr⟩ := not_forall.mp hx'
      exact (Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])).symm
  rw [hprob, show (volume : Measure (Space (m + 2))) = Measure.pi (fun _ => volume) from rfl,
    MeasureTheory.integral_fintype_prod_eq_prod]
  have h1d : ∀ (β : ℝ), 0 ≤ β → β ≤ 1 →
      (∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun s => (if β < |s| then (1 : ℝ) else 0) / 2) t) =
        1 - β := by
    intro β h0 h1
    have hfun : (fun t : ℝ => (Icc (-1 : ℝ) 1).indicator (fun s => (if β < |s| then (1 : ℝ) else 0) / 2) t) =
        (Ioc β 1 ∪ Ico (-1 : ℝ) (-β)).indicator (fun _ => (1 / 2 : ℝ)) := by
      ext t
      by_cases ht : t ∈ Icc (-1 : ℝ) 1
      · by_cases hgt : β < |t|
        · have hmem : t ∈ Ioc β 1 ∪ Ico (-1 : ℝ) (-β) := by
            rcases lt_abs.mp hgt with h | h
            · exact Or.inl ⟨h, ht.2⟩
            · exact Or.inr ⟨ht.1, by linarith⟩
          simp [ht, hgt, hmem]
        · have hnot : t ∉ Ioc β 1 ∪ Ico (-1 : ℝ) (-β) := by
            rintro (⟨ha, _⟩ | ⟨_, hb⟩)
            · exact hgt (lt_of_lt_of_le ha (le_abs_self _))
            · exact hgt (lt_of_lt_of_le (by linarith) (neg_le_abs _))
          simp [ht, hgt, hnot]
      · have hnot : t ∉ Ioc β 1 ∪ Ico (-1 : ℝ) (-β) := fun h => ht (by
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> constructor <;> linarith)
        simp [ht, hnot]
    rw [hfun, integral_indicator (measurableSet_Ioc.union measurableSet_Ico),
      setIntegral_const, smul_eq_mul]
    have hdisj : Disjoint (Ioc β 1) (Ico (-1 : ℝ) (-β)) :=
      Set.disjoint_left.mpr fun t ha hb => by linarith [ha.1, hb.2]
    rw [measureReal_union hdisj measurableSet_Ico, Real.volume_real_Ioc, Real.volume_real_Ico,
      max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  have h1d_const : (∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ) / 2) t) = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 - -1)]
    norm_num
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  have hrest : ∏ r ∈ (Finset.univ.erase i).erase j,
      ∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun s =>
        (if r = i then if βi < |s| then (1 : ℝ) else 0
         else if r = j then if βj < |s| then 1 else 0 else 1) / 2) t = 1 := by
    refine Finset.prod_eq_one fun r hr => ?_
    simp only [Finset.mem_erase] at hr
    simp only [hr.2.1, hr.1, ↓reduceIte]
    exact h1d_const
  rw [hrest, mul_one]
  simp only [↓reduceIte, Ne.symm hij]
  rw [h1d βi hi0 hi1, h1d βj hj0 hj1]

/-- Symmetric strip widths and counting bound for `SymmBody K ⊆ Q_{m+2}` with `0 < a ≤ (1/2)^24`. -/
private lemma symm_trim_counting {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (hsub : K ⊆ cube (m + 2)) (ha_pos : 0 < missingFrac K)
    (ha_le : missingFrac K ≤ (1 / 2 : ℝ) ^ 24) :
    let a := missingFrac K
    let τ := a ^ ((1 : ℝ) / 6)
    ∃ (β₀ ℓ s : Fin (m + 2) → ℝ),
      (∀ i, 0 ≤ β₀ i ∧ β₀ i ≤ 1) ∧
      (∀ i, ℓ i = (1 - β₀ i) / τ) ∧
      (∀ i, s i = 1 - ℓ i) ∧
      (∀ i, ∀ t ∈ Ioo (β₀ i) 1, sliceQ K i t < 1 - τ) ∧
      (∀ i, ∀ t ∈ Ico (0 : ℝ) (β₀ i), 1 - τ ≤ sliceQ K i t) ∧
      (∑ i : Fin (m + 2), ℓ i) ≤ 2 * Real.sqrt a ∧
      (∑ i : Fin (m + 2), ℓ i) ≤ 1 / 8 ∧
      (∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ 1 / 8 ∧ 7 / 8 ≤ s i ∧ s i ≤ 1) ∧
      (∀ i, ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - τ ≤ sliceQ K i (s i * t)) := by
  intro a τ
  have ha_def : a = missingFrac K := rfl
  have hτ_def : τ = a ^ ((1 : ℝ) / 6) := rfl
  have ha_pos' : 0 < a := ha_pos
  have ha_le' : a ≤ (1 / 2 : ℝ) ^ 24 := ha_le
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos ha_pos' _
  have hτ_le : τ ≤ 1 / 16 := by
    calc τ = a ^ ((1 : ℝ) / 6) := rfl
      _ ≤ ((1 / 2 : ℝ) ^ 24) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow ha_pos'.le ha_le' (by norm_num)
      _ = (1 / 2 : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          norm_num
      _ = 1 / 16 := by norm_num
  have ha_lt_τ : a < τ := by
    have h1 : a ≤ a ^ ((1 : ℝ) / 6) * ((1 / 2 : ℝ) ^ 24) ^ ((5 : ℝ) / 6) := by
      have hpow : a = a ^ ((1 : ℝ) / 6) * a ^ ((5 : ℝ) / 6) := by
        rw [← Real.rpow_add ha_pos']; norm_num
      conv_lhs => rw [hpow]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ha_pos'.le ha_le' (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 6))
        (Real.rpow_nonneg ha_pos'.le ((1 : ℝ) / 6))
    have h2 : ((1 / 2 : ℝ) ^ 24) ^ ((5 : ℝ) / 6) = (1 / 2 : ℝ) ^ 20 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
    rw [h2] at h1
    nlinarith [hτ_pos]
  have hτ3_eq : τ ^ 3 = Real.sqrt a := by
    rw [hτ_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast (a ^ ((1 : ℝ) / 6)) 3,
      ← Real.rpow_mul ha_pos'.le]
    norm_num
  have hτ2_ge : 2 * a ≤ τ ^ 2 := by
    have hsq : τ ^ 2 = a ^ ((1 : ℝ) / 3) := by
      rw [hτ_def, ← Real.rpow_natCast (a ^ ((1 : ℝ) / 6)) 2, ← Real.rpow_mul ha_pos'.le]
      norm_num
    have ha_eq : a = a ^ ((1 : ℝ) / 3) * a ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add ha_pos']; norm_num
    have hle23 : a ^ ((2 : ℝ) / 3) ≤ 1 / 2 := by
      calc a ^ ((2 : ℝ) / 3) ≤ ((1 / 2 : ℝ) ^ 24) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow ha_pos'.le ha_le' (by norm_num)
        _ = (1 / 2 : ℝ) ^ 16 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
        _ ≤ 1 / 2 := by norm_num
    rw [hsq]; nlinarith [Real.rpow_pos_of_pos ha_pos' ((1 : ℝ) / 3)]
  let G : Fin (m + 2) → Set ℝ := fun i => {t ∈ Icc (0 : ℝ) 1 | 1 - τ ≤ sliceQ K i t}
  have hG_ne : ∀ i, (G i).Nonempty := fun i => by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have hvf : 1 - a = volFrac K := by rw [ha_def, missingFrac]; ring
    linarith [volFrac_le_sliceQ_zero hK hsub i]
  have hG_bdd : ∀ i, BddAbove (G i) := fun i => ⟨1, fun _ ht => ht.1.2⟩
  let β₀ : Fin (m + 2) → ℝ := fun i => sSup (G i)
  let δ : Fin (m + 2) → ℝ := fun i => 1 - β₀ i
  let ℓ : Fin (m + 2) → ℝ := fun i => δ i / τ
  let s : Fin (m + 2) → ℝ := fun i => 1 - ℓ i
  have hβ_bounds : ∀ i, 0 ≤ β₀ i ∧ β₀ i ≤ 1 := fun i =>
    ⟨le_csSup (hG_bdd i) (hG_ne i).choose_spec |> le_trans (hG_ne i).choose_spec.1.1,
     csSup_le (hG_ne i) fun _ ht => ht.1.2⟩
  have hδ_bounds : ∀ i, 0 ≤ δ i ∧ δ i ≤ 1 := fun i => by
    have := hβ_bounds i; constructor <;> linarith
  have hgt_lt : ∀ i, ∀ t ∈ Ioo (β₀ i) 1, sliceQ K i t < 1 - τ := by
    intro i t ht
    by_contra hge; push Not at hge
    have htG : t ∈ G i := ⟨⟨(hβ_bounds i).1.trans ht.1.le, ht.2.le⟩, hge⟩
    exact not_lt_of_ge (le_csSup (hG_bdd i) htG) ht.1
  have hlt_ge : ∀ i, ∀ t ∈ Ico (0 : ℝ) (β₀ i), 1 - τ ≤ sliceQ K i t := by
    intro i t ht
    obtain ⟨u, huG, htu⟩ := exists_lt_of_lt_csSup (hG_ne i) ht.2
    exact huG.2.trans (sliceQ_antitone_nonneg hK hsub i ht.1 htu.le)
  -- Counting bound via Cauchy–Schwarz on N(x) = ∑ i, 1_{|x i| > β₀ i}
  set l : ℝ := ∑ i : Fin (m + 2), δ i
  have hl_nn : 0 ≤ l := Finset.sum_nonneg fun i _ => (hδ_bounds i).1
  let E0 : Fin (m + 2) → Set (Space (m + 2)) := fun i => {x : Space (m + 2) | β₀ i < |x i|}
  have hE0m : ∀ i, MeasurableSet (E0 i) := fun i =>
    measurableSet_lt measurable_const (continuous_abs.comp (continuous_apply i)).measurable
  let N : Space (m + 2) → ℝ := fun x => ∑ i : Fin (m + 2), (E0 i).indicator (fun _ => (1 : ℝ)) x
  have hN_int : Integrable N (cubeProb (m + 2)) :=
    integrable_finset_sum_local Finset.univ _ fun i _ => (integrable_const 1).indicator (hE0m i)
  have hN_sq_int : Integrable (fun x => (N x) ^ 2) (cubeProb (m + 2)) := by
    have hfun : (fun x => (N x) ^ 2) = fun x =>
        ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), (E0 i ∩ E0 j).indicator (fun _ => (1 : ℝ)) x := by
      ext x; simp only [N, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : x ∈ E0 i <;> by_cases hj : x ∈ E0 j <;> simp [hi, hj]
    rw [hfun]
    exact integrable_finset_sum_local Finset.univ _ fun i _ =>
      integrable_finset_sum_local Finset.univ _ fun j _ =>
        (integrable_const 1).indicator ((hE0m i).inter (hE0m j))
  have hEN2 : (∫ x, (N x) ^ 2 ∂(cubeProb (m + 2))) ≤ l + l ^ 2 := by
    have hfun : (fun x => (N x) ^ 2) = fun x =>
        ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), (E0 i ∩ E0 j).indicator (fun _ => (1 : ℝ)) x := by
      ext x; simp only [N, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : x ∈ E0 i <;> by_cases hj : x ∈ E0 j <;> simp [hi, hj]
    rw [hfun, integral_finset_sum_local Finset.univ _ fun i _ =>
      integrable_finset_sum_local Finset.univ _ fun j _ =>
        (integrable_const 1).indicator ((hE0m i).inter (hE0m j))]
    have hstep : ∀ i : Fin (m + 2),
        (∫ x, ∑ j : Fin (m + 2), (E0 i ∩ E0 j).indicator (fun _ => (1 : ℝ)) x ∂(cubeProb (m + 2))) ≤
          δ i + δ i * l := by
      intro i
      rw [integral_finset_sum_local Finset.univ _ fun j _ =>
        (integrable_const 1).indicator ((hE0m i).inter (hE0m j))]
      have hterm : ∀ j : Fin (m + 2),
          (∫ x, (E0 i ∩ E0 j).indicator (fun _ => (1 : ℝ)) x ∂(cubeProb (m + 2))) ≤
            (if j = i then δ i else 0) + δ i * δ j := by
        intro j
        rw [integral_indicator ((hE0m i).inter (hE0m j)), setIntegral_const, smul_eq_mul, mul_one]
        by_cases hji : j = i
        · subst hji
          rw [inter_self, cubeProb_real_abs_gt j (hβ_bounds j).1 (hβ_bounds j).2]
          simp only [↓reduceIte]; nlinarith [(hδ_bounds j).1]
        · rw [cubeProb_real_abs_gt_inter (Ne.symm hji) (hβ_bounds i).1 (hβ_bounds i).2
            (hβ_bounds j).1 (hβ_bounds j).2]
          simp only [hji, ↓reduceIte, zero_add]; exact le_rfl
      calc ∑ j : Fin (m + 2), ∫ x, (E0 i ∩ E0 j).indicator (fun _ => (1 : ℝ)) x ∂(cubeProb (m + 2))
          ≤ ∑ j : Fin (m + 2), ((if j = i then δ i else 0) + δ i * δ j) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = δ i + δ i * l := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            simp [Finset.sum_ite_eq', l]
    calc ∑ i : Fin (m + 2),
          ∫ x, ∑ j : Fin (m + 2), (E0 i ∩ E0 j).indicator (fun _ => (1 : ℝ)) x ∂(cubeProb (m + 2))
        ≤ ∑ i : Fin (m + 2), (δ i + δ i * l) := Finset.sum_le_sum fun i _ => hstep i
      _ = l + l ^ 2 := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, sq]
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hMN_ge : τ * l ≤ ∫ x, Kᶜ.indicator (fun _ => (1 : ℝ)) x * N x ∂(cubeProb (m + 2)) := by
    have hfun : (fun x => Kᶜ.indicator (fun _ => (1 : ℝ)) x * N x) =
        fun x => ∑ i : Fin (m + 2), (E0 i ∩ Kᶜ).indicator (fun _ => (1 : ℝ)) x := by
      ext x; simp only [N, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : x ∈ E0 i <;> by_cases hK' : x ∈ Kᶜ <;> simp [hi, hK']
    rw [hfun, integral_finset_sum_local Finset.univ _ fun i _ =>
      (integrable_const 1).indicator ((hE0m i).inter hKm.compl), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_indicator ((hE0m i).inter hKm.compl), setIntegral_const, smul_eq_mul, mul_one]
    have hsub_eq : (cubeProb (m + 2)).real (E0 i ∩ Kᶜ) =
        (cubeProb (m + 2)).real ({x : Space (m + 2) | x i ∈ Ioo (β₀ i) 1 ∪ Ioo (-1 : ℝ) (-β₀ i)} ∩ Kᶜ) := by
      have hset : E0 i ∩ Kᶜ ∩ cube (m + 2) =ᵐ[volume]
          {x : Space (m + 2) | x i ∈ Ioo (β₀ i) 1 ∪ Ioo (-1 : ℝ) (-β₀ i)} ∩ Kᶜ ∩ cube (m + 2) := by
        have hnull1 : volume {x : Space (m + 2) | x i = 1} = 0 := by
          have : {x : Space (m + 2) | x i = 1} =
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i) ⁻¹'
                (({(1 : ℝ)} : Set ℝ) ×ˢ Set.univ) := by
            ext x; simp
          rw [this, (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).measure_preimage_equiv,
            Measure.volume_eq_prod, Measure.prod_prod]
          simp
        have hnull2 : volume {x : Space (m + 2) | x i = -1} = 0 := by
          have : {x : Space (m + 2) | x i = -1} =
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i) ⁻¹'
                (({(-1 : ℝ)} : Set ℝ) ×ˢ Set.univ) := by
            ext x; simp
          rw [this, (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).measure_preimage_equiv,
            Measure.volume_eq_prod, Measure.prod_prod]
          simp
        filter_upwards [compl_mem_ae_iff.mpr hnull1, compl_mem_ae_iff.mpr hnull2] with x hx1 hx2
        simp only [E0, mem_inter_iff, mem_ofPred_eq, mem_union, mem_Ioo]
        constructor
        · rintro ⟨⟨hgt, hKc⟩, hQ⟩
          have hxi := (Witnesses.cube_eq_pi (m + 2) ▸ hQ) i (mem_univ i)
          refine ⟨⟨?_, hKc⟩, hQ⟩
          rcases lt_abs.mp hgt with h | h
          · exact Or.inl ⟨h, lt_of_le_of_ne hxi.2 hx1⟩
          · exact Or.inr ⟨lt_of_le_of_ne hxi.1 (Ne.symm hx2), by linarith⟩
        · rintro ⟨⟨hmem, hKc⟩, hQ⟩
          refine ⟨⟨?_, hKc⟩, hQ⟩
          rcases hmem with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact lt_of_lt_of_le ha (le_abs_self _)
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
      unfold Measure.real cubeProb
      rw [smul_apply, smul_apply,
        Measure.restrict_apply' (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet,
        Measure.restrict_apply' (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet,
        measure_congr hset]
    have hIsub_i : Ioo (β₀ i) 1 ∪ Ioo (-1 : ℝ) (-β₀ i) ⊆ Icc (-1 : ℝ) 1 :=
      union_subset (fun t ht => ⟨by linarith [(hβ_bounds i).1, ht.1], ht.2.le⟩)
        (fun t ht => ⟨ht.1.le, by linarith [(hβ_bounds i).1, ht.2]⟩)
    rw [hsub_eq, integral_sliceQ_compl_on_set hK.toConvexBody hsub i
      (Ioo (β₀ i) 1 ∪ Ioo (-1 : ℝ) (-β₀ i)) (measurableSet_Ioo.union measurableSet_Ioo) hIsub_i]
    have hI_fin : volume (Ioo (β₀ i) 1 ∪ Ioo (-1 : ℝ) (-β₀ i)) ≠ ∞ :=
      ((measure_mono hIsub_i).trans_lt (by simp)).ne
    have hint_f : IntegrableOn (fun t => 1 - sliceQ K i t) (Ioo (β₀ i) 1 ∪ Ioo (-1 : ℝ) (-β₀ i)) volume := by
      haveI : IsFiniteMeasure (volume.restrict (Ioo (β₀ i) 1 ∪ Ioo (-1 : ℝ) (-β₀ i))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hI_fin⟩
      exact Integrable.of_bound (measurable_const.sub (measurable_sliceQ hK.toConvexBody i)).aestronglyMeasurable 1
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [sliceQ_le_one hsub i t])]
          linarith [sliceQ_nonneg K i t])
    have hge_int : (∫ _t in Ioo (β₀ i) 1 ∪ Ioo (-1 : ℝ) (-β₀ i), τ) ≤
        ∫ t in Ioo (β₀ i) 1 ∪ Ioo (-1 : ℝ) (-β₀ i), (1 - sliceQ K i t) := by
      refine setIntegral_mono_on (integrableOn_const hI_fin) hint_f
        (measurableSet_Ioo.union measurableSet_Ioo) fun t ht => ?_
      rcases ht with ht1 | ht2
      · linarith [hgt_lt i t ht1]
      · have hneg : -t ∈ Ioo (β₀ i) 1 := ⟨by linarith [ht2.2], by linarith [ht2.1]⟩
        have hlt := hgt_lt i (-t) hneg
        rw [sliceQ_even hK i t] at hlt
        linarith
    rw [setIntegral_const, smul_eq_mul] at hge_int
    have hdisj : Disjoint (Ioo (β₀ i) 1) (Ioo (-1 : ℝ) (-β₀ i)) :=
      Set.disjoint_left.mpr fun t ha hb => by linarith [(hβ_bounds i).1, ha.1, hb.2]
    rw [measureReal_union hdisj measurableSet_Ioo, Real.volume_real_Ioo, Real.volume_real_Ioo,
      max_eq_left (by linarith [(hβ_bounds i).2]), max_eq_left (by linarith [(hβ_bounds i).2])] at hge_int
    linarith
  have hcs := cauchy_schwarz_integral
    (f := Kᶜ.indicator (fun _ => (1 : ℝ))) (g := N)
    (by
      have heq : (fun x => (Kᶜ.indicator (fun _ => (1 : ℝ)) x) ^ 2) =
          Kᶜ.indicator (fun _ => (1 : ℝ)) := by ext x; by_cases hx : x ∈ Kᶜ <;> simp [hx]
      rw [heq]; exact (integrable_const 1).indicator hKm.compl)
    hN_sq_int
    (by
      have hfun : (fun x => Kᶜ.indicator (fun _ => (1 : ℝ)) x * N x) =
          fun x => ∑ i : Fin (m + 2), (E0 i ∩ Kᶜ).indicator (fun _ => (1 : ℝ)) x := by
        ext x; simp only [N, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : x ∈ E0 i <;> by_cases hK' : x ∈ Kᶜ <;> simp [hi, hK']
      rw [hfun]
      exact integrable_finset_sum_local Finset.univ _ fun i _ =>
        (integrable_const 1).indicator ((hE0m i).inter hKm.compl))
  have h1sq : (∫ x, (Kᶜ.indicator (fun _ => (1 : ℝ)) x) ^ 2 ∂(cubeProb (m + 2))) = a := by
    have heq : (fun x => (Kᶜ.indicator (fun _ => (1 : ℝ)) x) ^ 2) =
        Kᶜ.indicator (fun _ => (1 : ℝ)) := by ext x; by_cases hx : x ∈ Kᶜ <;> simp [hx]
    rw [heq, integral_indicator hKm.compl, setIntegral_const, smul_eq_mul, mul_one,
      ← missingFrac_eq_cubeProb hKm hsub]
  rw [h1sq] at hcs
  have hquad : (τ * l) ^ 2 ≤ a * (l + l ^ 2) := by
    calc (τ * l) ^ 2 ≤ (∫ x, Kᶜ.indicator (fun _ => (1 : ℝ)) x * N x ∂(cubeProb (m + 2))) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hτ_pos.le hl_nn) hMN_ge 2
      _ ≤ a * (∫ x, (N x) ^ 2 ∂(cubeProb (m + 2))) := hcs
      _ ≤ a * (l + l ^ 2) := mul_le_mul_of_nonneg_left hEN2 ha_pos.le
  have hl_le : l ≤ 2 * a / τ ^ 2 := by
    rw [le_div_iff₀ (pow_pos hτ_pos 2)]
    rcases eq_or_lt_of_le hl_nn with hl0 | hl_pos
    · rw [← hl0, zero_mul]; linarith
    · have h1 : (τ ^ 2 - a) * l ^ 2 ≤ a * l := by nlinarith
      have h2 : (τ ^ 2 / 2) * l ^ 2 ≤ a * l := by nlinarith [sq_nonneg l]
      have h3 : (τ ^ 2 / 2) * l ≤ a := by nlinarith
      linarith
  have hL_sum : ∑ i : Fin (m + 2), ℓ i = l / τ := by
    simp only [ℓ, ← Finset.sum_div]; rfl
  have hL_le_sqrt : ∑ i : Fin (m + 2), ℓ i ≤ 2 * Real.sqrt a := by
    rw [hL_sum, div_le_iff₀ hτ_pos]
    calc l ≤ 2 * a / τ ^ 2 := hl_le
      _ = 2 * (a / τ ^ 3) * τ := by field_simp [hτ_pos.ne']
      _ = 2 * Real.sqrt a * τ := by
          rw [hτ3_eq]
          have hsq : a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha_pos.le).symm
          have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
          field_simp [hsqrt_pos.ne']; linarith
  have hL_le_eighth : ∑ i : Fin (m + 2), ℓ i ≤ 1 / 8 := by
    have hsqrt_le : Real.sqrt a ≤ 1 / 16 := by
      calc Real.sqrt a ≤ Real.sqrt ((1 / 2 : ℝ) ^ 24) := Real.sqrt_le_sqrt ha_le
        _ = (1 / 2 : ℝ) ^ 12 := by
            rw [show (1 / 2 : ℝ) ^ 24 = ((1 / 2 : ℝ) ^ 12) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
        _ ≤ 1 / 16 := by norm_num
    linarith
  have hℓ_bounds : ∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ 1 / 8 ∧ 7 / 8 ≤ s i ∧ s i ≤ 1 := by
    intro i
    have hℓ0 : 0 ≤ ℓ i := div_nonneg (hδ_bounds i).1 hτ_pos.le
    have hℓ_le : ℓ i ≤ 1 / 8 :=
      (Finset.single_le_sum (fun j _ => div_nonneg (hδ_bounds j).1 hτ_pos.le) (Finset.mem_univ i)).trans
        hL_le_eighth
    exact ⟨hℓ0, hℓ_le, by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
  have hinner_slice : ∀ i, ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - τ ≤ sliceQ K i (s i * t) := by
    intro i t ht
    have habs : |t| < 1 := abs_lt.mpr ht
    have hs_pos : 0 < s i := by linarith [(hℓ_bounds i).2.2.1]
    have hst_lt : |s i * t| < β₀ i := by
      rw [abs_mul, abs_of_pos hs_pos]
      have hs_le_β : s i ≤ β₀ i := by
        dsimp only [s, ℓ, δ]
        have h1 : 1 - β₀ i ≤ (1 - β₀ i) / τ := by
          rw [le_div_iff₀ hτ_pos]; nlinarith [(hδ_bounds i).1]
        linarith
      rcases eq_or_lt_of_le (hβ_bounds i).1 with hβ0 | hβ_pos
      · exfalso
        have hδ1 : δ i = 1 := by dsimp only [δ]; linarith
        have hℓ1 : ℓ i = 1 / τ := by dsimp only [ℓ]; rw [hδ1]
        have h16 : (16 : ℝ) ≤ 1 / τ := by
          rw [le_div_iff₀ hτ_pos]; linarith
        linarith [(hℓ_bounds i).2.1]
      · calc s i * |t| < s i * 1 := mul_lt_mul_of_pos_left habs hs_pos
          _ = s i := mul_one _
          _ ≤ β₀ i := hs_le_β
    have hge := hlt_ge i |s i * t| ⟨abs_nonneg _, hst_lt⟩
    rcases le_total 0 (s i * t) with h | h
    · rwa [abs_of_nonneg h] at hge
    · rw [abs_of_nonpos h, sliceQ_even hK i] at hge; exact hge
  exact ⟨β₀, ℓ, s, hβ_bounds, fun _ => rfl, fun _ => rfl, hgt_lt, hlt_ge,
    hL_le_sqrt, hL_le_eighth, hℓ_bounds, hinner_slice⟩

/-- Transverse rescaling weights for index `i`: `s_j` for `j < i` and `1` for `j > i`. -/
private def stripScaleVec {m : ℕ} (s : Fin (m + 2) → ℝ) (i : Fin (m + 2)) : Space (m + 1) :=
  fun k => if i.succAbove k < i then s (i.succAbove k) else 1

private def stripWeight {m : ℕ} (s : Fin (m + 2) → ℝ) (i : Fin (m + 2)) : ℝ :=
  ∏ k : Fin (m + 1), stripScaleVec s i k

private lemma stripScaleVec_pos {m : ℕ} {s : Fin (m + 2) → ℝ} (hs : ∀ j, 0 < s j)
    (i : Fin (m + 2)) (k : Fin (m + 1)) : 0 < stripScaleVec s i k := by
  unfold stripScaleVec; split_ifs; exact hs _; exact zero_lt_one

private lemma stripWeight_bounds {m : ℕ} {s : Fin (m + 2) → ℝ}
    (hs0 : ∀ j, 0 ≤ s j) (hs1 : ∀ j, s j ≤ 1) (i : Fin (m + 2)) :
    1 - ∑ j : Fin (m + 2), (1 - s j) ≤ stripWeight s i ∧ stripWeight s i ≤ 1 := by
  constructor
  · have h1 := one_sub_prod_le_sum Finset.univ (stripScaleVec s i)
      (fun k _ => by unfold stripScaleVec; split_ifs; exact hs0 _; exact zero_le_one)
      (fun k _ => by unfold stripScaleVec; split_ifs; exact hs1 _; exact le_rfl)
    have h2 : ∑ k : Fin (m + 1), (1 - stripScaleVec s i k) ≤ ∑ j : Fin (m + 2), (1 - s j) := by
      rw [Fin.sum_univ_succAbove _ i]
      have hterm : ∀ k : Fin (m + 1), 1 - stripScaleVec s i k ≤ 1 - s (i.succAbove k) := fun k => by
        unfold stripScaleVec; split_ifs
        · exact le_rfl
        · linarith [hs1 (i.succAbove k)]
      have hsum_le : ∑ k : Fin (m + 1), (1 - stripScaleVec s i k) ≤
          ∑ k : Fin (m + 1), (1 - s (i.succAbove k)) :=
        Finset.sum_le_sum fun k _ => hterm k
      linarith [hs1 i]
    unfold stripWeight; linarith
  · exact prod_le_one_local Finset.univ (stripScaleVec s i)
      (fun k _ => by unfold stripScaleVec; split_ifs; exact hs0 _; exact zero_le_one)
      (fun k _ => by unfold stripScaleVec; split_ifs; exact hs1 _; exact le_rfl)

/-- Retained height `F_i(y)` on the positive face strip `x_i ∈ [s_i, 1]`. -/
private def stripF {m : ℕ} (K : Set (Space (m + 2))) (s : Fin (m + 2) → ℝ)
    (hs : ∀ j, 0 < s j) (i : Fin (m + 2)) (y : Space (m + 1)) : ℝ :=
  if 1 - s i = 0 then 1
  else volume.real {t ∈ Icc (s i) 1 |
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm
      (t, diagFrame (stripScaleVec s i) (stripScaleVec_pos hs i) y) ∈ K} / (1 - s i)

private def stripA {m : ℕ} (K : Set (Space (m + 2))) (s : Fin (m + 2) → ℝ)
    (hs : ∀ j, 0 < s j) (i : Fin (m + 2)) : Set (Space (m + 1)) :=
  {y ∈ cube (m + 1) | ∃ t ∈ Icc (s i) 1,
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm
      (t, diagFrame (stripScaleVec s i) (stripScaleVec_pos hs i) y) ∈ K}

private lemma stripF_props {m : ℕ} {K : Set (Space (m + 2))} (hK : ConvexBody K)
    {s : Fin (m + 2) → ℝ} (hs : ∀ j, 0 < s j) (i : Fin (m + 2)) (hsi : s i < 1) :
    Convex ℝ (stripA K s hs i) ∧
    stripA K s hs i ⊆ cube (m + 1) ∧
    Measurable (stripF K s hs i) ∧
    (∀ y ∈ cube (m + 1), 0 ≤ stripF K s hs i y ∧ stripF K s hs i y ≤ 1) ∧
    ConcaveOn ℝ (stripA K s hs i) (stripF K s hs i) ∧
    (∀ y ∈ cube (m + 1), y ∉ stripA K s hs i → stripF K s hs i y = 0) ∧
    (∀ y ∈ cube (m + 1), ∀ z ∈ cube (m + 1), ∀ θ : ℝ, 0 < θ → θ < 1 →
      stripF K s hs i y ^ (1 - θ) * stripF K s hs i z ^ θ ≤
        stripF K s hs i ((1 - θ) • y + θ • z)) := by
  let φ : Frame (m + 1) := diagFrame (stripScaleVec s i) (stripScaleVec_pos hs i)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
  have hℓ_pos : 0 < 1 - s i := sub_pos.mpr hsi
  have hF_eq : ∀ y, stripF K s hs i y =
      volume.real {t ∈ Icc (s i) 1 | e.symm (t, φ y) ∈ K} / (1 - s i) := fun y => by
    unfold stripF; rw [if_neg hℓ_pos.ne']
  have hA_sub : stripA K s hs i ⊆ cube (m + 1) := fun _ hy => hy.1
  have hA_conv : Convex ℝ (stripA K s hs i) := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    refine ⟨(Witnesses.cube_symmBody (m + 1)).convex hy₁.1 hy₂.1 ha hb hab, ?_⟩
    obtain ⟨t₁, ht₁, hK₁⟩ := hy₁.2
    obtain ⟨t₂, ht₂, hK₂⟩ := hy₂.2
    refine ⟨a * t₁ + b * t₂, ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩, ?_⟩
    have hlin : e.symm (a * t₁ + b * t₂, φ (a • y₁ + b • y₂)) =
        a • e.symm (t₁, φ y₁) + b • e.symm (t₂, φ y₂) := by
      ext r; by_cases hri : r = i
      · subst hri; simp [e]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri; simp [e]
    rw [hlin]; exact hK.convex hK₁ hK₂ ha hb hab
  have hF_meas : Measurable (stripF K s hs i) := by
    have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
    have hS : MeasurableSet {p : Space (m + 1) × ℝ | p.2 ∈ Icc (s i) 1 ∧ e.symm (p.2, φ p.1) ∈ K} :=
      (measurableSet_Icc.preimage measurable_snd).inter
        (hKm.preimage (e.symm.measurable.comp
          (measurable_snd.prodMk (φ.toLinearMap.continuous_of_finiteDimensional.measurable.comp measurable_fst))))
    have hrew : stripF K s hs i = fun y =>
        (∫⁻ t : ℝ, {p : Space (m + 1) × ℝ | p.2 ∈ Icc (s i) 1 ∧ e.symm (p.2, φ p.1) ∈ K}.indicator
          (fun _ => (1 : ℝ≥0∞)) (y, t)).toReal / (1 - s i) := by
      ext y; rw [hF_eq y]
      have hms : MeasurableSet {t ∈ Icc (s i) 1 | e.symm (t, φ y) ∈ K} := by
        change MeasurableSet (Icc (s i) 1 ∩ {t : ℝ | e.symm (t, φ y) ∈ K})
        exact measurableSet_Icc.inter (hKm.preimage (e.symm.measurable.comp measurable_prodMk_right))
      have hind : (fun t : ℝ => {p : Space (m + 1) × ℝ | p.2 ∈ Icc (s i) 1 ∧ e.symm (p.2, φ p.1) ∈ K}.indicator
          (fun _ => (1 : ℝ≥0∞)) (y, t)) =
          {t ∈ Icc (s i) 1 | e.symm (t, φ y) ∈ K}.indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext t
        by_cases ht : t ∈ Icc (s i) 1 ∧ e.symm (t, φ y) ∈ K
        · rw [indicator_of_mem (show (y, t) ∈ _ from ht), indicator_of_mem ht]
        · rw [indicator_of_notMem (show (y, t) ∉ _ from ht), indicator_of_notMem ht]
      rw [hind, lintegral_indicator hms, lintegral_one, Measure.restrict_apply_univ]; rfl
    rw [hrew]
    exact ((measurable_const.indicator hS).lintegral_prod_right'.ennreal_toReal).div_const _
  have hF_bd : ∀ y ∈ cube (m + 1), 0 ≤ stripF K s hs i y ∧ stripF K s hs i y ≤ 1 := by
    intro y _
    rw [hF_eq y]
    refine ⟨div_nonneg ENNReal.toReal_nonneg hℓ_pos.le, ?_⟩
    rw [div_le_one hℓ_pos]
    have hsubI : {t ∈ Icc (s i) 1 | e.symm (t, φ y) ∈ K} ⊆ Icc (s i) 1 := fun _ ht => ht.1
    calc volume.real {t ∈ Icc (s i) 1 | e.symm (t, φ y) ∈ K}
        ≤ volume.real (Icc (s i) 1) :=
          ENNReal.toReal_mono (by simp) (measure_mono hsubI)
      _ = 1 - s i := by rw [Real.volume_real_Icc, max_eq_left hℓ_pos.le]
  have hF_zero : ∀ y ∈ cube (m + 1), y ∉ stripA K s hs i → stripF K s hs i y = 0 := by
    intro y hyQ hyA
    rw [hF_eq y]
    have hemp : {t ∈ Icc (s i) 1 | e.symm (t, φ y) ∈ K} = ∅ := by
      ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro ht; exact hyA ⟨hyQ, t, ht.1, ht.2⟩
    rw [hemp, measureReal_empty, zero_div]
  have hF_conc : ConcaveOn ℝ (stripA K s hs i) (stripF K s hs i) := by
    refine ⟨hA_conv, fun y₁ hy₁ y₂ hy₂ a b ha hb hab => ?_⟩
    rw [hF_eq y₁, hF_eq y₂, hF_eq (a • y₁ + b • y₂)]
    let I₁ : Set ℝ := {t ∈ Icc (s i) 1 | e.symm (t, φ y₁) ∈ K}
    let I₂ : Set ℝ := {t ∈ Icc (s i) 1 | e.symm (t, φ y₂) ∈ K}
    let I₃ : Set ℝ := {t ∈ Icc (s i) 1 | e.symm (t, φ (a • y₁ + b • y₂)) ∈ K}
    have hI_props : ∀ y, (∃ t ∈ Icc (s i) 1, e.symm (t, φ y) ∈ K) →
        let I := {t ∈ Icc (s i) 1 | e.symm (t, φ y) ∈ K}
        I.Nonempty ∧ IsClosed I ∧ BddBelow I ∧ BddAbove I ∧
        sInf I ∈ I ∧ sSup I ∈ I ∧ volume.real I = sSup I - sInf I := by
      intro y hne I
      have hcont : Continuous (fun t : ℝ => e.symm (t, φ y)) := by
        refine continuous_pi fun r => ?_
        by_cases hri : r = i
        · subst hri; simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
            Fin.insertNth_apply_same]; exact continuous_id
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri
          simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
            Fin.insertNth_apply_succAbove]; exact continuous_const
      have hcl : IsClosed I := isClosed_Icc.inter (hK.compact.isClosed.preimage hcont)
      have hbb : BddBelow I := ⟨s i, fun _ ht => ht.1.1⟩
      have hba : BddAbove I := ⟨1, fun _ ht => ht.1.2⟩
      have hinf_mem : sInf I ∈ I := hcl.csInf_mem hne hbb
      have hsup_mem : sSup I ∈ I := hcl.csSup_mem hne hba
      have hI_eq : I = Icc (sInf I) (sSup I) := by
        apply Subset.antisymm
        · exact fun t ht => ⟨csInf_le hbb ht, le_csSup hba ht⟩
        · intro t ht
          have hconvI : Convex ℝ I := by
            change Convex ℝ (Icc (s i) 1 ∩ {t : ℝ | e.symm (t, φ y) ∈ K})
            refine (convex_Icc (s i) 1).inter fun t₁ ht₁ t₂ ht₂ c d hc hd hcd => ?_
            show e.symm (c * t₁ + d * t₂, φ y) ∈ K
            have hlin : e.symm (c * t₁ + d * t₂, φ y) =
                c • e.symm (t₁, φ y) + d • e.symm (t₂, φ y) := by
              ext r; by_cases hri : r = i
              · subst hri; simp [e]
              · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri
                simp [e, ← add_mul, hcd]
            rw [hlin]; exact hK.convex ht₁ ht₂ hc hd hcd
          exact hconvI.ordConnected.out hinf_mem hsup_mem ht
      have hvol : volume.real I = sSup I - sInf I := by
        conv_lhs => rw [hI_eq]
        rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr (csInf_le hbb hsup_mem))]
      exact ⟨hne, hcl, hbb, hba, hinf_mem, hsup_mem, hvol⟩
    obtain ⟨_, _, _, _, h1lo, h1hi, h1vol⟩ := hI_props y₁ hy₁.2
    obtain ⟨_, _, _, _, h2lo, h2hi, h2vol⟩ := hI_props y₂ hy₂.2
    have hcomb_mem : ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, a * u₁ + b * u₂ ∈ I₃ := by
      intro u₁ hu₁ u₂ hu₂
      refine ⟨⟨by nlinarith [hu₁.1.1, hu₂.1.1], by nlinarith [hu₁.1.2, hu₂.1.2]⟩, ?_⟩
      have hlin : e.symm (a * u₁ + b * u₂, φ (a • y₁ + b • y₂)) =
          a • e.symm (u₁, φ y₁) + b • e.symm (u₂, φ y₂) := by
        ext r; by_cases hri : r = i
        · subst hri; simp [e]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri; simp [e]
      rw [hlin]; exact hK.convex hu₁.2 hu₂.2 ha hb hab
    have hI3_ne : I₃.Nonempty := ⟨a * sInf I₁ + b * sInf I₂, hcomb_mem _ h1lo _ h2lo⟩
    obtain ⟨_, _, h3bb, h3ba, _, _, h3vol⟩ := hI_props (a • y₁ + b • y₂) hI3_ne
    have h3lo : sInf I₃ ≤ a * sInf I₁ + b * sInf I₂ := csInf_le h3bb (hcomb_mem _ h1lo _ h2lo)
    have h3hi : a * sSup I₁ + b * sSup I₂ ≤ sSup I₃ := le_csSup h3ba (hcomb_mem _ h1hi _ h2hi)
    simp only [smul_eq_mul]
    rw [h1vol, h2vol, h3vol]
    have hnum : a * (sSup I₁ - sInf I₁) + b * (sSup I₂ - sInf I₂) ≤ sSup I₃ - sInf I₃ := by linarith
    calc a * ((sSup I₁ - sInf I₁) / (1 - s i)) + b * ((sSup I₂ - sInf I₂) / (1 - s i))
        = (a * (sSup I₁ - sInf I₁) + b * (sSup I₂ - sInf I₂)) / (1 - s i) := by ring
      _ ≤ (sSup I₃ - sInf I₃) / (1 - s i) := div_le_div_of_nonneg_right hnum hℓ_pos.le
  have hF_lc : ∀ y ∈ cube (m + 1), ∀ z ∈ cube (m + 1), ∀ θ : ℝ, 0 < θ → θ < 1 →
      stripF K s hs i y ^ (1 - θ) * stripF K s hs i z ^ θ ≤
        stripF K s hs i ((1 - θ) • y + θ • z) := by
    intro y hy z hz θ hθ0 hθ1
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    have hcombQ : (1 - θ) • y + θ • z ∈ cube (m + 1) :=
      (Witnesses.cube_symmBody (m + 1)).convex hy hz h1θ.le hθ0.le (by ring)
    by_cases hyA : y ∈ stripA K s hs i
    · by_cases hzA : z ∈ stripA K s hs i
      · have hgm := Real.geom_mean_le_arith_mean2_weighted h1θ.le hθ0.le
          (hF_bd y hy).1 (hF_bd z hz).1 (by ring)
        exact hgm.trans (by simpa [smul_eq_mul] using hF_conc.2 hyA hzA h1θ.le hθ0.le (by ring))
      · rw [hF_zero z hz hzA, Real.zero_rpow hθ0.ne', mul_zero]
        exact (hF_bd _ hcombQ).1
    · rw [hF_zero y hy hyA, Real.zero_rpow h1θ.ne', zero_mul]
      exact (hF_bd _ hcombQ).1
  exact ⟨hA_conv, hA_sub, hF_meas, hF_bd, hF_conc, hF_zero, hF_lc⟩

/-- Fubini change of variables on the positive first strip `U⁺_i = {∀ j < i, |x_j| ≤ s_j, s_i < x_i}`. -/
private lemma integral_first_strip_pos {m : ℕ} (s : Fin (m + 2) → ℝ)
    (hs : ∀ j, 0 < s j) (hs1 : ∀ j, s j ≤ 1) (i : Fin (m + 2)) (hsi : s i < 1)
    (f : Space (m + 2) → ℝ) (hfm : Measurable f) (C : ℝ) (hC : ∀ x ∈ cube (m + 2), |f x| ≤ C) :
    let Upos : Set (Space (m + 2)) :=
      {x ∈ cube (m + 2) | (∀ j : Fin (m + 2), j < i → |x j| ≤ s j) ∧ s i < x i}
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
    let φ := diagFrame (stripScaleVec s i) (stripScaleVec_pos hs i)
    (∫ x in Upos, f x ∂(cubeProb (m + 2))) =
      (stripWeight s i / 2) *
        ∫ y : Space (m + 1), (∫ t in Ioc (s i) 1, f (e.symm (t, φ y))) ∂(cubeProb (m + 1)) := by
  intro Upos e φ
  have hQm : MeasurableSet (cube (m + 2)) :=
    (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet
  have hQ1m : MeasurableSet (cube (m + 1)) :=
    (Witnesses.cube_symmBody (m + 1)).compact.isClosed.measurableSet
  have hUpos_m : MeasurableSet Upos := by
    have hUpos_eq : Upos = cube (m + 2) ∩
        ((⋂ j : Fin (m + 2), ⋂ _ : j < i, {x : Space (m + 2) | |x j| ≤ s j}) ∩
          {x : Space (m + 2) | s i < x i}) := by
      ext x; simp only [Upos, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [hUpos_eq]
    refine hQm.inter ((MeasurableSet.iInter fun j : Fin (m + 2) => MeasurableSet.iInter fun _ : j < i =>
      measurableSet_le (continuous_abs.comp (continuous_apply j)).measurable measurable_const).inter
      (measurableSet_lt measurable_const (continuous_apply i).measurable))
  have hUpos_sub : Upos ⊆ cube (m + 2) := fun _ hx => hx.1
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  have hdet_pos : 0 < φ.det.val := by
    rw [diagFrame_det]; exact Finset.prod_pos fun k _ => stripScaleVec_pos hs i k
  have hdet_eq : φ.det.val = stripWeight s i := diagFrame_det _ _
  -- Rewrite LHS as Lebesgue integral divided by 2^(m+2)
  rw [cubeProb, Measure.restrict_smul, Measure.restrict_restrict hUpos_m,
    inter_eq_left.mpr hUpos_sub, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, smul_eq_mul, ← integral_indicator hUpos_m]
  -- Apply piFinSuccAbove to split into ℝ × Space (m+1)
  rw [← hmp.symm.integral_comp' (g := Upos.indicator f)]
  have hpre : ∀ p : ℝ × Space (m + 1),
      e.symm p ∈ Upos ↔ p.1 ∈ Ioc (s i) 1 ∧ p.2 ∈ φ '' cube (m + 1) := by
    intro ⟨t, z⟩
    rw [diagFrame_image_cube]
    have he_i : e.symm (t, z) i = t := by simp [e]
    have he_s : ∀ k : Fin (m + 1), e.symm (t, z) (i.succAbove k) = z k := fun k => by simp [e]
    simp only [Upos, mem_ofPred_eq, mem_Ioc, Witnesses.cube_eq_pi, mem_univ_pi]
    constructor
    · rintro ⟨hQ, hprev, hgt⟩
      rw [he_i] at hgt
      have hQi := hQ i; rw [he_i] at hQi
      refine ⟨⟨hgt, hQi.2⟩, fun k => ?_⟩
      unfold stripScaleVec
      split_ifs with hlt
      · simpa [he_s k] using hprev (i.succAbove k) hlt
      · exact abs_le.mpr (by simpa [he_s k] using hQ (i.succAbove k))
    · rintro ⟨⟨hgt, hle1⟩, hz⟩
      refine ⟨fun r => ?_, fun j hj => ?_, by rwa [he_i]⟩
      · by_cases hri : r = i
        · subst hri; rw [he_i]; exact ⟨by linarith [hs r], hle1⟩
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri
          rw [he_s k]
          have hzk := hz k
          unfold stripScaleVec at hzk
          split_ifs at hzk with hlt
          · exact abs_le.mp (hzk.trans (hs1 _))
          · exact abs_le.mp hzk
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt hj)
        rw [he_s k]
        have hzk := hz k
        simpa [stripScaleVec, hj] using hzk
  have hprod_int : Integrable (fun p : ℝ × Space (m + 1) => Upos.indicator f (e.symm p))
      (volume.prod volume) := by
    have hint1 : Integrable (Upos.indicator f) volume := by
      rw [integrable_indicator_iff hUpos_m]
      haveI : IsFiniteMeasure (volume.restrict Upos) :=
        ⟨by
          rw [Measure.restrict_apply_univ]
          exact (measure_mono hUpos_sub).trans_lt (Witnesses.cube_symmBody (m + 2)).compact.measure_lt_top⟩
      exact Integrable.of_bound hfm.aestronglyMeasurable.restrict (max C 0)
        (by
          filter_upwards [ae_restrict_mem hUpos_m] with x hx
          rw [Real.norm_eq_abs]; exact (hC x (hUpos_sub hx)).trans (le_max_left _ _))
    exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint1
  rw [Measure.volume_eq_prod, integral_prod_symm _ hprod_int]
  have hslice : ∀ z : Space (m + 1),
      (∫ t : ℝ, Upos.indicator f (e.symm (t, z))) =
        (φ '' cube (m + 1)).indicator (fun z => ∫ t in Ioc (s i) 1, f (e.symm (t, z))) z := by
    intro z
    by_cases hz : z ∈ φ '' cube (m + 1)
    · rw [indicator_of_mem hz, ← integral_indicator measurableSet_Ioc]
      congr 1; ext t
      by_cases ht : t ∈ Ioc (s i) 1
      · rw [indicator_of_mem ((hpre (t, z)).mpr ⟨ht, hz⟩), indicator_of_mem ht]
      · rw [indicator_of_notMem (fun h => ht ((hpre (t, z)).mp h).1), indicator_of_notMem ht]
    · rw [indicator_of_notMem hz]
      have h0 : (fun t : ℝ => Upos.indicator f (e.symm (t, z))) = fun _ => 0 := by
        ext t; rw [indicator_of_notMem (fun h => hz ((hpre (t, z)).mp h).2)]
      rw [h0, integral_zero]
  simp_rw [hslice]
  -- Change variable z = φ y via integral_comp_symm
  have hchg : (∫ z : Space (m + 1),
      (φ '' cube (m + 1)).indicator (fun z => ∫ t in Ioc (s i) 1, f (e.symm (t, z))) z) =
      stripWeight s i * ∫ y in cube (m + 1), ∫ t in Ioc (s i) 1, f (e.symm (t, φ y)) := by
    let g : Space (m + 1) → ℝ := fun y =>
      (cube (m + 1)).indicator (fun y => ∫ t in Ioc (s i) 1, f (e.symm (t, φ y))) y
    have hcomp : (fun z : Space (m + 1) =>
        (φ '' cube (m + 1)).indicator (fun z => ∫ t in Ioc (s i) 1, f (e.symm (t, z))) z) =
        fun z => g (φ.symm z) := by
      ext z
      have hmem : z ∈ φ '' cube (m + 1) ↔ φ.symm z ∈ cube (m + 1) :=
        ⟨fun ⟨y, hy, hyz⟩ => by rw [← hyz, φ.symm_apply_apply]; exact hy,
         fun h => ⟨φ.symm z, h, φ.apply_symm_apply z⟩⟩
      by_cases hz : z ∈ φ '' cube (m + 1)
      · rw [indicator_of_mem hz]; dsimp only [g]; rw [indicator_of_mem (hmem.mp hz), φ.apply_symm_apply]
      · rw [indicator_of_notMem hz]; dsimp only [g]; rw [indicator_of_notMem (mt hmem.mpr hz)]
    rw [hcomp, integral_comp_symm φ g, abs_of_pos hdet_pos, hdet_eq, integral_indicator hQ1m]
  rw [hchg, cubeProb, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, smul_eq_mul, pow_succ]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  field_simp [h2pos.ne']

/-! ### Section 3F: Elementary analytic bounds, inner box rescaling, and negative strip trace -/

private lemma abs_exp_neg_sub_one_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp (-x) - (1 - x)| ≤ 2 * x ^ 2 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h1x_pos : 0 < 1 + x := by linarith
  have h2 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ h1x_pos (by linarith [Real.add_one_le_exp x])
  have h3 : (1 + x)⁻¹ - (1 - x) = x ^ 2 / (1 + x) := by
    field_simp [h1x_pos.ne']; ring
  have h4 : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ h1x_pos]; nlinarith [sq_nonneg x]
  rw [abs_of_nonneg (by linarith)]; linarith

private lemma mul_log_exp_div_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    x * Real.log (Real.exp 1 / x) ≤ y * Real.log (Real.exp 1 / y) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  let f : ℝ → ℝ := fun t => t * (1 - Real.log t)
  have hf_eq : ∀ t : ℝ, 0 < t → t * Real.log (Real.exp 1 / t) = f t := fun t ht => by
    dsimp only [f]; rw [Real.log_div (Real.exp_pos 1).ne' ht.ne', Real.log_exp]
  rw [hf_eq x hx, hf_eq y (lt_of_lt_of_le hx hxy)]
  have hderiv : ∀ t ∈ Icc x y, HasDerivAt f (-Real.log t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hx ht.1
    have hlog : HasDerivAt (fun s : ℝ => 1 - Real.log s) (0 - t⁻¹) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_log ht_pos.ne')
    have hmul : HasDerivAt (fun s : ℝ => s * (1 - Real.log s))
        (1 * (1 - Real.log t) + t * (0 - t⁻¹)) t :=
      (hasDerivAt_id t).mul hlog
    have hsimp : 1 * (1 - Real.log t) + t * (0 - t⁻¹) = -Real.log t := by
      field_simp [ht_pos.ne']; ring
    rwa [hsimp] at hmul
  have hcont : ContinuousOn f (Icc x y) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => -Real.log t) hlt hcont
    (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
  have hc_pos : 0 < c := lt_trans hx hc.1
  have hc_le1 : c ≤ 1 := hc.2.le.trans hy
  have hlog_le0 : Real.log c ≤ 0 := Real.log_nonpos hc_pos.le hc_le1
  have hdiv_nn : 0 ≤ (f y - f x) / (y - x) := by rw [← hslope]; linarith
  have hsub_pos : 0 < y - x := sub_pos.mpr hlt
  have := mul_nonneg hdiv_nn hsub_pos.le
  rw [div_mul_cancel₀ _ hsub_pos.ne'] at this
  linarith

private lemma tau_log_le_a_eighth {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ (1 / 2 : ℝ) ^ 24) :
    let τ := a ^ ((1 : ℝ) / 6)
    (4 * τ) * Real.log (Real.exp 1 / (4 * τ)) ≤ 200 * a ^ ((1 : ℝ) / 8) := by
  intro τ
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos ha_pos _
  have h4τ_pos : 0 < 4 * τ := by positivity
  -- Use log u ≤ 24 * u^(1/24) for u = exp 1 / (4 τ) > 0
  set u : ℝ := Real.exp 1 / (4 * τ)
  have hu_pos : 0 < u := div_pos (Real.exp_pos 1) h4τ_pos
  have hlog_u : Real.log u ≤ 24 * u ^ ((1 : ℝ) / 24) := by
    have h1 : Real.log (u ^ ((1 : ℝ) / 24)) ≤ u ^ ((1 : ℝ) / 24) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos _)).trans (by linarith)
    rw [Real.log_rpow hu_pos] at h1
    linarith
  have hu_pow : u ^ ((1 : ℝ) / 24) ≤ 2 * τ ^ (-(1 : ℝ) / 24) := by
    have h1 : u ≤ Real.exp 1 * τ⁻¹ := by
      dsimp only [u]; rw [div_eq_mul_inv, mul_inv]
      have h4inv : (4 : ℝ)⁻¹ ≤ 1 := by norm_num
      have hpos : 0 ≤ Real.exp 1 * τ⁻¹ := by positivity
      calc Real.exp 1 * ((4 : ℝ)⁻¹ * τ⁻¹) = (4 : ℝ)⁻¹ * (Real.exp 1 * τ⁻¹) := by ring
        _ ≤ 1 * (Real.exp 1 * τ⁻¹) := mul_le_mul_of_nonneg_right h4inv hpos
        _ = Real.exp 1 * τ⁻¹ := one_mul _
    have h2 : u ^ ((1 : ℝ) / 24) ≤ (Real.exp 1 * τ⁻¹) ^ ((1 : ℝ) / 24) :=
      Real.rpow_le_rpow hu_pos.le h1 (by norm_num)
    rw [Real.mul_rpow (Real.exp_pos 1).le (inv_nonneg.mpr hτ_pos.le),
      Real.inv_rpow hτ_pos.le, ← Real.rpow_neg hτ_pos.le] at h2
    have hexp_le : (Real.exp 1) ^ ((1 : ℝ) / 24) ≤ 2 := by
      rw [← Real.exp_mul, one_mul]
      have : Real.exp (1 / 24 : ℝ) ≤ (1 - (1 / 24 : ℝ))⁻¹ := by
        have h := Real.add_one_le_exp (-(1 / 24 : ℝ))
        rw [Real.exp_neg] at h
        have hpos : 0 < Real.exp (1 / 24 : ℝ) := Real.exp_pos _
        exact (le_inv_comm₀ (by norm_num) hpos).mp (by linarith)
      linarith [show ((1 - (1 / 24 : ℝ))⁻¹ : ℝ) ≤ 2 by norm_num]
    have hneg_eq : -((1 : ℝ) / 24) = -(1 : ℝ) / 24 := by ring
    rw [hneg_eq] at h2
    calc u ^ ((1 : ℝ) / 24) ≤ (Real.exp 1) ^ ((1 : ℝ) / 24) * τ ^ (-(1 : ℝ) / 24) := h2
      _ ≤ 2 * τ ^ (-(1 : ℝ) / 24) :=
          mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hτ_pos.le _)
  have hprod : τ * τ ^ (-(1 : ℝ) / 24) = a ^ ((23 : ℝ) / 144) := by
    calc τ * τ ^ (-(1 : ℝ) / 24) = τ ^ (1 : ℝ) * τ ^ (-(1 : ℝ) / 24) := by rw [Real.rpow_one]
      _ = τ ^ ((1 : ℝ) + -(1 : ℝ) / 24) := (Real.rpow_add hτ_pos _ _).symm
      _ = (a ^ ((1 : ℝ) / 6)) ^ ((23 : ℝ) / 24) := by norm_num [τ]
      _ = a ^ (((1 : ℝ) / 6) * ((23 : ℝ) / 24)) := (Real.rpow_mul ha_pos.le _ _).symm
      _ = a ^ ((23 : ℝ) / 144) := by norm_num
  have ha_le1 : a ≤ 1 := ha_le.trans (by norm_num)
  have hpow_le : a ^ ((23 : ℝ) / 144) ≤ a ^ ((1 : ℝ) / 8) :=
    Real.rpow_le_rpow_of_exponent_ge ha_pos ha_le1 (by norm_num)
  calc (4 * τ) * Real.log u ≤ (4 * τ) * (24 * u ^ ((1 : ℝ) / 24)) :=
        mul_le_mul_of_nonneg_left hlog_u h4τ_pos.le
    _ ≤ (4 * τ) * (24 * (2 * τ ^ (-(1 : ℝ) / 24))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_pow (by norm_num)) h4τ_pos.le
    _ = 192 * (τ * τ ^ (-(1 : ℝ) / 24)) := by ring
    _ = 192 * a ^ ((23 : ℝ) / 144) := by rw [hprod]
    _ ≤ 200 * a ^ ((1 : ℝ) / 8) := by nlinarith [Real.rpow_pos_of_pos ha_pos ((1 : ℝ) / 8)]

private lemma integral_totalScore_cubeProb_zero (n : ℕ) :
    (∫ x : Space n, totalScore x ∂(cubeProb n)) = 0 := by
  unfold totalScore
  rw [integral_finset_sum_local Finset.univ _ fun i _ => integrable_continuous_cubeProb (by
    unfold coordScore; fun_prop)]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold coordScore
  haveI := cubeProb_isProbabilityMeasure n
  rw [integral_sub (integrable_continuous_cubeProb (by fun_prop)) (integrable_const 1),
    integral_const_mul, integral_const, smul_eq_mul, Measure.real, measure_univ,
    ENNReal.toReal_one, one_mul]
  have hsq : (∫ x : Space n, (x i) ^ 2 ∂(cubeProb n)) = 1 / 3 := by
    simpa [sq] using integral_cubeProb_coord_mul i i
  rw [hsq]; ring

/-- Inner box rescaling properties for symmetric `K ⊆ Q_{m+2}`. -/
private lemma inner_box_rescaled {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (hsub : K ⊆ cube (m + 2)) {s : Fin (m + 2) → ℝ}
    (hs_lo : ∀ i, 7 / 8 ≤ s i) (hs_hi : ∀ i, s i ≤ 1)
    (hL_le : ∑ i : Fin (m + 2), (1 - s i) ≤ 1 / 8)
    {τ : ℝ} (hτ_pos : 0 < τ)
    (hinner : ∀ i, ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - τ ≤ sliceQ K i (s i * t)) :
    let hs_pos : ∀ i, 0 < s i := fun i => lt_of_lt_of_le (by norm_num) (hs_lo i)
    let D : Frame (m + 2) := diagFrame s hs_pos
    let B : Set (Space (m + 2)) := D '' cube (m + 2)
    let K' : Set (Space (m + 2)) := D.symm '' (B ∩ K)
    let v : ℝ := ∏ i : Fin (m + 2), s i
    let L : ℝ := ∑ i : Fin (m + 2), (1 - s i)
    SymmBody K' ∧ K' ⊆ cube (m + 2) ∧
    1 - L ≤ v ∧ v ≤ 1 ∧ 7 / 8 ≤ v ∧
    (∀ i : Fin (m + 2), ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      condMissingProb K' i t ≤ 2 * τ) ∧
    (cubeProb (m + 2)).real (B \ K) = v * missingFrac K' ∧
    v * missingTrace K' - 6 * L * (v * missingFrac K') ≤
      ∫ x in B \ K, totalScore x ∂(cubeProb (m + 2)) := by
  intro hs_pos D B K' v L
  have hv_ge : 1 - L ≤ v :=
    one_sub_prod_le_sum Finset.univ s (fun i _ => (hs_pos i).le) (fun i _ => hs_hi i)
      |> fun h => by dsimp only [v, L]; linarith
  have hv_le : v ≤ 1 := prod_le_one_local Finset.univ s (fun i _ => (hs_pos i).le) (fun i _ => hs_hi i)
  have hv_78 : 7 / 8 ≤ v := by linarith
  have hv_pos : 0 < v := by linarith
  have hB_symm : SymmBody B := symmBody_image_frame (Witnesses.cube_symmBody (m + 2)) D
  have hB_sub : B ⊆ cube (m + 2) := by
    intro x hx; dsimp only [B, D] at hx; rw [diagFrame_image_cube] at hx
    rw [Witnesses.cube_eq_pi, mem_univ_pi]
    intro i; exact abs_le.mp ((hx i).trans (hs_hi i))
  have hBK_symm : SymmBody (B ∩ K) :=
    { compact := hB_symm.compact.inter_right hK.compact.isClosed
      convex := hB_symm.convex.inter hK.convex
      interiorNonempty := ⟨0, by
        rw [interior_inter]
        exact ⟨symmBody_zero_mem_interior hB_symm, symmBody_zero_mem_interior hK⟩⟩
      symm := fun x hx => ⟨hB_symm.symm x hx.1, hK.symm x hx.2⟩ }
  have hK'_symm : SymmBody K' := symmBody_image_frame hBK_symm D.symm
  have hK'_sub : K' ⊆ cube (m + 2) := by
    rintro y ⟨x, ⟨hxB, _⟩, rfl⟩
    obtain ⟨z, hzQ, rfl⟩ := hxB
    simpa using hzQ
  have hD_det : D.det.val = v := diagFrame_det s hs_pos
  -- Slice bound for K': for t ∈ Ioo (-1) 1, condMissingProb K' i t ≤ 2 * τ
  have hslice_K' : ∀ i : Fin (m + 2), ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      condMissingProb K' i t ≤ 2 * τ := by
    intro i
    have hnull_end : volume ({(-1 : ℝ), (1 : ℝ)} : Set ℝ) = 0 :=
      (Set.toFinite _).measure_zero volume
    have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)), t ∈ Ioo (-1 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [compl_mem_ae_iff.mpr hnull_end] with t ht htI
      have hne1 : t ≠ -1 := fun h => ht (Or.inl h)
      have hne2 : t ≠ 1 := fun h => ht (Or.inr h)
      exact ⟨lt_of_le_of_ne htI.1 hne1.symm, lt_of_le_of_ne htI.2 hne2⟩
    filter_upwards [hae_Ioo] with t ht
    rw [show condMissingProb K' i t = 1 - sliceQ K' i t by
      linarith [sliceQ_eq_one_sub_condMissingProb K' i t]]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
    let d_tr : Space (m + 1) := fun k => s (i.succAbove k)
    have hd_pos : ∀ k, 0 < d_tr k := fun k => hs_pos (i.succAbove k)
    let φ_tr : Frame (m + 1) := diagFrame d_tr hd_pos
    set w_tr : ℝ := ∏ k : Fin (m + 1), d_tr k
    have hw_tr_ge : 7 / 8 ≤ w_tr := by
      have hv_fac : v = s i * w_tr := by
        dsimp only [v, w_tr, d_tr]; rw [Fin.prod_univ_succAbove _ i]
      have hw_nn : 0 ≤ w_tr := Finset.prod_nonneg fun k _ => (hd_pos k).le
      nlinarith [hs_hi i]
    have hw_tr_pos : 0 < w_tr := by linarith
    have hK'_slice_pre : φ_tr '' {y : Space (m + 1) | e.symm (t, y) ∈ K'} =
        (φ_tr '' cube (m + 1)) ∩ {z : Space (m + 1) | e.symm (s i * t, z) ∈ K} := by
      ext z
      have hDz : ∀ y : Space (m + 1), D (e.symm (t, y)) = e.symm (s i * t, φ_tr y) := by
        intro y; ext r
        by_cases hri : r = i
        · subst hri; simp [D, diagFrame, e]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri; simp [D, φ_tr, d_tr, diagFrame, e]
      constructor
      · rintro ⟨y, hyK', rfl⟩
        have hyQ : y ∈ cube (m + 1) := by
          have h1 := hK'_sub hyK'
          rw [Witnesses.cube_eq_pi, mem_univ_pi] at h1 ⊢
          intro k; simpa [e] using h1 (i.succAbove k)
        obtain ⟨x, ⟨_, hxK⟩, hxy⟩ := hyK'
        have hx_eq : x = D (e.symm (t, y)) := by rw [← hxy, D.apply_symm_apply]
        rw [hDz y] at hx_eq
        exact ⟨⟨y, hyQ, rfl⟩, by show e.symm (s i * t, φ_tr y) ∈ K; rwa [← hx_eq]⟩
      · rintro ⟨⟨y, hyQ, rfl⟩, hzK⟩
        refine ⟨y, ?_, rfl⟩
        have hmem_B : e.symm (s i * t, φ_tr y) ∈ B := by
          rw [← hDz y]
          refine ⟨e.symm (t, y), ?_, rfl⟩
          rw [Witnesses.cube_eq_pi, mem_univ_pi]
          intro r; by_cases hri : r = i
          · subst hri; simp [e, ht.1.le, ht.2.le]
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri
            have hyQk : y k ∈ Icc (-1 : ℝ) 1 := (Witnesses.cube_eq_pi (m + 1) ▸ hyQ) k (mem_univ k)
            simpa [e] using hyQk
        refine ⟨e.symm (s i * t, φ_tr y), ⟨hmem_B, hzK⟩, ?_⟩
        rw [← hDz y, D.symm_apply_apply]
    have hvol_img : vol (φ_tr '' {y : Space (m + 1) | e.symm (t, y) ∈ K'}) =
        w_tr * vol {y : Space (m + 1) | e.symm (t, y) ∈ K'} := by
      rw [vol_image_frame, diagFrame_det, abs_of_pos hw_tr_pos]
    have hB_tr_sub : φ_tr '' cube (m + 1) ⊆ cube (m + 1) := by
      intro z hz; rw [diagFrame_image_cube] at hz
      rw [Witnesses.cube_eq_pi, mem_univ_pi]
      intro k; exact abs_le.mp ((hz k).trans (hs_hi (i.succAbove k)))
    have hvol_Btr : vol (φ_tr '' cube (m + 1)) = w_tr * (2 : ℝ) ^ (m + 1) := by
      rw [vol_image_frame, diagFrame_det, abs_of_pos hw_tr_pos, Witnesses.vol_cube]
    have hS_m : MeasurableSet {z : Space (m + 1) | e.symm (s i * t, z) ∈ K} :=
      hK.compact.isClosed.measurableSet.preimage (e.symm.measurable.comp measurable_prodMk_left)
    have hdiff_sub : (φ_tr '' cube (m + 1)) \ {z : Space (m + 1) | e.symm (s i * t, z) ∈ K} ⊆
        cube (m + 1) \ {z : Space (m + 1) | e.symm (s i * t, z) ∈ K} :=
      sdiff_subset_sdiff hB_tr_sub Subset.rfl
    have hvol_diff1 : vol ((φ_tr '' cube (m + 1)) \ {z : Space (m + 1) | e.symm (s i * t, z) ∈ K}) =
        w_tr * (2 : ℝ) ^ (m + 1) * (1 - sliceQ K' i t) := by
      have hBtr_fin : volume (φ_tr '' cube (m + 1)) < ∞ :=
        (convexBody_image_frame (Witnesses.cube_symmBody (m + 1)).toConvexBody φ_tr).compact.measure_lt_top
      have hsplit := measure_inter_add_sdiff (φ_tr '' cube (m + 1)) hS_m (μ := volume)
      have hfin1 : volume ((φ_tr '' cube (m + 1)) ∩ {z | e.symm (s i * t, z) ∈ K}) ≠ ∞ :=
        ((measure_mono inter_subset_left).trans_lt hBtr_fin).ne
      have hfin2 : volume ((φ_tr '' cube (m + 1)) \ {z | e.symm (s i * t, z) ∈ K}) ≠ ∞ :=
        ((measure_mono sdiff_subset).trans_lt hBtr_fin).ne
      have htoR : vol ((φ_tr '' cube (m + 1)) ∩ {z | e.symm (s i * t, z) ∈ K}) +
          vol ((φ_tr '' cube (m + 1)) \ {z | e.symm (s i * t, z) ∈ K}) =
          vol (φ_tr '' cube (m + 1)) := by
        unfold vol Measure.real; rw [← ENNReal.toReal_add hfin1 hfin2, hsplit]
      rw [← hK'_slice_pre, hvol_img, hvol_Btr] at htoR
      have hsq_eq : vol {y : Space (m + 1) | e.symm (t, y) ∈ K'} =
          (2 : ℝ) ^ (m + 1) * sliceQ K' i t := by
        unfold sliceQ; dsimp only [e]; field_simp [show (2 : ℝ) ^ (m + 1) ≠ 0 by positivity]
      rw [hsq_eq] at htoR; linarith
    have hvol_diff2 : vol (cube (m + 1) \ {z : Space (m + 1) | e.symm (s i * t, z) ∈ K}) =
        (2 : ℝ) ^ (m + 1) * (1 - sliceQ K i (s i * t)) := by
      have hQfin : volume (cube (m + 1)) < ∞ := (Witnesses.cube_symmBody (m + 1)).compact.measure_lt_top
      have hsplit := measure_inter_add_sdiff (cube (m + 1)) hS_m (μ := volume)
      have hsubQ : {z : Space (m + 1) | e.symm (s i * t, z) ∈ K} ⊆ cube (m + 1) := by
        intro z hz; have h1 := hsub hz; rw [Witnesses.cube_eq_pi, mem_univ_pi] at h1 ⊢
        intro k; simpa [e] using h1 (i.succAbove k)
      rw [inter_eq_right.mpr hsubQ] at hsplit
      have hfin1 : volume {z : Space (m + 1) | e.symm (s i * t, z) ∈ K} ≠ ∞ :=
        ((measure_mono hsubQ).trans_lt hQfin).ne
      have hfin2 : volume (cube (m + 1) \ {z : Space (m + 1) | e.symm (s i * t, z) ∈ K}) ≠ ∞ :=
        ((measure_mono sdiff_subset).trans_lt hQfin).ne
      have htoR : vol {z : Space (m + 1) | e.symm (s i * t, z) ∈ K} +
          vol (cube (m + 1) \ {z : Space (m + 1) | e.symm (s i * t, z) ∈ K}) =
          (2 : ℝ) ^ (m + 1) := by
        rw [← Witnesses.vol_cube (m + 1)]; unfold vol Measure.real
        rw [← ENNReal.toReal_add hfin1 hfin2, hsplit]
      have hsq_eq : vol {z : Space (m + 1) | e.symm (s i * t, z) ∈ K} =
          (2 : ℝ) ^ (m + 1) * sliceQ K i (s i * t) := by
        unfold sliceQ; dsimp only [e]; field_simp [show (2 : ℝ) ^ (m + 1) ≠ 0 by positivity]
      rw [hsq_eq] at htoR; linarith
    have hmono : vol ((φ_tr '' cube (m + 1)) \ {z : Space (m + 1) | e.symm (s i * t, z) ∈ K}) ≤
        vol (cube (m + 1) \ {z : Space (m + 1) | e.symm (s i * t, z) ∈ K}) :=
      ENNReal.toReal_mono ((measure_mono sdiff_subset).trans_lt
        (Witnesses.cube_symmBody (m + 1)).compact.measure_lt_top).ne (measure_mono hdiff_sub)
    rw [hvol_diff1, hvol_diff2] at hmono
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    have hle1 : w_tr * (1 - sliceQ K' i t) ≤ 1 - sliceQ K i (s i * t) := by nlinarith
    have hle2 : 1 - sliceQ K i (s i * t) ≤ τ := by linarith [hinner i t ht]
    have hnn : 0 ≤ 1 - sliceQ K' i t := by linarith [sliceQ_le_one hK'_sub i t]
    nlinarith
  -- Change of variables on B \ K = D '' (cube (m + 2) \ K')
  have hBK_diff_eq : B \ K = D '' (cube (m + 2) \ K') := by
    ext x; constructor
    · rintro ⟨hxB, hxK⟩
      obtain ⟨y, hyQ, rfl⟩ := hxB
      refine ⟨y, ⟨hyQ, fun hyK' => ?_⟩, rfl⟩
      obtain ⟨z, ⟨_, hzK⟩, hzy⟩ := hyK'
      have hzx : z = D y := by rw [← hzy, D.apply_symm_apply]
      exact hxK (hzx ▸ hzK)
    · rintro ⟨y, ⟨hyQ, hyK'⟩, rfl⟩
      refine ⟨⟨y, hyQ, rfl⟩, fun hDyK => hyK' ⟨D y, ⟨⟨y, hyQ, rfl⟩, hDyK⟩, D.symm_apply_apply y⟩⟩
  have hprob_BK : (cubeProb (m + 2)).real (B \ K) = v * missingFrac K' := by
    rw [cubeProb_real_eq (sdiff_subset.trans hB_sub), hBK_diff_eq, vol_image_frame, hD_det,
      abs_of_pos hv_pos, mul_div_assoc]
    congr 1
    rw [← cubeProb_real_eq sdiff_subset, missingFrac_eq_cubeProb hK'_symm.compact.isClosed.measurableSet hK'_sub]
    unfold Measure.real cubeProb
    rw [smul_apply, smul_apply,
      Measure.restrict_apply' (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet,
      Measure.restrict_apply' (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet,
      show (cube (m + 2) \ K') ∩ cube (m + 2) = K'ᶜ ∩ cube (m + 2) by ext x; simp [and_comm]]
  -- Trace bound on B \ K
  have htrace_BK : v * missingTrace K' - 6 * L * (v * missingFrac K') ≤
      ∫ x in B \ K, totalScore x ∂(cubeProb (m + 2)) := by
    have hBKm : MeasurableSet (B \ K) :=
      hB_symm.compact.isClosed.measurableSet.diff hK.compact.isClosed.measurableSet
    have hK'm : MeasurableSet K' := hK'_symm.compact.isClosed.measurableSet
    have hQm : MeasurableSet (cube (m + 2)) :=
      (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet
    have htot_cont : Continuous (totalScore (n := m + 2)) := by
      unfold totalScore coordScore; fun_prop
    have hlhs_eq : (∫ x in B \ K, totalScore x ∂(cubeProb (m + 2))) =
        v * ∫ y in cube (m + 2) \ K', totalScore (D y) ∂(cubeProb (m + 2)) := by
      rw [cubeProb, Measure.restrict_smul, Measure.restrict_restrict hBKm,
        inter_eq_left.mpr (sdiff_subset.trans hB_sub), integral_smul_measure,
        Measure.restrict_smul, Measure.restrict_restrict (hQm.diff hK'm),
        inter_eq_left.mpr sdiff_subset, integral_smul_measure,
        ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul,
        ← integral_indicator hBKm, ← integral_indicator (hQm.diff hK'm)]
      have hcomp : (fun x : Space (m + 2) => (B \ K).indicator totalScore x) =
          fun x => (cube (m + 2) \ K').indicator (fun y => totalScore (D y)) (D.symm x) := by
        ext x
        have hmem : x ∈ B \ K ↔ D.symm x ∈ cube (m + 2) \ K' := by
          rw [hBK_diff_eq]
          exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx, D.symm_apply_apply]; exact hy,
            fun h => ⟨D.symm x, h, D.apply_symm_apply x⟩⟩
        by_cases hx : x ∈ B \ K
        · rw [indicator_of_mem hx, indicator_of_mem (hmem.mp hx), D.apply_symm_apply]
        · rw [indicator_of_notMem hx, indicator_of_notMem (mt hmem.mpr hx)]
      rw [hcomp, integral_comp_symm D, hD_det, abs_of_pos hv_pos]; ring
    have hmt_K' : missingTrace K' = ∫ y in cube (m + 2) \ K', totalScore y ∂(cubeProb (m + 2)) := by
      unfold missingTrace missingTraceCoord
      rw [← integral_finset_sum_local Finset.univ _ fun i _ =>
        (integrable_continuous_cubeProb (by unfold coordScore; fun_prop)).indicator hK'm.compl]
      have hfun : (fun y : Space (m + 2) => ∑ i : Fin (m + 2), K'ᶜ.indicator (coordScore i) y) =
          K'ᶜ.indicator totalScore := by
        ext y; by_cases hy : y ∈ K'ᶜ <;> simp [totalScore, hy]
      rw [hfun, integral_indicator hK'm.compl]
      have hae : (cubeProb (m + 2)).restrict K'ᶜ = (cubeProb (m + 2)).restrict (cube (m + 2) \ K') := by
        unfold cubeProb
        rw [Measure.restrict_smul, Measure.restrict_smul, Measure.restrict_restrict hK'm.compl,
          Measure.restrict_restrict (hQm.diff hK'm)]
        congr 2; ext y; simp [and_comm]
      rw [hae]
    have hpt : ∀ y ∈ cube (m + 2) \ K', totalScore y - 6 * L ≤ totalScore (D y) := by
      intro y hy
      have hyQ : y ∈ cube (m + 2) := hy.1
      have hterm : ∀ j : Fin (m + 2), coordScore j y - 6 * (1 - s j) ≤ coordScore j (D y) := by
        intro j
        have hyj : |y j| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 2) ▸ hyQ) j (mem_univ j))
        have hyj2 : (y j) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (y j)]
        have hsj1 : s j ≤ 1 := hs_hi j
        have hsj0 : 0 ≤ s j := (hs_pos j).le
        have hdiff : coordScore j (D y) - coordScore j y = -3 * (1 - s j) * (1 + s j) * (y j) ^ 2 := by
          simp only [coordScore, D, diagFrame, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
          ring
        have hbd : 3 * (1 - s j) * (1 + s j) * (y j) ^ 2 ≤ 6 * (1 - s j) := by
          have h1 : (1 + s j) * (y j) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (y j)]
          nlinarith [show 0 ≤ 1 - s j by linarith]
        linarith
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
      exact hsum
    have hint1 : IntegrableOn (fun y => totalScore y - 6 * L) (cube (m + 2) \ K') (cubeProb (m + 2)) :=
      ((integrable_continuous_cubeProb htot_cont).sub (integrable_const (6 * L))).integrableOn
    have hint2 : IntegrableOn (fun y => totalScore (D y)) (cube (m + 2) \ K') (cubeProb (m + 2)) :=
      (integrable_continuous_cubeProb (htot_cont.comp D.toLinearMap.continuous_of_finiteDimensional)).integrableOn
    have hmono := setIntegral_mono_on hint1 hint2 (hQm.diff hK'm) hpt
    rw [integral_sub (integrable_continuous_cubeProb htot_cont).integrableOn (integrable_const (6 * L)).integrableOn,
      setIntegral_const, smul_eq_mul, ← hmt_K'] at hmono
    have hreal_diff : (cubeProb (m + 2)).real (cube (m + 2) \ K') = missingFrac K' := by
      rw [missingFrac_eq_cubeProb hK'm hK'_sub]
      unfold Measure.real cubeProb
      rw [smul_apply, smul_apply, Measure.restrict_apply' hQm, Measure.restrict_apply' hQm,
        show (cube (m + 2) \ K') ∩ cube (m + 2) = K'ᶜ ∩ cube (m + 2) by ext x; simp [and_comm]]
    rw [hreal_diff] at hmono
    rw [hlhs_eq]
    have hmul := mul_le_mul_of_nonneg_left hmono hv_pos.le
    linarith
  exact ⟨hK'_symm, hK'_sub, hv_ge, hv_le, hv_78, hslice_K', hprob_BK, htrace_BK⟩

/-- Lower bound on the negative part of a strip's transverse trace `S_i`. -/
private lemma strip_neg_score_bound {m : ℕ} {K : Set (Space (m + 2))} (hK : ConvexBody K)
    {s : Fin (m + 2) → ℝ} (hs : ∀ j, 0 < s j) (i : Fin (m + 2)) (hsi : s i < 1)
    {C_lc C_bm : ℝ} (hC_lc : 0 < C_lc) (hC_bm : 0 < C_bm)
    (hLC : ∀ (f : Space (m + 1) → ℝ), (∀ x ∈ cube (m + 1), 0 ≤ f x) → Measurable f →
      (∀ x ∈ cube (m + 1), ∀ y ∈ cube (m + 1), ∀ t : ℝ, 0 < t → t < 1 →
        f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)) →
      Integrable f (cubeProb (m + 1)) → 0 < (∫ x, f x ∂(cubeProb (m + 1))) →
      -C_lc * (∑ k : Fin (m + 1), (∫ x, x k * f x ∂(cubeProb (m + 1))) ^ 2) /
        (∫ x, f x ∂(cubeProb (m + 1))) ≤ -(∫ x, totalScore x * f x ∂(cubeProb (m + 1))))
    (hBM : ∀ (h : Space (m + 1) → ℝ), Measurable h → (∀ x ∈ cube (m + 1), 0 ≤ h x ∧ h x ≤ 1) →
      let b : ℝ := ∫ x, h x ∂(cubeProb (m + 1))
      0 < b → ∑ k : Fin (m + 1), (∫ x, x k * h x ∂(cubeProb (m + 1))) ^ 2 ≤
        (C_bm * b * Real.sqrt (Real.log (Real.exp 1 / b))) ^ 2)
    (hb_pos : 0 < ∫ y, (1 - stripF K s hs i y) ∂(cubeProb (m + 1)))
    (hb_le : ∫ y, (1 - stripF K s hs i y) ∂(cubeProb (m + 1)) ≤ 1 / 2) :
    let b : ℝ := ∫ y, (1 - stripF K s hs i y) ∂(cubeProb (m + 1));
    -2 * C_lc * C_bm ^ 2 * b ^ 2 * Real.log (Real.exp 1 / b) ≤
      ∫ y, totalScore y * (1 - stripF K s hs i y) ∂(cubeProb (m + 1)) := by
  intro b
  obtain ⟨_, _, hFm, hFbd, _, _, hFlc⟩ := stripF_props hK hs i hsi
  haveI := cubeProb_isProbabilityMeasure (m + 1)
  have hF_int : Integrable (stripF K s hs i) (cubeProb (m + 1)) :=
    Integrable.of_bound hFm.aestronglyMeasurable 1 (by
      filter_upwards [ae_cubeProb_mem (m + 1)] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (hFbd y hy).1]; exact (hFbd y hy).2)
  have hF_mean : (∫ y, stripF K s hs i y ∂(cubeProb (m + 1))) = 1 - b := by
    have h1 : b = (∫ _y : Space (m + 1), (1 : ℝ) ∂(cubeProb (m + 1))) -
        ∫ y, stripF K s hs i y ∂(cubeProb (m + 1)) :=
      integral_sub (integrable_const 1) hF_int
    rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at h1
    linarith
  have hF_pos : 0 < ∫ y, stripF K s hs i y ∂(cubeProb (m + 1)) := by linarith
  have hlc_bound := hLC (stripF K s hs i) (fun y hy => (hFbd y hy).1) hFm hFlc hF_int hF_pos
  have hS_eq : (∫ y, totalScore y * (1 - stripF K s hs i y) ∂(cubeProb (m + 1))) =
      -(∫ y, totalScore y * stripF K s hs i y ∂(cubeProb (m + 1))) := by
    have htot_int : Integrable (totalScore (n := m + 1)) (cubeProb (m + 1)) :=
      integrable_continuous_cubeProb (by unfold totalScore coordScore; fun_prop)
    have hmul_int : Integrable (fun y => totalScore y * stripF K s hs i y) (cubeProb (m + 1)) :=
      Integrable.of_bound ((by unfold totalScore coordScore; fun_prop : Continuous (totalScore (n := m + 1))).measurable.mul hFm).aestronglyMeasurable
        (3 * ((m + 1 : ℕ) : ℝ)) (by
          filter_upwards [ae_cubeProb_mem (m + 1)] with y hy
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hFbd y hy).1]
          have htot_bd : |totalScore y| ≤ 3 * ((m + 1 : ℕ) : ℝ) := by
            unfold totalScore
            calc |∑ k : Fin (m + 1), coordScore k y|
                ≤ ∑ k : Fin (m + 1), |coordScore k y| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _k : Fin (m + 1), (3 : ℝ) := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  have hyk : |y k| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 1) ▸ hy) k (mem_univ k))
                  have hyk2 : (y k) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (y k)]
                  unfold coordScore; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y k)]
              _ = 3 * ((m + 1 : ℕ) : ℝ) := by simp [Finset.sum_const, mul_comm]
          exact mul_le_of_le_one_right (abs_nonneg _) (hFbd y hy).2 |> fun h => h.trans htot_bd)
    have hfun : (fun y => totalScore y * (1 - stripF K s hs i y)) =
        fun y => totalScore y - totalScore y * stripF K s hs i y := by ext y; ring
    rw [hfun, integral_sub htot_int hmul_int, integral_totalScore_cubeProb_zero (m + 1), zero_sub]
  have hmom_eq : ∀ k : Fin (m + 1),
      (∫ y, y k * stripF K s hs i y ∂(cubeProb (m + 1))) ^ 2 =
        (∫ y, y k * (1 - stripF K s hs i y) ∂(cubeProb (m + 1))) ^ 2 := by
    intro k
    have hyk_int : Integrable (fun y : Space (m + 1) => y k) (cubeProb (m + 1)) :=
      integrable_continuous_cubeProb (continuous_apply k)
    have hykF_int : Integrable (fun y : Space (m + 1) => y k * stripF K s hs i y) (cubeProb (m + 1)) :=
      Integrable.of_bound ((continuous_apply k).measurable.mul hFm).aestronglyMeasurable 1 (by
        filter_upwards [ae_cubeProb_mem (m + 1)] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hFbd y hy).1]
        have hyk : |y k| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 1) ▸ hy) k (mem_univ k))
        nlinarith [abs_nonneg (y k), (hFbd y hy).2])
    have hyk_zero : (∫ y : Space (m + 1), y k ∂(cubeProb (m + 1))) = 0 := by
      have h := integral_cubeProb_linear_zero (Pi.single k (1 : ℝ))
      simpa [Pi.single_apply] using h
    have hsub_eq : (∫ y, y k * (1 - stripF K s hs i y) ∂(cubeProb (m + 1))) =
        -(∫ y, y k * stripF K s hs i y ∂(cubeProb (m + 1))) := by
      have hfun : (fun y : Space (m + 1) => y k * (1 - stripF K s hs i y)) =
          fun y => y k - y k * stripF K s hs i y := by ext y; ring
      rw [hfun, integral_sub hyk_int hykF_int, hyk_zero, zero_sub]
    rw [hsub_eq, neg_sq]
  have hbm_bound := hBM (fun y => 1 - stripF K s hs i y) (measurable_const.sub hFm)
    (fun y hy => ⟨by linarith [(hFbd y hy).2], by linarith [(hFbd y hy).1]⟩) hb_pos
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 / b) := by
    apply Real.log_nonneg
    rw [one_le_div hb_pos]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsum_le : ∑ k : Fin (m + 1), (∫ y, y k * stripF K s hs i y ∂(cubeProb (m + 1))) ^ 2 ≤
      C_bm ^ 2 * b ^ 2 * Real.log (Real.exp 1 / b) := by
    simp_rw [hmom_eq]
    calc ∑ k : Fin (m + 1), (∫ y, y k * (1 - stripF K s hs i y) ∂(cubeProb (m + 1))) ^ 2
        ≤ (C_bm * b * Real.sqrt (Real.log (Real.exp 1 / b))) ^ 2 := hbm_bound
      _ = C_bm ^ 2 * b ^ 2 * (Real.sqrt (Real.log (Real.exp 1 / b))) ^ 2 := by ring
      _ = C_bm ^ 2 * b ^ 2 * Real.log (Real.exp 1 / b) := by rw [Real.sq_sqrt hlog_nn]
  rw [hS_eq]
  have h1 : -2 * C_lc * C_bm ^ 2 * b ^ 2 * Real.log (Real.exp 1 / b) ≤
      -C_lc * (∑ k : Fin (m + 1), (∫ y, y k * stripF K s hs i y ∂(cubeProb (m + 1))) ^ 2) /
        (∫ y, stripF K s hs i y ∂(cubeProb (m + 1))) := by
    rw [hF_mean, le_div_iff₀ (by linarith : 0 < 1 - b)]
    have hnn : 0 ≤ C_bm ^ 2 * b ^ 2 * Real.log (Real.exp 1 / b) := by positivity
    have hmul1 : -C_lc * (C_bm ^ 2 * b ^ 2 * Real.log (Real.exp 1 / b)) ≤
        -C_lc * (∑ k : Fin (m + 1), (∫ y, y k * stripF K s hs i y ∂(cubeProb (m + 1))) ^ 2) := by
      nlinarith
    have hb_half : (1 / 2 : ℝ) ≤ 1 - b := by linarith
    have hnn2 : 0 ≤ C_lc * (C_bm ^ 2 * b ^ 2 * Real.log (Real.exp 1 / b)) := mul_nonneg hC_lc.le hnn
    have hmul2 : -2 * C_lc * C_bm ^ 2 * b ^ 2 * Real.log (Real.exp 1 / b) * (1 - b) ≤
        -C_lc * (C_bm ^ 2 * b ^ 2 * Real.log (Real.exp 1 / b)) := by nlinarith
    linarith
  exact h1.trans hlc_bound

/-! ### Section 3G: Row location (`eq:rowlocation`) and Lemma 8.1 (`lem_rows`) -/

private lemma cubeProb_real_neg_preimage {n : ℕ} (S : Set (Space n)) :
    (cubeProb n).real (Neg.neg ⁻¹' S) = (cubeProb n).real S := by
  have hQneg : Neg.neg ⁻¹' cube n = cube n := by
    ext x; simp only [mem_preimage]
    exact ⟨fun h => by simpa using (Witnesses.cube_symmBody n).symm (-x) h,
      (Witnesses.cube_symmBody n).symm x⟩
  unfold Measure.real cubeProb
  rw [smul_apply, smul_apply,
    Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
    Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet]
  have hinter : Neg.neg ⁻¹' S ∩ cube n = Neg.neg ⁻¹' (S ∩ cube n) := by
    ext x; simp only [mem_inter_iff, mem_preimage]
    have hQ : -x ∈ cube n ↔ x ∈ cube n :=
      ⟨fun h => by simpa using (Witnesses.cube_symmBody n).symm (-x) h,
       (Witnesses.cube_symmBody n).symm x⟩
    tauto
  rw [hinter, Measure.measure_preimage_neg]

private lemma setIntegral_neg_preimage_cubeProb {n : ℕ} (S : Set (Space n))
    (hSm : MeasurableSet S) (f : Space n → ℝ) (heven : ∀ x, f (-x) = f x) :
    (∫ x in Neg.neg ⁻¹' S, f x ∂(cubeProb n)) = ∫ x in S, f x ∂(cubeProb n) := by
  rw [← integral_indicator (hSm.preimage measurable_neg), ← integral_indicator hSm]
  have hfun : (Neg.neg ⁻¹' S).indicator f = fun x => S.indicator f (-x) := by
    ext x
    by_cases hx : -x ∈ S
    · rw [indicator_of_mem (show x ∈ Neg.neg ⁻¹' S from hx), indicator_of_mem hx, heven x]
    · rw [indicator_of_notMem (show x ∉ Neg.neg ⁻¹' S from hx), indicator_of_notMem hx]
  rw [hfun, integral_neg_cubeProb]

private lemma volume_symmDiff_upper_Icc {u v : ℝ} :
    volume.real (({t ∈ Icc (-1 : ℝ) 1 | u < t} \ {t ∈ Icc (-1 : ℝ) 1 | v < t}) ∪
      ({t ∈ Icc (-1 : ℝ) 1 | v < t} \ {t ∈ Icc (-1 : ℝ) 1 | u < t})) ≤ |u - v| := by
  have hsub : (({t ∈ Icc (-1 : ℝ) 1 | u < t} \ {t ∈ Icc (-1 : ℝ) 1 | v < t}) ∪
      ({t ∈ Icc (-1 : ℝ) 1 | v < t} \ {t ∈ Icc (-1 : ℝ) 1 | u < t})) ⊆
      Icc (min u v) (max u v) := by
    rintro t (⟨⟨_, htu⟩, hnv⟩ | ⟨⟨_, htv⟩, hnu⟩)
    · have ht_le : t ≤ v := by
        by_contra hlt; push Not at hlt; exact hnv ⟨by assumption, hlt⟩
      exact ⟨(min_le_left u v).trans htu.le, ht_le.trans (le_max_right u v)⟩
    · have ht_le : t ≤ u := by
        by_contra hlt; push Not at hlt; exact hnu ⟨by assumption, hlt⟩
      exact ⟨(min_le_right u v).trans htv.le, ht_le.trans (le_max_left u v)⟩
  calc volume.real (({t ∈ Icc (-1 : ℝ) 1 | u < t} \ {t ∈ Icc (-1 : ℝ) 1 | v < t}) ∪
        ({t ∈ Icc (-1 : ℝ) 1 | v < t} \ {t ∈ Icc (-1 : ℝ) 1 | u < t}))
      ≤ volume.real (Icc (min u v) (max u v)) :=
        ENNReal.toReal_mono (by simp) (measure_mono hsub)
    _ = max u v - min u v := by
        rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr (min_le_max))]
    _ = |u - v| := by
        rcases le_total u v with h | h
        · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

private lemma volume_abs_violation_Icc {d u : ℝ} :
    volume.real {t ∈ Icc (-1 : ℝ) 1 | 1 - d < |t + u|} ≤ 2 * (|d| + |u|) := by
  have hsub : {t ∈ Icc (-1 : ℝ) 1 | 1 - d < |t + u|} ⊆
      Ioc (1 - d - u) 1 ∪ Ico (-1 : ℝ) (-1 + d - u) := by
    intro t ⟨htI, hgt⟩
    rcases lt_abs.mp hgt with h | h
    · exact Or.inl ⟨by linarith, htI.2⟩
    · exact Or.inr ⟨htI.1, by linarith⟩
  have hfin1 : volume (Ioc (1 - d - u) 1) < ∞ := by simp
  have hfin2 : volume (Ico (-1 : ℝ) (-1 + d - u)) < ∞ := by simp
  calc volume.real {t ∈ Icc (-1 : ℝ) 1 | 1 - d < |t + u|}
      ≤ volume.real (Ioc (1 - d - u) 1 ∪ Ico (-1 : ℝ) (-1 + d - u)) :=
        ENNReal.toReal_mono (measure_union_lt_top hfin1 hfin2).ne (measure_mono hsub)
    _ ≤ volume.real (Ioc (1 - d - u) 1) + volume.real (Ico (-1 : ℝ) (-1 + d - u)) :=
        measureReal_union_le _ _
    _ = max (d + u) 0 + max (d - u) 0 := by
        rw [Real.volume_real_Ioc, Real.volume_real_Ico]
        ring_nf
    _ ≤ (|d| + |u|) + (|d| + |u|) := by
        have h1 : max (d + u) 0 ≤ |d| + |u| :=
          max_le (by linarith [le_abs_self d, le_abs_self u]) (by positivity)
        have h2 : max (d - u) 0 ≤ |d| + |u| :=
          max_le (by linarith [le_abs_self d, neg_le_abs u]) (by positivity)
        linarith
    _ = 2 * (|d| + |u|) := by ring

set_option maxHeartbeats 800000 in
/-- Location bound (`eq:rowlocation`) for the symmetric difference between affine violation set `E_i`
and first-strip missing set `M_i`. -/
private lemma row_location_bound {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (hsub : K ⊆ cube (m + 2)) {s : Fin (m + 2) → ℝ}
    (hs_lo : ∀ j, 7 / 8 ≤ s j) (hs_hi : ∀ j, s j ≤ 1)
    (hL_le : ∑ j : Fin (m + 2), (1 - s j) ≤ 1 / 8)
    (i : Fin (m + 2)) (d₀ : ℝ) (β : Space (m + 1))
    (hs_pos : ∀ j, 0 < s j)
    (hcoeff : let ℓ := 1 - s i
      let b := if ℓ = 0 then 0 else ∫ y, (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1))
      |d₀| + Real.sqrt (sqNorm β) ≤ 62 * b) :
    let ℓ := 1 - s i
    let d := ℓ * d₀
    let α : Fin (m + 2) → ℝ := fun j =>
      if h : j = i then 0
      else ℓ * β ((succAboveEquiv i).symm ⟨j, h⟩) /
        stripScaleVec s i ((succAboveEquiv i).symm ⟨j, h⟩)
    let E : Set (Space (m + 2)) :=
      {x ∈ cube (m + 2) | 1 - d < |x i + ∑ j : Fin (m + 2), α j * x j|}
    let M : Set (Space (m + 2)) :=
      {x ∈ cube (m + 2) | (∀ j : Fin (m + 2), j < i → |x j| ≤ s j) ∧ s i < |x i|} \ K
    let b := if ℓ = 0 then 0 else ∫ y, (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1))
    let ε := if ℓ = 0 then 0
      else ∫ y, |(1 - stripF K s hs_pos i y) - (d₀ + ∑ k : Fin (m + 1), β k * y k)| ∂(cubeProb (m + 1))
    let L := ∑ j : Fin (m + 2), (1 - s j)
    (cubeProb (m + 2)).real ((E \ M) ∪ (M \ E)) ≤
      stripWeight s i * ℓ * ε + ℓ * missingFrac K + 250 * Real.sqrt L * ℓ * b := by
  intro ℓ d α E M b ε L
  have hℓ_nn : 0 ≤ ℓ := sub_nonneg.mpr (hs_hi i)
  rcases eq_or_lt_of_le hℓ_nn with hℓ0 | hℓ_pos
  · have hsi1 : s i = 1 := by dsimp only [ℓ] at hℓ0; linarith
    have hd0 : d = 0 := by dsimp only [d]; rw [← hℓ0, zero_mul]
    have hα0 : ∀ j, α j = 0 := fun j => by
      dsimp only [α]; split_ifs
      · rfl
      · rw [← hℓ0]; ring
    have hE_emp : E = ∅ := by
      ext x; simp only [E, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hxQ, hgt⟩
      have hxi : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 2) ▸ hxQ) i (mem_univ i))
      simp only [hd0, hα0, zero_mul, Finset.sum_const_zero, add_zero, sub_zero] at hgt
      linarith
    have hM_emp : M = ∅ := by
      ext x; simp only [M, mem_diff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨⟨hxQ, _, hgt⟩, _⟩
      have hxi : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 2) ▸ hxQ) i (mem_univ i))
      rw [hsi1] at hgt; linarith
    rw [hE_emp, hM_emp]; simp [← hℓ0]
  have hsi_lt : s i < 1 := by dsimp only [ℓ] at hℓ_pos; linarith
  have hb_eq : b = ∫ y, (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1)) := by
    dsimp only [b]; rw [if_neg hℓ_pos.ne']
  have hε_eq : ε = ∫ y, |(1 - stripF K s hs_pos i y) - (d₀ + ∑ k : Fin (m + 1), β k * y k)| ∂(cubeProb (m + 1)) := by
    dsimp only [ε]; rw [if_neg hℓ_pos.ne']
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hs_hi j)
  obtain ⟨_, _, hFm, hFbd, _, _, _⟩ := stripF_props hK.toConvexBody hs_pos i hsi_lt
  have hb_nn : 0 ≤ b := by
    rw [hb_eq]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_cubeProb_mem (m + 1)] with y hy
    show 0 ≤ 1 - stripF K s hs_pos i y
    linarith [(hFbd y hy).2]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
  let φ : Frame (m + 1) := diagFrame (stripScaleVec s i) (stripScaleVec_pos hs_pos i)
  have hφ_det : φ.det.val = stripWeight s i := diagFrame_det _ _
  have hw_pos : 0 < stripWeight s i := Finset.prod_pos fun k _ => stripScaleVec_pos hs_pos i k
  have hw_ge : 1 - L ≤ stripWeight s i := (stripWeight_bounds (fun j => (hs_pos j).le) hs_hi i).1
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  have hQm : MeasurableSet (cube (m + 2)) :=
    (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet
  have hQ1m : MeasurableSet (cube (m + 1)) :=
    (Witnesses.cube_symmBody (m + 1)).compact.isClosed.measurableSet
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  -- Define G = {x ∈ Q_{m+2} | ∀ j < i, |x j| ≤ s j}
  let G : Set (Space (m + 2)) := {x ∈ cube (m + 2) | ∀ j : Fin (m + 2), j < i → |x j| ≤ s j}
  have hGm : MeasurableSet G := by
    have hG_eq : G = cube (m + 2) ∩
        ⋂ j : Fin (m + 2), ⋂ _ : j < i, {x : Space (m + 2) | |x j| ≤ s j} := by
      ext x; simp only [G, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [hG_eq]
    exact hQm.inter (MeasurableSet.iInter fun j : Fin (m + 2) => MeasurableSet.iInter fun _ : j < i =>
      measurableSet_le (continuous_abs.comp (continuous_apply j)).measurable measurable_const)
  have hEm : MeasurableSet E :=
    hQm.inter (measurableSet_lt measurable_const (by fun_prop : Continuous fun x : Space (m + 2) =>
      |x i + ∑ j : Fin (m + 2), α j * x j|).measurable)
  have hMm : MeasurableSet M := by
    have hM_eq : M = (G ∩ {x : Space (m + 2) | s i < |x i|}) \ K := by
      ext x; simp only [M, G, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [hM_eq]
    exact (hGm.inter (measurableSet_lt measurable_const (continuous_abs.comp (continuous_apply i)).measurable)).diff hKm
  have hM_sub_G : M ⊆ G := fun x hx => ⟨hx.1.1, hx.1.2.1⟩
  have hsplit_G : ((E \ M) ∪ (M \ E)) ⊆ (((E \ M) ∪ (M \ E)) ∩ G) ∪ (E \ G) := by
    intro x hx
    by_cases hxG : x ∈ G
    · exact Or.inl ⟨hx, hxG⟩
    · rcases hx with ⟨hxE, _⟩ | ⟨hxM, _⟩
      · exact Or.inr ⟨hxE, hxG⟩
      · exact absurd (hM_sub_G hxM) hxG
  have hprob_split : (cubeProb (m + 2)).real ((E \ M) ∪ (M \ E)) ≤
      (cubeProb (m + 2)).real (((E \ M) ∪ (M \ E)) ∩ G) + (cubeProb (m + 2)).real (E \ G) := by
    haveI := cubeProb_isProbabilityMeasure (m + 2)
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsplit_G)).trans
      (measureReal_union_le _ _)
  -- Helper: α_i · (e.symm (t, z)) = ∑ k, α (i.succAbove k) * z k
  have hα_succ : ∀ k : Fin (m + 1),
      α (i.succAbove k) = ℓ * β k / stripScaleVec s i k := by
    intro k
    dsimp only [α]
    rw [dif_neg (i.succAbove_ne k)]
    have hk : (succAboveEquiv i).symm ⟨i.succAbove k, i.succAbove_ne k⟩ = k :=
      (succAboveEquiv i).symm_apply_apply k
    rw [hk]
  have hα_dot : ∀ (t : ℝ) (z : Space (m + 1)),
      ∑ j : Fin (m + 2), α j * e.symm (t, z) j = ∑ k : Fin (m + 1), α (i.succAbove k) * z k := by
    intro t z
    rw [Fin.sum_univ_succAbove _ i]
    have hαi : α i = 0 := by dsimp only [α]; rw [dif_pos rfl]
    rw [hαi, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [e]
  have hα_phi : ∀ (t : ℝ) (y : Space (m + 1)),
      d + ∑ j : Fin (m + 2), α j * e.symm (t, φ y) j = ℓ * (d₀ + ∑ k : Fin (m + 1), β k * y k) := by
    intro t y
    rw [hα_dot t (φ y), mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hα_succ k]
    have hφy : φ y k = stripScaleVec s i k * y k := rfl
    rw [hφy]
    have hpos := stripScaleVec_pos hs_pos i k
    field_simp [hpos.ne']
  -- PART 1: Outside G, (cubeProb (m+2)).real (E \ G) ≤ 250 * √L * ℓ * b
  have hout_G : (cubeProb (m + 2)).real (E \ G) ≤ 250 * Real.sqrt L * ℓ * b := by
    set Out : Set (Space (m + 1)) := cube (m + 1) \ (φ '' cube (m + 1))
    have hOut_m : MeasurableSet Out :=
      hQ1m.diff (convexBody_image_frame (Witnesses.cube_symmBody (m + 1)).toConvexBody φ).compact.isClosed.measurableSet
    have hpre_EG : ∀ (t : ℝ) (z : Space (m + 1)),
        e.symm (t, z) ∈ E \ G ↔
          z ∈ Out ∧ t ∈ Icc (-1 : ℝ) 1 ∧ 1 - d < |t + ∑ k : Fin (m + 1), α (i.succAbove k) * z k| := by
      intro t z
      have hG_iff : e.symm (t, z) ∈ G ↔ t ∈ Icc (-1 : ℝ) 1 ∧ z ∈ φ '' cube (m + 1) := by
        rw [diagFrame_image_cube]
        have he_i : e.symm (t, z) i = t := by simp [e]
        have he_s : ∀ k, e.symm (t, z) (i.succAbove k) = z k := fun k => by simp [e]
        simp only [G, mem_ofPred_eq, Witnesses.cube_eq_pi, mem_univ_pi]
        constructor
        · rintro ⟨hQ, hprev⟩
          have hQi := hQ i; rw [he_i] at hQi
          refine ⟨hQi, fun k => ?_⟩
          unfold stripScaleVec; split_ifs with hlt
          · simpa [he_s k] using hprev (i.succAbove k) hlt
          · exact abs_le.mpr (by simpa [he_s k] using hQ (i.succAbove k))
        · rintro ⟨htI, hz⟩
          refine ⟨fun r => ?_, fun j hj => ?_⟩
          · by_cases hri : r = i
            · subst hri; rwa [he_i]
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri
              rw [he_s k]
              have hzk := hz k; unfold stripScaleVec at hzk; split_ifs at hzk with hlt
              · exact abs_le.mp (hzk.trans (hs_hi _))
              · exact abs_le.mp hzk
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt hj)
            rw [he_s k]; simpa [stripScaleVec, hj] using hz k
      have hQ_iff : e.symm (t, z) ∈ cube (m + 2) ↔ t ∈ Icc (-1 : ℝ) 1 ∧ z ∈ cube (m + 1) := by
        simp only [Witnesses.cube_eq_pi, mem_univ_pi]
        constructor
        · intro hQ
          refine ⟨by simpa [e] using hQ i, fun k => by simpa [e] using hQ (i.succAbove k)⟩
        · rintro ⟨htI, hzQ⟩ r
          by_cases hri : r = i
          · subst hri; simpa [e] using htI
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri; simpa [e] using hzQ k
      simp only [mem_diff, E, mem_ofPred_eq, hQ_iff, hG_iff, hα_dot, Out]
      have he_i : e.symm (t, z) i = t := by simp [e]
      rw [he_i]; tauto
    -- Express (cubeProb (m+2)).real (E \ G) by Tonelli/Fubini
    have hvol_EG : (cubeProb (m + 2)).real (E \ G) ≤
        ∫ z, Out.indicator (fun z => |d| + |∑ k : Fin (m + 1), α (i.succAbove k) * z k|) z ∂(cubeProb (m + 1)) := by
      have hsubQ : E \ G ⊆ cube (m + 2) := sdiff_subset.trans fun _ hx => hx.1
      rw [cubeProb_real_eq hsubQ]
      have hEG_vol : volume (E \ G) = ∫⁻ x, (E \ G).indicator (fun _ => (1 : ℝ≥0∞)) x := by
        rw [lintegral_indicator (hEm.diff hGm), lintegral_one, Measure.restrict_apply_univ]
      rw [vol, Measure.real, hEG_vol, ← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding,
        Measure.volume_eq_prod,
        lintegral_prod_symm (fun p : ℝ × Space (m + 1) => (E \ G).indicator (fun _ => (1 : ℝ≥0∞)) (e.symm p))
          ((measurable_const.indicator (hEm.diff hGm)).comp e.symm.measurable).aemeasurable]
      have hinner_le : ∀ z : Space (m + 1),
          (∫⁻ t : ℝ, (E \ G).indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (t, z))) ≤
            ENNReal.ofReal (Out.indicator (fun z => 2 * (|d| + |∑ k : Fin (m + 1), α (i.succAbove k) * z k|)) z) := by
        intro z
        by_cases hz : z ∈ Out
        · rw [indicator_of_mem hz]
          set Fz : Set ℝ := {t ∈ Icc (-1 : ℝ) 1 | 1 - d < |t + ∑ k : Fin (m + 1), α (i.succAbove k) * z k|}
          have hFzm : MeasurableSet Fz :=
            measurableSet_Icc.inter (measurableSet_lt measurable_const
              (continuous_abs.comp (continuous_id.add continuous_const)).measurable)
          have hfun : (fun t : ℝ => (E \ G).indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (t, z))) =
              Fz.indicator (fun _ => (1 : ℝ≥0∞)) := by
            ext t
            by_cases ht : t ∈ Fz
            · rw [indicator_of_mem ((hpre_EG t z).mpr ⟨hz, ht.1, ht.2⟩), indicator_of_mem ht]
            · rw [indicator_of_notMem (fun h => ht ⟨((hpre_EG t z).mp h).2.1, ((hpre_EG t z).mp h).2.2⟩),
                indicator_of_notMem ht]
          rw [hfun, lintegral_indicator hFzm, lintegral_one, Measure.restrict_apply_univ]
          have hFz_fin : volume Fz ≠ ∞ :=
            ((measure_mono (fun _ ht => ht.1 : Fz ⊆ Icc (-1 : ℝ) 1)).trans_lt (by simp)).ne
          rw [← ENNReal.ofReal_toReal hFz_fin]
          exact ENNReal.ofReal_le_ofReal volume_abs_violation_Icc
        · rw [indicator_of_notMem hz, ENNReal.ofReal_zero]
          have hfun : (fun t : ℝ => (E \ G).indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (t, z))) = fun _ => 0 := by
            ext t; rw [indicator_of_notMem (fun h => hz ((hpre_EG t z).mp h).1)]
          rw [hfun, lintegral_zero]
      have hlint_le : (∫⁻ z : Space (m + 1), ∫⁻ t : ℝ, (E \ G).indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (t, z))) ≤
          ∫⁻ z : Space (m + 1), ENNReal.ofReal (Out.indicator
            (fun z => 2 * (|d| + |∑ k : Fin (m + 1), α (i.succAbove k) * z k|)) z) :=
        lintegral_mono hinner_le
      have hrhs_int : Integrable (Out.indicator (fun z => 2 * (|d| + |∑ k : Fin (m + 1), α (i.succAbove k) * z k|))) volume := by
        rw [integrable_indicator_iff hOut_m]
        exact ((by fun_prop : Continuous fun z : Space (m + 1) =>
          2 * (|d| + |∑ k : Fin (m + 1), α (i.succAbove k) * z k|)).continuousOn.integrableOn_compact
          (Witnesses.cube_symmBody (m + 1)).compact).mono_set sdiff_subset
      have hrhs_eq : (∫⁻ z : Space (m + 1), ENNReal.ofReal (Out.indicator
          (fun z => 2 * (|d| + |∑ k : Fin (m + 1), α (i.succAbove k) * z k|)) z)).toReal =
          ∫ z : Space (m + 1), Out.indicator
            (fun z => 2 * (|d| + |∑ k : Fin (m + 1), α (i.succAbove k) * z k|)) z :=
        (integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun z => by
            by_cases hz : z ∈ Out
            · show 0 ≤ Out.indicator _ z; rw [indicator_of_mem hz]; positivity
            · show 0 ≤ Out.indicator _ z; rw [indicator_of_notMem hz])
          hrhs_int.aestronglyMeasurable).symm
      have hrhs_fin : (∫⁻ z : Space (m + 1), ENNReal.ofReal (Out.indicator
          (fun z => 2 * (|d| + |∑ k : Fin (m + 1), α (i.succAbove k) * z k|)) z)) ≠ ∞ := by
        have h := hrhs_int.2
        rw [HasFiniteIntegral] at h
        refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun z => ?_) h)
        rw [Real.eNorm_eq_ofReal (by
          by_cases hz : z ∈ Out
          · rw [indicator_of_mem hz]; positivity
          · rw [indicator_of_notMem hz])]
      have htoR_le := ENNReal.toReal_mono hrhs_fin hlint_le
      rw [hrhs_eq] at htoR_le
      have hrhs_prob : (∫ z : Space (m + 1), Out.indicator
          (fun z => 2 * (|d| + |∑ k : Fin (m + 1), α (i.succAbove k) * z k|)) z) / (2 : ℝ) ^ (m + 2) =
          ∫ z : Space (m + 1), Out.indicator
            (fun z => |d| + |∑ k : Fin (m + 1), α (i.succAbove k) * z k|) z ∂(cubeProb (m + 1)) := by
        rw [cubeProb, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
          ENNReal.toReal_ofNat, smul_eq_mul, ← integral_indicator hQ1m]
        have hfun : (fun z : Space (m + 1) => Out.indicator
            (fun z => 2 * (|d| + |∑ k : Fin (m + 1), α (i.succAbove k) * z k|)) z) =
            fun z => 2 * (cube (m + 1)).indicator
              (Out.indicator fun z => |d| + |∑ k : Fin (m + 1), α (i.succAbove k) * z k|) z := by
          ext z
          by_cases hz : z ∈ Out
          · rw [indicator_of_mem hz, indicator_of_mem hz.1, indicator_of_mem hz]
          · by_cases hzQ : z ∈ cube (m + 1) <;> simp [hz, hzQ]
        rw [hfun, integral_const_mul, pow_succ]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
        field_simp [h2pos.ne']
      calc (∫⁻ z : Space (m + 1), ∫⁻ t : ℝ, (E \ G).indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (t, z))).toReal /
            (2 : ℝ) ^ (m + 2)
          ≤ (∫ z : Space (m + 1), Out.indicator
              (fun z => 2 * (|d| + |∑ k : Fin (m + 1), α (i.succAbove k) * z k|)) z) / (2 : ℝ) ^ (m + 2) :=
            div_le_div_of_nonneg_right htoR_le (by positivity)
        _ = ∫ z : Space (m + 1), Out.indicator
              (fun z => |d| + |∑ k : Fin (m + 1), α (i.succAbove k) * z k|) z ∂(cubeProb (m + 1)) :=
            hrhs_prob
    -- Cauchy–Schwarz on cubeProb (m + 1)
    let g_out : Space (m + 1) → ℝ := fun z => |d| + |∑ k : Fin (m + 1), α (i.succAbove k) * z k|
    have hg_cont : Continuous g_out := by unfold g_out; fun_prop
    have hcs := cauchy_schwarz_integral (μ := cubeProb (m + 1))
      (f := Out.indicator fun _ => (1 : ℝ)) (g := g_out)
      (by
        have hsq : (fun z => (Out.indicator (fun _ => (1 : ℝ)) z) ^ 2) = Out.indicator fun _ => (1 : ℝ) := by
          ext z; by_cases hz : z ∈ Out <;> simp [hz]
        rw [hsq]; exact (integrable_const 1).indicator hOut_m)
      (integrable_continuous_cubeProb (hg_cont.pow 2))
      (by
        have hmul : (fun z => Out.indicator (fun _ => (1 : ℝ)) z * g_out z) = Out.indicator g_out := by
          ext z; by_cases hz : z ∈ Out <;> simp [hz]
        rw [hmul]; exact (integrable_continuous_cubeProb hg_cont).indicator hOut_m)
    have hmul_eq : (fun z => Out.indicator (fun _ => (1 : ℝ)) z * g_out z) = Out.indicator g_out := by
      ext z; by_cases hz : z ∈ Out <;> simp [hz]
    have h1_val : (∫ z, (Out.indicator (fun _ => (1 : ℝ)) z) ^ 2 ∂(cubeProb (m + 1))) =
        (cubeProb (m + 1)).real Out := by
      have hsq : (fun z => (Out.indicator (fun _ => (1 : ℝ)) z) ^ 2) = Out.indicator fun _ => (1 : ℝ) := by
        ext z; by_cases hz : z ∈ Out <;> simp [hz]
      rw [hsq, integral_indicator hOut_m, setIntegral_const, smul_eq_mul, mul_one]
    rw [hmul_eq, h1_val] at hcs
    have hOut_prob : (cubeProb (m + 1)).real Out ≤ L := by
      have hφQ_sub : φ '' cube (m + 1) ⊆ cube (m + 1) := by
        intro z hz; dsimp only [φ] at hz; rw [diagFrame_image_cube] at hz
        rw [Witnesses.cube_eq_pi, mem_univ_pi]
        intro k
        have hle1 : stripScaleVec s i k ≤ 1 := by
          unfold stripScaleVec; split_ifs; exact hs_hi _; exact le_rfl
        exact abs_le.mp ((hz k).trans hle1)
      have hφQ_m : MeasurableSet (φ '' cube (m + 1)) :=
        (convexBody_image_frame (Witnesses.cube_symmBody (m + 1)).toConvexBody φ).compact.isClosed.measurableSet
      have hsplit := measure_inter_add_sdiff (cube (m + 1)) hφQ_m (μ := volume)
      rw [inter_eq_right.mpr hφQ_sub] at hsplit
      have hQfin : volume (cube (m + 1)) < ∞ :=
        (Witnesses.cube_symmBody (m + 1)).compact.measure_lt_top
      have htoR : vol (φ '' cube (m + 1)) + vol Out = (2 : ℝ) ^ (m + 1) := by
        rw [← Witnesses.vol_cube (m + 1)]; unfold vol Measure.real
        rw [← ENNReal.toReal_add ((measure_mono hφQ_sub).trans_lt hQfin).ne
          ((measure_mono sdiff_subset).trans_lt hQfin).ne, hsplit]
      have hvol_φ : vol (φ '' cube (m + 1)) = stripWeight s i * (2 : ℝ) ^ (m + 1) := by
        rw [vol_image_frame, hφ_det, abs_of_pos hw_pos, Witnesses.vol_cube]
      rw [hvol_φ] at htoR
      rw [cubeProb_real_eq sdiff_subset]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      have hEq : vol Out / (2 : ℝ) ^ (m + 1) = 1 - stripWeight s i := by
        field_simp [h2pos.ne']; linarith
      rw [hEq]; linarith
    have hg2_le : (∫ z, g_out z ^ 2 ∂(cubeProb (m + 1))) ≤ (250 * ℓ * b) ^ 2 := by
      have hpt : ∀ z : Space (m + 1),
          g_out z ^ 2 ≤ 2 * d ^ 2 + 2 * (∑ k : Fin (m + 1), α (i.succAbove k) * z k) ^ 2 := by
        intro z; dsimp only [g_out]
        have h1 : (|d| + |∑ k, α (i.succAbove k) * z k|) ^ 2 ≤
            2 * |d| ^ 2 + 2 * |∑ k, α (i.succAbove k) * z k| ^ 2 := by
          nlinarith [sq_nonneg (|d| - |∑ k, α (i.succAbove k) * z k|)]
        rwa [sq_abs, sq_abs] at h1
      haveI := cubeProb_isProbabilityMeasure (m + 1)
      have h2_int : Integrable (fun z : Space (m + 1) =>
          2 * (∑ k : Fin (m + 1), α (i.succAbove k) * z k) ^ 2) (cubeProb (m + 1)) :=
        integrable_continuous_cubeProb (by fun_prop)
      have hsum_int : Integrable (fun z : Space (m + 1) =>
          2 * d ^ 2 + 2 * (∑ k : Fin (m + 1), α (i.succAbove k) * z k) ^ 2) (cubeProb (m + 1)) :=
        (integrable_const (2 * d ^ 2)).add h2_int
      have hint := integral_mono (integrable_continuous_cubeProb (hg_cont.pow 2)) hsum_int hpt
      rw [integral_add (integrable_const (2 * d ^ 2)) h2_int,
        integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
        integral_const_mul, linear_form_sq_moment_cube] at hint
      have hα_sq : sqNorm (fun k : Fin (m + 1) => α (i.succAbove k)) ≤ 4 * ℓ ^ 2 * sqNorm β := by
        change ∑ k : Fin (m + 1), (α (i.succAbove k)) ^ 2 ≤ 4 * ℓ ^ 2 * ∑ k : Fin (m + 1), (β k) ^ 2
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hα_succ k]
        have hsc_ge : (1 / 2 : ℝ) ≤ stripScaleVec s i k := by
          unfold stripScaleVec; split_ifs; linarith [hs_lo (i.succAbove k)]; norm_num
        have hsc_pos : 0 < stripScaleVec s i k := by linarith
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hsc_pos)]
        have hsq_ge : (1 / 4 : ℝ) ≤ (stripScaleVec s i k) ^ 2 := by nlinarith
        calc (ℓ * β k) ^ 2 = 4 * (ℓ ^ 2 * (β k) ^ 2) * (1 / 4) := by ring
          _ ≤ 4 * (ℓ ^ 2 * (β k) ^ 2) * (stripScaleVec s i k) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_ge (by positivity)
          _ = 4 * ℓ ^ 2 * (β k) ^ 2 * (stripScaleVec s i k) ^ 2 := by ring
      have hd_bd : |d| ≤ 62 * ℓ * b := by
        dsimp only [d]; rw [abs_mul, abs_of_pos hℓ_pos]
        have h1 : |d₀| ≤ 62 * b := by
          have := Real.sqrt_nonneg (sqNorm β); linarith [hcoeff]
        nlinarith
      have hβ_bd : Real.sqrt (sqNorm β) ≤ 62 * b := by linarith [hcoeff, abs_nonneg d₀]
      have hβ_sq : sqNorm β ≤ (62 * b) ^ 2 := by
        have hsq_nn : 0 ≤ sqNorm β := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [← Real.sq_sqrt hsq_nn]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hβ_bd 2
      have hd_sq : d ^ 2 ≤ (62 * ℓ * b) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd_bd 2
      have hα_bd : sqNorm (fun k : Fin (m + 1) => α (i.succAbove k)) ≤ 4 * (62 * ℓ * b) ^ 2 := by
        calc sqNorm (fun k : Fin (m + 1) => α (i.succAbove k)) ≤ 4 * ℓ ^ 2 * sqNorm β := hα_sq
          _ ≤ 4 * ℓ ^ 2 * (62 * b) ^ 2 := mul_le_mul_of_nonneg_left hβ_sq (by positivity)
          _ = 4 * (62 * ℓ * b) ^ 2 := by ring
      have h1 : 2 * d ^ 2 + 2 * (sqNorm (fun k : Fin (m + 1) => α (i.succAbove k)) / 3) ≤
          (250 * ℓ * b) ^ 2 := by
        have h2 : 2 * d ^ 2 + 2 * (sqNorm (fun k : Fin (m + 1) => α (i.succAbove k)) / 3) ≤
            (14 / 3 : ℝ) * (62 * ℓ * b) ^ 2 := by linarith
        have h3 : (14 / 3 : ℝ) * (62 * ℓ * b) ^ 2 ≤ (250 * ℓ * b) ^ 2 := by
          have hnn : 0 ≤ (ℓ * b) ^ 2 := sq_nonneg _
          nlinarith
        linarith
      have hint' : (∫ z : Space (m + 1), g_out z ^ 2 ∂(cubeProb (m + 1))) ≤
          2 * d ^ 2 + 2 * (sqNorm (fun k : Fin (m + 1) => α (i.succAbove k)) / 3) := hint
      linarith
    have hsq_le : (∫ z, Out.indicator g_out z ∂(cubeProb (m + 1))) ^ 2 ≤
        (250 * Real.sqrt L * ℓ * b) ^ 2 := by
      calc (∫ z, Out.indicator g_out z ∂(cubeProb (m + 1))) ^ 2
          ≤ (cubeProb (m + 1)).real Out * (∫ z, g_out z ^ 2 ∂(cubeProb (m + 1))) := hcs
        _ ≤ L * (250 * ℓ * b) ^ 2 :=
            mul_le_mul hOut_prob hg2_le (integral_nonneg fun _ => sq_nonneg _) hL_nn
        _ = (250 * Real.sqrt L * ℓ * b) ^ 2 := by
            rw [show (250 * Real.sqrt L * ℓ * b) ^ 2 = (Real.sqrt L) ^ 2 * (250 * ℓ * b) ^ 2 by ring,
              Real.sq_sqrt hL_nn]
    have hfinal : ∫ z, Out.indicator g_out z ∂(cubeProb (m + 1)) ≤ 250 * Real.sqrt L * ℓ * b := by
      have hnn : 0 ≤ 250 * Real.sqrt L * ℓ * b := by positivity
      rw [← Real.sqrt_sq hnn]
      exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hsq_le))
    exact hvol_EG.trans hfinal
  -- PART 2: Inside G, (cubeProb (m+2)).real (((E \ M) ∪ (M \ E)) ∩ G) ≤ w_i * ℓ * ε + ℓ * a
  have hin_G : (cubeProb (m + 2)).real (((E \ M) ∪ (M \ E)) ∩ G) ≤
      stripWeight s i * ℓ * ε + ℓ * missingFrac K := by
    let Epos : Set (Space (m + 2)) :=
      {x ∈ cube (m + 2) | 1 - d < x i + ∑ j : Fin (m + 2), α j * x j}
    let Eneg : Set (Space (m + 2)) :=
      {x ∈ cube (m + 2) | x i + ∑ j : Fin (m + 2), α j * x j < -(1 - d)}
    let Mpos : Set (Space (m + 2)) := {x ∈ G | s i < x i} \ K
    let Mneg : Set (Space (m + 2)) := {x ∈ G | x i < -s i} \ K
    have hE_union : E = Epos ∪ Eneg := by
      ext x; simp only [E, Epos, Eneg, mem_union, mem_ofPred_eq, lt_abs]
      constructor
      · rintro ⟨hQ, h1 | h2⟩
        · exact Or.inl ⟨hQ, h1⟩
        · exact Or.inr ⟨hQ, by linarith⟩
      · rintro (⟨hQ, h1⟩ | ⟨hQ, h2⟩)
        · exact ⟨hQ, Or.inl h1⟩
        · exact ⟨hQ, Or.inr (by linarith)⟩
    have hM_union : M = Mpos ∪ Mneg := by
      ext x; simp only [M, Mpos, Mneg, G, mem_union, mem_diff, mem_ofPred_eq, lt_abs]
      constructor
      · rintro ⟨⟨hQ, hprev, h1 | h2⟩, hK'⟩
        · exact Or.inl ⟨⟨⟨hQ, hprev⟩, h1⟩, hK'⟩
        · exact Or.inr ⟨⟨⟨hQ, hprev⟩, by linarith⟩, hK'⟩
      · rintro (⟨⟨⟨hQ, hprev⟩, h1⟩, hK'⟩ | ⟨⟨⟨hQ, hprev⟩, h2⟩, hK'⟩)
        · exact ⟨⟨hQ, hprev, Or.inl h1⟩, hK'⟩
        · exact ⟨⟨hQ, hprev, Or.inr (by linarith)⟩, hK'⟩
    have hsub_sym : ((E \ M) ∪ (M \ E)) ∩ G ⊆
        (((Epos \ Mpos) ∪ (Mpos \ Epos)) ∩ G) ∪ (((Eneg \ Mneg) ∪ (Mneg \ Eneg)) ∩ G) := by
      intro x hx
      rw [hE_union, hM_union] at hx
      rcases hx with ⟨(⟨h1 | h2, hnm⟩ | ⟨h1 | h2, hne⟩), hxG⟩
      · exact Or.inl ⟨Or.inl ⟨h1, fun h => hnm (Or.inl h)⟩, hxG⟩
      · exact Or.inr ⟨Or.inl ⟨h2, fun h => hnm (Or.inr h)⟩, hxG⟩
      · exact Or.inl ⟨Or.inr ⟨h1, fun h => hne (Or.inl h)⟩, hxG⟩
      · exact Or.inr ⟨Or.inr ⟨h2, fun h => hne (Or.inr h)⟩, hxG⟩
    have hneg_eq : (((Eneg \ Mneg) ∪ (Mneg \ Eneg)) ∩ G) =
        Neg.neg ⁻¹' (((Epos \ Mpos) ∪ (Mpos \ Epos)) ∩ G) := by
      ext x
      have hQneg : -x ∈ cube (m + 2) ↔ x ∈ cube (m + 2) :=
        ⟨fun h => by simpa using (Witnesses.cube_symmBody (m + 2)).symm (-x) h,
         (Witnesses.cube_symmBody (m + 2)).symm x⟩
      have hKneg : -x ∈ K ↔ x ∈ K :=
        ⟨fun h => by simpa using hK.symm (-x) h, hK.symm x⟩
      have hGneg : -x ∈ G ↔ x ∈ G := by
        simp only [G, mem_ofPred_eq, hQneg, Pi.neg_apply, abs_neg]
      have hEneg : x ∈ Eneg ↔ -x ∈ Epos := by
        simp only [Eneg, Epos, mem_ofPred_eq, hQneg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
        constructor <;> rintro ⟨hQ, h⟩ <;> exact ⟨hQ, by linarith⟩
      have hMneg : x ∈ Mneg ↔ -x ∈ Mpos := by
        simp only [Mneg, Mpos, mem_diff, mem_ofPred_eq, hGneg, hKneg, Pi.neg_apply]
        constructor <;> rintro ⟨⟨hG', h⟩, hK'⟩ <;> exact ⟨⟨hG', by linarith⟩, hK'⟩
      simp only [mem_inter_iff, mem_union, mem_diff, mem_preimage, hEneg, hMneg, hGneg]
    have hhalf_le : (cubeProb (m + 2)).real (((E \ M) ∪ (M \ E)) ∩ G) ≤
        2 * (cubeProb (m + 2)).real (((Epos \ Mpos) ∪ (Mpos \ Epos)) ∩ G) := by
      haveI := cubeProb_isProbabilityMeasure (m + 2)
      have h1 := (measureReal_mono (μ := cubeProb (m + 2)) hsub_sym).trans
        (measureReal_union_le _ _)
      rw [hneg_eq, cubeProb_real_neg_preimage] at h1
      linarith
    -- Now bound 2 * (cubeProb (m+2)).real (((Epos \ Mpos) ∪ (Mpos \ Epos)) ∩ G) via Fubini on G
    set Dpos : Set (Space (m + 2)) := ((Epos \ Mpos) ∪ (Mpos \ Epos)) ∩ G
    have hEpos_m : MeasurableSet Epos :=
      hQm.inter (measurableSet_lt measurable_const (by fun_prop : Continuous fun x : Space (m + 2) =>
        x i + ∑ j : Fin (m + 2), α j * x j).measurable)
    have hMpos_m : MeasurableSet Mpos :=
      (hGm.inter (measurableSet_lt measurable_const (continuous_apply i).measurable)).diff hKm
    have hDpos_m : MeasurableSet Dpos := ((hEpos_m.diff hMpos_m).union (hMpos_m.diff hEpos_m)).inter hGm
    have hDpos_sub : Dpos ⊆ cube (m + 2) := fun _ hx => hx.2.1
    -- For each y ∈ cube (m + 1), bound the 1D fiber volume of Dpos at z = φ y
    let bad0 : Set (Space (m + 1)) := {y ∈ cube (m + 1) | e.symm (0, φ y) ∉ K}
    have hbad0_m : MeasurableSet bad0 :=
      hQ1m.inter (hKm.preimage (e.symm.measurable.comp
        (measurable_const.prodMk φ.toLinearMap.continuous_of_finiteDimensional.measurable))).compl
    have hfiber_bound : ∀ y ∈ cube (m + 1),
        volume.real {t : ℝ | e.symm (t, φ y) ∈ Dpos} ≤
          ℓ * |(1 - stripF K s hs_pos i y) - (d₀ + ∑ k : Fin (m + 1), β k * y k)| +
          bad0.indicator (fun _ => ℓ) y := by
      intro y hyQ
      have hφy_G : ∀ t ∈ Icc (-1 : ℝ) 1, e.symm (t, φ y) ∈ G := by
        intro t htI
        have hyk : ∀ k, |y k| ≤ 1 := fun k =>
          abs_le.mpr ((Witnesses.cube_eq_pi (m + 1) ▸ hyQ) k (mem_univ k))
        refine ⟨?_, fun j hj => ?_⟩
        · rw [Witnesses.cube_eq_pi, mem_univ_pi]
          intro r; by_cases hri : r = i
          · subst hri; simpa [e] using htI
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri
            have he_s : e.symm (t, φ y) (i.succAbove k) = stripScaleVec s i k * y k := by simp [e, φ, diagFrame]
            rw [he_s, mem_Icc, ← abs_le, abs_mul, abs_of_pos (stripScaleVec_pos hs_pos i k)]
            have hle1 : stripScaleVec s i k ≤ 1 := by
              unfold stripScaleVec; split_ifs; exact hs_hi _; exact le_rfl
            nlinarith [hyk k, abs_nonneg (y k)]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt hj)
          have he_s : e.symm (t, φ y) (i.succAbove k) = s (i.succAbove k) * y k := by
            have h1 : e.symm (t, φ y) (i.succAbove k) = φ y k := by simp [e]
            rw [h1]; change stripScaleVec s i k * y k = _
            unfold stripScaleVec; rw [if_pos hj]
          rw [he_s, abs_mul, abs_of_pos (hs_pos _)]
          nlinarith [hyk k, hs_pos (i.succAbove k)]
      set h_y : ℝ := ℓ * (d₀ + ∑ k : Fin (m + 1), β k * y k)
      set g_y : ℝ := ℓ * (1 - stripF K s hs_pos i y)
      let FyE : Set ℝ := {t ∈ Icc (-1 : ℝ) 1 | 1 - h_y < t}
      let FyM : Set ℝ := {t ∈ Icc (-1 : ℝ) 1 | s i < t ∧ e.symm (t, φ y) ∉ K}
      let FyT : Set ℝ := {t ∈ Icc (-1 : ℝ) 1 | 1 - g_y < t}
      have hfib_eq : {t : ℝ | e.symm (t, φ y) ∈ Dpos} = (FyE \ FyM) ∪ (FyM \ FyE) := by
        ext t
        have he_i : e.symm (t, φ y) i = t := by simp [e]
        have hsum_eq := hα_phi t y
        have hE_iff : e.symm (t, φ y) ∈ Epos ↔ t ∈ FyE := by
          simp only [Epos, FyE, mem_ofPred_eq, he_i]
          constructor
          · rintro ⟨hQ, hgt⟩
            have htI : t ∈ Icc (-1 : ℝ) 1 := by
              have h1 := (Witnesses.cube_eq_pi (m + 2) ▸ hQ) i (mem_univ i); rwa [he_i] at h1
            exact ⟨htI, by linarith⟩
          · rintro ⟨htI, hgt⟩
            exact ⟨(hφy_G t htI).1, by linarith⟩
        have hM_iff : e.symm (t, φ y) ∈ Mpos ↔ t ∈ FyM := by
          simp only [Mpos, FyM, Set.mem_sdiff, mem_ofPred_eq, he_i]
          constructor
          · rintro ⟨⟨hG', hgt⟩, hK'⟩
            have htI : t ∈ Icc (-1 : ℝ) 1 := by
              have h1 := (Witnesses.cube_eq_pi (m + 2) ▸ hG'.1) i (mem_univ i); rwa [he_i] at h1
            exact ⟨htI, hgt, hK'⟩
          · rintro ⟨htI, hgt, hK'⟩
            exact ⟨⟨hφy_G t htI, hgt⟩, hK'⟩
        have hG_iff : e.symm (t, φ y) ∈ G ↔ t ∈ Icc (-1 : ℝ) 1 :=
          ⟨fun hG' => by
            have h1 := (Witnesses.cube_eq_pi (m + 2) ▸ hG'.1) i (mem_univ i); rwa [he_i] at h1,
           hφy_G t⟩
        simp only [Dpos, mem_ofPred_eq, mem_inter_iff, mem_union, mem_diff, hE_iff, hM_iff, hG_iff]
        constructor
        · rintro ⟨h, _⟩; exact h
        · intro h
          refine ⟨h, ?_⟩
          rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact h1.1
          · exact h2.1
      rw [hfib_eq]
      have htri_sub : (FyE \ FyM) ∪ (FyM \ FyE) ⊆ ((FyE \ FyT) ∪ (FyT \ FyE)) ∪ ((FyT \ FyM) ∪ (FyM \ FyT)) := by
        intro t ht
        by_cases hT : t ∈ FyT
        · rcases ht with ⟨hE, hM⟩ | ⟨hM, hE⟩
          · exact Or.inr (Or.inl ⟨hT, hM⟩)
          · exact Or.inl (Or.inr ⟨hT, hE⟩)
        · rcases ht with ⟨hE, hM⟩ | ⟨hM, hE⟩
          · exact Or.inl (Or.inl ⟨hE, hT⟩)
          · exact Or.inr (Or.inr ⟨hM, hT⟩)
      have hfin_Icc : ∀ S : Set ℝ, S ⊆ Icc (-1 : ℝ) 1 → volume S < ∞ := fun S hS =>
        (measure_mono hS).trans_lt (by simp)
      have hsub1 : (FyE \ FyT) ∪ (FyT \ FyE) ⊆ Icc (-1 : ℝ) 1 :=
        union_subset (sdiff_subset.trans fun _ h => h.1) (sdiff_subset.trans fun _ h => h.1)
      have hsub2 : (FyT \ FyM) ∪ (FyM \ FyT) ⊆ Icc (-1 : ℝ) 1 :=
        union_subset (sdiff_subset.trans fun _ h => h.1) (sdiff_subset.trans fun _ h => h.1)
      have htri : volume.real ((FyE \ FyM) ∪ (FyM \ FyE)) ≤
          volume.real ((FyE \ FyT) ∪ (FyT \ FyE)) + volume.real ((FyT \ FyM) ∪ (FyM \ FyT)) :=
        (ENNReal.toReal_mono (measure_union_lt_top (hfin_Icc _ hsub1) (hfin_Icc _ hsub2)).ne
          (measure_mono htri_sub)).trans (measureReal_union_le _ _)
      have hterm1 : volume.real ((FyE \ FyT) ∪ (FyT \ FyE)) ≤
          ℓ * |(1 - stripF K s hs_pos i y) - (d₀ + ∑ k : Fin (m + 1), β k * y k)| := by
        have h1 := volume_symmDiff_upper_Icc (u := 1 - h_y) (v := 1 - g_y)
        have h2 : |(1 - h_y) - (1 - g_y)| =
            ℓ * |(1 - stripF K s hs_pos i y) - (d₀ + ∑ k : Fin (m + 1), β k * y k)| := by
          dsimp only [h_y, g_y]
          rw [show (1 - ℓ * (d₀ + ∑ k, β k * y k)) - (1 - ℓ * (1 - stripF K s hs_pos i y)) =
            ℓ * ((1 - stripF K s hs_pos i y) - (d₀ + ∑ k, β k * y k)) by ring,
            abs_mul, abs_of_pos hℓ_pos]
        exact h1.trans_eq h2
      have hterm2 : volume.real ((FyT \ FyM) ∪ (FyM \ FyT)) ≤ bad0.indicator (fun _ => ℓ) y := by
        by_cases hy0 : e.symm (0, φ y) ∈ K
        · have hy_notbad : y ∉ bad0 := fun h => h.2 hy0
          rw [indicator_of_notMem hy_notbad]
          -- Show FyT = FyM!
          let J : Set ℝ := {t ∈ Icc (s i) 1 | e.symm (t, φ y) ∈ K}
          have hF_val : stripF K s hs_pos i y = volume.real J / ℓ := by
            unfold stripF; rw [if_neg hℓ_pos.ne']
          have hTM_eq : FyT = FyM := by
            by_cases hJne : J.Nonempty
            · have hcont : Continuous (fun t : ℝ => e.symm (t, φ y)) := by
                refine continuous_pi fun r => ?_
                by_cases hri : r = i
                · subst hri; simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
                    Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]; exact continuous_id
                · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri
                  simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
                    Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]; exact continuous_const
              have hJcl : IsClosed J := isClosed_Icc.inter (hK.compact.isClosed.preimage hcont)
              have hJba : BddAbove J := ⟨1, fun _ ht => ht.1.2⟩
              have hsup_mem : sSup J ∈ J := hJcl.csSup_mem hJne hJba
              -- Since 0 ∈ K_y and sSup J ∈ K_y with 0 ≤ s i ≤ sSup J, Icc (s i) (sSup J) ⊆ J
              have hJ_eq : J = Icc (s i) (sSup J) := by
                apply Subset.antisymm
                · exact fun t ht => ⟨ht.1.1, le_csSup hJba ht⟩
                · intro t ht
                  refine ⟨⟨ht.1, ht.2.trans hsup_mem.1.2⟩, ?_⟩
                  have hsup_pos : 0 < sSup J := lt_of_lt_of_le (hs_pos i) hsup_mem.1.1
                  set θ : ℝ := t / sSup J
                  have hθ0 : 0 ≤ θ := div_nonneg ((hs_pos i).le.trans ht.1) hsup_pos.le
                  have hθ1 : θ ≤ 1 := (div_le_one hsup_pos).mpr ht.2
                  have hlin : e.symm (t, φ y) = (1 - θ) • e.symm (0, φ y) + θ • e.symm (sSup J, φ y) := by
                    ext r; by_cases hri : r = i
                    · subst hri; simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
                        Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Pi.add_apply,
                        Pi.smul_apply, smul_eq_mul, mul_zero, zero_add, θ]
                      field_simp [hsup_pos.ne']
                    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri; simp [e]; ring
                  rw [hlin]
                  exact hK.convex hy0 hsup_mem.2 (by linarith) hθ0 (by ring)
              have hvolJ : volume.real J = sSup J - s i := by
                conv_lhs => rw [hJ_eq]
                rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hsup_mem.1.1)]
              have hsup_eq : sSup J = 1 - g_y := by
                dsimp only [g_y]; rw [hF_val, hvolJ]; field_simp [hℓ_pos.ne']; dsimp only [ℓ]; ring
              ext t; simp only [FyT, FyM, mem_ofPred_eq]
              constructor
              · rintro ⟨htI, hgt⟩
                refine ⟨htI, lt_of_le_of_lt hsup_mem.1.1 (by rwa [hsup_eq]), fun htK => ?_⟩
                have htJ : t ∈ J := ⟨⟨(hsup_mem.1.1.trans (by linarith [hsup_eq])), htI.2⟩, htK⟩
                linarith [le_csSup hJba htJ]
              · rintro ⟨htI, hsi_t, htK⟩
                refine ⟨htI, ?_⟩
                by_contra hle; push Not at hle
                have htJ : t ∈ J := hJ_eq.symm ▸ ⟨hsi_t.le, by linarith⟩
                exact htK htJ.2
            · have hJemp : J = ∅ := Set.not_nonempty_iff_eq_empty.mp hJne
              have hgy_eq : 1 - g_y = s i := by
                dsimp only [g_y]; rw [hF_val, hJemp, measureReal_empty, zero_div, sub_zero, mul_one]
                dsimp only [ℓ]; ring
              ext t; simp only [FyT, FyM, mem_ofPred_eq, hgy_eq]
              constructor
              · rintro ⟨htI, hgt⟩
                refine ⟨htI, hgt, fun htK => ?_⟩
                have htJ : t ∈ J := ⟨⟨hgt.le, htI.2⟩, htK⟩
                rw [hJemp] at htJ; exact htJ
              · rintro ⟨htI, hgt, _⟩; exact ⟨htI, hgt⟩
          rw [hTM_eq, Set.sdiff_self, union_empty, measureReal_empty]
        · have hy_bad : y ∈ bad0 := ⟨hyQ, hy0⟩
          rw [indicator_of_mem hy_bad]
          have hsub_si : (FyT \ FyM) ∪ (FyM \ FyT) ⊆ Icc (s i) 1 := by
            have hT_sub : FyT ⊆ Icc (s i) 1 := fun t ⟨htI, hgt⟩ => by
              have h1 : s i ≤ 1 - g_y := by
                dsimp only [g_y, ℓ]; nlinarith [(hFbd y hyQ).1, hℓ_pos]
              exact ⟨h1.trans hgt.le, htI.2⟩
            have hM_sub : FyM ⊆ Icc (s i) 1 := fun t ⟨htI, hgt, _⟩ => ⟨hgt.le, htI.2⟩
            exact union_subset (sdiff_subset.trans hT_sub) (sdiff_subset.trans hM_sub)
          calc volume.real ((FyT \ FyM) ∪ (FyM \ FyT))
              ≤ volume.real (Icc (s i) 1) := ENNReal.toReal_mono (by simp) (measure_mono hsub_si)
            _ = ℓ := by rw [Real.volume_real_Icc, max_eq_left hℓ_pos.le]
      linarith
    -- Integrate hfiber_bound over y ∈ cube (m + 1) using Fubini + change of variable z = φ y
    have hDpos_le : 2 * (cubeProb (m + 2)).real Dpos ≤
        stripWeight s i * ℓ * ε + ℓ * missingFrac K := by
      rw [cubeProb_real_eq hDpos_sub]
      have hD_vol : volume Dpos = ∫⁻ x, Dpos.indicator (fun _ => (1 : ℝ≥0∞)) x := by
        rw [lintegral_indicator hDpos_m, lintegral_one, Measure.restrict_apply_univ]
      rw [vol, Measure.real, hD_vol, ← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding,
        Measure.volume_eq_prod,
        lintegral_prod_symm (fun p : ℝ × Space (m + 1) => Dpos.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm p))
          ((measurable_const.indicator hDpos_m).comp e.symm.measurable).aemeasurable]
      let rhsFn : Space (m + 1) → ℝ := fun y =>
        ℓ * |(1 - stripF K s hs_pos i y) - (d₀ + ∑ k : Fin (m + 1), β k * y k)| +
        bad0.indicator (fun _ => ℓ) y
      have hrhs_meas : Measurable rhsFn :=
        (measurable_const.mul (continuous_abs.measurable.comp
          ((measurable_const.sub hFm).sub (by fun_prop : Continuous fun y : Space (m + 1) =>
            d₀ + ∑ k : Fin (m + 1), β k * y k).measurable))).add (measurable_const.indicator hbad0_m)
      have hrhs_nn : ∀ y, 0 ≤ rhsFn y := fun y => by
        dsimp only [rhsFn]
        have h1 : 0 ≤ bad0.indicator (fun _ => ℓ) y := by
          by_cases h : y ∈ bad0 <;> simp [h, hℓ_pos.le]
        positivity
      have hinner_z : ∀ z : Space (m + 1),
          (∫⁻ t : ℝ, Dpos.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (t, z))) ≤
            (φ '' cube (m + 1)).indicator (fun z => ENNReal.ofReal (rhsFn (φ.symm z))) z := by
        intro z
        by_cases hz : z ∈ φ '' cube (m + 1)
        · rw [indicator_of_mem hz]
          obtain ⟨y, hyQ, rfl⟩ := hz
          rw [φ.symm_apply_apply]
          have hms : MeasurableSet {t : ℝ | e.symm (t, φ y) ∈ Dpos} :=
            hDpos_m.preimage (e.symm.measurable.comp measurable_prodMk_right)
          have hfun : (fun t : ℝ => Dpos.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (t, φ y))) =
              {t : ℝ | e.symm (t, φ y) ∈ Dpos}.indicator (fun _ => (1 : ℝ≥0∞)) := by
            ext t; by_cases ht : e.symm (t, φ y) ∈ Dpos <;> simp [ht]
          rw [hfun, lintegral_indicator hms, lintegral_one, Measure.restrict_apply_univ]
          have hsub_Icc : {t : ℝ | e.symm (t, φ y) ∈ Dpos} ⊆ Icc (-1 : ℝ) 1 := fun t ht => by
            have h1 := (Witnesses.cube_eq_pi (m + 2) ▸ (hDpos_sub ht)) i (mem_univ i)
            have he_i : e.symm (t, φ y) i = t := by simp [e]
            rwa [he_i] at h1
          have hfin : volume {t : ℝ | e.symm (t, φ y) ∈ Dpos} ≠ ∞ :=
            ((measure_mono hsub_Icc).trans_lt (by simp)).ne
          rw [← ENNReal.ofReal_toReal hfin]
          exact ENNReal.ofReal_le_ofReal (hfiber_bound y hyQ)
        · rw [indicator_of_notMem hz]
          have h0 : (fun t : ℝ => Dpos.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (t, z))) = fun _ => 0 := by
            ext t
            rw [indicator_of_notMem]
            intro htD
            apply hz
            dsimp only [φ]; rw [diagFrame_image_cube]
            intro k
            have hQ := (Witnesses.cube_eq_pi (m + 2) ▸ htD.2.1) (i.succAbove k) (mem_univ _)
            have he_s : e.symm (t, z) (i.succAbove k) = z k := by simp [e]
            unfold stripScaleVec; split_ifs with hlt
            · simpa [he_s] using htD.2.2 (i.succAbove k) hlt
            · exact abs_le.mpr (by simpa [he_s] using hQ)
          rw [h0, lintegral_zero]
      have hlint_le := lintegral_mono (μ := volume) hinner_z
      -- Change variable z = φ y on RHS
      have hrhs_int_Q : Integrable ((cube (m + 1)).indicator rhsFn) volume := by
        rw [integrable_indicator_iff hQ1m]
        have hF_intQ : IntegrableOn (fun y => 1 - stripF K s hs_pos i y) (cube (m + 1)) volume := by
          haveI : IsFiniteMeasure (volume.restrict (cube (m + 1))) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact (Witnesses.cube_symmBody (m + 1)).compact.measure_lt_top⟩
          exact Integrable.of_bound (measurable_const.sub hFm).aestronglyMeasurable.restrict 1 (by
            filter_upwards [ae_restrict_mem hQ1m] with y hy
            rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hFbd y hy).2])]
            linarith [(hFbd y hy).1])
        have hP_intQ : IntegrableOn (fun y => d₀ + ∑ k : Fin (m + 1), β k * y k) (cube (m + 1)) volume :=
          (by fun_prop : Continuous fun y : Space (m + 1) =>
            d₀ + ∑ k : Fin (m + 1), β k * y k).continuousOn.integrableOn_compact
            (Witnesses.cube_symmBody (m + 1)).compact
        have hbad_intQ : IntegrableOn (bad0.indicator fun _ => ℓ) (cube (m + 1)) volume := by
          haveI : IsFiniteMeasure (volume.restrict (cube (m + 1))) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact (Witnesses.cube_symmBody (m + 1)).compact.measure_lt_top⟩
          exact (integrable_const ℓ).indicator hbad0_m
        exact ((hF_intQ.sub hP_intQ).abs.const_mul ℓ).add hbad_intQ
      have hfun_eq : (fun z : Space (m + 1) =>
          (φ '' cube (m + 1)).indicator (fun z => ENNReal.ofReal (rhsFn (φ.symm z))) z) =
          fun z => ENNReal.ofReal ((cube (m + 1)).indicator rhsFn (φ.symm z)) := by
        ext z
        have hmem : z ∈ φ '' cube (m + 1) ↔ φ.symm z ∈ cube (m + 1) :=
          ⟨fun ⟨y, hy, hyz⟩ => by rw [← hyz, φ.symm_apply_apply]; exact hy,
           fun h => ⟨φ.symm z, h, φ.apply_symm_apply z⟩⟩
        by_cases hz : z ∈ φ '' cube (m + 1)
        · rw [indicator_of_mem hz, indicator_of_mem (hmem.mp hz)]
        · rw [indicator_of_notMem hz, indicator_of_notMem (mt hmem.mpr hz), ENNReal.ofReal_zero]
      have hφ_symm_meas : Measurable (φ.symm : Space (m + 1) → Space (m + 1)) :=
        φ.symm.toLinearMap.continuous_of_finiteDimensional.measurable
      have hint_comp : Integrable (fun z => (cube (m + 1)).indicator rhsFn (φ.symm z)) volume := by
        have hmeas_c : Measurable (fun z => (cube (m + 1)).indicator rhsFn (φ.symm z)) :=
          (hrhs_meas.indicator hQ1m).comp hφ_symm_meas
        refine ⟨hmeas_c.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        let eφ : Space (m + 1) ≃ᵐ Space (m + 1) :=
          { toEquiv := φ.symm.toEquiv
            measurable_toFun := hφ_symm_meas
            measurable_invFun := φ.toLinearMap.continuous_of_finiteDimensional.measurable }
        have hmp_φ : Measure.map (eφ : Space (m + 1) → Space (m + 1)) volume =
            ENNReal.ofReal |φ.det.val| • volume := by
          ext S hS
          rw [Measure.map_apply eφ.measurable hS, smul_apply, smul_eq_mul]
          have hpre : eφ ⁻¹' S = φ.toLinearMap '' S := by
            ext z
            exact ⟨fun hz => ⟨φ.symm z, hz, φ.apply_symm_apply z⟩,
              fun ⟨w, hw, hwz⟩ => by rw [← hwz]; change φ.symm (φ w) ∈ S; rwa [φ.symm_apply_apply]⟩
          rw [hpre, Measure.addHaar_image_linearMap volume φ.toLinearMap S, LinearEquiv.coe_det]
        have hmap_l : (∫⁻ z, ‖(cube (m + 1)).indicator rhsFn (φ.symm z)‖ₑ) =
            ∫⁻ y, ‖(cube (m + 1)).indicator rhsFn y‖ₑ ∂(Measure.map (eφ : Space (m + 1) → Space (m + 1)) volume) := by
          convert (eφ.measurableEmbedding.lintegral_map (μ := volume)
            (fun y => ‖(cube (m + 1)).indicator rhsFn y‖ₑ)).symm
          rfl
        rw [hmap_l, hmp_φ, lintegral_smul_measure]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrhs_int_Q.2
      have hrhs_chg : (∫⁻ z : Space (m + 1),
          (φ '' cube (m + 1)).indicator (fun z => ENNReal.ofReal (rhsFn (φ.symm z))) z).toReal =
          stripWeight s i * ∫ y in cube (m + 1), rhsFn y := by
        rw [hfun_eq]
        have heq_int := (integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun z => by
            by_cases hz : φ.symm z ∈ cube (m + 1)
            · show 0 ≤ (cube (m + 1)).indicator rhsFn (φ.symm z); rw [indicator_of_mem hz]; exact hrhs_nn _
            · show 0 ≤ (cube (m + 1)).indicator rhsFn (φ.symm z); rw [indicator_of_notMem hz])
          hint_comp.aestronglyMeasurable).symm
        rw [heq_int, integral_comp_symm φ ((cube (m + 1)).indicator rhsFn), hφ_det,
          abs_of_pos hw_pos, integral_indicator hQ1m]
      have hrhs_ne_top : (∫⁻ z : Space (m + 1),
          (φ '' cube (m + 1)).indicator (fun z => ENNReal.ofReal (rhsFn (φ.symm z))) z) ≠ ∞ := by
        rw [hfun_eq]
        have h := hint_comp.2; rw [HasFiniteIntegral] at h
        refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun z => ?_) h)
        rw [Real.eNorm_eq_ofReal (by
          by_cases hz : φ.symm z ∈ cube (m + 1)
          · rw [indicator_of_mem hz]; exact hrhs_nn _
          · rw [indicator_of_notMem hz])]
      have htoR_le := ENNReal.toReal_mono hrhs_ne_top hlint_le
      rw [hrhs_chg] at htoR_le
      have hprob_rhs : (∫ y in cube (m + 1), rhsFn y) / (2 : ℝ) ^ (m + 1) =
          ℓ * ε + ℓ * (cubeProb (m + 1)).real bad0 := by
        have h1 : (∫ y in cube (m + 1), rhsFn y) / (2 : ℝ) ^ (m + 1) =
            ∫ y, rhsFn y ∂(cubeProb (m + 1)) := by
          rw [cubeProb, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
            ENNReal.toReal_ofNat, smul_eq_mul, div_eq_mul_inv, mul_comm]
        rw [h1]
        have hF_intP : Integrable (fun y => 1 - stripF K s hs_pos i y) (cubeProb (m + 1)) :=
          Integrable.of_bound (measurable_const.sub hFm).aestronglyMeasurable 1 (by
            filter_upwards [ae_cubeProb_mem (m + 1)] with y hy
            rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hFbd y hy).2])]
            linarith [(hFbd y hy).1])
        have hP_intP : Integrable (fun y => d₀ + ∑ k : Fin (m + 1), β k * y k) (cubeProb (m + 1)) :=
          integrable_continuous_cubeProb (by fun_prop)
        have hbad_intP : Integrable (bad0.indicator fun _ => ℓ) (cubeProb (m + 1)) :=
          (integrable_const ℓ).indicator hbad0_m
        have h1_int : Integrable
            (fun y => ℓ * |1 - stripF K s hs_pos i y - (d₀ + ∑ k : Fin (m + 1), β k * y k)|)
            (cubeProb (m + 1)) := (hF_intP.sub hP_intP).abs.const_mul ℓ
        dsimp only [rhsFn]
        rw [integral_add h1_int hbad_intP,
          integral_const_mul, ← hε_eq, integral_indicator hbad0_m, setIntegral_const, smul_eq_mul,
          mul_comm _ ℓ]
      have hbad0_bound : stripWeight s i * (cubeProb (m + 1)).real bad0 ≤ missingFrac K := by
        rw [cubeProb_real_eq (show bad0 ⊆ cube (m + 1) from fun _ hy => hy.1)]
        have himg_bad : φ '' bad0 = (φ '' cube (m + 1)) \ {z : Space (m + 1) | e.symm (0, z) ∈ K} := by
          ext z; constructor
          · rintro ⟨y, ⟨hyQ, hyK⟩, rfl⟩; exact ⟨⟨y, hyQ, rfl⟩, hyK⟩
          · rintro ⟨⟨y, hyQ, rfl⟩, hyK⟩; exact ⟨y, ⟨hyQ, hyK⟩, rfl⟩
        have hvol_bad : stripWeight s i * vol bad0 = vol (φ '' bad0) := by
          rw [vol_image_frame, hφ_det, abs_of_pos hw_pos]
        have hφQ_sub : φ '' cube (m + 1) ⊆ cube (m + 1) := by
          intro z hz; dsimp only [φ] at hz; rw [diagFrame_image_cube] at hz
          rw [Witnesses.cube_eq_pi, mem_univ_pi]; intro k
          have hle1 : stripScaleVec s i k ≤ 1 := by
            unfold stripScaleVec; split_ifs; exact hs_hi _; exact le_rfl
          exact abs_le.mp ((hz k).trans hle1)
        have hbad_sub : φ '' bad0 ⊆ cube (m + 1) \ {z : Space (m + 1) | e.symm (0, z) ∈ K} := by
          rw [himg_bad]; exact sdiff_subset_sdiff hφQ_sub Subset.rfl
        have hvol_diff : vol (cube (m + 1) \ {z : Space (m + 1) | e.symm (0, z) ∈ K}) =
            (2 : ℝ) ^ (m + 1) * (1 - sliceQ K i 0) := by
          have hSm0 : MeasurableSet {z : Space (m + 1) | e.symm (0, z) ∈ K} :=
            hKm.preimage (e.symm.measurable.comp measurable_prodMk_left)
          have hsubQ0 : {z : Space (m + 1) | e.symm (0, z) ∈ K} ⊆ cube (m + 1) := fun z hz => by
            have h1 := hsub hz; rw [Witnesses.cube_eq_pi, mem_univ_pi] at h1 ⊢
            intro k; simpa [e] using h1 (i.succAbove k)
          have hQfin : volume (cube (m + 1)) < ∞ :=
        (Witnesses.cube_symmBody (m + 1)).compact.measure_lt_top
          have hsplit := measure_inter_add_sdiff (cube (m + 1)) hSm0 (μ := volume)
          rw [inter_eq_right.mpr hsubQ0] at hsplit
          have htoR : vol {z : Space (m + 1) | e.symm (0, z) ∈ K} +
              vol (cube (m + 1) \ {z : Space (m + 1) | e.symm (0, z) ∈ K}) = (2 : ℝ) ^ (m + 1) := by
            rw [← Witnesses.vol_cube (m + 1)]; unfold vol Measure.real
            rw [← ENNReal.toReal_add ((measure_mono hsubQ0).trans_lt hQfin).ne
              ((measure_mono sdiff_subset).trans_lt hQfin).ne, hsplit]
          have hsq0 : vol {z : Space (m + 1) | e.symm (0, z) ∈ K} = (2 : ℝ) ^ (m + 1) * sliceQ K i 0 := by
            unfold sliceQ; dsimp only [e]; field_simp [show (2 : ℝ) ^ (m + 1) ≠ 0 by positivity]
          rw [hsq0] at htoR; linarith
        have hle_vol : vol (φ '' bad0) ≤ (2 : ℝ) ^ (m + 1) * (1 - sliceQ K i 0) := by
          rw [← hvol_diff]
          exact ENNReal.toReal_mono ((measure_mono sdiff_subset).trans_lt
            ((Witnesses.cube_symmBody (m + 1)).compact.measure_lt_top (μ := volume))).ne (measure_mono hbad_sub)
        rw [← mul_div_assoc, hvol_bad]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
        have h1 : vol (φ '' bad0) / (2 : ℝ) ^ (m + 1) ≤ 1 - sliceQ K i 0 := by
          rw [div_le_iff₀ h2pos]; linarith
        have h2 : 1 - sliceQ K i 0 ≤ missingFrac K := by
          unfold missingFrac; linarith [volFrac_le_sliceQ_zero hK hsub i]
        exact h1.trans h2
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      calc 2 * ((∫⁻ z : Space (m + 1), ∫⁻ t : ℝ, Dpos.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (t, z))).toReal /
            (2 : ℝ) ^ (m + 2))
          ≤ 2 * ((stripWeight s i * ∫ y in cube (m + 1), rhsFn y) / (2 : ℝ) ^ (m + 2)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htoR_le (by positivity)) (by norm_num)
        _ = stripWeight s i * ((∫ y in cube (m + 1), rhsFn y) / (2 : ℝ) ^ (m + 1)) := by
            rw [pow_succ]; field_simp [h2pos.ne']
        _ = stripWeight s i * ℓ * ε + ℓ * (stripWeight s i * (cubeProb (m + 1)).real bad0) := by
            rw [hprob_rhs]; ring
        _ ≤ stripWeight s i * ℓ * ε + ℓ * missingFrac K := by
            nlinarith [hbad0_bound, hℓ_pos]
    exact hhalf_le.trans hDpos_le
  linarith

set_option maxHeartbeats 1000000 in
/-- Steps 1–5 of Lemma 8.1: symmetric strip partition, mass/trace decomposition, and budget bound. -/
private lemma lem_rows_budget {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (hsub : K ⊆ cube (m + 2))
    {τ_diff c_diff C_lc C_bm : ℝ} (hc_diff : 0 < c_diff) (hC_lc : 0 < C_lc) (hC_bm : 0 < C_bm)
    (hdiff : ∀ (K' : Set (Space (m + 2))), Convex ℝ K' → K' ⊆ cube (m + 2) →
      (∀ i : Fin (m + 2), ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
        condMissingProb K' i t ≤ τ_diff) →
      (2 + c_diff) * missingFrac K' ≤ missingTrace K')
    (hLC : ∀ (f : Space (m + 1) → ℝ), (∀ x ∈ cube (m + 1), 0 ≤ f x) → Measurable f →
      (∀ x ∈ cube (m + 1), ∀ y ∈ cube (m + 1), ∀ t : ℝ, 0 < t → t < 1 →
        f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)) →
      Integrable f (cubeProb (m + 1)) → 0 < (∫ x, f x ∂(cubeProb (m + 1))) →
      -C_lc * (∑ k : Fin (m + 1), (∫ x, x k * f x ∂(cubeProb (m + 1))) ^ 2) /
        (∫ x, f x ∂(cubeProb (m + 1))) ≤ -(∫ x, totalScore x * f x ∂(cubeProb (m + 1))))
    (hBM : ∀ (h : Space (m + 1) → ℝ), Measurable h → (∀ x ∈ cube (m + 1), 0 ≤ h x ∧ h x ≤ 1) →
      let b : ℝ := ∫ x, h x ∂(cubeProb (m + 1))
      0 < b → ∑ k : Fin (m + 1), (∫ x, x k * h x ∂(cubeProb (m + 1))) ^ 2 ≤
        (C_bm * b * Real.sqrt (Real.log (Real.exp 1 / b))) ^ 2)
    (ha_pos : 0 < missingFrac K) (ha_24 : missingFrac K ≤ (1 / 2 : ℝ) ^ 24)
    (h2τ_diff : 2 * (missingFrac K) ^ ((1 : ℝ) / 6) ≤ τ_diff)
    (h4τ_half : 4 * (missingFrac K) ^ ((1 : ℝ) / 6) ≤ 1 / 2) :
    let a := missingFrac K
    let τ := a ^ ((1 : ℝ) / 6)
    let C_neg := 2 * C_lc * C_bm ^ 2
    let C_bud := 24 + 200 * C_neg
    ∃ (ℓ s : Fin (m + 2) → ℝ) (hs_pos : ∀ i, 0 < s i) (a₀_in : ℝ),
      (∀ i, ℓ i = 1 - s i) ∧
      (∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ 1 / 8 ∧ 7 / 8 ≤ s i ∧ s i ≤ 1) ∧
      (∑ i : Fin (m + 2), ℓ i) ≤ 2 * Real.sqrt a ∧
      (∑ i : Fin (m + 2), ℓ i) ≤ 1 / 8 ∧
      0 ≤ a₀_in ∧
      (cubeProb (m + 2)).real ((diagFrame s hs_pos '' cube (m + 2)) \ K) = a₀_in ∧
      (let b : Fin (m + 2) → ℝ := fun i =>
        if ℓ i = 0 then 0 else ∫ y, (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1))
      let S : Fin (m + 2) → ℝ := fun i =>
        if ℓ i = 0 then 0 else ∫ y, totalScore y * (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1))
      (∀ i, 0 ≤ b i ∧ b i ≤ 4 * τ) ∧
      (∑ i : Fin (m + 2), stripWeight s i * ℓ i * b i) = a - a₀_in ∧
      c_diff * a₀_in + ∑ i : Fin (m + 2), stripWeight s i * ℓ i * max (S i) 0 ≤
        missingTrace K - 2 * a + C_bud * a ^ ((9 : ℝ) / 8)) := by
  intro a τ C_neg C_bud
  have ha_pos' : 0 < a := ha_pos
  have ha_24' : a ≤ (1 / 2 : ℝ) ^ 24 := ha_24
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos ha_pos' _
  have hC_neg_pos : 0 < C_neg := by positivity
  -- Step 1: Symmetric trim counting
  obtain ⟨β₀, ℓ, s, hβ_bd, hℓ_eq, hs_eq, hgt_lt, hlt_ge, hL_sqrt, hL_eighth, hℓ_bd, hinner⟩ :=
    symm_trim_counting hK hsub ha_pos ha_24
  have hs_lo : ∀ i, 7 / 8 ≤ s i := fun i => (hℓ_bd i).2.2.1
  have hs_hi : ∀ i, s i ≤ 1 := fun i => (hℓ_bd i).2.2.2
  have hs_pos : ∀ i, 0 < s i := fun i => lt_of_lt_of_le (by norm_num) (hs_lo i)
  have hℓ_def : ∀ i, ℓ i = 1 - s i := fun i => by linarith [hs_eq i]
  set L : ℝ := ∑ i : Fin (m + 2), ℓ i
  have hL_eq_s : L = ∑ i : Fin (m + 2), (1 - s i) := Finset.sum_congr rfl fun i _ => hℓ_def i
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun i _ => (hℓ_bd i).1
  -- Step 2: Inner box K' and diffuse trace lower bound
  let D : Frame (m + 2) := diagFrame s hs_pos
  let B : Set (Space (m + 2)) := D '' cube (m + 2)
  let K' : Set (Space (m + 2)) := D.symm '' (B ∩ K)
  set v : ℝ := ∏ i : Fin (m + 2), s i
  have hinner_box := inner_box_rescaled hK hsub hs_lo hs_hi (hL_eq_s ▸ hL_eighth) hτ_pos hinner
  obtain ⟨hK'_symm, hK'_sub, hv_ge, hv_le, hv_78, hK'_slice, hprob_BK, htrace_BK⟩ := hinner_box
  have hv_pos : 0 < v := by linarith
  set a₀_in : ℝ := v * missingFrac K'
  have ha₀_in_nn : 0 ≤ a₀_in := mul_nonneg hv_pos.le (missingFrac_nonneg hK'_sub)
  have hdiff_K' : (2 + c_diff) * missingFrac K' ≤ missingTrace K' :=
    hdiff K' hK'_symm.convex hK'_sub fun i =>
      (hK'_slice i).mono fun _ ht => ht.trans h2τ_diff
  have hvT'_ge : (2 + c_diff) * a₀_in ≤ v * missingTrace K' := by
    calc (2 + c_diff) * a₀_in = v * ((2 + c_diff) * missingFrac K') := by dsimp only [a₀_in]; ring
      _ ≤ v * missingTrace K' := mul_le_mul_of_nonneg_left hdiff_K' hv_pos.le
  -- Step 3: Exact disjoint partition of cube (m + 2) into B and first strips U_i
  let Upos : Fin (m + 2) → Set (Space (m + 2)) := fun i =>
    {x ∈ cube (m + 2) | (∀ j : Fin (m + 2), j < i → |x j| ≤ s j) ∧ s i < x i}
  let Uneg : Fin (m + 2) → Set (Space (m + 2)) := fun i =>
    {x ∈ cube (m + 2) | (∀ j : Fin (m + 2), j < i → |x j| ≤ s j) ∧ x i < -s i}
  let U : Fin (m + 2) → Set (Space (m + 2)) := fun i => Upos i ∪ Uneg i
  let M : Fin (m + 2) → Set (Space (m + 2)) := fun i => U i \ K
  have hQm : MeasurableSet (cube (m + 2)) :=
    (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hBm : MeasurableSet B :=
    (convexBody_image_frame (Witnesses.cube_symmBody (m + 2)).toConvexBody D).compact.isClosed.measurableSet
  have hUpos_m : ∀ i, MeasurableSet (Upos i) := fun i => by
    have hEq : Upos i = cube (m + 2) ∩
        ((⋂ j : Fin (m + 2), ⋂ _ : j < i, {x : Space (m + 2) | |x j| ≤ s j}) ∩
          {x : Space (m + 2) | s i < x i}) := by
      ext x; simp only [Upos, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [hEq]
    exact hQm.inter ((MeasurableSet.iInter fun j : Fin (m + 2) => MeasurableSet.iInter fun _ : j < i =>
      measurableSet_le (continuous_abs.comp (continuous_apply j)).measurable measurable_const).inter
      (measurableSet_lt measurable_const (continuous_apply i).measurable))
  have hUneg_eq : ∀ i, Uneg i = Neg.neg ⁻¹' Upos i := fun i => by
    ext x
    have hQneg : -x ∈ cube (m + 2) ↔ x ∈ cube (m + 2) :=
      ⟨fun h => by simpa using (Witnesses.cube_symmBody (m + 2)).symm (-x) h,
       (Witnesses.cube_symmBody (m + 2)).symm x⟩
    simp only [Uneg, Upos, mem_ofPred_eq, mem_preimage, hQneg, Pi.neg_apply, abs_neg]
    constructor <;> rintro ⟨hQ, hprev, h⟩ <;> exact ⟨hQ, hprev, by linarith⟩
  have hUneg_m : ∀ i, MeasurableSet (Uneg i) := fun i => by
    rw [hUneg_eq i]; exact (hUpos_m i).preimage measurable_neg
  have hUm : ∀ i, MeasurableSet (U i) := fun i => (hUpos_m i).union (hUneg_m i)
  have hMm : ∀ i, MeasurableSet (M i) := fun i => (hUm i).diff hKm
  have hU_eq_abs : ∀ i x, x ∈ U i ↔
      x ∈ cube (m + 2) ∧ (∀ j : Fin (m + 2), j < i → |x j| ≤ s j) ∧ s i < |x i| := by
    intro i x
    simp only [U, Upos, Uneg, mem_union, mem_ofPred_eq, lt_abs]
    constructor
    · rintro (⟨hQ, hprev, h1⟩ | ⟨hQ, hprev, h2⟩)
      · exact ⟨hQ, hprev, Or.inl h1⟩
      · exact ⟨hQ, hprev, Or.inr (by linarith)⟩
    · rintro ⟨hQ, hprev, h1 | h2⟩
      · exact Or.inl ⟨hQ, hprev, h1⟩
      · exact Or.inr ⟨hQ, hprev, by linarith⟩
  have hdisj_BU : ∀ i, Disjoint B (U i) := fun i => Set.disjoint_left.mpr fun x hxB hxU => by
    dsimp only [B, D] at hxB; rw [diagFrame_image_cube] at hxB
    exact not_lt_of_ge (hxB i) ((hU_eq_abs i x).mp hxU).2.2
  have hdisj_UU : ∀ i j : Fin (m + 2), i ≠ j → Disjoint (U i) (U j) := fun i j hij =>
    Set.disjoint_left.mpr fun x hxi hxj => by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact not_lt_of_ge (((hU_eq_abs j x).mp hxj).2.1 i hlt) ((hU_eq_abs i x).mp hxi).2.2
      · exact not_lt_of_ge (((hU_eq_abs i x).mp hxi).2.1 j hgt) ((hU_eq_abs j x).mp hxj).2.2
  have hpart_cube : ∀ x ∈ cube (m + 2), x ∈ B ∨ ∃ i : Fin (m + 2), x ∈ U i := by
    intro x hxQ
    by_cases hall : ∀ i : Fin (m + 2), |x i| ≤ s i
    · left; dsimp only [B, D]; rwa [diagFrame_image_cube]
    · right
      push Not at hall
      let Sset : Finset (Fin (m + 2)) := Finset.univ.filter fun i => s i < |x i|
      have hSne : Sset.Nonempty := by
        obtain ⟨i, hi⟩ := hall; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let i₀ := Sset.min' hSne
      have hi₀_mem : i₀ ∈ Sset := Finset.min'_mem Sset hSne
      refine ⟨i₀, (hU_eq_abs i₀ x).mpr ⟨hxQ, fun j hj => ?_, (Finset.mem_filter.mp hi₀_mem).2⟩⟩
      by_contra hgt; push Not at hgt
      have hj_mem : j ∈ Sset := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩
      exact not_lt_of_ge (Finset.min'_le Sset j hj_mem) hj
  have hind_part : ∀ x ∈ cube (m + 2),
      Kᶜ.indicator (fun _ => (1 : ℝ)) x =
        (B \ K).indicator (fun _ => (1 : ℝ)) x +
        ∑ i : Fin (m + 2), (M i).indicator (fun _ => (1 : ℝ)) x := by
    intro x hxQ
    by_cases hxK : x ∈ K
    · have h1 : x ∉ B \ K := fun h => h.2 hxK
      have h2 : ∀ i, x ∉ M i := fun i h => h.2 hxK
      simp [hxK, h1, h2]
    · rw [indicator_of_mem hxK]
      rcases hpart_cube x hxQ with hxB | ⟨i₀, hxi₀⟩
      · have hnotM : ∀ i, x ∉ M i := fun i h => Set.disjoint_left.mp (hdisj_BU i) hxB h.1
        simp [hxB, hxK, hnotM]
      · have hnotB : x ∉ B \ K := fun h => Set.disjoint_left.mp (hdisj_BU i₀) h.1 hxi₀
        rw [indicator_of_notMem hnotB, zero_add, Finset.sum_eq_single i₀]
        · rw [indicator_of_mem (show x ∈ M i₀ from ⟨hxi₀, hxK⟩)]
        · intro j _ hji
          exact indicator_of_notMem (f := fun _ => (1 : ℝ)) fun (h : x ∈ M j) =>
            Set.disjoint_left.mp (hdisj_UU j i₀ hji) h.1 hxi₀
        · intro h; exact absurd (Finset.mem_univ i₀) h
  have ha_part : a = a₀_in + ∑ i : Fin (m + 2), (cubeProb (m + 2)).real (M i) := by
    have h1 : a = ∫ x, Kᶜ.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb (m + 2)) := by
      rw [integral_indicator hKm.compl, setIntegral_const, smul_eq_mul, mul_one,
        ← missingFrac_eq_cubeProb hKm hsub]
    rw [h1]
    have hae : (fun x => Kᶜ.indicator (fun _ => (1 : ℝ)) x) =ᵐ[cubeProb (m + 2)]
        fun x => (B \ K).indicator (fun _ => (1 : ℝ)) x +
          ∑ i : Fin (m + 2), (M i).indicator (fun _ => (1 : ℝ)) x := by
      filter_upwards [ae_cubeProb_mem (m + 2)] with x hx; exact hind_part x hx
    rw [integral_congr_ae hae, integral_add ((integrable_const 1).indicator (hBm.diff hKm))
      (integrable_finset_sum_local Finset.univ _ fun i _ => (integrable_const 1).indicator (hMm i)),
      integral_finset_sum_local Finset.univ _ fun i _ => (integrable_const 1).indicator (hMm i)]
    simp_rw [integral_indicator (hBm.diff hKm), integral_indicator (hMm _), setIntegral_const,
      smul_eq_mul, mul_one]
    rw [hprob_BK]
  have hT_part : missingTrace K =
      (∫ x in B \ K, totalScore x ∂(cubeProb (m + 2))) +
      ∑ i : Fin (m + 2), ∫ x in M i, totalScore x ∂(cubeProb (m + 2)) := by
    have htot_cont : Continuous (totalScore (n := m + 2)) := by unfold totalScore coordScore; fun_prop
    have htot_int : Integrable (totalScore (n := m + 2)) (cubeProb (m + 2)) :=
      integrable_continuous_cubeProb htot_cont
    have hmt_eq : missingTrace K = ∫ x, Kᶜ.indicator totalScore x ∂(cubeProb (m + 2)) := by
      unfold missingTrace missingTraceCoord
      rw [← integral_finset_sum_local Finset.univ _ fun i _ =>
        (integrable_continuous_cubeProb (by unfold coordScore; fun_prop)).indicator hKm.compl]
      congr 1; ext x; by_cases hx : x ∈ Kᶜ <;> simp [totalScore, hx]
    rw [hmt_eq]
    have hae : Kᶜ.indicator totalScore =ᵐ[cubeProb (m + 2)]
        fun x => (B \ K).indicator totalScore x +
          ∑ i : Fin (m + 2), (M i).indicator totalScore x := by
      filter_upwards [ae_cubeProb_mem (m + 2)] with x hx
      have h1 := hind_part x hx
      have hmul := congrArg (fun r => totalScore x * r) h1
      have hsimp : ∀ Sset : Set (Space (m + 2)), totalScore x * Sset.indicator (fun _ => (1 : ℝ)) x =
          Sset.indicator totalScore x := fun Sset => by by_cases h : x ∈ Sset <;> simp [h]
      rw [mul_add, Finset.mul_sum] at hmul
      simpa [hsimp] using hmul
    rw [integral_congr_ae hae, integral_add (htot_int.indicator (hBm.diff hKm))
      (integrable_finset_sum_local Finset.univ _ fun i _ => htot_int.indicator (hMm i)),
      integral_finset_sum_local Finset.univ _ fun i _ => htot_int.indicator (hMm i)]
    simp_rw [integral_indicator (hBm.diff hKm), integral_indicator (hMm _)]
  -- Step 4: Strip quantities b i, S i, mass, upper bound b i ≤ 4 τ, and trace lower bound
  let b : Fin (m + 2) → ℝ := fun i =>
    if ℓ i = 0 then 0 else ∫ y, (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1))
  let S : Fin (m + 2) → ℝ := fun i =>
    if ℓ i = 0 then 0 else ∫ y, totalScore y * (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1))
  let w : Fin (m + 2) → ℝ := fun i => stripWeight s i
  have hw_lo : ∀ i, 7 / 8 ≤ w i := fun i => by
    have h := (stripWeight_bounds (fun j => (hs_pos j).le) hs_hi i).1
    dsimp only [w]; linarith [hL_eq_s ▸ hL_eighth]
  have hw_hi : ∀ i, w i ≤ 1 := fun i => (stripWeight_bounds (fun j => (hs_pos j).le) hs_hi i).2
  have hM_prob : ∀ i, (cubeProb (m + 2)).real (M i) = w i * ℓ i * b i := by
    intro i
    rcases eq_or_lt_of_le (hℓ_bd i).1 with hℓ0 | hℓ_pos
    · have hsi1 : s i = 1 := by linarith [hℓ_def i]
      have hM_emp : M i = ∅ := by
        ext x; simp only [M, Set.mem_sdiff, hU_eq_abs, mem_empty_iff_false, iff_false]
        rintro ⟨⟨hxQ, _, hgt⟩, _⟩
        have hxi : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 2) ▸ hxQ) i (mem_univ i))
        rw [hsi1] at hgt; linarith
      rw [hM_emp, measureReal_empty, ← hℓ0, mul_zero, zero_mul]
    · have hsi_lt : s i < 1 := by linarith [hℓ_def i]
      have hdisj_pn : Disjoint (Upos i \ K) (Uneg i \ K) := Set.disjoint_left.mpr fun x h1 h2 => by
        linarith [h1.1.2.2, h2.1.2.2, hs_pos i]
      have hM_split : M i = (Upos i \ K) ∪ (Uneg i \ K) := by
        ext x; simp only [M, U, Set.mem_sdiff, mem_union]; tauto
      have hneg_M : Uneg i \ K = Neg.neg ⁻¹' (Upos i \ K) := by
        ext x
        have hKneg : -x ∈ K ↔ x ∈ K := ⟨fun h => by simpa using hK.symm (-x) h, hK.symm x⟩
        simp only [Set.mem_sdiff, mem_preimage, hUneg_eq i, hKneg]
      rw [hM_split, measureReal_union hdisj_pn ((hUneg_m i).diff hKm), hneg_M,
        cubeProb_real_neg_preimage]
      have hpos_int : (cubeProb (m + 2)).real (Upos i \ K) =
          ∫ x in Upos i, Kᶜ.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb (m + 2)) := by
        rw [integral_indicator hKm.compl, Measure.restrict_restrict hKm.compl, setIntegral_const,
          smul_eq_mul, mul_one]
        congr 1; ext x; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]; tauto
      rw [hpos_int, integral_first_strip_pos s hs_pos hs_hi i hsi_lt
        (Kᶜ.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hKm.compl) 1 (fun x _ => by
          by_cases hx : x ∈ Kᶜ <;> simp [hx])]
      have hfib : ∀ y : Space (m + 1),
          (∫ t in Ioc (s i) 1, Kᶜ.indicator (fun _ => (1 : ℝ))
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i).symm
              (t, diagFrame (stripScaleVec s i) (stripScaleVec_pos hs_pos i) y))) =
          ℓ i * (1 - stripF K s hs_pos i y) := by
        intro y
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
        let φ := diagFrame (stripScaleVec s i) (stripScaleVec_pos hs_pos i)
        have hSm : MeasurableSet {t : ℝ | e.symm (t, φ y) ∈ K} :=
          hKm.preimage (e.symm.measurable.comp measurable_prodMk_right)
        have hfun : (fun t : ℝ => Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (t, φ y))) =
            {t : ℝ | e.symm (t, φ y) ∈ K}ᶜ.indicator (fun _ => (1 : ℝ)) := by
          ext t; by_cases ht : e.symm (t, φ y) ∈ K <;> simp [ht]
        rw [hfun, integral_indicator hSm.compl, Measure.restrict_restrict hSm.compl,
          setIntegral_const, smul_eq_mul, mul_one]
        have hsplit := measure_inter_add_sdiff (Ioc (s i) 1) hSm (μ := volume)
        have hIfin : volume (Ioc (s i) 1) < ∞ := by simp
        have htoR : volume.real (Ioc (s i) 1 ∩ {t : ℝ | e.symm (t, φ y) ∈ K}) +
            volume.real ({t : ℝ | e.symm (t, φ y) ∈ K}ᶜ ∩ Ioc (s i) 1) = ℓ i := by
          have hcomm : Ioc (s i) 1 \ {t : ℝ | e.symm (t, φ y) ∈ K} =
              {t : ℝ | e.symm (t, φ y) ∈ K}ᶜ ∩ Ioc (s i) 1 := by ext t; simp [and_comm]
          rw [← hcomm]; unfold Measure.real
          rw [← ENNReal.toReal_add ((measure_mono inter_subset_left).trans_lt hIfin).ne
            ((measure_mono sdiff_subset).trans_lt hIfin).ne, hsplit,
            show (volume (Ioc (s i) 1)).toReal = volume.real (Ioc (s i) 1) from rfl,
            Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hsi_lt.le), hℓ_def i]
        have hIcc_eq : volume.real (Ioc (s i) 1 ∩ {t : ℝ | e.symm (t, φ y) ∈ K}) =
            volume.real {t ∈ Icc (s i) 1 | e.symm (t, φ y) ∈ K} := by
          unfold Measure.real; congr 1
          refine measure_congr ?_
          have hnull : volume ({s i} : Set ℝ) = 0 := by simp
          filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
          simp only [mem_inter_iff, mem_Ioc, mem_ofPred_eq, mem_Icc]
          have hne : t ≠ s i := ht
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1.le, h2⟩, h3⟩,
            fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨lt_of_le_of_ne h1 hne.symm, h2⟩, h3⟩⟩
        have hF_val : stripF K s hs_pos i y =
            volume.real {t ∈ Icc (s i) 1 | e.symm (t, φ y) ∈ K} / ℓ i := by
          unfold stripF; rw [← hℓ_def i, if_neg hℓ_pos.ne']
        rw [hIcc_eq] at htoR
        have hmul_F : ℓ i * stripF K s hs_pos i y =
            volume.real {t ∈ Icc (s i) 1 | e.symm (t, φ y) ∈ K} := by
          rw [hF_val, mul_div_cancel₀ _ hℓ_pos.ne']
        linarith
      simp_rw [hfib, integral_const_mul]
      have hb_i : b i = ∫ y, (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1)) := by
        dsimp only [b]; rw [if_neg hℓ_pos.ne']
      rw [← hb_i]; dsimp only [w]; ring
  have hb_nn : ∀ i, 0 ≤ b i := fun i => by
    dsimp only [b]; split_ifs with hℓ0
    · exact le_rfl
    · have hsi_lt : s i < 1 := by
        have hpos : 0 < ℓ i := lt_of_le_of_ne (hℓ_bd i).1 (Ne.symm hℓ0)
        linarith [hℓ_def i]
      obtain ⟨_, _, _, hFbd, _, _, _⟩ := stripF_props hK.toConvexBody hs_pos i hsi_lt
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_cubeProb_mem (m + 1)] with y hy
      show 0 ≤ 1 - stripF K s hs_pos i y; linarith [(hFbd y hy).2]
  have hb_le_4τ : ∀ i, b i ≤ 4 * τ := by
    intro i
    rcases eq_or_lt_of_le (hℓ_bd i).1 with hℓ0 | hℓ_pos
    · dsimp only [b]; rw [if_pos hℓ0.symm]; positivity
    · have hsi_lt : s i < 1 := by linarith [hℓ_def i]
      have hpos_sub : Upos i \ K ⊆ {x : Space (m + 2) | x i ∈ Ioc (s i) 1} ∩ Kᶜ :=
        fun x ⟨hxU, hxK⟩ => ⟨⟨hxU.2.2, ((Witnesses.cube_eq_pi (m + 2) ▸ hxU.1) i (mem_univ i)).2⟩, hxK⟩
      have hpos_prob : (cubeProb (m + 2)).real (Upos i \ K) = w i * ℓ i * b i / 2 := by
        have hdisj_pn : Disjoint (Upos i \ K) (Uneg i \ K) := Set.disjoint_left.mpr fun x h1 h2 => by
          linarith [h1.1.2.2, h2.1.2.2, hs_pos i]
        have hM_split : M i = (Upos i \ K) ∪ (Uneg i \ K) := by
          ext x; simp only [M, U, Set.mem_sdiff, mem_union]; tauto
        have hneg_M : Uneg i \ K = Neg.neg ⁻¹' (Upos i \ K) := by
          ext x
          have hKneg : -x ∈ K ↔ x ∈ K := ⟨fun h => by simpa using hK.symm (-x) h, hK.symm x⟩
          simp only [Set.mem_sdiff, mem_preimage, hUneg_eq i, hKneg]
        have h1 := hM_prob i
        rw [hM_split, measureReal_union hdisj_pn ((hUneg_m i).diff hKm), hneg_M,
          cubeProb_real_neg_preimage] at h1
        linarith
      have hIsub : Ioc (s i) 1 ⊆ Icc (-1 : ℝ) 1 := fun t ht => ⟨by linarith [hs_pos i, ht.1], ht.2⟩
      have hle_int : (cubeProb (m + 2)).real (Upos i \ K) ≤
          (∫ t in Ioc (s i) 1, (1 - sliceQ K i t)) / 2 := by
        rw [← integral_sliceQ_compl_on_set hK.toConvexBody hsub i (Ioc (s i) 1) measurableSet_Ioc hIsub]
        haveI := cubeProb_isProbabilityMeasure (m + 2)
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hpos_sub)
      have hs_le_β : s i ≤ β₀ i := by
        rw [hs_eq i, hℓ_eq i]
        have h1 : 1 - β₀ i ≤ (1 - β₀ i) / τ := by
          rw [le_div_iff₀ hτ_pos]; nlinarith [hβ_bd i, h4τ_half]
        linarith
      have hI_split : Ioc (s i) 1 = Ioc (s i) (β₀ i) ∪ Ioc (β₀ i) 1 :=
        (Set.Ioc_union_Ioc_eq_Ioc hs_le_β (hβ_bd i).2).symm
      have hint_f : ∀ J : Set ℝ, J ⊆ Icc (-1 : ℝ) 1 → IntegrableOn (fun t => 1 - sliceQ K i t) J volume :=
        fun J hJ => by
          haveI : IsFiniteMeasure (volume.restrict J) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hJ).trans_lt (by simp)⟩
          exact Integrable.of_bound (measurable_const.sub (measurable_sliceQ hK.toConvexBody i)).aestronglyMeasurable 1
            (Eventually.of_forall fun t => by
              rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [sliceQ_le_one hsub i t])]
              linarith [sliceQ_nonneg K i t])
      have hI1_sub : Ioc (s i) (β₀ i) ⊆ Icc (-1 : ℝ) 1 := fun t ht =>
        ⟨by linarith [hs_pos i, ht.1], ht.2.trans (hβ_bd i).2⟩
      have hI2_sub : Ioc (β₀ i) 1 ⊆ Icc (-1 : ℝ) 1 := fun t ht =>
        ⟨by linarith [(hβ_bd i).1, ht.1], ht.2⟩
      have hdisj_Ioc : Disjoint (Ioc (s i) (β₀ i)) (Ioc (β₀ i) 1) :=
        Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1.2 h2.1
      have hpart_int : (∫ t in Ioc (s i) 1, (1 - sliceQ K i t)) =
          (∫ t in Ioc (s i) (β₀ i), (1 - sliceQ K i t)) +
          (∫ t in Ioc (β₀ i) 1, (1 - sliceQ K i t)) := by
        rw [hI_split, setIntegral_union hdisj_Ioc measurableSet_Ioc (hint_f _ hI1_sub) (hint_f _ hI2_sub)]
      have hpart1 : (∫ t in Ioc (s i) (β₀ i), (1 - sliceQ K i t)) ≤ τ * ℓ i := by
        have hae : ∀ᵐ t ∂(volume.restrict (Ioc (s i) (β₀ i))), 1 - sliceQ K i t ≤ τ := by
          have hnull : volume ({β₀ i} : Set ℝ) = 0 := by simp
          rw [ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht htI
          have hlt : t < β₀ i := lt_of_le_of_ne htI.2 ht
          have h0 : 0 ≤ t := (hs_pos i).le.trans htI.1.le
          linarith [hlt_ge i t ⟨h0, hlt⟩]
        have h1 : (∫ t in Ioc (s i) (β₀ i), (1 - sliceQ K i t)) ≤
            ∫ _t in Ioc (s i) (β₀ i), τ :=
          integral_mono_ae (hint_f _ hI1_sub) (integrableOn_const (by simp)) hae
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hs_le_β)] at h1
        have hlen : β₀ i - s i ≤ ℓ i := by linarith [(hβ_bd i).2, hℓ_def i]
        nlinarith
      have hpart2 : (∫ t in Ioc (β₀ i) 1, (1 - sliceQ K i t)) ≤ τ * ℓ i := by
        have h1 : (∫ t in Ioc (β₀ i) 1, (1 - sliceQ K i t)) ≤ ∫ _t in Ioc (β₀ i) 1, (1 : ℝ) :=
          setIntegral_mono_on (hint_f _ hI2_sub) (integrableOn_const (by simp)) measurableSet_Ioc
            fun t _ => by linarith [sliceQ_nonneg K i t]
        rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc,
          max_eq_left (sub_nonneg.mpr (hβ_bd i).2)] at h1
        have hδ_eq : 1 - β₀ i = τ * ℓ i := by
          rw [hℓ_eq i]; dsimp only [τ, a]; field_simp [hτ_pos.ne']
        have h1' : (∫ t in Ioc (β₀ i) 1, (1 - sliceQ K i t)) ≤ 1 - β₀ i := h1
        linarith
      have hbound_prod : w i * ℓ i * b i ≤ 2 * τ * ℓ i := by linarith
      have hw_ge_half : (1 / 2 : ℝ) ≤ w i := by linarith [hw_lo i]
      have hℓb_nn : 0 ≤ ℓ i * b i := mul_nonneg hℓ_pos.le (hb_nn i)
      have h1 : (1 / 2 : ℝ) * (ℓ i * b i) ≤ 2 * τ * ℓ i := by nlinarith
      nlinarith
  have hM_trace : ∀ i, w i * ℓ i * (2 * b i + S i - 12 * L * b i) ≤
      ∫ x in M i, totalScore x ∂(cubeProb (m + 2)) := by
    intro i
    rcases eq_or_lt_of_le (hℓ_bd i).1 with hℓ0 | hℓ_pos
    · have hsi1 : s i = 1 := by linarith [hℓ_def i]
      have hM_emp : M i = ∅ := by
        ext x; simp only [M, Set.mem_sdiff, hU_eq_abs, mem_empty_iff_false, iff_false]
        rintro ⟨⟨hxQ, _, hgt⟩, _⟩
        have hxi : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 2) ▸ hxQ) i (mem_univ i))
        rw [hsi1] at hgt; linarith
      rw [hM_emp, setIntegral_empty, ← hℓ0]; simp
    · have hsi_lt : s i < 1 := by linarith [hℓ_def i]
      have hdisj_pn : Disjoint (Upos i \ K) (Uneg i \ K) := Set.disjoint_left.mpr fun x h1 h2 => by
        linarith [h1.1.2.2, h2.1.2.2, hs_pos i]
      have hM_split : M i = (Upos i \ K) ∪ (Uneg i \ K) := by
        ext x; simp only [M, U, Set.mem_sdiff, mem_union]; tauto
      have hneg_M : Uneg i \ K = Neg.neg ⁻¹' (Upos i \ K) := by
        ext x
        have hKneg : -x ∈ K ↔ x ∈ K := ⟨fun h => by simpa using hK.symm (-x) h, hK.symm x⟩
        simp only [Set.mem_sdiff, mem_preimage, hUneg_eq i, hKneg]
      have htot_cont : Continuous (totalScore (n := m + 2)) := by unfold totalScore coordScore; fun_prop
      have htot_int : Integrable (totalScore (n := m + 2)) (cubeProb (m + 2)) :=
        integrable_continuous_cubeProb htot_cont
      have htot_even : ∀ x : Space (m + 2), totalScore (-x) = totalScore x := fun x => by
        unfold totalScore coordScore; simp [Pi.neg_apply]
      rw [hM_split, setIntegral_union hdisj_pn ((hUneg_m i).diff hKm) htot_int.integrableOn htot_int.integrableOn,
        hneg_M, setIntegral_neg_preimage_cubeProb (Upos i \ K) ((hUpos_m i).diff hKm) totalScore htot_even]
      have hpos_int : (∫ x in Upos i \ K, totalScore x ∂(cubeProb (m + 2))) =
          ∫ x in Upos i, Kᶜ.indicator totalScore x ∂(cubeProb (m + 2)) := by
        rw [integral_indicator hKm.compl, Measure.restrict_restrict hKm.compl,
          show Kᶜ ∩ Upos i = Upos i \ K by ext x; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]; tauto]
      rw [hpos_int, integral_first_strip_pos s hs_pos hs_hi i hsi_lt
        (Kᶜ.indicator totalScore) (htot_cont.measurable.indicator hKm.compl) (3 * ((m + 2 : ℕ) : ℝ))
        (fun x hxQ => by
          by_cases hx : x ∈ Kᶜ
          · rw [indicator_of_mem hx]
            unfold totalScore
            calc |∑ r : Fin (m + 2), coordScore r x|
                ≤ ∑ r : Fin (m + 2), |coordScore r x| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _r : Fin (m + 2), (3 : ℝ) := by
                  refine Finset.sum_le_sum fun r _ => ?_
                  have hxr : |x r| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 2) ▸ hxQ) r (mem_univ r))
                  have hxr2 : (x r) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x r)]
                  unfold coordScore; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x r)]
              _ = 3 * ((m + 2 : ℕ) : ℝ) := by simp [Finset.sum_const, mul_comm]
          · rw [indicator_of_notMem hx, abs_zero]; positivity)]
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
      let φ := diagFrame (stripScaleVec s i) (stripScaleVec_pos hs_pos i)
      have hfib_ge : ∀ y ∈ cube (m + 1),
          ℓ i * (1 - stripF K s hs_pos i y) * (2 + totalScore y - 12 * L) ≤
          ∫ t in Ioc (s i) 1, Kᶜ.indicator totalScore (e.symm (t, φ y)) := by
        intro y hyQ
        have hpt : ∀ t ∈ Ioc (s i) 1,
            Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (t, φ y)) * (2 + totalScore y - 12 * L) ≤
            Kᶜ.indicator totalScore (e.symm (t, φ y)) := by
          intro t ht
          by_cases htK : e.symm (t, φ y) ∈ Kᶜ
          · rw [indicator_of_mem htK, indicator_of_mem htK, one_mul]
            unfold totalScore
            rw [Fin.sum_univ_succAbove _ i]
            have hcoord_i : 2 - 6 * L ≤ coordScore i (e.symm (t, φ y)) := by
              have he_i : e.symm (t, φ y) i = t := by simp [e]
              rw [coordScore, he_i]
              have hsi_sq : (s i) ^ 2 ≤ t ^ 2 := by nlinarith [hs_pos i, ht.1]
              have hℓi_le : ℓ i ≤ L :=
                Finset.single_le_sum (fun j _ => (hℓ_bd j).1) (Finset.mem_univ i)
              have hs_sq : (s i) ^ 2 = (1 - ℓ i) ^ 2 := by rw [hs_eq i]
              nlinarith [sq_nonneg (ℓ i)]
            have hcoord_tr : ∀ k : Fin (m + 1),
                coordScore k y - 6 * (1 - stripScaleVec s i k) ≤
                coordScore (i.succAbove k) (e.symm (t, φ y)) := by
              intro k
              have he_s : e.symm (t, φ y) (i.succAbove k) = stripScaleVec s i k * y k := by
                simp [e, φ, diagFrame]
              rw [coordScore, coordScore, he_s]
              have hyk : |y k| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 1) ▸ hyQ) k (mem_univ k))
              have hyk2 : (y k) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (y k)]
              have hsc0 : 0 ≤ stripScaleVec s i k := (stripScaleVec_pos hs_pos i k).le
              have hsc1 : stripScaleVec s i k ≤ 1 := by
                unfold stripScaleVec; split_ifs; exact hs_hi _; exact le_rfl
              have hdiff : 3 * (stripScaleVec s i k * y k) ^ 2 - 1 - (3 * (y k) ^ 2 - 1) =
                  -3 * (1 - stripScaleVec s i k) * (1 + stripScaleVec s i k) * (y k) ^ 2 := by ring
              have hbd : 3 * (1 - stripScaleVec s i k) * (1 + stripScaleVec s i k) * (y k) ^ 2 ≤
                  6 * (1 - stripScaleVec s i k) := by
                have h1 : (1 + stripScaleVec s i k) * (y k) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (y k)]
                nlinarith [show 0 ≤ 1 - stripScaleVec s i k by linarith]
              linarith
            have hsum_tr := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hcoord_tr k
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_tr
            have hsum_sc : ∑ k : Fin (m + 1), (1 - stripScaleVec s i k) ≤ L := by
              rw [hL_eq_s, Fin.sum_univ_succAbove _ i]
              have h1 : ∑ k : Fin (m + 1), (1 - stripScaleVec s i k) ≤
                  ∑ k : Fin (m + 1), (1 - s (i.succAbove k)) :=
                Finset.sum_le_sum fun k _ => by
                  unfold stripScaleVec; split_ifs
                  · exact le_rfl
                  · linarith [hs_hi (i.succAbove k)]
              linarith [hs_hi i]
            linarith
          · rw [indicator_of_notMem htK, indicator_of_notMem htK, zero_mul]
        have hSm : MeasurableSet {t : ℝ | e.symm (t, φ y) ∈ K} :=
          hKm.preimage (e.symm.measurable.comp measurable_prodMk_right)
        have hcont_t : Continuous (fun t : ℝ => e.symm (t, φ y)) := by
          refine continuous_pi fun r => ?_
          by_cases hri : r = i
          · subst hri; simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
              Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]; exact continuous_id
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri
            simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
              Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]; exact continuous_const
        have hintL : IntegrableOn (fun t => Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (t, φ y)) *
            (2 + totalScore y - 12 * L)) (Ioc (s i) 1) volume := by
          have hfun : (fun t => Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (t, φ y)) *
              (2 + totalScore y - 12 * L)) =
              {t : ℝ | e.symm (t, φ y) ∈ K}ᶜ.indicator (fun _ => 2 + totalScore y - 12 * L) := by
            ext t; by_cases ht : e.symm (t, φ y) ∈ K <;> simp [ht]
          rw [hfun]
          haveI : IsFiniteMeasure (volume.restrict (Ioc (s i) 1)) :=
            ⟨by rw [Measure.restrict_apply_univ]; simp⟩
          exact (integrable_const _).indicator hSm.compl
        have hintR : IntegrableOn (fun t => Kᶜ.indicator totalScore (e.symm (t, φ y))) (Ioc (s i) 1) volume := by
          have hfun : (fun t => Kᶜ.indicator totalScore (e.symm (t, φ y))) =
              {t : ℝ | e.symm (t, φ y) ∈ K}ᶜ.indicator (fun t => totalScore (e.symm (t, φ y))) := by
            ext t; by_cases ht : e.symm (t, φ y) ∈ K <;> simp [ht]
          rw [hfun]
          exact ((htot_cont.comp hcont_t).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Ioc_subset_Icc_self |>.indicator hSm.compl
        have hmono := setIntegral_mono_on hintL hintR measurableSet_Ioc hpt
        rw [integral_mul_const] at hmono
        have hlen_eq : (∫ t in Ioc (s i) 1, Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (t, φ y))) =
            ℓ i * (1 - stripF K s hs_pos i y) := by
          have hfun : (fun t : ℝ => Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (t, φ y))) =
              {t : ℝ | e.symm (t, φ y) ∈ K}ᶜ.indicator (fun _ => (1 : ℝ)) := by
            ext t; by_cases ht : e.symm (t, φ y) ∈ K <;> simp [ht]
          rw [hfun, integral_indicator hSm.compl, Measure.restrict_restrict hSm.compl,
            setIntegral_const, smul_eq_mul, mul_one]
          have hsplit := measure_inter_add_sdiff (Ioc (s i) 1) hSm (μ := volume)
          have hIfin : volume (Ioc (s i) 1) < ∞ := by simp
          have htoR : volume.real (Ioc (s i) 1 ∩ {t : ℝ | e.symm (t, φ y) ∈ K}) +
              volume.real ({t : ℝ | e.symm (t, φ y) ∈ K}ᶜ ∩ Ioc (s i) 1) = ℓ i := by
            have hcomm : Ioc (s i) 1 \ {t : ℝ | e.symm (t, φ y) ∈ K} =
                {t : ℝ | e.symm (t, φ y) ∈ K}ᶜ ∩ Ioc (s i) 1 := by ext t; simp [and_comm]
            rw [← hcomm]; unfold Measure.real
            rw [← ENNReal.toReal_add ((measure_mono inter_subset_left).trans_lt hIfin).ne
              ((measure_mono sdiff_subset).trans_lt hIfin).ne, hsplit,
              show (volume (Ioc (s i) 1)).toReal = volume.real (Ioc (s i) 1) from rfl,
              Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hsi_lt.le), hℓ_def i]
          have hIcc_eq : volume.real (Ioc (s i) 1 ∩ {t : ℝ | e.symm (t, φ y) ∈ K}) =
              volume.real {t ∈ Icc (s i) 1 | e.symm (t, φ y) ∈ K} := by
            unfold Measure.real; congr 1; refine measure_congr ?_
            have hnull : volume ({s i} : Set ℝ) = 0 := by simp
            filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
            simp only [mem_inter_iff, mem_Ioc, mem_ofPred_eq, mem_Icc]
            have hne : t ≠ s i := ht
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1.le, h2⟩, h3⟩,
              fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨lt_of_le_of_ne h1 hne.symm, h2⟩, h3⟩⟩
          have hF_val : stripF K s hs_pos i y =
              volume.real {t ∈ Icc (s i) 1 | e.symm (t, φ y) ∈ K} / ℓ i := by
            unfold stripF; rw [← hℓ_def i, if_neg hℓ_pos.ne']
          rw [hIcc_eq] at htoR
          have hmul_F : ℓ i * stripF K s hs_pos i y =
              volume.real {t ∈ Icc (s i) 1 | e.symm (t, φ y) ∈ K} := by
            rw [hF_val, mul_div_cancel₀ _ hℓ_pos.ne']
          linarith
        rwa [hlen_eq] at hmono
      obtain ⟨_, _, hFm, hFbd, _, _, _⟩ := stripF_props hK.toConvexBody hs_pos i hsi_lt
      have hint_lhs : Integrable (fun y => ℓ i * (1 - stripF K s hs_pos i y) *
          (2 + totalScore y - 12 * L)) (cubeProb (m + 1)) := by
        have htot1_cont : Continuous (totalScore (n := m + 1)) := by unfold totalScore coordScore; fun_prop
        refine Integrable.of_bound ((measurable_const.mul (measurable_const.sub hFm)).mul
          ((measurable_const.add htot1_cont.measurable).sub measurable_const)).aestronglyMeasurable
          (ℓ i * (2 + 3 * ((m + 1 : ℕ) : ℝ) + 12 * L)) (by
            filter_upwards [ae_cubeProb_mem (m + 1)] with y hy
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hℓ_pos,
              abs_of_nonneg (by linarith [(hFbd y hy).2])]
            have h1 : 1 - stripF K s hs_pos i y ≤ 1 := by linarith [(hFbd y hy).1]
            have htot_bd : |totalScore y| ≤ 3 * ((m + 1 : ℕ) : ℝ) := by
              unfold totalScore
              calc |∑ k : Fin (m + 1), coordScore k y|
                  ≤ ∑ k : Fin (m + 1), |coordScore k y| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _k : Fin (m + 1), (3 : ℝ) := by
                    refine Finset.sum_le_sum fun k _ => ?_
                    have hyk : |y k| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 1) ▸ hy) k (mem_univ k))
                    have hyk2 : (y k) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (y k)]
                    unfold coordScore; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y k)]
                _ = 3 * ((m + 1 : ℕ) : ℝ) := by simp [Finset.sum_const, mul_comm]
            have h2 : |2 + totalScore y - 12 * L| ≤ 2 + 3 * ((m + 1 : ℕ) : ℝ) + 12 * L := by
              rw [abs_le]; constructor <;> linarith [(abs_le.mp htot_bd).1, (abs_le.mp htot_bd).2]
            calc ℓ i * (1 - stripF K s hs_pos i y) * |2 + totalScore y - 12 * L|
                ≤ ℓ i * 1 * (2 + 3 * ((m + 1 : ℕ) : ℝ) + 12 * L) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h1 hℓ_pos.le) h2 (abs_nonneg _) (by positivity)
              _ = ℓ i * (2 + 3 * ((m + 1 : ℕ) : ℝ) + 12 * L) := by ring)
      have hint_rhs : Integrable (fun y => ∫ t in Ioc (s i) 1, Kᶜ.indicator totalScore (e.symm (t, φ y)))
          (cubeProb (m + 1)) := by
        have hmeas_int : StronglyMeasurable (fun y => ∫ t in Ioc (s i) 1, Kᶜ.indicator totalScore (e.symm (t, φ y))) :=
          ((htot_cont.measurable.indicator hKm.compl).comp (e.symm.measurable.comp
            (measurable_snd.prodMk (φ.toLinearMap.continuous_of_finiteDimensional.measurable.comp
              measurable_fst)))).stronglyMeasurable.integral_prod_right'
        refine Integrable.of_bound hmeas_int.aestronglyMeasurable (ℓ i * (3 * ((m + 2 : ℕ) : ℝ))) (by
          filter_upwards [ae_cubeProb_mem (m + 1)] with y hy
          rw [Real.norm_eq_abs]
          have hbd_t : ∀ t ∈ Ioc (s i) 1,
              |Kᶜ.indicator totalScore (e.symm (t, φ y))| ≤ 3 * ((m + 2 : ℕ) : ℝ) := by
            intro t ht
            by_cases hx : e.symm (t, φ y) ∈ Kᶜ
            · rw [indicator_of_mem hx]
              have hxQ : e.symm (t, φ y) ∈ cube (m + 2) := by
                rw [Witnesses.cube_eq_pi, mem_univ_pi]; intro r
                by_cases hri : r = i
                · subst hri
                  have he_i : e.symm (t, φ y) r = t := by simp [e]
                  rw [he_i]; exact ⟨by linarith [hs_pos r, ht.1], ht.2⟩
                · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri
                  have he_s : e.symm (t, φ y) (i.succAbove k) = stripScaleVec s i k * y k := by
                    simp [e, φ, diagFrame]
                  rw [he_s, mem_Icc, ← abs_le, abs_mul, abs_of_pos (stripScaleVec_pos hs_pos i k)]
                  have hyk : |y k| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 1) ▸ hy) k (mem_univ k))
                  have hle1 : stripScaleVec s i k ≤ 1 := by
                    unfold stripScaleVec; split_ifs; exact hs_hi _; exact le_rfl
                  nlinarith [abs_nonneg (y k)]
              unfold totalScore
              calc |∑ r : Fin (m + 2), coordScore r (e.symm (t, φ y))|
                  ≤ ∑ r : Fin (m + 2), |coordScore r (e.symm (t, φ y))| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _r : Fin (m + 2), (3 : ℝ) := by
                    refine Finset.sum_le_sum fun r _ => ?_
                    have hxr : |e.symm (t, φ y) r| ≤ 1 :=
                      abs_le.mpr ((Witnesses.cube_eq_pi (m + 2) ▸ hxQ) r (mem_univ r))
                    have hxr2 : (e.symm (t, φ y) r) ^ 2 ≤ 1 := by
                      rw [← sq_abs]; nlinarith [abs_nonneg (e.symm (t, φ y) r)]
                    unfold coordScore; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (e.symm (t, φ y) r)]
                _ = 3 * ((m + 2 : ℕ) : ℝ) := by simp [Finset.sum_const, mul_comm]
            · rw [indicator_of_notMem hx, abs_zero]; positivity
          have h1 : |∫ t in Ioc (s i) 1, Kᶜ.indicator totalScore (e.symm (t, φ y))| ≤
              ∫ t in Ioc (s i) 1, |Kᶜ.indicator totalScore (e.symm (t, φ y))| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (μ := volume.restrict (Ioc (s i) 1)) (fun t => Kᶜ.indicator totalScore (e.symm (t, φ y)))
          have h2 : (∫ t in Ioc (s i) 1, |Kᶜ.indicator totalScore (e.symm (t, φ y))|) ≤
              ∫ _t in Ioc (s i) 1, (3 * ((m + 2 : ℕ) : ℝ)) := by
            refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioc hbd_t
            have hcont_t : Continuous (fun t : ℝ => e.symm (t, φ y)) := by
              refine continuous_pi fun r => ?_
              by_cases hri : r = i
              · subst hri; simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
                  Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]; exact continuous_id
              · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri
                simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
                  Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]; exact continuous_const
            have hSm : MeasurableSet {t : ℝ | e.symm (t, φ y) ∈ K} :=
              hKm.preimage (e.symm.measurable.comp measurable_prodMk_right)
            have hfun : (fun t => |Kᶜ.indicator totalScore (e.symm (t, φ y))|) =
                {t : ℝ | e.symm (t, φ y) ∈ K}ᶜ.indicator (fun t => |totalScore (e.symm (t, φ y))|) := by
              ext t; by_cases ht : e.symm (t, φ y) ∈ K <;> simp [ht]
            rw [hfun]
            exact (((htot_cont.comp hcont_t).abs).continuousOn.integrableOn_compact isCompact_Icc).mono_set
              Ioc_subset_Icc_self |>.indicator hSm.compl
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc,
            max_eq_left (sub_nonneg.mpr hsi_lt.le), ← hℓ_def i] at h2
          exact h1.trans h2)
      have hint_mono := integral_mono_ae hint_lhs hint_rhs
        (by filter_upwards [ae_cubeProb_mem (m + 1)] with y hy; exact hfib_ge y hy)
      have hlhs_eval : (∫ y, ℓ i * (1 - stripF K s hs_pos i y) * (2 + totalScore y - 12 * L) ∂(cubeProb (m + 1))) =
          ℓ i * (2 * b i + S i - 12 * L * b i) := by
        have h1 : (fun y => ℓ i * (1 - stripF K s hs_pos i y) * (2 + totalScore y - 12 * L)) =
            fun y => (ℓ i * (2 - 12 * L)) * (1 - stripF K s hs_pos i y) +
              ℓ i * (totalScore y * (1 - stripF K s hs_pos i y)) := by ext y; ring
        have htot1_cont : Continuous (totalScore (n := m + 1)) := by unfold totalScore coordScore; fun_prop
        have htot1_bd : ∀ y ∈ cube (m + 1), |totalScore y| ≤ 3 * ((m + 1 : ℕ) : ℝ) := fun y hy => by
          unfold totalScore
          calc |∑ k : Fin (m + 1), coordScore k y|
              ≤ ∑ k : Fin (m + 1), |coordScore k y| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k : Fin (m + 1), (3 : ℝ) := by
                refine Finset.sum_le_sum fun k _ => ?_
                have hyk : |y k| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 1) ▸ hy) k (mem_univ k))
                have hyk2 : (y k) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (y k)]
                unfold coordScore; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y k)]
            _ = 3 * ((m + 1 : ℕ) : ℝ) := by simp [Finset.sum_const, mul_comm]
        have hg_int : Integrable (fun y => 1 - stripF K s hs_pos i y) (cubeProb (m + 1)) :=
          Integrable.of_bound (measurable_const.sub hFm).aestronglyMeasurable 1 (by
            filter_upwards [ae_cubeProb_mem (m + 1)] with y hy
            rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hFbd y hy).2])]
            linarith [(hFbd y hy).1])
        have hSg_int : Integrable (fun y => totalScore y * (1 - stripF K s hs_pos i y)) (cubeProb (m + 1)) :=
          Integrable.of_bound (htot1_cont.measurable.mul (measurable_const.sub hFm)).aestronglyMeasurable
            (3 * ((m + 1 : ℕ) : ℝ)) (by
              filter_upwards [ae_cubeProb_mem (m + 1)] with y hy
              have h1sub_nn : 0 ≤ 1 - stripF K s hs_pos i y := by linarith [(hFbd y hy).2]
              have h1sub_le : 1 - stripF K s hs_pos i y ≤ 1 := by linarith [(hFbd y hy).1]
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1sub_nn]
              exact (mul_le_of_le_one_right (abs_nonneg _) h1sub_le).trans (htot1_bd y hy))
        rw [h1, integral_add (hg_int.const_mul _) (hSg_int.const_mul _),
          integral_const_mul, integral_const_mul]
        have hb_i : b i = ∫ y, (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1)) := by
          dsimp only [b]; rw [if_neg hℓ_pos.ne']
        have hS_i : S i = ∫ y, totalScore y * (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1)) := by
          dsimp only [S]; rw [if_neg hℓ_pos.ne']
        rw [← hb_i, ← hS_i]; ring
      rw [hlhs_eval] at hint_mono
      have hw_pos : 0 < w i := by linarith [hw_lo i]
      have hmul := mul_le_mul_of_nonneg_left hint_mono (show 0 ≤ w i / 2 by positivity)
      dsimp only [w] at hmul ⊢; linarith
  -- Step 5: Budget inequality (eq:rowbudget)
  have hsum_wlb : ∑ i : Fin (m + 2), w i * ℓ i * b i = a - a₀_in := by
    simp_rw [← hM_prob]; linarith [ha_part]
  have hsum_wlb_le : ∑ i : Fin (m + 2), w i * ℓ i * b i ≤ a := by linarith
  have hS_neg_bd : ∀ i, -C_neg * b i * (200 * a ^ ((1 : ℝ) / 8)) ≤ S i := by
    intro i
    rcases eq_or_lt_of_le (hℓ_bd i).1 with hℓ0 | hℓ_pos
    · have hb0 : b i = 0 := by dsimp only [b]; rw [if_pos hℓ0.symm]
      have hS0 : S i = 0 := by dsimp only [S]; rw [if_pos hℓ0.symm]
      rw [hb0, hS0]; simp
    · rcases eq_or_lt_of_le (hb_nn i) with hb0 | hb_pos
      · have hsi_lt : s i < 1 := by linarith [hℓ_def i]
        obtain ⟨_, _, hFm, hFbd, _, _, _⟩ := stripF_props hK.toConvexBody hs_pos i hsi_lt
        have hg_zero : (fun y => 1 - stripF K s hs_pos i y) =ᵐ[cubeProb (m + 1)] 0 := by
          have hg_int : Integrable (fun y => 1 - stripF K s hs_pos i y) (cubeProb (m + 1)) :=
            Integrable.of_bound (measurable_const.sub hFm).aestronglyMeasurable 1 (by
              filter_upwards [ae_cubeProb_mem (m + 1)] with y hy
              rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hFbd y hy).2])]
              linarith [(hFbd y hy).1])
          have hb_int0 : (∫ y, (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1))) = 0 := by
            have := hb0.symm; dsimp only [b] at this; rwa [if_neg hℓ_pos.ne'] at this
          exact (integral_eq_zero_iff_of_nonneg_ae
            (by filter_upwards [ae_cubeProb_mem (m + 1)] with y hy
                show 0 ≤ 1 - stripF K s hs_pos i y; linarith [(hFbd y hy).2])
            hg_int).mp hb_int0
        have hS0 : S i = 0 := by
          dsimp only [S]; rw [if_neg hℓ_pos.ne']
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hg_zero] with y hy
          have hy' : 1 - stripF K s hs_pos i y = 0 := by
            simpa [Pi.zero_apply] using hy
          rw [hy', mul_zero]; rfl
        rw [← hb0, hS0]; simp
      · have hsi_lt : s i < 1 := by linarith [hℓ_def i]
        have hb_eq : b i = ∫ y, (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1)) := by
          dsimp only [b]; rw [if_neg hℓ_pos.ne']
        have hS_eq : S i = ∫ y, totalScore y * (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1)) := by
          dsimp only [S]; rw [if_neg hℓ_pos.ne']
        have hneg := strip_neg_score_bound hK.toConvexBody hs_pos i hsi_lt hC_lc hC_bm
          hLC hBM (hb_eq ▸ hb_pos) (hb_eq ▸ (hb_le_4τ i).trans h4τ_half)
        rw [← hb_eq, ← hS_eq] at hneg
        have hmono_log := mul_log_exp_div_mono hb_pos (hb_le_4τ i) (h4τ_half.trans (by norm_num))
        have htau_log := tau_log_le_a_eighth ha_pos' ha_24'
        have hprod_le : b i ^ 2 * Real.log (Real.exp 1 / b i) ≤ b i * (200 * a ^ ((1 : ℝ) / 8)) := by
          calc b i ^ 2 * Real.log (Real.exp 1 / b i)
              = b i * (b i * Real.log (Real.exp 1 / b i)) := by ring
            _ ≤ b i * ((4 * τ) * Real.log (Real.exp 1 / (4 * τ))) :=
                mul_le_mul_of_nonneg_left hmono_log hb_pos.le
            _ ≤ b i * (200 * a ^ ((1 : ℝ) / 8)) :=
                mul_le_mul_of_nonneg_left htau_log hb_pos.le
        have hmul_C := mul_le_mul_of_nonneg_left hprod_le hC_neg_pos.le
        dsimp only [C_neg] at hmul_C ⊢
        linarith
  have hbudget : c_diff * a₀_in + ∑ i : Fin (m + 2), w i * ℓ i * max (S i) 0 ≤
      missingTrace K - 2 * a + C_bud * a ^ ((9 : ℝ) / 8) := by
    have hsum_tr := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hM_trace i
    have hS_split : ∀ i, w i * ℓ i * max (S i) 0 - w i * ℓ i * (C_neg * b i * (200 * a ^ ((1 : ℝ) / 8))) ≤
        w i * ℓ i * S i := by
      intro i
      have hwl_nn : 0 ≤ w i * ℓ i := mul_nonneg (by linarith [hw_lo i]) (hℓ_bd i).1
      have hmax_le : max (S i) 0 - C_neg * b i * (200 * a ^ ((1 : ℝ) / 8)) ≤ S i := by
        rcases le_total 0 (S i) with hS0 | hS0
        · rw [max_eq_left hS0]
          have : 0 ≤ C_neg * b i * (200 * a ^ ((1 : ℝ) / 8)) :=
            mul_nonneg (mul_nonneg hC_neg_pos.le (hb_nn i)) (by positivity)
          linarith
        · rw [max_eq_right hS0]; linarith [hS_neg_bd i]
      nlinarith
    have hsum_S : (∑ i : Fin (m + 2), w i * ℓ i * max (S i) 0) -
        C_neg * (200 * a ^ ((1 : ℝ) / 8)) * a ≤
        ∑ i : Fin (m + 2), w i * ℓ i * S i := by
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hS_split i
      rw [Finset.sum_sub_distrib] at h1
      have h2 : ∑ i : Fin (m + 2), w i * ℓ i * (C_neg * b i * (200 * a ^ ((1 : ℝ) / 8))) =
          C_neg * (200 * a ^ ((1 : ℝ) / 8)) * ∑ i : Fin (m + 2), w i * ℓ i * b i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h2] at h1
      have hnn : 0 ≤ C_neg * (200 * a ^ ((1 : ℝ) / 8)) :=
        mul_nonneg hC_neg_pos.le (by positivity)
      nlinarith [hsum_wlb_le]
    have hsum_expand : ∑ i : Fin (m + 2), w i * ℓ i * (2 * b i + S i - 12 * L * b i) =
        2 * (a - a₀_in) + (∑ i : Fin (m + 2), w i * ℓ i * S i) - 12 * L * (a - a₀_in) := by
      have hrew : ∀ i, w i * ℓ i * (2 * b i + S i - 12 * L * b i) =
          2 * (w i * ℓ i * b i) + w i * ℓ i * S i - 12 * L * (w i * ℓ i * b i) := fun i => by ring
      simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_wlb]
    rw [hsum_expand] at hsum_tr
    have hLa_le : 12 * L * a ≤ 24 * a ^ ((9 : ℝ) / 8) := by
      have ha32 : Real.sqrt a * a = a ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, show a ^ ((3 : ℝ) / 2) = a ^ ((1 : ℝ) / 2) * a ^ (1 : ℝ) by
          rw [← Real.rpow_add ha_pos']; norm_num, Real.rpow_one]
      have ha32_le : a ^ ((3 : ℝ) / 2) ≤ a ^ ((9 : ℝ) / 8) :=
        Real.rpow_le_rpow_of_exponent_ge ha_pos' (ha_24'.trans (by norm_num)) (by norm_num)
      calc 12 * L * a ≤ 12 * (2 * Real.sqrt a) * a := by nlinarith [hL_sqrt]
        _ = 24 * (Real.sqrt a * a) := by ring
        _ = 24 * a ^ ((3 : ℝ) / 2) := by rw [ha32]
        _ ≤ 24 * a ^ ((9 : ℝ) / 8) := mul_le_mul_of_nonneg_left ha32_le (by norm_num)
    have ha18_mul : a ^ ((1 : ℝ) / 8) * a = a ^ ((9 : ℝ) / 8) := by
      rw [show (9 : ℝ) / 8 = (1 : ℝ) / 8 + 1 by norm_num, Real.rpow_add ha_pos', Real.rpow_one]
    have hCneg_eq : C_neg * (200 * a ^ ((1 : ℝ) / 8)) * a = 200 * C_neg * a ^ ((9 : ℝ) / 8) := by
      rw [← ha18_mul]; ring
    rw [hCneg_eq] at hsum_S
    have h6L : 6 * L * a₀_in + 12 * L * (a - a₀_in) ≤ 12 * L * a := by nlinarith
    have htrace_BK' : v * missingTrace K' - 6 * L * a₀_in ≤
        ∫ x in B \ K, totalScore x ∂(cubeProb (m + 2)) := by
      dsimp only [a₀_in]; rw [hL_eq_s]; exact htrace_BK
    dsimp only [C_bud]
    linarith [hT_part, htrace_BK', hvT'_ge, hsum_tr, hsum_S, hLa_le, h6L]
  exact ⟨ℓ, s, hs_pos, a₀_in, hℓ_def, hℓ_bd, hL_sqrt, hL_eighth, ha₀_in_nn, hprob_BK,
    fun i => ⟨hb_nn i, hb_le_4τ i⟩, hsum_wlb, hbudget⟩

set_option maxHeartbeats 600000 in
/-- Steps 7–9 of Lemma 8.1: matrix `A`, determinant bound, parallelepiped `P`, and `distCube` bound. -/
private lemma lem_rows_matrix_overlap {m : ℕ} {K : Set (Space (m + 2))} (hK : SymmBody K)
    (hsub : K ⊆ cube (m + 2))
    (ℓ s : Fin (m + 2) → ℝ) (hs_pos : ∀ i, 0 < s i) (a₀_in : ℝ)
    (hℓ_def : ∀ i, ℓ i = 1 - s i)
    (hℓ_bd : ∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ 1 / 8 ∧ 7 / 8 ≤ s i ∧ s i ≤ 1)
    (hL_sqrt : ∑ i : Fin (m + 2), ℓ i ≤ 2 * Real.sqrt (missingFrac K))
    (hL_eighth : ∑ i : Fin (m + 2), ℓ i ≤ 1 / 8)
    (ha₀_in_nn : 0 ≤ a₀_in)
    (hprob_BK : (cubeProb (m + 2)).real ((diagFrame s hs_pos '' cube (m + 2)) \ K) = a₀_in)
    (ha_pos : 0 < missingFrac K) (ha_24 : missingFrac K ≤ (1 / 2 : ℝ) ^ 24)
    (ha_1e6 : missingFrac K ≤ 1 / 1000000)
    (d₀ : Fin (m + 2) → ℝ) (β : Fin (m + 2) → Space (m + 1))
    (hb_nn : ∀ i, 0 ≤ (if ℓ i = 0 then 0 else ∫ y, (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1))))
    (hsum_wlb : ∑ i : Fin (m + 2), stripWeight s i * ℓ i *
      (if ℓ i = 0 then 0 else ∫ y, (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1))) =
      missingFrac K - a₀_in)
    (hcoeff_bd : ∀ i, |d₀ i| + Real.sqrt (sqNorm (β i)) ≤
      62 * (if ℓ i = 0 then 0 else ∫ y, (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1))))
    (hd₀_mean : ∀ i, |d₀ i - (if ℓ i = 0 then 0 else ∫ y, (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1)))| ≤
      (if ℓ i = 0 then 0 else ∫ y, |(1 - stripF K s hs_pos i y) -
        (d₀ i + ∑ k : Fin (m + 1), β i k * y k)| ∂(cubeProb (m + 1)))) :
    let a := missingFrac K
    let ε : Fin (m + 2) → ℝ := fun i =>
      if ℓ i = 0 then 0
      else ∫ y, |(1 - stripF K s hs_pos i y) - (d₀ i + ∑ k : Fin (m + 1), β i k * y k)| ∂(cubeProb (m + 1))
    distCube (unif K) ≤
      20 * (a₀_in + ∑ i : Fin (m + 2), stripWeight s i * ℓ i * ε i) + 4000000 * a ^ ((9 : ℝ) / 8) := by
  intro a ε
  have ha_pos' : 0 < a := ha_pos
  have ha_24' : a ≤ (1 / 2 : ℝ) ^ 24 := ha_24
  have ha_1e6' : a ≤ 1 / 1000000 := ha_1e6
  have hs_lo : ∀ i, 7 / 8 ≤ s i := fun i => (hℓ_bd i).2.2.1
  have hs_hi : ∀ i, s i ≤ 1 := fun i => (hℓ_bd i).2.2.2
  set L : ℝ := ∑ i : Fin (m + 2), ℓ i
  have hL_eq_s : L = ∑ i : Fin (m + 2), (1 - s i) := Finset.sum_congr rfl fun i _ => hℓ_def i
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun i _ => (hℓ_bd i).1
  let b : Fin (m + 2) → ℝ := fun i =>
    if ℓ i = 0 then 0 else ∫ y, (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1))
  let w : Fin (m + 2) → ℝ := fun i => stripWeight s i
  have hw_lo : ∀ i, 7 / 8 ≤ w i := fun i => by
    have h := (stripWeight_bounds (fun j => (hs_pos j).le) hs_hi i).1
    dsimp only [w]; linarith [hL_eq_s ▸ hL_eighth]
  have hw_hi : ∀ i, w i ≤ 1 := fun i => (stripWeight_bounds (fun j => (hs_pos j).le) hs_hi i).2
  have hε_nn : ∀ i, 0 ≤ ε i := fun i => by
    dsimp only [ε]; split_ifs; exact le_rfl; exact integral_nonneg fun _ => abs_nonneg _
  have hsum_wlb_le : ∑ i : Fin (m + 2), w i * ℓ i * b i ≤ a := by linarith
  let d : Fin (m + 2) → ℝ := fun i => ℓ i * d₀ i
  let α : Fin (m + 2) → Fin (m + 2) → ℝ := fun i j =>
    if h : j = i then 0
    else ℓ i * β i ((succAboveEquiv i).symm ⟨j, h⟩) /
      stripScaleVec s i ((succAboveEquiv i).symm ⟨j, h⟩)
  have hsum_ℓb : ∑ i : Fin (m + 2), ℓ i * b i ≤ 2 * a := by
    have h1 : ∑ i : Fin (m + 2), ℓ i * b i ≤ 2 * ∑ i : Fin (m + 2), w i * ℓ i * b i := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      have hw_half : (1 / 2 : ℝ) ≤ w i := by linarith [hw_lo i]
      have hnn : 0 ≤ ℓ i * b i := mul_nonneg (hℓ_bd i).1 (hb_nn i)
      nlinarith
    linarith
  have hd_abs : ∀ i, |d i| ≤ 62 * ℓ i * b i := fun i => by
    dsimp only [d]; rw [abs_mul, abs_of_nonneg (hℓ_bd i).1]
    have h1 : |d₀ i| ≤ 62 * b i := by linarith [hcoeff_bd i, Real.sqrt_nonneg (sqNorm (β i))]
    nlinarith [(hℓ_bd i).1]
  have hd_half : ∀ i, |d i| ≤ 1 / 2 := fun i => by
    have h1 : ℓ i * b i ≤ 2 * a :=
      (Finset.single_le_sum (fun j _ => mul_nonneg (hℓ_bd j).1 (hb_nn j)) (Finset.mem_univ i)).trans hsum_ℓb
    linarith [hd_abs i, ha_1e6']
  have h1d_ge : ∀ i, 1 / 2 ≤ 1 - d i := fun i => by linarith [(abs_le.mp (hd_half i)).2]
  have hα_sq : ∀ i, ∑ j : Fin (m + 2), (α i j) ^ 2 ≤ 4 * (62 * ℓ i * b i) ^ 2 := by
    intro i
    rw [Fin.sum_univ_succAbove _ i]
    have hαii : α i i = 0 := by dsimp only [α]; rw [dif_pos rfl]
    rw [hαii, zero_pow (by omega : 2 ≠ 0), zero_add]
    have hterm : ∀ k : Fin (m + 1), (α i (i.succAbove k)) ^ 2 ≤ 4 * (ℓ i) ^ 2 * (β i k) ^ 2 := by
      intro k
      dsimp only [α]; rw [dif_neg (i.succAbove_ne k)]
      have hk : (succAboveEquiv i).symm ⟨i.succAbove k, i.succAbove_ne k⟩ = k :=
        (succAboveEquiv i).symm_apply_apply k
      rw [hk, div_pow]
      have hsc_ge : (1 / 2 : ℝ) ≤ stripScaleVec s i k := by
        unfold stripScaleVec; split_ifs; linarith [hs_lo (i.succAbove k)]; norm_num
      have hsc_pos : 0 < stripScaleVec s i k := by linarith
      rw [div_le_iff₀ (sq_pos_of_pos hsc_pos)]
      have hsq_ge : (1 / 4 : ℝ) ≤ (stripScaleVec s i k) ^ 2 := by nlinarith
      calc (ℓ i * β i k) ^ 2 = 4 * ((ℓ i) ^ 2 * (β i k) ^ 2) * (1 / 4) := by ring
        _ ≤ 4 * ((ℓ i) ^ 2 * (β i k) ^ 2) * (stripScaleVec s i k) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_ge (by positivity)
        _ = 4 * (ℓ i) ^ 2 * (β i k) ^ 2 * (stripScaleVec s i k) ^ 2 := by ring
    have hsum_le : ∑ k : Fin (m + 1), (α i (i.succAbove k)) ^ 2 ≤ 4 * (ℓ i) ^ 2 * sqNorm (β i) := by
      unfold sqNorm; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hterm k
    have hβ_sq : sqNorm (β i) ≤ (62 * b i) ^ 2 := by
      have h1 : Real.sqrt (sqNorm (β i)) ≤ 62 * b i := by linarith [hcoeff_bd i, abs_nonneg (d₀ i)]
      have hsq_nn : 0 ≤ sqNorm (β i) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [← Real.sq_sqrt hsq_nn]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    calc ∑ k : Fin (m + 1), (α i (i.succAbove k)) ^ 2 ≤ 4 * (ℓ i) ^ 2 * sqNorm (β i) := hsum_le
      _ ≤ 4 * (ℓ i) ^ 2 * (62 * b i) ^ 2 := mul_le_mul_of_nonneg_left hβ_sq (by positivity)
      _ = 4 * (62 * ℓ i * b i) ^ 2 := by ring
  let A_mat : Mat (m + 2) := Matrix.of fun i j => (if i = j then 1 else α i j) / (1 - d i)
  let B_mat : Mat (m + 2) := A_mat - 1
  have hB_row_sq : ∀ i, ∑ j : Fin (m + 2), (B_mat i j) ^ 2 ≤ 20 * (62 * ℓ i * b i) ^ 2 := by
    intro i
    rw [Fin.sum_univ_succAbove _ i]
    have hBii : B_mat i i = d i / (1 - d i) := by
      simp only [B_mat, A_mat, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_eq, ↓reduceIte]
      have hne : 1 - d i ≠ 0 := by linarith [h1d_ge i]
      field_simp [hne]; ring
    have hBij : ∀ k : Fin (m + 1), B_mat i (i.succAbove k) = α i (i.succAbove k) / (1 - d i) := by
      intro k
      have hne : i ≠ i.succAbove k := (i.succAbove_ne k).symm
      simp only [B_mat, A_mat, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_ne hne, hne,
        ↓reduceIte, sub_zero]
    rw [hBii]; simp_rw [hBij, div_pow, ← Finset.sum_div]
    have h1d_sq : (1 / 4 : ℝ) ≤ (1 - d i) ^ 2 := by nlinarith [h1d_ge i]
    have h1d_pos : 0 < (1 - d i) ^ 2 := by linarith
    rw [← add_div, div_le_iff₀ h1d_pos]
    have hd_sq : (d i) ^ 2 ≤ (62 * ℓ i * b i) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd_abs i) 2
    have hα_s : ∑ k : Fin (m + 1), (α i (i.succAbove k)) ^ 2 ≤ 4 * (62 * ℓ i * b i) ^ 2 := by
      have := hα_sq i
      rw [Fin.sum_univ_succAbove _ i] at this
      have hαii : α i i = 0 := by dsimp only [α]; rw [dif_pos rfl]
      simpa [hαii] using this
    nlinarith [sq_nonneg (62 * ℓ i * b i)]
  have hfrob_le : frobSq B_mat ≤ 310000 * a ^ 2 := by
    unfold frobSq
    have h1 : ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), (B_mat i j) ^ 2 ≤
        ∑ i : Fin (m + 2), 20 * (62 * ℓ i * b i) ^ 2 :=
      Finset.sum_le_sum fun i _ => hB_row_sq i
    have h2 : ∑ i : Fin (m + 2), (ℓ i * b i) ^ 2 ≤ (∑ i : Fin (m + 2), ℓ i * b i) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => mul_nonneg (hℓ_bd i).1 (hb_nn i)
    have h3 : ∑ i : Fin (m + 2), 20 * (62 * ℓ i * b i) ^ 2 =
        20 * 62 ^ 2 * ∑ i : Fin (m + 2), (ℓ i * b i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h3] at h1
    have hsq_sum : (∑ i : Fin (m + 2), ℓ i * b i) ^ 2 ≤ (2 * a) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => mul_nonneg (hℓ_bd i).1 (hb_nn i)) hsum_ℓb 2
    nlinarith
  have hfrob_16 : frobSq B_mat ≤ 1 / 16 := by nlinarith [hfrob_le, ha_1e6', ha_pos']
  have hA_eq_1B : A_mat = 1 + B_mat := by dsimp only [B_mat]; abel
  obtain ⟨hdet_pos, hlog_det_tr⟩ := abs_log_det_one_add_sub_trace_le hfrob_16
  rw [← hA_eq_1B] at hdet_pos hlog_det_tr
  have htr_diff : |Matrix.trace B_mat - ∑ i : Fin (m + 2), d i| ≤ 31000 * a ^ 2 := by
    have htr_eq : Matrix.trace B_mat - ∑ i : Fin (m + 2), d i =
        ∑ i : Fin (m + 2), (d i) ^ 2 / (1 - d i) := by
      simp only [Matrix.trace, Matrix.diag_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hBii : B_mat i i = d i / (1 - d i) := by
        simp only [B_mat, A_mat, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_eq, ↓reduceIte]
        have hne : 1 - d i ≠ 0 := by linarith [h1d_ge i]
        field_simp [hne]; ring
      rw [hBii]; have hne : 1 - d i ≠ 0 := by linarith [h1d_ge i]
      field_simp [hne]; ring
    rw [htr_eq]
    have hsum_nn : 0 ≤ ∑ i : Fin (m + 2), (d i) ^ 2 / (1 - d i) :=
      Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (by linarith [h1d_ge i])
    rw [abs_of_nonneg hsum_nn]
    have h1 : ∑ i : Fin (m + 2), (d i) ^ 2 / (1 - d i) ≤ 2 * ∑ i : Fin (m + 2), (62 * ℓ i * b i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      have hd_sq : (d i) ^ 2 ≤ (62 * ℓ i * b i) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd_abs i) 2
      rw [div_le_iff₀ (by linarith [h1d_ge i] : 0 < 1 - d i)]
      nlinarith [h1d_ge i, sq_nonneg (62 * ℓ i * b i)]
    have h2 : ∑ i : Fin (m + 2), (62 * ℓ i * b i) ^ 2 ≤ 62 ^ 2 * (2 * a) ^ 2 := by
      have hrew : ∑ i : Fin (m + 2), (62 * ℓ i * b i) ^ 2 =
          62 ^ 2 * ∑ i : Fin (m + 2), (ℓ i * b i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew]
      have hsq1 : ∑ i : Fin (m + 2), (ℓ i * b i) ^ 2 ≤ (∑ i : Fin (m + 2), ℓ i * b i) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => mul_nonneg (hℓ_bd i).1 (hb_nn i)
      have hsq2 : (∑ i : Fin (m + 2), ℓ i * b i) ^ 2 ≤ (2 * a) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => mul_nonneg (hℓ_bd i).1 (hb_nn i)) hsum_ℓb 2
      nlinarith
    nlinarith
  have hlog_det_d : |Real.log A_mat.det - ∑ i : Fin (m + 2), d i| ≤ 651000 * a ^ 2 := by
    have htri := abs_sub_le (Real.log A_mat.det) (Matrix.trace B_mat) (∑ i : Fin (m + 2), d i)
    linarith
  -- Construct invertible Frame A_frame and parallelepiped P = A_frame.symm '' cube (m + 2)
  have hA_unit : IsUnit A_mat.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  let A_frame : Frame (m + 2) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin A_mat) (Matrix.mulVecLin A_mat⁻¹)
      (by rw [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv A_mat hA_unit, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul A_mat hA_unit, Matrix.mulVecLin_one])
  have hAf_mat : LinearMap.toMatrix' A_frame.toLinearMap = A_mat := by
    ext i j; rw [LinearMap.toMatrix'_apply]
    change (A_mat *ᵥ Pi.single j (1 : ℝ)) i = A_mat i j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hAf_det : A_frame.det.val = A_mat.det := by
    rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix', hAf_mat]
  let P : Set (Space (m + 2)) := A_frame.symm '' cube (m + 2)
  have hP_body : ConvexBody P := convexBody_image_frame (Witnesses.cube_symmBody (m + 2)).toConvexBody A_frame.symm
  have hP_mem : ∀ x : Space (m + 2),
      x ∈ P ↔ ∀ i : Fin (m + 2), |x i + ∑ j : Fin (m + 2), α i j * x j| ≤ 1 - d i := by
    intro x
    have h1 : x ∈ P ↔ A_frame x ∈ cube (m + 2) :=
      ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx, A_frame.apply_symm_apply]; exact hy,
       fun h => ⟨A_frame x, h, A_frame.symm_apply_apply x⟩⟩
    rw [h1, Witnesses.cube_eq_pi, mem_univ_pi]
    refine forall_congr' fun i => ?_
    rw [mem_Icc, ← abs_le]
    have hAi : A_frame x i = (x i + ∑ j : Fin (m + 2), α i j * x j) / (1 - d i) := by
      change (A_mat *ᵥ x) i = _
      simp only [Matrix.mulVec, dotProduct, A_mat, Matrix.of_apply]
      have hrew : ∀ j : Fin (m + 2), ((if i = j then 1 else α i j) / (1 - d i)) * x j =
          ((if j = i then x i else α i j * x j)) / (1 - d i) := by
        intro j; by_cases hji : j = i
        · subst hji; simp [div_eq_mul_inv, mul_comm]
        · simp [hji, Ne.symm hji, div_mul_eq_mul_div]
      simp_rw [hrew, ← Finset.sum_div]
      congr 1
      have hαii : α i i = 0 := by dsimp only [α]; rw [dif_pos rfl]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j => α i j * x j) (Finset.mem_univ i)]
      simp only [↓reduceIte, hαii, zero_mul, zero_add]
      congr 1; refine Finset.sum_congr rfl fun j hj => ?_
      simp [(Finset.mem_erase.mp hj).1]
    rw [hAi, abs_div, abs_of_pos (by linarith [h1d_ge i] : 0 < 1 - d i),
      div_le_one (by linarith [h1d_ge i] : 0 < 1 - d i)]
  -- Compare K △ (P ∩ Q) via E_i △ M_i
  let B : Set (Space (m + 2)) := diagFrame s hs_pos '' cube (m + 2)
  let E : Fin (m + 2) → Set (Space (m + 2)) := fun i =>
    {x ∈ cube (m + 2) | 1 - d i < |x i + ∑ j : Fin (m + 2), α i j * x j|}
  let M : Fin (m + 2) → Set (Space (m + 2)) := fun i =>
    {x ∈ cube (m + 2) | (∀ j : Fin (m + 2), j < i → |x j| ≤ s j) ∧ s i < |x i|} \ K
  have hsymm_sub : (K \ (P ∩ cube (m + 2))) ∪ ((P ∩ cube (m + 2)) \ K) ⊆
      (B \ K) ∪ ⋃ i : Fin (m + 2), ((E i \ M i) ∪ (M i \ E i)) := by
    rintro x (⟨hxK, hxnPQ⟩ | ⟨⟨hxP, hxQ⟩, hxnK⟩)
    · have hxQ : x ∈ cube (m + 2) := hsub hxK
      have hxnP : x ∉ P := fun h => hxnPQ ⟨h, hxQ⟩
      rw [hP_mem] at hxnP; push Not at hxnP
      obtain ⟨i, hi⟩ := hxnP
      exact Or.inr (mem_iUnion.mpr ⟨i, Or.inl ⟨⟨hxQ, hi⟩, fun hM => hM.2 hxK⟩⟩)
    · by_cases hall : ∀ i : Fin (m + 2), |x i| ≤ s i
      · exact Or.inl ⟨by dsimp only [B]; rwa [diagFrame_image_cube], hxnK⟩
      · push Not at hall
        let Sset : Finset (Fin (m + 2)) := Finset.univ.filter fun i => s i < |x i|
        have hSne : Sset.Nonempty := by
          obtain ⟨i, hi⟩ := hall; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        let i₀ := Sset.min' hSne
        have hi₀_mem : i₀ ∈ Sset := Finset.min'_mem Sset hSne
        have hMi₀ : x ∈ M i₀ := ⟨⟨hxQ, fun j hj => by
          by_contra hgt; push Not at hgt
          exact not_lt_of_ge (Finset.min'_le Sset j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩)) hj,
          (Finset.mem_filter.mp hi₀_mem).2⟩, hxnK⟩
        have hnotE : x ∉ E i₀ := fun hE => not_lt_of_ge ((hP_mem x).mp hxP i₀) hE.2
        exact Or.inr (mem_iUnion.mpr ⟨i₀, Or.inr ⟨hMi₀, hnotE⟩⟩)
  have hloc : ∀ i : Fin (m + 2),
      (cubeProb (m + 2)).real ((E i \ M i) ∪ (M i \ E i)) ≤
        w i * ℓ i * ε i + ℓ i * a + 250 * Real.sqrt L * ℓ i * b i := by
    intro i
    have h := row_location_bound hK hsub hs_lo hs_hi (hL_eq_s ▸ hL_eighth) i (d₀ i) (β i) hs_pos
      (by simpa [hℓ_def i] using hcoeff_bd i)
    simpa [hℓ_def i, ← hL_eq_s, d, α, E, M, w, b, ε] using h
  have hKQ_symm : volFrac ((K \ (P ∩ cube (m + 2))) ∪ ((P ∩ cube (m + 2)) \ K)) ≤
      a₀_in + (∑ i : Fin (m + 2), w i * ℓ i * ε i) + 710 * a ^ ((9 : ℝ) / 8) := by
    have hsubQ : (K \ (P ∩ cube (m + 2))) ∪ ((P ∩ cube (m + 2)) \ K) ⊆ cube (m + 2) :=
      union_subset (sdiff_subset.trans hsub) (sdiff_subset.trans inter_subset_right)
    rw [volFrac_eq_cubeProb hsubQ]
    haveI := cubeProb_isProbabilityMeasure (m + 2)
    have h1 : (cubeProb (m + 2)).real ((K \ (P ∩ cube (m + 2))) ∪ ((P ∩ cube (m + 2)) \ K)) ≤
        (cubeProb (m + 2)).real (B \ K) +
        ∑ i : Fin (m + 2), (cubeProb (m + 2)).real ((E i \ M i) ∪ (M i \ E i)) := by
      have hle1 : (cubeProb (m + 2)).real ((K \ (P ∩ cube (m + 2))) ∪ ((P ∩ cube (m + 2)) \ K)) ≤
          (cubeProb (m + 2)).real ((B \ K) ∪ (⋃ i : Fin (m + 2), ((E i \ M i) ∪ (M i \ E i)))) :=
        measureReal_mono hsymm_sub
      have hle2 := measureReal_union_le (μ := cubeProb (m + 2)) (B \ K)
        (⋃ i : Fin (m + 2), ((E i \ M i) ∪ (M i \ E i)))
      have hle3 : (cubeProb (m + 2)).real (⋃ i : Fin (m + 2), ((E i \ M i) ∪ (M i \ E i))) ≤
          ∑ i : Fin (m + 2), (cubeProb (m + 2)).real ((E i \ M i) ∪ (M i \ E i)) := by
        have h_u : (⋃ i : Fin (m + 2), ((E i \ M i) ∪ (M i \ E i))) =
            ⋃ i ∈ (Finset.univ : Finset (Fin (m + 2))), ((E i \ M i) ∪ (M i \ E i)) := by
          ext x; simp
        rw [h_u]; exact measureReal_biUnion_finset_le _ _
      linarith
    have hsum_loc := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hloc i
    have hsum_rhs : ∑ i : Fin (m + 2), (w i * ℓ i * ε i + ℓ i * a + 250 * Real.sqrt L * ℓ i * b i) =
        (∑ i : Fin (m + 2), w i * ℓ i * ε i) + L * a + 250 * Real.sqrt L * (∑ i : Fin (m + 2), ℓ i * b i) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_rhs] at hsum_loc
    have hLa : L * a ≤ 2 * a ^ ((9 : ℝ) / 8) := by
      have ha32 : Real.sqrt a * a = a ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, show a ^ ((3 : ℝ) / 2) = a ^ ((1 : ℝ) / 2) * a ^ (1 : ℝ) by
          rw [← Real.rpow_add ha_pos']; norm_num, Real.rpow_one]
      have ha32_le : a ^ ((3 : ℝ) / 2) ≤ a ^ ((9 : ℝ) / 8) :=
        Real.rpow_le_rpow_of_exponent_ge ha_pos' (ha_24'.trans (by norm_num)) (by norm_num)
      calc L * a ≤ 2 * Real.sqrt a * a := by nlinarith [hL_sqrt]
        _ = 2 * (Real.sqrt a * a) := by ring
        _ = 2 * a ^ ((3 : ℝ) / 2) := by rw [ha32]
        _ ≤ 2 * a ^ ((9 : ℝ) / 8) := mul_le_mul_of_nonneg_left ha32_le (by norm_num)
    have hsqrtLa : 500 * Real.sqrt L * a ≤ 708 * a ^ ((9 : ℝ) / 8) := by
      have hsqrtL_le : Real.sqrt L ≤ Real.sqrt 2 * a ^ ((1 : ℝ) / 4) := by
        calc Real.sqrt L ≤ Real.sqrt (2 * Real.sqrt a) := Real.sqrt_le_sqrt hL_sqrt
          _ = Real.sqrt 2 * Real.sqrt (Real.sqrt a) := Real.sqrt_mul (by norm_num) _
          _ = Real.sqrt 2 * a ^ ((1 : ℝ) / 4) := by
              congr 1
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ha_pos'.le]; norm_num
      have hsqrt2 : Real.sqrt 2 ≤ 1415 / 1000 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1415 / 1000)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have ha54 : a ^ ((1 : ℝ) / 4) * a = a ^ ((5 : ℝ) / 4) := by
        rw [show (5 : ℝ) / 4 = (1 : ℝ) / 4 + 1 by norm_num, Real.rpow_add ha_pos', Real.rpow_one]
      have ha54_le : a ^ ((5 : ℝ) / 4) ≤ a ^ ((9 : ℝ) / 8) :=
        Real.rpow_le_rpow_of_exponent_ge ha_pos' (ha_24'.trans (by norm_num)) (by norm_num)
      calc 500 * Real.sqrt L * a ≤ 500 * (Real.sqrt 2 * a ^ ((1 : ℝ) / 4)) * a := by nlinarith
        _ = 500 * Real.sqrt 2 * (a ^ ((1 : ℝ) / 4) * a) := by ring
        _ = 500 * Real.sqrt 2 * a ^ ((5 : ℝ) / 4) := by rw [ha54]
        _ ≤ 708 * a ^ ((9 : ℝ) / 8) := by
            have h1 : 500 * Real.sqrt 2 ≤ 708 := by linarith
            have h2 : 0 ≤ a ^ ((5 : ℝ) / 4) := Real.rpow_nonneg ha_pos'.le _
            nlinarith
    have h250 : 250 * Real.sqrt L * (∑ i : Fin (m + 2), ℓ i * b i) ≤ 500 * Real.sqrt L * a := by
      have hnn : 0 ≤ 250 * Real.sqrt L := by positivity
      nlinarith [hsum_ℓb]
    rw [hprob_BK] at h1
    linarith
  -- Step 8: Volume comparison |volFrac P - (1 - a)|
  have hvolP_eq : volFrac P = Real.exp (-Real.log A_mat.det) := by
    rw [volFrac, vol_image_frame, Witnesses.vol_cube]
    have hdet_symm : A_frame.symm.det.val = (A_mat.det)⁻¹ := by
      have h1 : A_frame.symm.det.val * A_frame.det.val = 1 := by
        rw [LinearEquiv.coe_det, LinearEquiv.coe_det, ← LinearMap.det_comp]
        have hcomp : A_frame.symm.toLinearMap.comp A_frame.toLinearMap = LinearMap.id := by
          ext x i; simp
        rw [hcomp, LinearMap.det_id]
      rw [hAf_det] at h1
      exact eq_inv_of_mul_eq_one_left h1
    rw [hdet_symm, abs_of_pos (inv_pos.mpr hdet_pos), mul_div_cancel_right₀ _ (by positivity),
      Real.exp_neg, Real.exp_log hdet_pos]
  have hsum_d_diff : |∑ i : Fin (m + 2), d i - a| ≤
      a₀_in + 2 * (∑ i : Fin (m + 2), w i * ℓ i * ε i) + 4 * a ^ ((9 : ℝ) / 8) := by
    have h1 : |∑ i : Fin (m + 2), d i - ∑ i : Fin (m + 2), ℓ i * b i| ≤
        2 * ∑ i : Fin (m + 2), w i * ℓ i * ε i := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ i : Fin (m + 2), (d i - ℓ i * b i)|
          ≤ ∑ i : Fin (m + 2), |d i - ℓ i * b i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (m + 2), ℓ i * ε i := by
            refine Finset.sum_le_sum fun i _ => ?_
            dsimp only [d]; rw [← mul_sub, abs_mul, abs_of_nonneg (hℓ_bd i).1]
            exact mul_le_mul_of_nonneg_left (hd₀_mean i) (hℓ_bd i).1
        _ ≤ 2 * ∑ i : Fin (m + 2), w i * ℓ i * ε i := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
            have hw_half : (1 / 2 : ℝ) ≤ w i := by linarith [hw_lo i]
            have hnn : 0 ≤ ℓ i * ε i := mul_nonneg (hℓ_bd i).1 (hε_nn i)
            nlinarith
    have h2 : |∑ i : Fin (m + 2), ℓ i * b i - (a - a₀_in)| ≤ 4 * a ^ ((9 : ℝ) / 8) := by
      rw [← hsum_wlb, ← Finset.sum_sub_distrib]
      have hnonneg : ∀ i, 0 ≤ ℓ i * b i - w i * ℓ i * b i := fun i => by
        have hnn : 0 ≤ ℓ i * b i := mul_nonneg (hℓ_bd i).1 (hb_nn i)
        nlinarith [hw_hi i]
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => hnonneg i)]
      have hle_La : ∑ i : Fin (m + 2), (ℓ i * b i - w i * ℓ i * b i) ≤ 2 * L * a := by
        have hterm : ∀ i, ℓ i * b i - w i * ℓ i * b i ≤ L * (ℓ i * b i) := fun i => by
          have hw_ge_i : 1 - L ≤ w i := by
            have := (stripWeight_bounds (fun j => (hs_pos j).le) hs_hi i).1
            dsimp only [w]; rwa [← hL_eq_s] at this
          have hnn : 0 ≤ ℓ i * b i := mul_nonneg (hℓ_bd i).1 (hb_nn i)
          nlinarith
        calc ∑ i : Fin (m + 2), (ℓ i * b i - w i * ℓ i * b i)
            ≤ ∑ i : Fin (m + 2), L * (ℓ i * b i) := Finset.sum_le_sum fun i _ => hterm i
          _ = L * ∑ i : Fin (m + 2), ℓ i * b i := by rw [← Finset.mul_sum]
          _ ≤ L * (2 * a) := mul_le_mul_of_nonneg_left hsum_ℓb hL_nn
          _ = 2 * L * a := by ring
      have ha32 : Real.sqrt a * a = a ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, show a ^ ((3 : ℝ) / 2) = a ^ ((1 : ℝ) / 2) * a ^ (1 : ℝ) by
          rw [← Real.rpow_add ha_pos']; norm_num, Real.rpow_one]
      have ha32_le : a ^ ((3 : ℝ) / 2) ≤ a ^ ((9 : ℝ) / 8) :=
        Real.rpow_le_rpow_of_exponent_ge ha_pos' (ha_24'.trans (by norm_num)) (by norm_num)
      calc ∑ i : Fin (m + 2), (ℓ i * b i - w i * ℓ i * b i) ≤ 2 * L * a := hle_La
        _ ≤ 4 * (Real.sqrt a * a) := by nlinarith [hL_sqrt]
        _ = 4 * a ^ ((3 : ℝ) / 2) := by rw [ha32]
        _ ≤ 4 * a ^ ((9 : ℝ) / 8) := mul_le_mul_of_nonneg_left ha32_le (by norm_num)
    have htri := abs_sub_le (∑ i : Fin (m + 2), d i) (∑ i : Fin (m + 2), ℓ i * b i) a
    have htri2 := abs_sub_le (∑ i : Fin (m + 2), ℓ i * b i) (a - a₀_in) a
    rw [show (a - a₀_in) - a = -a₀_in by ring, abs_neg, abs_of_nonneg ha₀_in_nn] at htri2
    linarith
  have hlog_det_small : |Real.log A_mat.det| ≤ 1 / 2 := by
    have hsum_d_le : |∑ i : Fin (m + 2), d i| ≤ 124 * a := by
      calc |∑ i : Fin (m + 2), d i| ≤ ∑ i : Fin (m + 2), |d i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (m + 2), 62 * ℓ i * b i := Finset.sum_le_sum fun i _ => hd_abs i
        _ = 62 * ∑ i : Fin (m + 2), ℓ i * b i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 124 * a := by linarith
    have htri := abs_add_le (Real.log A_mat.det - ∑ i : Fin (m + 2), d i) (∑ i : Fin (m + 2), d i)
    rw [sub_add_cancel] at htri
    nlinarith [ha_1e6', ha_pos']
  have hvolP_diff : |volFrac P - (1 - a)| ≤
      a₀_in + 2 * (∑ i : Fin (m + 2), w i * ℓ i * ε i) + 700000 * a ^ ((9 : ℝ) / 8) := by
    rw [hvolP_eq]
    have hexp := abs_exp_neg_sub_one_sub_le hlog_det_small
    have hlog_sq : (Real.log A_mat.det) ^ 2 ≤ 20000 * a ^ 2 := by
      have hsum_d_le : |∑ i : Fin (m + 2), d i| ≤ 124 * a := by
        calc |∑ i : Fin (m + 2), d i| ≤ ∑ i : Fin (m + 2), |d i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin (m + 2), 62 * ℓ i * b i := Finset.sum_le_sum fun i _ => hd_abs i
          _ = 62 * ∑ i : Fin (m + 2), ℓ i * b i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ 124 * a := by linarith
      have hlog_le : |Real.log A_mat.det| ≤ 130 * a := by
        have htri := abs_add_le (Real.log A_mat.det - ∑ i : Fin (m + 2), d i) (∑ i : Fin (m + 2), d i)
        rw [sub_add_cancel] at htri; nlinarith [ha_1e6', ha_pos']
      rw [← sq_abs]
      calc |Real.log A_mat.det| ^ 2 ≤ (130 * a) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlog_le 2
        _ ≤ 20000 * a ^ 2 := by nlinarith [sq_nonneg a]
    have ha2_le : a ^ 2 ≤ a ^ ((9 : ℝ) / 8) := by
      rw [show a ^ 2 = a ^ (2 : ℝ) by norm_cast]
      exact Real.rpow_le_rpow_of_exponent_ge ha_pos' (ha_24'.trans (by norm_num)) (by norm_num)
    have htri1 := abs_sub_le (Real.exp (-Real.log A_mat.det)) (1 - Real.log A_mat.det) (1 - a)
    rw [show (1 - Real.log A_mat.det) - (1 - a) = -(Real.log A_mat.det - a) by ring, abs_neg] at htri1
    have htri2 := abs_sub_le (Real.log A_mat.det) (∑ i : Fin (m + 2), d i) a
    have hpow_nn : 0 ≤ a ^ ((9 : ℝ) / 8) := Real.rpow_nonneg ha_pos'.le _
    linarith [hexp, hlog_sq, hlog_det_d, hsum_d_diff, ha2_le, htri1, htri2]
  -- Step 9: Overlap formula
  have hdist_tv : distCube (unif K) ≤ tv (unif K) (unif P) := distCube_le_tv (unif K) A_frame.symm
  have htv_ov : tv (unif K) (unif P) = 1 - volFrac (K ∩ P) / max (volFrac K) (volFrac P) := by
    rw [tv_unif_overlap hK.toConvexBody hP_body]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
    have hmax : max (vol K) (vol P) = max (volFrac K) (volFrac P) * (2 : ℝ) ^ (m + 2) := by
      rw [volFrac, volFrac, max_mul_of_nonneg _ _ h2pos.le,
        div_mul_cancel₀ _ h2pos.ne', div_mul_cancel₀ _ h2pos.ne']
    rw [hmax, show vol (K ∩ P) = volFrac (K ∩ P) * (2 : ℝ) ^ (m + 2) by
      rw [volFrac, div_mul_cancel₀ _ h2pos.ne']]
    have hKpos : 0 < volFrac K := div_pos hK.vol_pos h2pos
    have hmax_pos : 0 < max (volFrac K) (volFrac P) := lt_of_lt_of_le hKpos (le_max_left _ _)
    field_simp [h2pos.ne', hmax_pos.ne']
  have hvfK : volFrac K = 1 - a := by dsimp only [a]; unfold missingFrac; ring
  have hvfK_ge : (1 / 2 : ℝ) ≤ volFrac K := by linarith [ha_1e6']
  have hQm : MeasurableSet (cube (m + 2)) :=
    (Witnesses.cube_symmBody (m + 2)).compact.isClosed.measurableSet
  have hPm : MeasurableSet P := hP_body.compact.isClosed.measurableSet
  have hKP_inter : K ∩ P = K ∩ (P ∩ cube (m + 2)) := by
    ext x; exact ⟨fun ⟨hxK, hxP⟩ => ⟨hxK, hxP, hsub hxK⟩, fun ⟨hxK, hxP, _⟩ => ⟨hxK, hxP⟩⟩
  have hdiff_K : volFrac K - volFrac (K ∩ P) ≤
      volFrac ((K \ (P ∩ cube (m + 2))) ∪ ((P ∩ cube (m + 2)) \ K)) := by
    rw [hKP_inter]
    have hsplit := measure_inter_add_sdiff K (hPm.inter hQm) (μ := volume)
    have hKfin : volume K < ∞ := hK.compact.measure_lt_top
    have htoR : vol (K ∩ (P ∩ cube (m + 2))) + vol (K \ (P ∩ cube (m + 2))) = vol K := by
      unfold vol Measure.real
      rw [← ENNReal.toReal_add ((measure_mono inter_subset_left).trans_lt hKfin).ne
        ((measure_mono sdiff_subset).trans_lt hKfin).ne, hsplit]
    have hEq : volFrac K - volFrac (K ∩ (P ∩ cube (m + 2))) = volFrac (K \ (P ∩ cube (m + 2))) := by
      unfold volFrac; rw [← htoR]; ring
    rw [hEq]; unfold volFrac vol
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact ENNReal.toReal_mono (measure_union_lt_top
      ((measure_mono sdiff_subset).trans_lt hKfin)
      ((measure_mono (sdiff_subset.trans inter_subset_right)).trans_lt
        ((Witnesses.cube_symmBody (m + 2)).compact.measure_lt_top (μ := volume)))).ne
      (measure_mono subset_union_left)
  have hdiff_P : volFrac P - volFrac (K ∩ P) ≤
      |volFrac P - (1 - a)| + volFrac ((K \ (P ∩ cube (m + 2))) ∪ ((P ∩ cube (m + 2)) \ K)) := by
    have h1 : volFrac P - (1 - a) ≤ |volFrac P - (1 - a)| := le_abs_self _
    linarith [hvfK, hdiff_K]
  have htv_le : tv (unif K) (unif P) ≤
      2 * (|volFrac P - (1 - a)| + volFrac ((K \ (P ∩ cube (m + 2))) ∪ ((P ∩ cube (m + 2)) \ K))) := by
    rw [htv_ov]
    have hmax_ge : (1 / 2 : ℝ) ≤ max (volFrac K) (volFrac P) := hvfK_ge.trans (le_max_left _ _)
    have hmax_pos : 0 < max (volFrac K) (volFrac P) := by linarith
    have hnum : max (volFrac K) (volFrac P) - volFrac (K ∩ P) ≤
        |volFrac P - (1 - a)| + volFrac ((K \ (P ∩ cube (m + 2))) ∪ ((P ∩ cube (m + 2)) \ K)) := by
      rw [sub_le_iff_le_add]
      exact max_le (by linarith [abs_nonneg (volFrac P - (1 - a))]) (by linarith)
    have hdiv : 1 - volFrac (K ∩ P) / max (volFrac K) (volFrac P) =
        (max (volFrac K) (volFrac P) - volFrac (K ∩ P)) / max (volFrac K) (volFrac P) := by
      field_simp [hmax_pos.ne']
    rw [hdiv, div_le_iff₀ hmax_pos]
    have hrhs_nn : 0 ≤ |volFrac P - (1 - a)| +
        volFrac ((K \ (P ∩ cube (m + 2))) ∪ ((P ∩ cube (m + 2)) \ K)) :=
      add_nonneg (abs_nonneg _) (div_nonneg ENNReal.toReal_nonneg (by positivity))
    nlinarith
  have hsum_ε_nn : 0 ≤ ∑ i : Fin (m + 2), w i * ℓ i * ε i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by linarith [hw_lo i]) (hℓ_bd i).1) (hε_nn i)
  have hpow_nn : 0 ≤ a ^ ((9 : ℝ) / 8) := Real.rpow_nonneg ha_pos'.le _
  linarith [hdist_tv, htv_le, hvolP_diff, hKQ_symm]

set_option maxHeartbeats 600000 in
/-- **Lemma 8.1 (§8 `lem:rows`).**
Given `Inputs.Goel278G`, there exist absolute `a₀, c, C > 0` such that for every `n ≥ 1`
and every `SymmBody K ⊆ cube n` with `missingFrac K ≤ a₀`:
`c * distCube (unif K) - C * (missingFrac K)^((9 : ℝ) / 8) ≤ missingTrace K - 2 * missingFrac K`. -/
theorem lem_rows (hG : Inputs.Goel278G) :
    ∃ a₀ c C : ℝ, 0 < a₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), SymmBody K → K ⊆ cube n →
        missingFrac K ≤ a₀ →
        c * distCube (unif K) - C * (missingFrac K) ^ ((9 : ℝ) / 8) ≤
          missingTrace K - 2 * missingFrac K := by
  obtain ⟨τ_diff, c_diff, hτ_diff, hc_diff, hdiff⟩ := (RandomRestrict.theorem_1_3_proof hG).2
  obtain ⟨b₀_aff, C_aff, hb₀_aff, hC_aff, haff⟩ := AffineFit.lem_affine hG
  obtain ⟨C_lc, hC_lc, hLC⟩ := ScalarMarginals.cube_logConcave_trace_lower
  obtain ⟨C_bm, hC_bm, hBM⟩ := ScalarMarginals.cube_bounded_first_moment
  let a₀ : ℝ := min ((1 / 2 : ℝ) ^ 24)
    (min ((min (τ_diff / 2) (min (b₀_aff / 4) (1 / 8))) ^ (6 : ℕ)) (1 / 1000000))
  have ha₀_pos : 0 < a₀ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  let C_neg : ℝ := 2 * C_lc * C_bm ^ 2
  let C_bud : ℝ := 24 + 200 * C_neg
  let C_err1 : ℝ := (1 + C_aff) / min c_diff 1
  let C_err2 : ℝ := C_err1 * C_bud + 200 * C_aff
  have hC_err1_pos : 0 < C_err1 := by positivity
  let C_fin1 : ℝ := 20
  let C_fin2 : ℝ := 4000000
  let c_out : ℝ := 1 / (C_fin1 * C_err1)
  let C_out : ℝ := max 3 (C_err2 / C_err1 + C_fin2 / (C_fin1 * C_err1))
  have hc_out_pos : 0 < c_out := by positivity
  have hC_out_pos : 0 < C_out := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨a₀, c_out, C_out, ha₀_pos, hc_out_pos, hC_out_pos, fun n hn K hK hsub ha_le => ?_⟩
  match n with
  | 0 => omega
  | 1 =>
    set a : ℝ := missingFrac K
    have ha_nn : 0 ≤ a := missingFrac_nonneg hsub
    obtain ⟨hdist0, hmt1⟩ := lem_rows_dim_one hK hsub
    rw [hdist0, mul_zero, zero_sub]
    have hC3 : 3 ≤ C_out := le_max_left _ _
    have hpow_nn : 0 ≤ a ^ ((9 : ℝ) / 8) := Real.rpow_nonneg ha_nn _
    nlinarith
  | m + 2 =>
    set a : ℝ := missingFrac K
    have ha_nn : 0 ≤ a := missingFrac_nonneg hsub
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · obtain ⟨_, hdist0, hmt0⟩ := lem_rows_zero hK hsub ha0.symm
      rw [hdist0, hmt0, ← ha0]; norm_num
    have ha_24 : a ≤ (1 / 2 : ℝ) ^ 24 := ha_le.trans (min_le_left _ _)
    have ha_1e6 : a ≤ 1 / 1000000 := ha_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    set τ : ℝ := a ^ ((1 : ℝ) / 6)
    have hτ_small : τ ≤ min (τ_diff / 2) (min (b₀_aff / 4) (1 / 8)) := by
      have ha_τ : a ≤ (min (τ_diff / 2) (min (b₀_aff / 4) (1 / 8))) ^ (6 : ℕ) :=
        ha_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hmin_pos : 0 < min (τ_diff / 2) (min (b₀_aff / 4) (1 / 8)) :=
        lt_min (by positivity) (lt_min (by positivity) (by norm_num))
      calc τ = a ^ ((1 : ℝ) / 6) := rfl
        _ ≤ ((min (τ_diff / 2) (min (b₀_aff / 4) (1 / 8))) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) :=
            Real.rpow_le_rpow ha_pos.le ha_τ (by norm_num)
        _ = min (τ_diff / 2) (min (b₀_aff / 4) (1 / 8)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hmin_pos.le]; norm_num
    have h2τ_diff : 2 * τ ≤ τ_diff := by linarith [hτ_small.trans (min_le_left _ _)]
    have h4τ_aff : 4 * τ ≤ b₀_aff := by
      linarith [hτ_small.trans ((min_le_right _ _).trans (min_le_left _ _))]
    have h4τ_half : 4 * τ ≤ 1 / 2 := by
      linarith [hτ_small.trans ((min_le_right _ _).trans (min_le_right _ _))]
    obtain ⟨ℓ, s, hs_pos, a₀_in, hℓ_def, hℓ_bd, hL_sqrt, hL_eighth, ha₀_in_nn, hprob_BK,
      hb_bds, hsum_wlb, hbudget⟩ :=
      lem_rows_budget hK hsub hc_diff hC_lc hC_bm
        (hdiff (m + 2) (by omega)) (hLC (m + 1) (by omega)) (hBM (m + 1) (by omega))
        ha_pos ha_24 h2τ_diff h4τ_half
    let b : Fin (m + 2) → ℝ := fun i =>
      if ℓ i = 0 then 0 else ∫ y, (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1))
    let S : Fin (m + 2) → ℝ := fun i =>
      if ℓ i = 0 then 0 else ∫ y, totalScore y * (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1))
    let w : Fin (m + 2) → ℝ := fun i => stripWeight s i
    have hb_nn : ∀ i, 0 ≤ b i := fun i => (hb_bds i).1
    have hb_le_4τ : ∀ i, b i ≤ 4 * τ := fun i => (hb_bds i).2
    have hsum_wlb_le : ∑ i : Fin (m + 2), w i * ℓ i * b i ≤ a := by linarith
    have hw_lo : ∀ i, 7 / 8 ≤ w i := fun i => by
      have hL_eq : ∑ j : Fin (m + 2), ℓ j = ∑ j : Fin (m + 2), (1 - s j) :=
        Finset.sum_congr rfl fun j _ => hℓ_def j
      have h := (stripWeight_bounds (fun j => (hs_pos j).le) (fun j => (hℓ_bd j).2.2.2) i).1
      dsimp only [w]; linarith [hL_eq ▸ hL_eighth]
    -- Affine fit on each strip
    have hex_aff : ∀ i : Fin (m + 2), ∃ (d₀ : ℝ) (β : Space (m + 1)),
        let ε_i := if ℓ i = 0 then 0
          else ∫ y, |(1 - stripF K s hs_pos i y) - (d₀ + ∑ k : Fin (m + 1), β k * y k)| ∂(cubeProb (m + 1))
        ε_i ≤ C_aff * max (S i) 0 + C_aff * b i * (200 * a ^ ((1 : ℝ) / 8)) ∧
        |d₀| + Real.sqrt (sqNorm β) ≤ 62 * b i ∧
        |d₀ - b i| ≤ ε_i := by
      intro i
      rcases eq_or_lt_of_le (hℓ_bd i).1 with hℓ0 | hℓ_pos
      · refine ⟨0, 0, ?_, ?_, ?_⟩
        · simp only [hℓ0.symm, ↓reduceIte]
          have h1 : 0 ≤ C_aff * max (S i) 0 := mul_nonneg hC_aff.le (le_max_right _ _)
          have h2 : 0 ≤ C_aff * b i * (200 * a ^ ((1 : ℝ) / 8)) :=
            mul_nonneg (mul_nonneg hC_aff.le (hb_nn i)) (by positivity)
          linarith
        · simp [sqNorm, hb_nn i]
        · have hb0 : b i = 0 := by dsimp only [b]; rw [if_pos hℓ0.symm]
          simp [hℓ0.symm, hb0]
      · have hsi_lt : s i < 1 := by linarith [hℓ_def i]
        obtain ⟨hAc, hAsub, hFm, hFbd, hFconc, hFzero, _⟩ := stripF_props hK.toConvexBody hs_pos i hsi_lt
        have hb_eq : b i = ∫ y, (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1)) := by
          dsimp only [b]; rw [if_neg hℓ_pos.ne']
        have hS_eq : S i = ∫ y, totalScore y * (1 - stripF K s hs_pos i y) ∂(cubeProb (m + 1)) := by
          dsimp only [S]; rw [if_neg hℓ_pos.ne']
        rcases eq_or_lt_of_le (hb_nn i) with hb0 | hb_pos
        · refine ⟨0, 0, ?_, ?_, ?_⟩
          · simp only [hℓ_pos.ne', ↓reduceIte, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
              add_zero, sub_zero]
            have h1 : (∫ y, |1 - stripF K s hs_pos i y| ∂(cubeProb (m + 1))) = 0 := by
              rw [← hb0.symm, hb_eq]; refine integral_congr_ae ?_
              filter_upwards [ae_cubeProb_mem (m + 1)] with y hy
              exact abs_of_nonneg (by linarith [(hFbd y hy).2])
            rw [h1, ← hb0]; simp [mul_nonneg hC_aff.le (le_max_right (S i) 0)]
          · simp [sqNorm, ← hb0]
          · simp [← hb0, hℓ_pos.ne']; exact integral_nonneg fun _ => abs_nonneg _
        · obtain ⟨d₀', β', hε'⟩ := haff (m + 1) (by omega) (stripA K s hs_pos i) (stripF K s hs_pos i)
            hAc hAsub hFm hFbd hFconc hFzero (hb_eq ▸ hb_pos) (hb_eq ▸ (hb_le_4τ i).trans h4τ_aff)
          rw [← hb_eq, ← hS_eq] at hε'
          have hlog_bd : b i ^ 2 * Real.log (Real.exp 1 / b i) ≤ b i * (200 * a ^ ((1 : ℝ) / 8)) := by
            calc b i ^ 2 * Real.log (Real.exp 1 / b i)
                = b i * (b i * Real.log (Real.exp 1 / b i)) := by ring
              _ ≤ b i * ((4 * τ) * Real.log (Real.exp 1 / (4 * τ))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_log_exp_div_mono hb_pos (hb_le_4τ i) (h4τ_half.trans (by norm_num))) hb_pos.le
              _ ≤ b i * (200 * a ^ ((1 : ℝ) / 8)) :=
                  mul_le_mul_of_nonneg_left (tau_log_le_a_eighth ha_pos ha_24) hb_pos.le
          have hε'_bd : (∫ y, |(1 - stripF K s hs_pos i y) - (d₀' + ∑ k : Fin (m + 1), β' k * y k)|
              ∂(cubeProb (m + 1))) ≤
              C_aff * max (S i) 0 + C_aff * b i * (200 * a ^ ((1 : ℝ) / 8)) := by
            have hmul := mul_le_mul_of_nonneg_left hlog_bd hC_aff.le
            linarith
          have hcommon : ∀ (d₀ : ℝ) (β : Space (m + 1)),
              (∫ y, |(1 - stripF K s hs_pos i y) - (d₀ + ∑ k : Fin (m + 1), β k * y k)| ∂(cubeProb (m + 1))) ≤ b i →
              |d₀| + Real.sqrt (sqNorm β) ≤ 62 * b i ∧
              |d₀ - b i| ≤ ∫ y, |(1 - stripF K s hs_pos i y) - (d₀ + ∑ k : Fin (m + 1), β k * y k)| ∂(cubeProb (m + 1)) := by
            intro d₀ β hε_le_b
            have hg_int : Integrable (fun y => 1 - stripF K s hs_pos i y) (cubeProb (m + 1)) :=
              Integrable.of_bound (measurable_const.sub hFm).aestronglyMeasurable 1 (by
                filter_upwards [ae_cubeProb_mem (m + 1)] with y hy
                rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hFbd y hy).2])]; linarith [(hFbd y hy).1])
            have hP_int : Integrable (fun y => d₀ + ∑ k : Fin (m + 1), β k * y k) (cubeProb (m + 1)) :=
              integrable_continuous_cubeProb (by fun_prop)
            have hL1_P : (∫ y, |d₀ + ∑ k : Fin (m + 1), β k * y k| ∂(cubeProb (m + 1))) ≤ 2 * b i := by
              have h1 : (∫ y, |d₀ + ∑ k : Fin (m + 1), β k * y k| ∂(cubeProb (m + 1))) ≤
                  (∫ y, |1 - stripF K s hs_pos i y| ∂(cubeProb (m + 1))) +
                  (∫ y, |(1 - stripF K s hs_pos i y) - (d₀ + ∑ k : Fin (m + 1), β k * y k)| ∂(cubeProb (m + 1))) := by
                have hdiff_abs : Integrable (fun y => |(1 - stripF K s hs_pos i y) -
                    (d₀ + ∑ k : Fin (m + 1), β k * y k)|) (cubeProb (m + 1)) := (hg_int.sub hP_int).abs
                rw [← integral_add hg_int.abs hdiff_abs]
                refine integral_mono hP_int.abs (hg_int.abs.add hdiff_abs) fun y => ?_
                have htri := abs_sub_le (d₀ + ∑ k, β k * y k) (1 - stripF K s hs_pos i y) 0
                rw [sub_zero, sub_zero, abs_sub_comm (d₀ + ∑ k, β k * y k)] at htri
                linarith
              have hg_abs : (∫ y, |1 - stripF K s hs_pos i y| ∂(cubeProb (m + 1))) = b i := by
                rw [hb_eq]; refine integral_congr_ae ?_
                filter_upwards [ae_cubeProb_mem (m + 1)] with y hy
                exact abs_of_nonneg (by linarith [(hFbd y hy).2])
              linarith
            have hcoeff_bd : |d₀| + Real.sqrt (sqNorm β) ≤ 62 * b i := by
              linarith [affine_coeff_le_L1_cube d₀ β]
            have hmean_bd : |d₀ - b i| ≤
                ∫ y, |(1 - stripF K s hs_pos i y) - (d₀ + ∑ k : Fin (m + 1), β k * y k)| ∂(cubeProb (m + 1)) := by
              haveI := cubeProb_isProbabilityMeasure (m + 1)
              have hdiff_int : (∫ y, ((1 - stripF K s hs_pos i y) - (d₀ + ∑ k : Fin (m + 1), β k * y k))
                  ∂(cubeProb (m + 1))) = b i - d₀ := by
                rw [integral_sub hg_int hP_int, ← hb_eq,
                  integral_add (integrable_const d₀) (integrable_continuous_cubeProb (by fun_prop)),
                  integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
                  integral_cubeProb_linear_zero β, add_zero]
              rw [abs_sub_comm, ← hdiff_int]
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (μ := cubeProb (m + 1)) (fun y => (1 - stripF K s hs_pos i y) - (d₀ + ∑ k : Fin (m + 1), β k * y k))
            exact ⟨hcoeff_bd, hmean_bd⟩
          by_cases hcmp : (∫ y, |(1 - stripF K s hs_pos i y) - (d₀' + ∑ k : Fin (m + 1), β' k * y k)|
              ∂(cubeProb (m + 1))) ≤ b i
          · refine ⟨d₀', β', ?_, (hcommon d₀' β' hcmp).1, ?_⟩
            · simp only [hℓ_pos.ne', ↓reduceIte]; exact hε'_bd
            · simp only [hℓ_pos.ne', ↓reduceIte]; exact (hcommon d₀' β' hcmp).2
          · push Not at hcmp
            have h0_val : (∫ y, |(1 - stripF K s hs_pos i y) - ((0 : ℝ) + ∑ k : Fin (m + 1), (0 : Space (m + 1)) k * y k)|
                ∂(cubeProb (m + 1))) = b i := by
              simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
              rw [hb_eq]; refine integral_congr_ae ?_
              filter_upwards [ae_cubeProb_mem (m + 1)] with y hy
              exact abs_of_nonneg (by linarith [(hFbd y hy).2])
            refine ⟨0, 0, ?_, (hcommon 0 0 h0_val.le).1, ?_⟩
            · simp only [hℓ_pos.ne', ↓reduceIte, h0_val]; exact hcmp.le.trans hε'_bd
            · simp only [hℓ_pos.ne', ↓reduceIte]; exact (hcommon 0 0 h0_val.le).2
    choose d₀ β hε_bd hcoeff_bd hd₀_mean using hex_aff
    let ε : Fin (m + 2) → ℝ := fun i =>
      if ℓ i = 0 then 0
      else ∫ y, |(1 - stripF K s hs_pos i y) - (d₀ i + ∑ k : Fin (m + 1), β i k * y k)| ∂(cubeProb (m + 1))
    -- Combined error bound (eq:rowerrors)
    have hrowerrors : a₀_in + ∑ i : Fin (m + 2), w i * ℓ i * ε i ≤
        C_err1 * (missingTrace K - 2 * a) + C_err2 * a ^ ((9 : ℝ) / 8) := by
      have hsum_ε : ∑ i : Fin (m + 2), w i * ℓ i * ε i ≤
          C_aff * (∑ i : Fin (m + 2), w i * ℓ i * max (S i) 0) +
          200 * C_aff * a ^ ((9 : ℝ) / 8) := by
        have h1 : ∑ i : Fin (m + 2), w i * ℓ i * ε i ≤
            ∑ i : Fin (m + 2), w i * ℓ i * (C_aff * max (S i) 0 + C_aff * b i * (200 * a ^ ((1 : ℝ) / 8))) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hε_bd i) (mul_nonneg (by linarith [hw_lo i]) (hℓ_bd i).1)
        have h2 : ∑ i : Fin (m + 2), w i * ℓ i * (C_aff * max (S i) 0 + C_aff * b i * (200 * a ^ ((1 : ℝ) / 8))) =
            C_aff * (∑ i : Fin (m + 2), w i * ℓ i * max (S i) 0) +
            200 * C_aff * a ^ ((1 : ℝ) / 8) * (∑ i : Fin (m + 2), w i * ℓ i * b i) := by
          have hrew : ∀ i, w i * ℓ i * (C_aff * max (S i) 0 + C_aff * b i * (200 * a ^ ((1 : ℝ) / 8))) =
              C_aff * (w i * ℓ i * max (S i) 0) + (200 * C_aff * a ^ ((1 : ℝ) / 8)) * (w i * ℓ i * b i) :=
            fun i => by ring
          simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [h2] at h1
        have ha18_mul : a ^ ((1 : ℝ) / 8) * a = a ^ ((9 : ℝ) / 8) := by
          rw [show (9 : ℝ) / 8 = (1 : ℝ) / 8 + 1 by norm_num, Real.rpow_add ha_pos, Real.rpow_one]
        have h3 : 200 * C_aff * a ^ ((1 : ℝ) / 8) * (∑ i : Fin (m + 2), w i * ℓ i * b i) ≤
            200 * C_aff * a ^ ((9 : ℝ) / 8) := by
          rw [← ha18_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hsum_wlb_le (by positivity)
        linarith
      have hm_pos : 0 < min c_diff 1 := lt_min hc_diff zero_lt_one
      have hcomb1 : a₀_in + ∑ i : Fin (m + 2), w i * ℓ i * ε i ≤
          C_err1 * (c_diff * a₀_in + ∑ i : Fin (m + 2), w i * ℓ i * max (S i) 0) +
          200 * C_aff * a ^ ((9 : ℝ) / 8) := by
        have hc1 : 1 ≤ C_err1 * c_diff := by
          dsimp only [C_err1]; rw [div_mul_eq_mul_div, one_le_div hm_pos]
          have : min c_diff 1 ≤ c_diff := min_le_left _ _; nlinarith [hC_aff]
        have hc2 : C_aff ≤ C_err1 := by
          dsimp only [C_err1]; rw [le_div_iff₀ hm_pos]
          have : min c_diff 1 ≤ 1 := min_le_right _ _; nlinarith [hC_aff]
        have hS_nn : 0 ≤ ∑ i : Fin (m + 2), w i * ℓ i * max (S i) 0 :=
          Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by linarith [hw_lo i]) (hℓ_bd i).1) (le_max_right _ _)
        nlinarith
      have hmul_bud := mul_le_mul_of_nonneg_left hbudget hC_err1_pos.le
      dsimp only [C_err2]
      linarith
    have hdist_le := lem_rows_matrix_overlap hK hsub ℓ s hs_pos a₀_in hℓ_def hℓ_bd hL_sqrt
      hL_eighth ha₀_in_nn hprob_BK ha_pos ha_24 ha_1e6 d₀ β hb_nn hsum_wlb hcoeff_bd hd₀_mean
    -- Combine hdist_le with hrowerrors!
    have hcomb : distCube (unif K) ≤
        (C_fin1 * C_err1) * (missingTrace K - 2 * a) +
        (C_fin1 * C_err2 + C_fin2) * a ^ ((9 : ℝ) / 8) := by
      have hmul := mul_le_mul_of_nonneg_left hrowerrors (show (0 : ℝ) ≤ C_fin1 by norm_num [C_fin1])
      dsimp only [C_fin1, C_fin2] at hmul ⊢
      linarith
    have hden_pos : 0 < C_fin1 * C_err1 := by positivity
    have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hden_pos.le)
    have hC_ge : (C_fin1 * C_err2 + C_fin2) / (C_fin1 * C_err1) ≤ C_out := by
      have h1 : C_err2 / C_err1 + C_fin2 / (C_fin1 * C_err1) ≤ C_out := le_max_right _ _
      have hEq : (C_fin1 * C_err2 + C_fin2) / (C_fin1 * C_err1) =
          C_err2 / C_err1 + C_fin2 / (C_fin1 * C_err1) := by
        have hCf : C_fin1 ≠ 0 := by norm_num [C_fin1]
        field_simp [hCf, hC_err1_pos.ne']
      linarith
    have hpow_nn : 0 ≤ a ^ ((9 : ℝ) / 8) := Real.rpow_nonneg ha_pos.le _
    have hrew1 : (C_fin1 * C_err1)⁻¹ * distCube (unif K) = c_out * distCube (unif K) := by
      dsimp only [c_out]; ring
    have hrew2 : (C_fin1 * C_err1)⁻¹ * ((C_fin1 * C_err1) * (missingTrace K - 2 * a) +
        (C_fin1 * C_err2 + C_fin2) * a ^ ((9 : ℝ) / 8)) =
        (missingTrace K - 2 * a) +
        ((C_fin1 * C_err2 + C_fin2) / (C_fin1 * C_err1)) * a ^ ((9 : ℝ) / 8) := by
      field_simp [hden_pos.ne']; ring
    rw [hrew1, hrew2] at hdiv
    nlinarith

/-! ### Section 4: Theorem 1.2 (`th:body`) -/

/-- **Theorem 1.2 (`th:body`, §8).** -/
theorem theorem_1_2_proof (hG : Inputs.Goel278G) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), SymmBody K → distCube (unif K) ≤ δ →
        -2 * (n : ℝ) * Real.log (Real.sqrt 12 * isotropicConstant K) = gap (unif K) ∧
        c * distCube (unif K) ≤ gap (unif K) ∧
        isotropicConstant K ≤ 1 / Real.sqrt 12 ∧
        (isotropicConstant K = 1 / Real.sqrt 12 ↔ parallelotope K) := by
  obtain ⟨ε₀, c_out, C_out, hε₀, hc_out, hC_out, hout⟩ := Outside.lem_outside
  obtain ⟨a₀, c_rows, C_rows, ha₀, hc_rows, hC_rows, hrows⟩ := lem_rows hG
  -- Choose R ≥ 1 large so 2 * (c_rows + 1) * C_out * exp(-c_out * R) ≤ c_rows / 4
  let M_exp : ℝ := (8 * (c_rows + 1) * C_out) / c_rows + 1
  let R : ℝ := max 1 (Real.log M_exp / c_out)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hExp_small : 2 * (c_rows + 1) * C_out * Real.exp (-c_out * R) ≤ c_rows / 4 := by
    have hM_pos : 0 < M_exp := by positivity
    have hlog_le : Real.log M_exp ≤ c_out * R := by
      have hdiv : Real.log M_exp / c_out ≤ R := le_max_right _ _
      have hmul := (div_le_iff₀ hc_out).mp hdiv
      linarith
    have hexp_le : Real.exp (-c_out * R) ≤ M_exp⁻¹ := by
      calc Real.exp (-c_out * R) ≤ Real.exp (-Real.log M_exp) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = M_exp⁻¹ := by rw [Real.exp_neg, Real.exp_log hM_pos]
    have h1 : 2 * (c_rows + 1) * C_out * Real.exp (-c_out * R) ≤
        2 * (c_rows + 1) * C_out * M_exp⁻¹ :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have h2 : (8 * (c_rows + 1) * C_out) / c_rows ≤ M_exp := by dsimp only [M_exp]; linarith
    have h3 : 2 * (c_rows + 1) * C_out ≤ (c_rows / 4) * M_exp := by
      have : 2 * (c_rows + 1) * C_out = (c_rows / 4) * ((8 * (c_rows + 1) * C_out) / c_rows) := by
        field_simp [hc_rows.ne']; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    calc 2 * (c_rows + 1) * C_out * Real.exp (-c_out * R)
        ≤ 2 * (c_rows + 1) * C_out * M_exp⁻¹ := h1
      _ ≤ ((c_rows / 4) * M_exp) * M_exp⁻¹ :=
          mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hM_pos.le)
      _ = c_rows / 4 := by rw [mul_assoc, mul_inv_cancel₀ hM_pos.ne', mul_one]
  -- Choose δ > 0 small so all three smallness conditions hold
  let K_pow : ℝ := C_rows * (2 * C_out * R) ^ ((9 : ℝ) / 8)
  have hK_pow_pos : 0 < K_pow := by positivity
  let δ : ℝ := min (ε₀ / (2 * R)) (min (a₀ / (2 * C_out * R))
    ((c_rows / (4 * K_pow)) ^ (8 : ℕ)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨c_rows / 4, δ, by positivity, hδ_pos, fun n hn K hK hdist_le => ?_⟩
  have hdet_pos : 0 < (generalCov (unif K)).det := by
    rw [generalCov_eq_cov_of_even hK.evenLogConcave.even]
    exact (symmBody_cov_posDef hK).det_pos
  have hident : -2 * (n : ℝ) * Real.log (Real.sqrt 12 * isotropicConstant K) = gap (unif K) :=
    neg_two_n_log_isotropic_eq_gap hn hK.toConvexBody hdet_pos
  -- Core gap lower bound: (c_rows / 4) * distCube (unif K) ≤ gap (unif K)
  have hgap_ge : (c_rows / 4) * distCube (unif K) ≤ gap (unif K) := by
    set Δ : ℝ := distCube (unif K)
    have hΔ_nn : 0 ≤ Δ := distCube_nonneg (unif K)
    rcases eq_or_lt_of_le hΔ_nn with hΔ0 | hΔ_pos
    · have hpar : parallelotope K :=
        (distCube_unif_eq_zero_iff_parallelotope hn hK).mp hΔ0.symm
      obtain ⟨A, rfl⟩ := hpar
      have hunif_eq : unif (A '' cube n) = fun x => |A.det.val|⁻¹ * unif (cube n) (A.symm x) := by
        ext x; exact unif_image_frame A (cube n) x
      have hgap0 : gap (unif (A '' cube n)) = 0 := by
        rw [hunif_eq, linear_gap A (unif (cube n)) (Witnesses.cube_evenLogConcave n)
          (unif_entropy_integrable (Witnesses.cube_symmBody n).toConvexBody)
          (unif_cov_integrable (Witnesses.cube_symmBody n).toConvexBody)
          (symmBody_cov_posDef (Witnesses.cube_symmBody n)).det_pos, gap_cube]
      rw [← hΔ0, mul_zero, hgap0]
    · have hlt : distCube (unif K) < 2 * Δ := by linarith
      obtain ⟨A, hA⟩ := exists_lt_of_ciInf_lt hlt
      let K₁ : Set (Space n) := A.symm '' K
      have hK₁ : SymmBody K₁ := symmBody_image_frame hK A.symm
      have hunif_K₁ : unif K₁ = fun x => |A.symm.det.val|⁻¹ * unif K (A x) := by
        ext x; simpa using unif_image_frame A.symm K x
      have hunif_K : unif K = fun x => |A.det.val|⁻¹ * unif K₁ (A.symm x) := by
        ext x
        have hAA : A '' K₁ = K := by
          ext y; simp only [K₁, Set.mem_image]
          exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ => by simpa [← hy] using hz,
            fun hy => ⟨A.symm y, ⟨y, hy, rfl⟩, A.apply_symm_apply y⟩⟩
        rw [← hAA]; exact unif_image_frame A K₁ x
      have he_eq : tv (unif K₁) (unif (cube n)) = tv (unif K) (unif (A '' cube n)) := by
        have hAQ_eq : unif (A '' cube n) = fun x => |A.det.val|⁻¹ * unif (cube n) (A.symm x) := by
          ext x; exact unif_image_frame A (cube n) x
        rw [hunif_K, hAQ_eq, tv_pushforward]
      set e : ℝ := tv (unif K₁) (unif (cube n))
      have he_nn : 0 ≤ e := tv_nonneg _ _
      have he_le : e ≤ 2 * Δ := by rw [he_eq]; exact hA.le
      have hdist_K₁ : distCube (unif K₁) = Δ := by
        rw [← distCube_pushforward A (unif K₁), ← hunif_K]
      have hgap_K₁ : gap (unif K₁) = gap (unif K) := by
        rw [hunif_K, linear_gap A (unif K₁) hK₁.evenLogConcave
          (unif_entropy_integrable hK₁.toConvexBody)
          (unif_cov_integrable hK₁.toConvexBody)
          (symmBody_cov_posDef hK₁).det_pos]
      have hRe : R * e ≤ ε₀ := by
        have hδ1 : δ ≤ ε₀ / (2 * R) := min_le_left _ _
        calc R * e ≤ R * (2 * Δ) := mul_le_mul_of_nonneg_left he_le hR_pos.le
          _ ≤ R * (2 * δ) := mul_le_mul_of_nonneg_left (by linarith) hR_pos.le
          _ ≤ R * (2 * (ε₀ / (2 * R))) := mul_le_mul_of_nonneg_left (by linarith) hR_pos.le
          _ = ε₀ := by field_simp [hR_pos.ne']
      obtain ⟨K', p, hK'_symm, hK'_sub, hp_lo, hp_hi, hmf_le, hgap_le, hdist_diff⟩ :=
        hout n hn K₁ hK₁ R hR_ge1 hRe
      have hmf_a₀ : missingFrac K' ≤ a₀ := by
        have hδ2 : δ ≤ a₀ / (2 * C_out * R) := (min_le_right _ _).trans (min_le_left _ _)
        calc missingFrac K' ≤ C_out * R * e := hmf_le
          _ ≤ C_out * R * (2 * Δ) := mul_le_mul_of_nonneg_left he_le (by positivity)
          _ ≤ C_out * R * (2 * δ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ C_out * R * (2 * (a₀ / (2 * C_out * R))) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = a₀ := by field_simp [hC_out.ne', hR_pos.ne']
      have hrows_K' := hrows n hn K' hK'_symm hK'_sub hmf_a₀
      have hmf_nn : 0 ≤ missingFrac K' := by
        unfold missingFrac volFrac
        have hvol_le : vol K' ≤ vol (cube n) :=
          ENNReal.toReal_mono (Witnesses.cube_symmBody n).compact.measure_lt_top.ne
            (measure_mono hK'_sub)
        rw [Witnesses.vol_cube] at hvol_le
        have : vol K' / (2 : ℝ) ^ n ≤ 1 := (div_le_one (by positivity)).mpr hvol_le
        linarith
      have hpow_le : C_rows * (missingFrac K') ^ ((9 : ℝ) / 8) ≤ (c_rows / 4) * Δ := by
        have h1 : (missingFrac K') ^ ((9 : ℝ) / 8) ≤ (2 * C_out * R * Δ) ^ ((9 : ℝ) / 8) := by
          refine Real.rpow_le_rpow hmf_nn ?_ (by norm_num)
          calc missingFrac K' ≤ C_out * R * e := hmf_le
            _ ≤ C_out * R * (2 * Δ) := mul_le_mul_of_nonneg_left he_le (by positivity)
            _ = 2 * C_out * R * Δ := by ring
        have h2 : (2 * C_out * R * Δ) ^ ((9 : ℝ) / 8) =
            (2 * C_out * R) ^ ((9 : ℝ) / 8) * Δ ^ ((9 : ℝ) / 8) :=
          Real.mul_rpow (by positivity) hΔ_nn
        have h3 : Δ ^ ((9 : ℝ) / 8) = Δ ^ ((1 : ℝ) / 8) * Δ := by
          rw [show (9 : ℝ) / 8 = (1 : ℝ) / 8 + 1 by norm_num, Real.rpow_add hΔ_pos, Real.rpow_one]
        have hδ3 : δ ≤ (c_rows / (4 * K_pow)) ^ (8 : ℕ) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have h4 : Δ ^ ((1 : ℝ) / 8) ≤ c_rows / (4 * K_pow) := by
          calc Δ ^ ((1 : ℝ) / 8) ≤ ((c_rows / (4 * K_pow)) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) :=
                Real.rpow_le_rpow hΔ_nn (hdist_le.trans hδ3) (by norm_num)
            _ = c_rows / (4 * K_pow) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
                norm_num
        calc C_rows * (missingFrac K') ^ ((9 : ℝ) / 8)
            ≤ C_rows * ((2 * C_out * R) ^ ((9 : ℝ) / 8) * (Δ ^ ((1 : ℝ) / 8) * Δ)) := by
              rw [← h3, ← h2]; exact mul_le_mul_of_nonneg_left h1 hC_rows.le
          _ = K_pow * Δ ^ ((1 : ℝ) / 8) * Δ := by dsimp only [K_pow]; ring
          _ ≤ K_pow * (c_rows / (4 * K_pow)) * Δ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hK_pow_pos.le) hΔ_nn
          _ = (c_rows / 4) * Δ := by field_simp [hK_pow_pos.ne']
      have hdist_K'_ge : Δ - C_out * e * Real.exp (-c_out * R) ≤ distCube (unif K') := by
        rw [hdist_K₁] at hdist_diff
        linarith [(abs_le.mp hdist_diff).1]
      have hexp_term : (c_rows + 1) * C_out * e * Real.exp (-c_out * R) ≤ (c_rows / 4) * Δ := by
        calc (c_rows + 1) * C_out * e * Real.exp (-c_out * R)
            ≤ (c_rows + 1) * C_out * (2 * Δ) * Real.exp (-c_out * R) := by
              have h1 := mul_le_mul_of_nonneg_left he_le (show 0 ≤ (c_rows + 1) * C_out by positivity)
              exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = (2 * (c_rows + 1) * C_out * Real.exp (-c_out * R)) * Δ := by ring
          _ ≤ (c_rows / 4) * Δ := mul_le_mul_of_nonneg_right hExp_small hΔ_nn
      have hpgap_ge : (c_rows / 2) * Δ ≤ p * gap (unif K) := by
        rw [← hgap_K₁]
        have h1 : c_rows * (Δ - C_out * e * Real.exp (-c_out * R)) ≤ c_rows * distCube (unif K') :=
          mul_le_mul_of_nonneg_left hdist_K'_ge hc_rows.le
        linarith
      have hgap_nn : 0 ≤ gap (unif K) := by nlinarith
      nlinarith
  have hgap_nn : 0 ≤ gap (unif K) :=
    le_trans (mul_nonneg (by positivity) (distCube_nonneg (unif K))) hgap_ge
  have h12_pos : (0 : ℝ) < Real.sqrt 12 := Real.sqrt_pos.mpr (by norm_num)
  have hLK_pos : 0 < isotropicConstant K := by
    unfold isotropicConstant
    exact Real.rpow_pos_of_pos (div_pos hdet_pos (pow_pos hK.vol_pos 2)) _
  have hlog_le0 : Real.log (Real.sqrt 12 * isotropicConstant K) ≤ 0 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hLK_le : isotropicConstant K ≤ 1 / Real.sqrt 12 := by
    have hmul_le1 : Real.sqrt 12 * isotropicConstant K ≤ 1 := by
      have hexp := Real.exp_le_exp.mpr hlog_le0
      rwa [Real.exp_log (mul_pos h12_pos hLK_pos), Real.exp_zero] at hexp
    rw [le_div_iff₀ h12_pos, mul_comm]; exact hmul_le1
  have heq_iff : isotropicConstant K = 1 / Real.sqrt 12 ↔ parallelotope K := by
    rw [← distCube_unif_eq_zero_iff_parallelotope hn hK]
    constructor
    · intro hEq
      have hlog0 : Real.log (Real.sqrt 12 * isotropicConstant K) = 0 := by
        rw [hEq, mul_one_div_cancel h12_pos.ne', Real.log_one]
      have hgap0 : gap (unif K) = 0 := by rw [← hident, hlog0, mul_zero]
      have hdist_le0 : distCube (unif K) ≤ 0 := by nlinarith [hc_rows]
      exact le_antisymm hdist_le0 (distCube_nonneg (unif K))
    · intro hdist0
      have hpar : parallelotope K :=
        (distCube_unif_eq_zero_iff_parallelotope hn hK).mp hdist0
      obtain ⟨A, rfl⟩ := hpar
      have hunif_eq : unif (A '' cube n) = fun x => |A.det.val|⁻¹ * unif (cube n) (A.symm x) := by
        ext x; exact unif_image_frame A (cube n) x
      have hgap0 : gap (unif (A '' cube n)) = 0 := by
        rw [hunif_eq, linear_gap A (unif (cube n)) (Witnesses.cube_evenLogConcave n)
          (unif_entropy_integrable (Witnesses.cube_symmBody n).toConvexBody)
          (unif_cov_integrable (Witnesses.cube_symmBody n).toConvexBody)
          (symmBody_cov_posDef (Witnesses.cube_symmBody n)).det_pos, gap_cube]
      have hlog0 : Real.log (Real.sqrt 12 * isotropicConstant (A '' cube n)) = 0 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        nlinarith
      have hmul1 : Real.sqrt 12 * isotropicConstant (A '' cube n) = 1 := by
        have := congrArg Real.exp hlog0
        rwa [Real.exp_log (mul_pos h12_pos hLK_pos), Real.exp_zero] at this
      rw [eq_div_iff h12_pos.ne', mul_comm]; exact hmul1
  exact ⟨hident, hgap_ge, hLK_le, heq_iff⟩

end CubeTV.Proofs.RowFitBody
