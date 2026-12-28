-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.Foundations

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeTV

/-!
# Cube Moments, Linear Invariance, and Determinant-Trace Bounds

Linear invariance and volume-scaling foundations for uniform densities and convex bodies.
Provides `cov_cube`, `gap_cube`, `linear_cov`, `linear_gap`,
`log_det_le_trace_sub_n` and `neg_two_n_log_isotropic_eq_gap`.
-/

private lemma integral_u_one :
    (∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t) = 1 := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_const, smul_eq_mul]
  norm_num

private lemma integral_u_id :
    (∫ t : ℝ, t * (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t) = 0 := by
  have h : (fun t : ℝ => t * (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t) =
      fun t : ℝ => (Icc (-1 : ℝ) 1).indicator (fun s : ℝ => s) t * (2 : ℝ)⁻¹ := by
    ext t; by_cases ht : t ∈ Icc (-1 : ℝ) 1 <;> simp [ht]
  rw [h, integral_mul_const, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id]
  norm_num

private lemma integral_u_sq :
    (∫ t : ℝ, t ^ 2 * (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t) = 1 / 3 := by
  have h : (fun t : ℝ => t ^ 2 * (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t) =
      fun t : ℝ => (Icc (-1 : ℝ) 1).indicator (fun s : ℝ => s ^ 2) t * (2 : ℝ)⁻¹ := by
    ext t; by_cases ht : t ∈ Icc (-1 : ℝ) 1 <;> simp [ht]
  rw [h, integral_mul_const, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
  norm_num

private lemma unif_cube_eq_prod (n : ℕ) (x : Space n) :
    unif (cube n) x = ∏ k : Fin n, (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) (x k) := by
  by_cases hx : x ∈ cube n
  · have hxk : ∀ k : Fin n, (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) (x k) = (2 : ℝ)⁻¹ := by
      intro k
      have hk : x k ∈ Icc (-1 : ℝ) 1 := by rw [Witnesses.cube_eq_pi, mem_univ_pi] at hx; exact hx k
      simp [hk]
    simp [unif, hx, Witnesses.vol_cube, hxk]
  · have hx' : ¬ ∀ k : Fin n, x k ∈ Icc (-1 : ℝ) 1 := by
      rwa [Witnesses.cube_eq_pi, mem_univ_pi] at hx
    obtain ⟨k, hk⟩ := not_forall.mp hx'
    have h0 : (∏ j : Fin n, (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) (x j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    simp [unif, hx, h0]

theorem cov_cube (n : ℕ) : cov (unif (cube n)) = (1 / 3 : ℝ) • (1 : Mat n) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    let g : Fin n → ℝ → ℝ :=
      fun k t => (if k = i then t ^ 2 else 1) * (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t
    have hprod : ∀ x : Space n, x i * x i * unif (cube n) x = ∏ k : Fin n, g k (x k) := by
      intro x; simp only [g]
      rw [Finset.prod_mul_distrib, ← unif_cube_eq_prod n x]
      simp [Finset.prod_ite_eq', sq]
    have hg : ∀ k : Fin n, (∫ t : ℝ, g k t) = if k = i then (1 / 3 : ℝ) else 1 := by
      intro k
      by_cases hk : k = i
      · subst hk
        have hfun : g k = fun t : ℝ => t ^ 2 * (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t := by
          ext t; simp [g]
        rw [hfun, integral_u_sq]; simp
      · have hfun : g k = fun t : ℝ => (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t := by
          ext t; simp [g, hk]
        rw [hfun, integral_u_one]; simp [hk]
    simp only [cov, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    simp_rw [hprod]
    rw [show (∫ x : Space n, ∏ k : Fin n, g k (x k)) = ∏ k : Fin n, ∫ t : ℝ, g k t from
      MeasureTheory.integral_fintype_prod_eq_prod g, Finset.prod_congr rfl (fun k _ => hg k)]
    simp [Finset.prod_ite_eq']
  · let g : Fin n → ℝ → ℝ :=
      fun k t => (if k = i then t else 1) * (if k = j then t else 1) *
        (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t
    have hprod : ∀ x : Space n, x i * x j * unif (cube n) x = ∏ k : Fin n, g k (x k) := by
      intro x; simp only [g]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← unif_cube_eq_prod n x]
      simp [Finset.prod_ite_eq']
    have hgi : (∫ t : ℝ, g i t) = 0 := by
      have hfun : g i = fun t : ℝ => t * (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t := by
        ext t; simp [g, hij]
      rw [hfun, integral_u_id]
    simp only [cov, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
      mul_zero]
    simp_rw [hprod]
    rw [show (∫ x : Space n, ∏ k : Fin n, g k (x k)) = ∏ k : Fin n, ∫ t : ℝ, g k t from
      MeasureTheory.integral_fintype_prod_eq_prod g]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hgi

/-- For any even density `f`, `meanVec f = 0` and hence `generalCov f = cov f`. -/
theorem meanVec_eq_zero_of_even {n : ℕ} {f : Density n} (heven : ∀ x, f (-x) = f x) :
    meanVec f = 0 := by
  ext i
  simp only [meanVec, Pi.zero_apply]
  have hneg : (∫ x : Space n, x i * f x) = ∫ x : Space n, (-x) i * f (-x) :=
    (MeasureTheory.integral_neg_eq_self (fun x : Space n => x i * f x) volume).symm
  have hodd : (∫ x : Space n, (-x) i * f (-x)) = -(∫ x : Space n, x i * f x) := by
    rw [← integral_neg]
    congr 1; ext x; simp [heven x]
  linarith

theorem generalCov_eq_cov_of_even {n : ℕ} {f : Density n} (heven : ∀ x, f (-x) = f x) :
    generalCov f = cov f := by
  ext i j
  simp [generalCov, cov, meanVec_eq_zero_of_even heven]

theorem gap_cube (n : ℕ) : gap (unif (cube n)) = 0 := by
  have heven : ∀ x, unif (cube n) (-x) = unif (cube n) x :=
    (Witnesses.cube_evenLogConcave n).even
  have hent : entropy (unif (cube n)) = (n : ℝ) * Real.log 2 := by
    rw [(Witnesses.cube_symmBody n).toConvexBody.entropy_unif, Witnesses.vol_cube, Real.log_pow]
  have hdet : Real.log (generalCov (unif (cube n))).det = -((n : ℝ) * Real.log 3) := by
    rw [generalCov_eq_cov_of_even heven, cov_cube, Matrix.det_smul, Matrix.det_one,
      Fintype.card_fin, mul_one, Real.log_pow, one_div, Real.log_inv]
    ring
  have hlog12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
    have h12 : (12 : ℝ) = (2 : ℝ) ^ 2 * 3 := by norm_num
    rw [h12, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; rfl
  rw [gap, hent, hdet, hlog12]; ring

/-- Change of variables for an invertible linear map `A : Frame n`. -/
theorem integral_comp_symm {n : ℕ} (A : Frame n) (g : Space n → ℝ) :
    (∫ x, g (A.symm x)) = |A.det.val| * ∫ y, g y := by
  let e : Space n ≃ᵐ Space n :=
    { toEquiv := A.symm.toEquiv
      measurable_toFun := A.symm.toLinearMap.continuous_of_finiteDimensional.measurable
      measurable_invFun := A.toLinearMap.continuous_of_finiteDimensional.measurable }
  have hmap : Measure.map e volume = ENNReal.ofReal |A.det.val| • volume := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hpre : (e : Space n → Space n) ⁻¹' s = A.toLinearMap '' s := by
      ext x
      constructor
      · intro hx; exact ⟨A.symm x, hx, A.apply_symm_apply x⟩
      · rintro ⟨y, hy, rfl⟩; change A.symm (A y) ∈ s; rwa [A.symm_apply_apply]
    rw [hpre, Measure.addHaar_image_linearMap volume A.toLinearMap s]
    simp only [LinearEquiv.coe_det]
  have hmap_int : ∫ y, g y ∂(Measure.map e volume) = ∫ x, g (A.symm x) :=
    e.measurableEmbedding.integral_map g
  rw [← hmap_int, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

/-- Volume scales by `|det A|` under an invertible linear map `A`. -/
theorem vol_image_frame {n : ℕ} (A : Frame n) (K : Set (Space n)) :
    vol (A '' K) = |A.det.val| * vol K := by
  unfold vol
  rw [Measure.real, Measure.real,
    show A '' K = A.toLinearMap '' K from rfl,
    Measure.addHaar_image_linearMap volume A.toLinearMap K,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  simp only [LinearEquiv.coe_det]

/-- Pushforward density of `unif K` under `A : Frame n` is `unif (A '' K)`. -/
theorem unif_image_frame {n : ℕ} (A : Frame n) (K : Set (Space n)) (x : Space n) :
    unif (A '' K) x = |A.det.val|⁻¹ * unif K (A.symm x) := by
  have hmem : x ∈ A '' K ↔ A.symm x ∈ K :=
    ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx, A.symm_apply_apply]; exact hy,
     fun h => ⟨A.symm x, h, A.apply_symm_apply x⟩⟩
  by_cases hx : x ∈ A '' K
  · rw [unif, indicator_of_mem hx, unif, indicator_of_mem (hmem.mp hx), vol_image_frame,
      mul_inv]
  · rw [unif, indicator_of_notMem hx, unif, indicator_of_notMem (mt hmem.mpr hx), mul_zero]

/-- Linear invariance of `tv` under `A : Frame n`. -/
theorem tv_pushforward {n : ℕ} (A : Frame n) (f g : Density n) :
    tv (fun x => |A.det.val|⁻¹ * f (A.symm x)) (fun x => |A.det.val|⁻¹ * g (A.symm x)) =
      tv f g := by
  have hd_pos : 0 < |A.det.val| := abs_pos.mpr A.det.ne_zero
  unfold tv
  have hpt : ∀ x, |(|A.det.val|⁻¹ * f (A.symm x)) - |A.det.val|⁻¹ * g (A.symm x)| =
      |A.det.val|⁻¹ * |f (A.symm x) - g (A.symm x)| := by
    intro x
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
  simp_rw [hpt]
  rw [integral_const_mul, integral_comp_symm A (fun y => |f y - g y|), ← mul_assoc,
    inv_mul_cancel₀ hd_pos.ne', one_mul]

/-- Linear invariance of `distCube` under `A : Frame n`. -/
theorem distCube_pushforward {n : ℕ} (A : Frame n) (f : Density n) :
    distCube (fun x => |A.det.val|⁻¹ * f (A.symm x)) = distCube f := by
  unfold distCube
  let e : Frame n ≃ Frame n :=
    { toFun := fun B => B.trans A
      invFun := fun B => B.trans A.symm
      left_inv := fun B => by ext x; simp
      right_inv := fun B => by ext x; simp }
  refine Equiv.iInf_congr e.symm fun B => ?_
  have hfun : unif (B '' cube n) =
      fun x => |A.det.val|⁻¹ * unif ((B.trans A.symm) '' cube n) (A.symm x) := by
    ext x
    have hAA : A '' ((B.trans A.symm) '' cube n) = B '' cube n := by
      ext y; simp only [Set.mem_image, LinearEquiv.trans_apply]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, by simp⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨A.symm (B z), ⟨z, hz, rfl⟩, by simp⟩
    rw [← hAA, unif_image_frame A ((B.trans A.symm) '' cube n) x]
  symm
  change tv (fun x => |A.det.val|⁻¹ * f (A.symm x)) (unif (B '' cube n)) =
    tv f (unif ((B.trans A.symm) '' cube n))
  rw [hfun, tv_pushforward]

/-- Linear transformation of `entropy` for `EvenLogConcave` densities. -/
theorem linear_entropy {n : ℕ} (A : Frame n) (f : Density n) (hf : EvenLogConcave f)
    (hh : Integrable (fun x => f x * Real.log (f x))) :
    entropy (fun x => |A.det.val|⁻¹ * f (A.symm x)) = entropy f + Real.log |A.det.val| := by
  have hd_ne : |A.det.val| ≠ 0 := abs_ne_zero.mpr A.det.ne_zero
  have hf_int : Integrable f := by
    by_contra h
    have h0 : (∫ x, f x) = 0 := integral_undef h
    linarith [hf.mass]
  have hpoint : ∀ y : Space n,
      (|A.det.val|⁻¹ * f y) * Real.log (|A.det.val|⁻¹ * f y) =
        |A.det.val|⁻¹ * ((-Real.log |A.det.val|) * f y + f y * Real.log (f y)) := by
    intro y
    by_cases hfy : f y = 0
    · simp [hfy]
    · rw [Real.log_mul (inv_ne_zero hd_ne) hfy, Real.log_inv]; ring
  have hint :
      (∫ x, (|A.det.val|⁻¹ * f (A.symm x)) * Real.log (|A.det.val|⁻¹ * f (A.symm x))) =
        -Real.log |A.det.val| + ∫ y, f y * Real.log (f y) := by
    rw [integral_comp_symm A (fun y => (|A.det.val|⁻¹ * f y) * Real.log (|A.det.val|⁻¹ * f y))]
    simp_rw [hpoint]
    rw [integral_const_mul, mul_inv_cancel_left₀ hd_ne,
      integral_add (hf_int.const_mul (-Real.log |A.det.val|)) hh,
      integral_const_mul, hf.mass, mul_one]
  simp only [entropy]; linarith

private lemma integrable_sum_finset {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → Space n → ℝ) :
    (∀ k ∈ s, Integrable (g k)) → Integrable (fun y => ∑ k ∈ s, g k y) := by
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
    intro hg; simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun k hk => hg k (Finset.mem_insert_of_mem hk))

private lemma integral_sum_finset {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → Space n → ℝ) :
    (∀ k ∈ s, Integrable (g k)) → (∫ y, ∑ k ∈ s, g k y) = ∑ k ∈ s, ∫ y, g k y := by
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
    intro hg; simp only [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_sum_finset s g fun k hk => hg k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => hg k (Finset.mem_insert_of_mem hk)]

theorem linear_cov {n : ℕ} (A : Frame n) (f : Density n)
    (hm : ∀ i j : Fin n, Integrable (fun x => x i * x j * f x)) :
    cov (fun x => |A.det.val|⁻¹ * f (A.symm x)) =
      LinearMap.toMatrix' A.toLinearMap * cov f * (LinearMap.toMatrix' A.toLinearMap).transpose := by
  set M : Mat n := LinearMap.toMatrix' A.toLinearMap
  have hd_ne : |A.det.val| ≠ 0 := abs_ne_zero.mpr A.det.ne_zero
  have hAy : ∀ (y : Space n) (i : Fin n), A y i = ∑ k, M i k * y k := by
    intro y i
    have hy : y = ∑ k : Fin n, y k • Pi.single k (1 : ℝ) := by ext j; simp [Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum]; simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hM : A (Pi.single k (1 : ℝ)) i = M i k := by
      change A.toLinearMap (Pi.single k 1) i = LinearMap.toMatrix' A.toLinearMap i k
      rw [LinearMap.toMatrix'_apply]
    rw [hM, mul_comm]
  ext i j; simp only [cov, Matrix.of_apply]
  have hrew : (∫ x, x i * x j * (|A.det.val|⁻¹ * f (A.symm x))) =
      ∫ x, A (A.symm x) i * A (A.symm x) j * (|A.det.val|⁻¹ * f (A.symm x)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by simp)
  rw [hrew, integral_comp_symm A (fun y => A y i * A y j * (|A.det.val|⁻¹ * f y))]
  have hpull : ∀ y : Space n,
      A y i * A y j * (|A.det.val|⁻¹ * f y) = |A.det.val|⁻¹ * (A y i * A y j * f y) := by
    intro y; ring
  simp_rw [hpull]; rw [integral_const_mul, mul_inv_cancel_left₀ hd_ne]
  have hpoint : ∀ y : Space n,
      A y i * A y j * f y =
        ∑ k : Fin n, ∑ l : Fin n, (M i k * M j l) * (y k * y l * f y) := by
    intro y; rw [hAy y i, hAy y j, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hpoint]
  rw [integral_sum_finset Finset.univ _ (fun k _ =>
      integrable_sum_finset Finset.univ _ (fun l _ => (hm k l).const_mul _))]
  have hsum : (∑ k : Fin n, ∫ y, ∑ l : Fin n, (M i k * M j l) * (y k * y l * f y)) =
      ∑ k : Fin n, ∑ l : Fin n, (M i k * M j l) * ∫ y, y k * y l * f y := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_sum_finset Finset.univ _ (fun l _ => (hm k l).const_mul _)]
    refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _
  rw [hsum]; symm
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem linear_gap {n : ℕ} (A : Frame n) (f : Density n) (hf : EvenLogConcave f)
    (hh : Integrable (fun x => f x * Real.log (f x)))
    (hm : ∀ i j : Fin n, Integrable (fun x => x i * x j * f x))
    (hd : 0 < (cov f).det) :
    gap (fun x => |A.det.val|⁻¹ * f (A.symm x)) = gap f := by
  have hevenA : ∀ x, |A.det.val|⁻¹ * f (A.symm (-x)) = |A.det.val|⁻¹ * f (A.symm x) := by
    intro x; rw [map_neg, hf.even]
  have hent := linear_entropy A f hf hh
  have hcov := linear_cov A f hm
  set M : Mat n := LinearMap.toMatrix' A.toLinearMap
  have hM_det : M.det = A.det.val := by
    dsimp only [M]; rw [LinearMap.det_toMatrix', ← LinearEquiv.coe_det]
  have hd_ne : |A.det.val| ≠ 0 := abs_ne_zero.mpr A.det.ne_zero
  have hdet_cov :
      (cov (fun x => |A.det.val|⁻¹ * f (A.symm x))).det =
        |A.det.val| * |A.det.val| * (cov f).det := by
    rw [hcov, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hM_det]
    calc A.det.val * (cov f).det * A.det.val = A.det.val ^ 2 * (cov f).det := by ring
      _ = |A.det.val| ^ 2 * (cov f).det := by rw [sq_abs]
      _ = |A.det.val| * |A.det.val| * (cov f).det := by ring
  have hlog_det :
      Real.log (cov (fun x => |A.det.val|⁻¹ * f (A.symm x))).det =
        2 * Real.log |A.det.val| + Real.log (cov f).det := by
    rw [hdet_cov, Real.log_mul (mul_ne_zero hd_ne hd_ne) hd.ne', Real.log_mul hd_ne hd_ne]; ring
  have hgc1 : generalCov (fun x => |A.det.val|⁻¹ * f (A.symm x)) =
      cov (fun x => |A.det.val|⁻¹ * f (A.symm x)) :=
    generalCov_eq_cov_of_even (f := fun x => |A.det.val|⁻¹ * f (A.symm x)) hevenA
  have hgc2 : generalCov f = cov f := generalCov_eq_cov_of_even hf.even
  rw [gap, gap, hgc1, hgc2, hent, hlog_det]; ring

/-- For any positive definite real symmetric matrix `M`, `log det M ≤ tr(M - I)`. -/
theorem log_det_le_trace_sub_n {n : ℕ} {M : Mat n} (hM : M.PosDef) :
    Real.log M.det ≤ M.trace - (n : ℝ) := by
  let ev : Fin n → ℝ := hM.isHermitian.eigenvalues
  have hev_pos : ∀ i, 0 < ev i := fun i => hM.eigenvalues_pos i
  have hdet : M.det = ∏ i, ev i := by simpa [ev] using hM.isHermitian.det_eq_prod_eigenvalues
  have htr : M.trace = ∑ i, ev i := by simpa [ev] using hM.isHermitian.trace_eq_sum_eigenvalues
  rw [hdet, htr, Real.log_prod (fun i _ => (hev_pos i).ne')]
  have hsum : (∑ i : Fin n, Real.log (ev i)) ≤ ∑ i : Fin n, (ev i - 1) :=
    Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hev_pos i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hsum
  exact hsum

/-- Relation `-2 n log (√12 L_K) = gap (unif K)` for any convex body `K ⊆ ℝ^n` (`n ≥ 1`)
with positive covariance determinant. -/
theorem neg_two_n_log_isotropic_eq_gap {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)}
    (hK : ConvexBody K) (hdet : 0 < (generalCov (unif K)).det) :
    -2 * (n : ℝ) * Real.log (Real.sqrt 12 * isotropicConstant K) = gap (unif K) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n0 : (2 * (n : ℝ)) ≠ 0 := by positivity
  have hvol : 0 < vol K := hK.vol_pos
  have hq : 0 < (generalCov (unif K)).det / vol K ^ 2 := div_pos hdet (pow_pos hvol 2)
  have hL : 0 < isotropicConstant K := Real.rpow_pos_of_pos hq _
  have h12 : (0 : ℝ) < Real.sqrt 12 := Real.sqrt_pos.mpr (by norm_num)
  rw [Real.log_mul h12.ne' hL.ne', Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 12),
    isotropicConstant, Real.log_rpow hq, Real.log_div hdet.ne' (pow_pos hvol 2).ne',
    Real.log_pow, gap, hK.entropy_unif]
  push_cast
  field_simp [hn0]
  ring

end CubeTV
