-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.WeakLower

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeTV.Proofs.RandomRestrict

/-!
# Lemma 5.1 & Theorem 1.3 (`lem:diffuse` + `th:full`, §5)

Random coordinate restriction bootstrap improving the optimal asymptotic ratio `λ`
under uniform slice smallness, deducing `λ = 2` via `FaceStrips.lem_trim_summary`,
and concluding both parts of Theorem 1.3.
-/

/-! ### Section 1: Basic cube probability, closure invariants, and elementary bounds -/

/-- Uniform probability measure on `[-1, 1]`. -/
private def mu1 : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)

private lemma mu1_isProbabilityMeasure : IsProbabilityMeasure mu1 := by
  constructor
  rw [mu1, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma cubeProb_isProbabilityMeasure (n : ℕ) : IsProbabilityMeasure (cubeProb n) := by
  constructor
  unfold cubeProb
  rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  have hvol : volume (cube n) = (2 : ℝ≥0∞) ^ n := by
    have h1 := Witnesses.vol_cube n
    unfold vol Measure.real at h1
    have hfin : volume (cube n) ≠ ⊤ := (Witnesses.cube_symmBody n).compact.measure_lt_top.ne
    rw [← ENNReal.ofReal_toReal hfin, h1]
    norm_cast
  rw [hvol, ENNReal.inv_mul_cancel (ENNReal.pow_ne_zero (by norm_num) n)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

private lemma ae_mu1_mem : ∀ᵐ t ∂mu1, t ∈ Icc (-1 : ℝ) 1 := by
  rw [ae_iff, mu1, smul_apply, Measure.restrict_apply' measurableSet_Icc]
  have h : {t : ℝ | t ∉ Icc (-1 : ℝ) 1} ∩ Icc (-1 : ℝ) 1 = ∅ := by ext t; simp
  rw [h, measure_empty, smul_zero]

private lemma ae_cubeProb_mem (n : ℕ) : ∀ᵐ x ∂(cubeProb n), x ∈ cube n := by
  rw [ae_iff]; unfold cubeProb
  rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet]
  have h : {a : Space n | a ∉ cube n} ∩ cube n = ∅ := by ext a; simp
  rw [h, measure_empty, smul_zero]

private lemma cubeProb_eq_pi (m : ℕ) :
    Measure.pi (fun _ : Fin m => mu1) = cubeProb m := by
  have := mu1_isProbabilityMeasure
  refine Measure.pi_eq fun s hs => ?_
  rw [cubeProb, smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs),
    Witnesses.cube_eq_pi, ← Set.pi_inter_distrib, volume_pi_pi]
  have hpow : ((2 : ℝ≥0∞) ^ m)⁻¹ = ∏ _i : Fin m, (2 : ℝ≥0∞)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mu1, smul_apply, smul_eq_mul, Measure.restrict_apply (hs i)]

private lemma integral_mu1_eq (f : ℝ → ℝ) :
    (∫ t, f t ∂mu1) = (∫ t in Icc (-1 : ℝ) 1, f t) / 2 := by
  rw [mu1, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul,
    div_eq_inv_mul]

private lemma integral_finset_sum_local {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  suffices h : Integrable (fun x => ∑ i ∈ s, f i x) μ ∧
      (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ from h.2
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | @insert a t ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add ht_int, by rw [integral_add ha_int ht_int, ht_eq]⟩

private lemma integrable_finset_sum_local {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_fintype_prod_cubeProb (n : ℕ) (f : Fin n → ℝ → ℝ) :
    (∫ x, ∏ k : Fin n, f k (x k) ∂(cubeProb n)) =
      ∏ k : Fin n, (∫ t in Icc (-1 : ℝ) 1, f k t) / 2 := by
  unfold cubeProb
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    smul_eq_mul, ← integral_indicator (Witnesses.cube_symmBody n).compact.isClosed.measurableSet]
  have hfun : (cube n).indicator (fun x : Space n => ∏ k : Fin n, f k (x k)) =
      fun x => ∏ k : Fin n, (Icc (-1 : ℝ) 1).indicator (f k) (x k) := by
    ext x
    by_cases hx : x ∈ cube n
    · rw [indicator_of_mem hx]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [indicator_of_mem ((Witnesses.cube_eq_pi n ▸ hx) k (mem_univ k))]
    · rw [indicator_of_notMem hx]
      have hex : ∃ k : Fin n, x k ∉ Icc (-1 : ℝ) 1 := by
        by_contra hall; push Not at hall
        exact hx (Witnesses.cube_eq_pi n ▸ fun k _ => hall k)
      obtain ⟨k, hk⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (indicator_of_notMem hk _)).symm
  rw [hfun, show (volume : Measure (Space n)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) from rfl,
    MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure ℝ))]
  simp_rw [integral_indicator measurableSet_Icc]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    div_eq_mul_inv, mul_comm]

private lemma integral_Icc_one : (∫ _t in Icc (-1 : ℝ) 1, (1 : ℝ)) = 2 := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]; norm_num

private lemma integral_Icc_id : (∫ t in Icc (-1 : ℝ) 1, t) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp

private lemma integral_Icc_sq : (∫ t in Icc (-1 : ℝ) 1, t ^ 2) = 2 / 3 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_pow]
  norm_num

private lemma integral_coord_cubeProb (n : ℕ) (i : Fin n) :
    (∫ x, x i ∂(cubeProb n)) = 0 := by
  have hfun : (fun x : Space n => x i) = fun x => ∏ k : Fin n, (if k = i then x k else 1) := by
    ext x; simp [Finset.prod_ite_eq']
  rw [hfun, integral_fintype_prod_cubeProb n (fun k t => if k = i then t else 1)]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [integral_Icc_id]

private lemma integral_coord_sq_cubeProb (n : ℕ) (i : Fin n) :
    (∫ x, (x i) ^ 2 ∂(cubeProb n)) = 1 / 3 := by
  have hfun : (fun x : Space n => (x i) ^ 2) =
      fun x => ∏ k : Fin n, (if k = i then (x k) ^ 2 else 1) := by
    ext x; simp [Finset.prod_ite_eq']
  rw [hfun, integral_fintype_prod_cubeProb n (fun k t => if k = i then t ^ 2 else 1)]
  rw [Finset.prod_eq_single i]
  · simp [integral_Icc_sq]; norm_num
  · intro b _ hbi; simp [hbi]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma integral_coord_mul_cubeProb (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (∫ x, x i * x j ∂(cubeProb n)) = 0 := by
  have hfun : (fun x : Space n => x i * x j) =
      fun x => ∏ k : Fin n, (if k = i then x k else if k = j then x k else 1) := by
    ext x
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl]
    congr 1
    rw [Finset.prod_eq_single j]
    · simp [hij.symm]
    · intro b hb hbj
      have hbi : b ≠ i := (Finset.mem_erase.mp hb).1
      simp [hbi, hbj]
    · intro hj; exfalso; apply hj
      exact Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [hfun, integral_fintype_prod_cubeProb n (fun k t => if k = i then t else if k = j then t else 1)]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [integral_Icc_id]

private lemma integral_coordScore_cubeProb (n : ℕ) (i : Fin n) :
    (∫ x, coordScore i x ∂(cubeProb n)) = 0 := by
  have := cubeProb_isProbabilityMeasure n
  have hsq_int : Integrable (fun x : Space n => (x i) ^ 2) (cubeProb n) :=
    Integrable.of_bound (continuous_apply i |>.pow 2).aestronglyMeasurable 1 (by
      filter_upwards [ae_cubeProb_mem n] with x hx
      have hxi : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i))
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [abs_nonneg (x i)])
  simp only [coordScore]
  rw [integral_sub (hsq_int.const_mul 3) (integrable_const 1), integral_const_mul,
    integral_coord_sq_cubeProb n i]
  simp

private lemma integrable_coordScore_cubeProb (n : ℕ) (i : Fin n) :
    Integrable (coordScore i) (cubeProb n) := by
  have := cubeProb_isProbabilityMeasure n
  refine Integrable.of_bound (by unfold coordScore; fun_prop : Continuous (coordScore i)).aestronglyMeasurable 2 ?_
  filter_upwards [ae_cubeProb_mem n] with x hx
  have hxi : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i))
  have hsq : (x i) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x i)]
  rw [Real.norm_eq_abs, abs_le]; unfold coordScore
  constructor <;> nlinarith [sq_nonneg (x i)]

private lemma integrable_totalScore_cubeProb (n : ℕ) :
    Integrable (totalScore (n := n)) (cubeProb n) :=
  integrable_finset_sum_local Finset.univ (fun i => coordScore i)
    fun i _ => integrable_coordScore_cubeProb n i

private lemma integral_totalScore_cubeProb (n : ℕ) :
    (∫ x, totalScore x ∂(cubeProb n)) = 0 := by
  unfold totalScore
  rw [integral_finset_sum_local Finset.univ (fun i => coordScore i)
    fun i _ => integrable_coordScore_cubeProb n i]
  simp [integral_coordScore_cubeProb]

private lemma cubeProb_real_eq {n : ℕ} {S : Set (Space n)} (hS : S ⊆ cube n) :
    (cubeProb n).real S = volume.real S / (2 : ℝ) ^ n := by
  unfold Measure.real cubeProb
  rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
    inter_eq_left.mpr hS, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]

private lemma volFrac_eq_cubeProb {n : ℕ} {S : Set (Space n)} (hS : S ⊆ cube n) :
    volFrac S = (cubeProb n).real S := by
  rw [volFrac, vol, cubeProb_real_eq hS]

private lemma volFrac_bounds {n : ℕ} {S : Set (Space n)} (hS : S ⊆ cube n) :
    0 ≤ volFrac S ∧ volFrac S ≤ 1 ∧ 0 ≤ missingFrac S ∧ missingFrac S ≤ 1 := by
  have := cubeProb_isProbabilityMeasure n
  rw [volFrac_eq_cubeProb hS, missingFrac, volFrac_eq_cubeProb hS]
  have h0 : 0 ≤ (cubeProb n).real S := ENNReal.toReal_nonneg
  have h1 : (cubeProb n).real S ≤ 1 := by
    have hle : cubeProb n S ≤ 1 := prob_le_one
    exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle) ENNReal.one_ne_top).mpr hle
  exact ⟨h0, h1, by linarith, by linarith⟩

private lemma integral_indicator_one_eq_volFrac {n : ℕ} {S : Set (Space n)}
    (hSm : MeasurableSet S) (hS : S ⊆ cube n) :
    (∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb n)) = volFrac S := by
  rw [show (fun _ : Space n => (1 : ℝ)) = 1 from rfl, integral_indicator_one hSm,
    volFrac_eq_cubeProb hS]

private lemma integral_compl_indicator_one_eq_missingFrac {n : ℕ} {S : Set (Space n)}
    (hSm : MeasurableSet S) (hS : S ⊆ cube n) :
    (∫ x, Sᶜ.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb n)) = missingFrac S := by
  have := cubeProb_isProbabilityMeasure n
  rw [show (fun _ : Space n => (1 : ℝ)) = 1 from rfl, integral_indicator_one hSm.compl,
    missingFrac, volFrac_eq_cubeProb hS]
  unfold Measure.real
  rw [prob_compl_eq_one_sub hSm, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]

private lemma missingTrace_eq_integral_totalScore {n : ℕ} {S : Set (Space n)}
    (hSm : MeasurableSet S) :
    missingTrace S = ∫ x, totalScore x * Sᶜ.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb n) := by
  have hint_c : ∀ i : Fin n, Integrable (Sᶜ.indicator (coordScore i)) (cubeProb n) := fun i =>
    (integrable_coordScore_cubeProb n i).indicator hSm.compl
  have hpt : (fun x : Space n => totalScore x * Sᶜ.indicator (fun _ => (1 : ℝ)) x) =
      fun x => ∑ i : Fin n, Sᶜ.indicator (coordScore i) x := by
    ext x
    by_cases hx : x ∈ Sᶜ
    · simp [totalScore, indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  rw [hpt, integral_finset_sum_local Finset.univ (fun i => Sᶜ.indicator (coordScore i))
    fun i _ => hint_c i]
  rfl

private lemma missingTrace_eq_neg_integral_totalScore {n : ℕ} {S : Set (Space n)}
    (hSm : MeasurableSet S) :
    missingTrace S = -(∫ x, totalScore x * S.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb n)) := by
  have hint_tot := integrable_totalScore_cubeProb n
  have hint_S : Integrable (fun x => totalScore x * S.indicator (fun _ => (1 : ℝ)) x) (cubeProb n) := by
    have h : (fun x => totalScore x * S.indicator (fun _ => (1 : ℝ)) x) = S.indicator totalScore := by
      ext x; by_cases hx : x ∈ S <;> simp [hx]
    rw [h]; exact hint_tot.indicator hSm
  have hsplit : (fun x : Space n => totalScore x * Sᶜ.indicator (fun _ => (1 : ℝ)) x) =
      fun x => totalScore x - totalScore x * S.indicator (fun _ => (1 : ℝ)) x := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  rw [missingTrace_eq_integral_totalScore hSm, hsplit, integral_sub hint_tot hint_S,
    integral_totalScore_cubeProb n, zero_sub]

private lemma convex_ae_eq_closure {n : ℕ} {K : Set (Space n)} (hK : Convex ℝ K) :
    K =ᵐ[volume] closure K := by
  rw [ae_eq_set]
  constructor
  · have h0 : K \ closure K = ∅ := by
      ext x; simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false]
      exact fun ⟨hx, hnc⟩ => hnc (subset_closure hx)
    rw [h0, measure_empty]
  · refine measure_mono_null (fun x hx => ?_) (hK.addHaar_frontier volume)
    exact ⟨hx.1, fun hxint => hx.2 (interior_subset hxint)⟩

private lemma ae_eq_cubeProb_of_ae_eq_volume {n : ℕ} {s t : Set (Space n)}
    (h : s =ᵐ[volume] t) : s =ᵐ[cubeProb n] t := by
  rw [ae_eq_set] at h ⊢
  unfold cubeProb
  constructor
  · rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
      measure_mono_null inter_subset_left h.1, smul_zero]
  · rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
      measure_mono_null inter_subset_left h.2, smul_zero]

/-- Replacing convex `K ⊆ cube n` by `closure K` preserves all invariants, including
`condMissingProb K i` a.e. on `[-1, 1]`. -/
private lemma closure_invariants {n : ℕ} {K : Set (Space n)} (hK : Convex ℝ K) (hsub : K ⊆ cube n) :
    IsClosed (closure K) ∧ Convex ℝ (closure K) ∧ closure K ⊆ cube n ∧
    volFrac K = volFrac (closure K) ∧
    missingFrac K = missingFrac (closure K) ∧
    missingTrace K = missingTrace (closure K) ∧
    FaceStrips.retainedCentroid K = FaceStrips.retainedCentroid (closure K) ∧
    (∀ i : Fin n, ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      condMissingProb K i t = condMissingProb (closure K) i t) := by
  have haeV : K =ᵐ[volume] closure K := convex_ae_eq_closure hK
  have haeP : K =ᵐ[cubeProb n] closure K := ae_eq_cubeProb_of_ae_eq_volume haeV
  have hvol : volFrac K = volFrac (closure K) := by
    unfold volFrac vol Measure.real; rw [measure_congr haeV]
  have hmiss : missingFrac K = missingFrac (closure K) := by
    unfold missingFrac; rw [hvol]
  have htrace : missingTrace K = missingTrace (closure K) := by
    unfold missingTrace missingTraceCoord
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [haeP.compl] with x hx
    change (x ∈ Kᶜ ↔ x ∈ (closure K)ᶜ) at hx
    by_cases h1 : x ∈ Kᶜ
    · rw [indicator_of_mem h1, indicator_of_mem (hx.mp h1)]
    · rw [indicator_of_notMem h1, indicator_of_notMem (mt hx.mpr h1)]
  have hcent : FaceStrips.retainedCentroid K = FaceStrips.retainedCentroid (closure K) := by
    unfold FaceStrips.retainedCentroid
    rw [hvol]
    split_ifs with h0
    · rfl
    · ext i; congr 1
      refine integral_congr_ae ?_
      filter_upwards [haeP] with x hx
      change (x ∈ K ↔ x ∈ closure K) at hx
      by_cases h1 : x ∈ K
      · rw [indicator_of_mem h1, indicator_of_mem (hx.mp h1)]
      · rw [indicator_of_notMem h1, indicator_of_notMem (mt hx.mpr h1)]
  have hcond : ∀ i : Fin n, ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      condMissingProb K i t = condMissingProb (closure K) i t := by
    intro i
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      let e : Space (m + 1) ≃ᵐ ℝ × Space m := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
      have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
      have hdiff_null : volume (e.symm ⁻¹' (symmDiff K (closure K))) = 0 := by
        rw [hmp.symm.measure_preimage_emb e.symm.measurableEmbedding]
        exact measure_union_null (ae_eq_set.mp haeV).1 (ae_eq_set.mp haeV).2
      have hzero_prod : (volume.prod volume) (e.symm ⁻¹' (symmDiff K (closure K))) = 0 := by
        rwa [← Measure.volume_eq_prod]
      obtain ⟨N, hN_sub, hNm, hN_zero⟩ := exists_measurable_superset_of_null hzero_prod
      have hae_N : ∀ᵐ t ∂volume, volume (Prod.mk t ⁻¹' N) = 0 :=
        (lintegral_eq_zero_iff (measurable_measure_prodMk_left hNm)).mp
          (by rw [← Measure.prod_apply hNm, hN_zero])
      refine ae_restrict_of_ae (hae_N.mono fun t ht => ?_)
      have he_eq : ∀ y : Space m, e.symm (t, y) = i.insertNth t y := fun y => by ext k; simp [e]
      have hslice_ae : CentroidMove.sliceInCube K i t =ᵐ[volume]
          CentroidMove.sliceInCube (closure K) i t := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun y hy => hN_sub ?_) ht,
          measure_mono_null (fun y hy => hN_sub ?_) ht⟩
        · left; change e.symm (t, y) ∈ K ∧ e.symm (t, y) ∉ closure K
          rw [he_eq]; exact hy
        · right; change e.symm (t, y) ∈ closure K ∧ e.symm (t, y) ∉ K
          rw [he_eq]; exact hy
      -- Relate condMissingProb K i t to volume.real (sliceInCube K i t)
      let idx : Fin m ≃ {j : Fin (m + 1) // j ≠ i} :=
        { toFun := fun j => ⟨i.succAbove j, Fin.succAbove_ne i j⟩
          invFun := fun j => (Fin.exists_succAbove_eq j.2).choose
          left_inv := fun j => Fin.succAbove_right_injective
            (Fin.exists_succAbove_eq (Fin.succAbove_ne i j)).choose_spec
          right_inv := fun j => Subtype.ext (Fin.exists_succAbove_eq j.2).choose_spec }
      let e2 : Space m ≃ᵐ ({j : Fin (m + 1) // j ≠ i} → ℝ) :=
        MeasurableEquiv.piCongrLeft (fun _ => ℝ) idx
      have hmp2 : MeasurePreserving e2 volume volume :=
        volume_measurePreserving_piCongrLeft (fun _ => ℝ) idx
      have hvol_slice : ∀ S : Set (Space (m + 1)),
          volume.real (coordSlice S i t) = volume.real (CentroidMove.sliceInCube S i t) := by
        intro S
        have hpre : CentroidMove.sliceInCube S i t = e2 ⁻¹' coordSlice S i t := by
          ext y
          simp only [CentroidMove.sliceInCube, coordSlice, mem_ofPred_eq, mem_preimage]
          have hvec : insertCoord i t (e2 y) = i.insertNth t y := by
            ext k
            by_cases hki : k = i
            · subst hki; simp [insertCoord, Fin.insertNth_apply_same]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
              have hinv : idx.symm ⟨i.succAbove j, hki⟩ = j := idx.symm_apply_apply j
              simp only [insertCoord, dite_eq_right hki, Fin.insertNth_apply_succAbove, e2,
                MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk, Equiv.piCongrLeft_apply_eq_cast,
                cast_eq, hinv]
          rw [hvec]
        rw [Measure.real, Measure.real, hpre, hmp2.measure_preimage_emb e2.measurableEmbedding]
      unfold condMissingProb
      rw [hvol_slice K, hvol_slice (closure K), Measure.real, Measure.real, measure_congr hslice_ae]
  exact ⟨isClosed_closure, hK.closure,
    closure_minimal hsub (Witnesses.cube_symmBody n).compact.isClosed,
    hvol, hmiss, htrace, hcent, hcond⟩

/-! ### Section 2: Centroid bounds, global trace lower bound, and elementary log estimates -/

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
  have h3 : Real.exp (1 / 2) ≤ 2 := by
    rw [h2] at h1
    have hp : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have hm := mul_le_mul_of_nonneg_right h1 hp.le
    rw [inv_mul_cancel₀ hp.ne'] at hm
    linarith
  have h4 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- Elementary bound `u * log (e / u) ≤ 4 * √u` for `0 < u`. -/
private lemma mul_log_div_le_sqrt {u : ℝ} (hu0 : 0 < u) :
    u * Real.log (Real.exp 1 / u) ≤ 4 * Real.sqrt u := by
  have h1 : Real.log (Real.exp 1 / u) = 2 * Real.log (Real.sqrt (Real.exp 1 / u)) := by
    rw [Real.log_sqrt (by positivity)]; ring
  have h2 : Real.log (Real.sqrt (Real.exp 1 / u)) ≤ Real.sqrt (Real.exp 1 / u) := by
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < Real.exp 1 / u))]
  have he : Real.sqrt (Real.exp 1) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [exp_one_le_four]
  have hsq : Real.sqrt (Real.exp 1 / u) = Real.sqrt (Real.exp 1) / Real.sqrt u :=
    Real.sqrt_div (by positivity) u
  have hmul : u * (Real.sqrt (Real.exp 1) / Real.sqrt u) = Real.sqrt (Real.exp 1) * Real.sqrt u := by
    have hsq2 : u = Real.sqrt u * Real.sqrt u := (Real.mul_self_sqrt hu0.le).symm
    have hsp : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
    calc u * (Real.sqrt (Real.exp 1) / Real.sqrt u)
        = (Real.sqrt u * Real.sqrt u) * (Real.sqrt (Real.exp 1) / Real.sqrt u) := by rw [← hsq2]
      _ = Real.sqrt (Real.exp 1) * Real.sqrt u := by field_simp [hsp]
  calc u * Real.log (Real.exp 1 / u)
      ≤ u * (2 * Real.sqrt (Real.exp 1 / u)) := by nlinarith [h1, h2]
    _ = 2 * (u * (Real.sqrt (Real.exp 1) / Real.sqrt u)) := by rw [hsq]; ring
    _ = 2 * Real.sqrt (Real.exp 1) * Real.sqrt u := by rw [hmul]; ring
    _ ≤ 4 * Real.sqrt u := by nlinarith [Real.sqrt_nonneg u]

/-- Elementary bound `√u * log (e / u) ≤ 8 * u^(1/4)` for `0 < u`. -/
private lemma sqrt_mul_log_div_le_rpow {u : ℝ} (hu0 : 0 < u) :
    Real.sqrt u * Real.log (Real.exp 1 / u) ≤ 8 * u ^ ((1 : ℝ) / 4) := by
  have h1 : Real.log (Real.exp 1 / u) = 4 * Real.log ((Real.exp 1 / u) ^ ((1 : ℝ) / 4)) := by
    rw [Real.log_rpow (by positivity)]; ring
  have h2 : Real.log ((Real.exp 1 / u) ^ ((1 : ℝ) / 4)) ≤ (Real.exp 1 / u) ^ ((1 : ℝ) / 4) := by
    linarith [Real.log_le_sub_one_of_pos
      (Real.rpow_pos_of_pos (by positivity : 0 < Real.exp 1 / u) ((1 : ℝ) / 4))]
  have he4 : (Real.exp 1) ^ ((1 : ℝ) / 4) ≤ 2 := by
    have h4 : ((Real.exp 1) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      linarith [exp_one_le_four]
    by_contra hlt; push Not at hlt
    have hpow : (2 : ℝ) ^ (4 : ℕ) < ((Real.exp 1) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hlt (by norm_num) (by omega)
    linarith
  have hdiv : (Real.exp 1 / u) ^ ((1 : ℝ) / 4) =
      (Real.exp 1) ^ ((1 : ℝ) / 4) / u ^ ((1 : ℝ) / 4) :=
    Real.div_rpow (by positivity) hu0.le _
  have hmul : Real.sqrt u * ((Real.exp 1) ^ ((1 : ℝ) / 4) / u ^ ((1 : ℝ) / 4)) =
      (Real.exp 1) ^ ((1 : ℝ) / 4) * u ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    have hne : u ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hu0 _).ne'
    have hadd : u ^ ((1 : ℝ) / 2) = u ^ ((1 : ℝ) / 4) * u ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hu0]; congr 1; norm_num
    rw [hadd]; field_simp [hne]
  calc Real.sqrt u * Real.log (Real.exp 1 / u)
      ≤ Real.sqrt u * (4 * (Real.exp 1 / u) ^ ((1 : ℝ) / 4)) := by
        nlinarith [Real.sqrt_nonneg u, h1, h2]
    _ = 4 * (Real.sqrt u * ((Real.exp 1) ^ ((1 : ℝ) / 4) / u ^ ((1 : ℝ) / 4))) := by
        rw [hdiv]; ring
    _ = 4 * (Real.exp 1) ^ ((1 : ℝ) / 4) * u ^ ((1 : ℝ) / 4) := by rw [hmul]; ring
    _ ≤ 8 * u ^ ((1 : ℝ) / 4) := by
        nlinarith [Real.rpow_nonneg hu0.le ((1 : ℝ) / 4)]

/-- Monotonicity of `u ↦ u^2 * log (e / u)` on `(0, 1]`. -/
private lemma sq_mul_log_div_mono {b a : ℝ} (hb0 : 0 < b) (hba : b ≤ a) (ha1 : a ≤ 1) :
    b ^ 2 * Real.log (Real.exp 1 / b) ≤ a ^ 2 * Real.log (Real.exp 1 / a) := by
  let g : ℝ → ℝ := fun u => u ^ 2 * (1 - Real.log u)
  have hrew : ∀ u : ℝ, 0 < u → u ^ 2 * Real.log (Real.exp 1 / u) = g u := by
    intro u hu
    simp only [g, Real.log_div (Real.exp_ne_zero 1) hu.ne', Real.log_exp]
  rw [hrew b hb0, hrew a (lt_of_lt_of_le hb0 hba)]
  have hmono : MonotoneOn g (Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
    · refine ContinuousOn.mul (continuousOn_pow 2) (continuousOn_const.sub ?_)
      exact Real.continuousOn_log.mono fun u hu => ne_of_gt hu.1
    · intro u hu
      have hu0 : 0 < u := (interior_subset hu).1
      exact ((differentiableAt_pow 2).mul
        ((differentiableAt_const 1).sub (Real.differentiableAt_log hu0.ne'))).differentiableWithinAt
    · intro u hu
      have hu0 : 0 < u := (interior_subset hu).1
      have hu1 : u ≤ 1 := (interior_subset hu).2
      have hderiv : HasDerivAt g (u * (1 - 2 * Real.log u)) u := by
        have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
          simpa using hasDerivAt_pow 2 u
        have h2 : HasDerivAt (fun t : ℝ => 1 - Real.log t) (0 - u⁻¹) u :=
          (hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_log hu0.ne')
        convert h1.mul h2 using 1
        field_simp [hu0.ne']; ring
      rw [hderiv.deriv]
      have hlog : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
      nlinarith
  exact hmono ⟨hb0, hba.trans ha1⟩ ⟨lt_of_lt_of_le hb0 hba, ha1⟩ hba

/-- Global centroid bound `volFrac K * |m|^2 ≤ 1 / 3` for any closed `K ⊆ cube n`. -/
private lemma volFrac_mul_sqNorm_retainedCentroid_le {n : ℕ} {K : Set (Space n)}
    (hKm : MeasurableSet K) (hsub : K ⊆ cube n) :
    volFrac K * sqNorm (FaceStrips.retainedCentroid K) ≤ 1 / 3 := by
  have := cubeProb_isProbabilityMeasure n
  by_cases hp0 : volFrac K = 0
  · simp [hp0]
  have hp_pos : 0 < volFrac K :=
    lt_of_le_of_ne (volFrac_bounds hsub).1 (Ne.symm hp0)
  set m := FaceStrips.retainedCentroid K
  have hsq_nn : 0 ≤ sqNorm m := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hsq0 : sqNorm m = 0
  · rw [hsq0, mul_zero]; norm_num
  have hsq_pos : 0 < sqNorm m := lt_of_le_of_ne hsq_nn (Ne.symm hsq0)
  -- Consider linear form L(x) = ∑ i, m i * x i
  let L : Space n → ℝ := fun x => ∑ i : Fin n, m i * x i
  have hL_cont : Continuous L := by unfold L; fun_prop
  have hL_int : Integrable (fun x => L x ^ 2) (cubeProb n) :=
    Integrable.of_bound (hL_cont.pow 2).aestronglyMeasurable
      ((∑ i : Fin n, |m i|) ^ 2) (by
        filter_upwards [ae_cubeProb_mem n] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have habs : |L x| ≤ ∑ i : Fin n, |m i| := by
          calc |∑ i : Fin n, m i * x i| ≤ ∑ i : Fin n, |m i * x i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin n, |m i| := Finset.sum_le_sum fun i _ => by
                rw [abs_mul]
                have hxi : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i))
                nlinarith [abs_nonneg (m i)]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2)
  have hL2_eq : (∫ x, L x ^ 2 ∂(cubeProb n)) = sqNorm m / 3 := by
    have hexp : ∀ x : Space n, L x ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (m i * m j) * (x i * x j) := by
      intro x
      simp only [L, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hint_ij : ∀ i j : Fin n,
        Integrable (fun x : Space n => (m i * m j) * (x i * x j)) (cubeProb n) := fun i j =>
      Integrable.of_bound (by fun_prop : Continuous fun x : Space n => (m i * m j) * (x i * x j)).aestronglyMeasurable
        |m i * m j| (by
          filter_upwards [ae_cubeProb_mem n] with x hx
          rw [Real.norm_eq_abs, abs_mul]
          have hi : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i))
          have hj : |x j| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) j (mem_univ j))
          have hxy : |x i * x j| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg (x i), abs_nonneg (x j)]
          nlinarith [abs_nonneg (m i * m j)])
    simp_rw [hexp]
    rw [integral_finset_sum_local Finset.univ _ fun i _ =>
      integrable_finset_sum_local Finset.univ _ fun j _ => hint_ij i j]
    trans ∑ i : Fin n, (m i) ^ 2 / 3
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finset_sum_local Finset.univ _ fun j _ => hint_ij i j]
      rw [Finset.sum_eq_single i]
      · rw [integral_const_mul]
        have hsq' : (fun x : Space n => x i * x i) = fun x => (x i) ^ 2 := by ext x; ring
        rw [hsq', integral_coord_sq_cubeProb n i]; ring
      · intro j _ hji
        rw [integral_const_mul, integral_coord_mul_cubeProb n hji.symm, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · rw [← Finset.sum_div]; rfl
  -- Compute ∫ L * 1_K = volFrac K * sqNorm m
  have hLK_eq : (∫ x, L x * K.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb n)) =
      volFrac K * sqNorm m := by
    have hpt : ∀ x : Space n, L x * K.indicator (fun _ => (1 : ℝ)) x =
        ∑ i : Fin n, m i * K.indicator (fun y => y i) x := by
      intro x
      by_cases hx : x ∈ K
      · simp [L, indicator_of_mem hx]
      · simp [indicator_of_notMem hx]
    have hint_i : ∀ i : Fin n,
        Integrable (fun x : Space n => m i * K.indicator (fun y => y i) x) (cubeProb n) := fun i =>
      (Integrable.of_bound (continuous_apply i).aestronglyMeasurable 1 (by
        filter_upwards [ae_cubeProb_mem n] with x hx
        rw [Real.norm_eq_abs]; exact abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i)))
        |>.indicator hKm).const_mul (m i)
    simp_rw [hpt]
    rw [integral_finset_sum_local Finset.univ _ fun i _ => hint_i i]
    have hterm : ∀ i : Fin n,
        (∫ x, m i * K.indicator (fun y => y i) x ∂(cubeProb n)) = volFrac K * (m i) ^ 2 := by
      intro i
      rw [integral_const_mul]
      have hm_eq : m i = (∫ x, K.indicator (fun y => y i) x ∂(cubeProb n)) / volFrac K := by
        simp [m, FaceStrips.retainedCentroid, hp0]
      have hint_eq : (∫ x, K.indicator (fun y => y i) x ∂(cubeProb n)) = m i * volFrac K := by
        rw [hm_eq, div_mul_cancel₀ _ hp0]
      rw [hint_eq]; ring
    simp_rw [hterm, ← Finset.mul_sum]; rfl
  -- Cauchy-Schwarz via nonnegativity of ∫ (L - t * 1_K)^2 ≥ 0 at t = (∫ L * 1_K) / volFrac K = sqNorm m!
  have hcs : (∫ x, L x * K.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb n)) ^ 2 ≤
      (∫ x, L x ^ 2 ∂(cubeProb n)) * volFrac K := by
    let t : ℝ := sqNorm m
    have hint_K : Integrable (K.indicator (fun _ : Space n => (1 : ℝ))) (cubeProb n) :=
      (integrable_const 1).indicator hKm
    have hint_LK : Integrable (fun x => L x * K.indicator (fun _ => (1 : ℝ)) x) (cubeProb n) := by
      have h : (fun x => L x * K.indicator (fun _ => (1 : ℝ)) x) = K.indicator L := by
        ext x; by_cases hx : x ∈ K <;> simp [hx]
      rw [h]
      exact (Integrable.of_bound hL_cont.aestronglyMeasurable (∑ i : Fin n, |m i|) (by
        filter_upwards [ae_cubeProb_mem n] with x hx
        rw [Real.norm_eq_abs]
        calc |∑ i : Fin n, m i * x i| ≤ ∑ i : Fin n, |m i * x i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, |m i| := Finset.sum_le_sum fun i _ => by
              rw [abs_mul]
              have hxi : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i))
              nlinarith [abs_nonneg (m i)])).indicator hKm
    have hnn : 0 ≤ ∫ x, (L x - t * K.indicator (fun _ => (1 : ℝ)) x) ^ 2 ∂(cubeProb n) :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp2 : (fun x : Space n => (L x - t * K.indicator (fun _ => (1 : ℝ)) x) ^ 2) =
        fun x => L x ^ 2 - (2 * t) * (L x * K.indicator (fun _ => (1 : ℝ)) x) +
          t ^ 2 * K.indicator (fun _ => (1 : ℝ)) x := by
      ext x; by_cases hx : x ∈ K
      · simp [hx]; ring
      · simp [hx]
    have hint_sub : Integrable (fun x : Space n => L x ^ 2 - (2 * t) * (L x * K.indicator (fun _ => (1 : ℝ)) x)) (cubeProb n) :=
      hL_int.sub (hint_LK.const_mul (2 * t))
    have hsplit_int :
        (∫ x, (L x ^ 2 - (2 * t) * (L x * K.indicator (fun _ => (1 : ℝ)) x) +
            t ^ 2 * K.indicator (fun _ => (1 : ℝ)) x) ∂(cubeProb n)) =
          (∫ x, L x ^ 2 ∂(cubeProb n)) - (2 * t) * (∫ x, L x * K.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb n)) +
            t ^ 2 * (∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb n)) := by
      rw [integral_add hint_sub (hint_K.const_mul (t ^ 2)),
        integral_sub hL_int (hint_LK.const_mul (2 * t)), integral_const_mul, integral_const_mul]
    rw [hexp2, hsplit_int, integral_indicator_one_eq_volFrac hKm hsub, hLK_eq] at hnn
    dsimp only [t] at hnn
    rw [hLK_eq]
    nlinarith
  rw [hLK_eq, hL2_eq] at hcs
  have hden : 0 < volFrac K * sqNorm m := mul_pos hp_pos hsq_pos
  nlinarith

/-- Global lower bound on `missingTrace K` for EVERY `n ≥ 1` and EVERY convex `K ⊆ cube n`. -/
private lemma global_missingTrace_lower :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
        -C₀ ≤ missingTrace K := by
  obtain ⟨C₁, hC₁, hLC⟩ := ScalarMarginals.cube_logConcave_trace_lower
  refine ⟨C₁ / 3, by positivity, fun n hn K hK hsub => ?_⟩
  obtain ⟨hKcl, hKcc, hKcsub, hvol_eq, _, htr_eq, _⟩ := closure_invariants hK hsub
  set Kc := closure K
  rw [htr_eq]
  have := cubeProb_isProbabilityMeasure n
  by_cases hp0 : volFrac Kc = 0
  · have hvol0 : cubeProb n Kc = 0 := by
      have h1 : (cubeProb n).real Kc = 0 := by rwa [← volFrac_eq_cubeProb hKcsub]
      unfold Measure.real at h1
      exact (ENNReal.toReal_eq_zero_iff _).mp h1 |>.resolve_right (measure_ne_top _ _)
    have hae_zero : Kc.indicator (fun _ => (1 : ℝ)) =ᵐ[cubeProb n] (fun _ => (0 : ℝ)) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx => ?_) hvol0
      by_contra hnot
      exact hx (by simp [indicator_of_notMem hnot])
    have htr0 : missingTrace Kc = 0 := by
      rw [missingTrace_eq_neg_integral_totalScore hKcl.measurableSet]
      have h0 : (fun x => totalScore x * Kc.indicator (fun _ => (1 : ℝ)) x) =ᵐ[cubeProb n] (fun _ => (0 : ℝ)) := by
        filter_upwards [hae_zero] with x hx; simp [hx]
      rw [integral_congr_ae h0, integral_zero, neg_zero]
    rw [htr0]; linarith
  have hp_pos : 0 < volFrac Kc := lt_of_le_of_ne (volFrac_bounds hKcsub).1 (Ne.symm hp0)
  let f : Space n → ℝ := Kc.indicator (fun _ => (1 : ℝ))
  have hf_nn : ∀ x ∈ cube n, 0 ≤ f x := fun x _ => by
    by_cases hx : x ∈ Kc <;> simp [f, hx]
  have hf_m : Measurable f := measurable_const.indicator hKcl.measurableSet
  have hf_lc : ∀ x ∈ cube n, ∀ y ∈ cube n, ∀ t : ℝ, 0 < t → t < 1 →
      f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y) := by
    intro x _ y _ t ht0 ht1
    by_cases hx : x ∈ Kc
    · by_cases hy : y ∈ Kc
      · have hxy : (1 - t) • x + t • y ∈ Kc := hKcc hx hy (by linarith) ht0.le (by ring)
        simp [f, hx, hy, hxy]
      · simp only [f, indicator_of_notMem hy, Real.zero_rpow ht0.ne', mul_zero]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
    · simp only [f, indicator_of_notMem hx, Real.zero_rpow (by linarith : 1 - t ≠ 0), zero_mul]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hf_int : Integrable f (cubeProb n) := (integrable_const 1).indicator hKcl.measurableSet
  have hf_I : (∫ x, f x ∂(cubeProb n)) = volFrac Kc :=
    integral_indicator_one_eq_volFrac hKcl.measurableSet hKcsub
  have h1 := hLC n hn f hf_nn hf_m hf_lc hf_int (by rwa [hf_I])
  rw [hf_I, ← missingTrace_eq_neg_integral_totalScore hKcl.measurableSet] at h1
  have hsum_eq : (∑ i : Fin n, (∫ x, x i * f x ∂(cubeProb n)) ^ 2) / volFrac Kc =
      volFrac Kc * sqNorm (FaceStrips.retainedCentroid Kc) := by
    have hcoord : ∀ i : Fin n,
        (∫ x, x i * f x ∂(cubeProb n)) = volFrac Kc * FaceStrips.retainedCentroid Kc i := by
      intro i
      have hpt : (fun x : Space n => x i * f x) = Kc.indicator (fun x => x i) := by
        ext x; by_cases hx : x ∈ Kc <;> simp [f, hx]
      rw [hpt]
      simp only [FaceStrips.retainedCentroid, hp0, ↓reduceIte]
      rw [mul_div_cancel₀ _ hp0]
    simp_rw [hcoord, mul_pow, ← Finset.mul_sum]
    change (volFrac Kc ^ 2 * sqNorm (FaceStrips.retainedCentroid Kc)) / volFrac Kc = _
    field_simp [hp0]
  have hbound : volFrac Kc * sqNorm (FaceStrips.retainedCentroid Kc) ≤ 1 / 3 :=
    volFrac_mul_sqNorm_retainedCentroid_le hKcl.measurableSet hKcsub
  have hlhs : -C₁ * (∑ i : Fin n, (∫ x, x i * f x ∂(cubeProb n)) ^ 2) / volFrac Kc =
      -C₁ * (volFrac Kc * sqNorm (FaceStrips.retainedCentroid Kc)) := by
    rw [mul_div_assoc, hsum_eq]
  rw [hlhs] at h1
  nlinarith

/-- Small-missing-fraction centroid bound via `ScalarMarginals.cube_bounded_first_moment`. -/
private lemma sqNorm_retainedCentroid_le_log :
    ∃ C_m : ℝ, 0 < C_m ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
        0 < missingFrac K → missingFrac K ≤ 1 / 2 →
        volFrac K * sqNorm (FaceStrips.retainedCentroid K) ≤
          C_m * (missingFrac K) ^ 2 * Real.log (Real.exp 1 / missingFrac K) ∧
        sqNorm (FaceStrips.retainedCentroid K) ≤
          2 * C_m * (missingFrac K) ^ 2 * Real.log (Real.exp 1 / missingFrac K) := by
  obtain ⟨C₂, hC₂, hBM⟩ := ScalarMarginals.cube_bounded_first_moment
  refine ⟨2 * C₂ ^ 2, by positivity, fun n hn K hK hsub ha0 ha_half => ?_⟩
  obtain ⟨hKcl, _, hKcsub, hvol_eq, hmiss_eq, _, hcent_eq, _⟩ := closure_invariants hK hsub
  set Kc := closure K
  rw [hvol_eq, hmiss_eq, hcent_eq]
  rw [hmiss_eq] at ha0 ha_half
  have hp_half : (1 / 2 : ℝ) ≤ volFrac Kc := by
    unfold missingFrac at ha_half; linarith
  have hp0 : volFrac Kc ≠ 0 := by linarith
  have ha1 : missingFrac Kc ≤ 1 := by linarith
  let h : Space n → ℝ := Kcᶜ.indicator (fun _ => (1 : ℝ))
  have hm : Measurable h := measurable_const.indicator hKcl.measurableSet.compl
  have hbd : ∀ x ∈ cube n, 0 ≤ h x ∧ h x ≤ 1 := fun x _ => by
    by_cases hx : x ∈ Kcᶜ <;> simp [h, hx]
  have hb_eq : (∫ x, h x ∂(cubeProb n)) = missingFrac Kc :=
    integral_compl_indicator_one_eq_missingFrac hKcl.measurableSet hKcsub
  have hbm := hBM n hn h hm hbd (by rwa [hb_eq])
  rw [hb_eq] at hbm
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 / missingFrac Kc) := by
    apply Real.log_nonneg
    rw [one_le_div ha0]
    exact le_trans ha1 (Real.one_le_exp zero_le_one)
  have hrhs_eq : (C₂ * missingFrac Kc * Real.sqrt (Real.log (Real.exp 1 / missingFrac Kc))) ^ 2 =
      C₂ ^ 2 * (missingFrac Kc) ^ 2 * Real.log (Real.exp 1 / missingFrac Kc) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hlog_nn]
  rw [hrhs_eq] at hbm
  -- Show ∑ i, (∫ x_i * 1_{Kc})^2 = ∑ i, (∫ x_i * h)^2
  have hcoord_eq : ∀ i : Fin n,
      (∫ x, Kc.indicator (fun y => y i) x ∂(cubeProb n)) = -(∫ x, x i * h x ∂(cubeProb n)) := by
    intro i
    have := cubeProb_isProbabilityMeasure n
    have hint_xi : Integrable (fun x : Space n => x i) (cubeProb n) :=
      Integrable.of_bound (continuous_apply i).aestronglyMeasurable 1 (by
        filter_upwards [ae_cubeProb_mem n] with x hx
        rw [Real.norm_eq_abs]; exact abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i)))
    have hpt : (fun x : Space n => x i * h x) = fun x => x i - Kc.indicator (fun y => y i) x := by
      ext x; by_cases hx : x ∈ Kc <;> simp [h, hx]
    rw [hpt, integral_sub hint_xi (hint_xi.indicator hKcl.measurableSet),
      integral_coord_cubeProb n i, zero_sub, neg_neg]
  have hsq_eq : volFrac Kc ^ 2 * sqNorm (FaceStrips.retainedCentroid Kc) =
      ∑ i : Fin n, (∫ x, x i * h x ∂(cubeProb n)) ^ 2 := by
    simp only [sqNorm, FaceStrips.retainedCentroid, hp0, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoord_eq i, div_pow, neg_sq]
    field_simp [hp0]
  have hsum_le : volFrac Kc ^ 2 * sqNorm (FaceStrips.retainedCentroid Kc) ≤
      C₂ ^ 2 * (missingFrac Kc) ^ 2 * Real.log (Real.exp 1 / missingFrac Kc) := by
    rwa [hsq_eq]
  have hsq_nn : 0 ≤ sqNorm (FaceStrips.retainedCentroid Kc) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · have h1 : (1 / 2 : ℝ) * (volFrac Kc * sqNorm (FaceStrips.retainedCentroid Kc)) ≤
        volFrac Kc ^ 2 * sqNorm (FaceStrips.retainedCentroid Kc) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ volFrac Kc) hsq_nn]
    nlinarith
  · have hp2 : (1 / 4 : ℝ) ≤ volFrac Kc ^ 2 := by nlinarith
    have h2 : (1 / 4 : ℝ) * sqNorm (FaceStrips.retainedCentroid Kc) ≤
        volFrac Kc ^ 2 * sqNorm (FaceStrips.retainedCentroid Kc) :=
      mul_le_mul_of_nonneg_right hp2 hsq_nn
    nlinarith

/-! ### Section 3: Asymptotic optimal ratio `λ` and nondecreasing modulus `ω` -/

/-- Set of ratios `missingTrace K / missingFrac K` over all dimensions `n ≥ 1` and convex
`K ⊆ Q_n` with `0 < missingFrac K ≤ ρ`. -/
private def ratioSet (ρ : ℝ) : Set ℝ :=
  { r : ℝ | ∃ (n : ℕ) (K : Set (Space n)),
    1 ≤ n ∧ Convex ℝ K ∧ K ⊆ cube n ∧
    0 < missingFrac K ∧ missingFrac K ≤ ρ ∧
    r = missingTrace K / missingFrac K }

/-- 1D interval witness `[-p, p] ⊆ Q_1`: `missingFrac = 1 - p` and `missingTrace = p (1 - p^2)`. -/
private lemma interval_witness_1d {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ K : Set (Space 1), Convex ℝ K ∧ K ⊆ cube 1 ∧
      missingFrac K = 1 - p ∧ missingTrace K = p * (1 - p ^ 2) := by
  let K : Set (Space 1) := { x : Space 1 | x 0 ∈ Icc (-p) p }
  have hK_conv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    exact convex_Icc (-p) p hx hy ha hb hab
  have hK_sub : K ⊆ cube 1 := by
    intro x hx
    rw [Witnesses.cube_eq_pi]; intro i _
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hK_meas : MeasurableSet K := measurableSet_Icc.preimage (measurable_pi_apply 0)
  let e : Space 1 ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hpre : K = e ⁻¹' Icc (-p) p := by ext x; rfl
  have hvol : volFrac K = p := by
    rw [volFrac, vol, Measure.real, hpre, hmp.measure_preimage_emb e.measurableEmbedding,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hmiss : missingFrac K = 1 - p := by rw [missingFrac, hvol]
  have htr : missingTrace K = p * (1 - p ^ 2) := by
    rw [missingTrace_eq_neg_integral_totalScore hK_meas]
    have hcube1 : (∫ x, totalScore x * K.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb 1)) =
        (∫ t in Icc (-p) p, (3 * t ^ 2 - 1 : ℝ)) / 2 := by
      unfold cubeProb
      rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        pow_one, smul_eq_mul, div_eq_inv_mul]
      congr 1
      rw [← integral_indicator (Witnesses.cube_symmBody 1).compact.isClosed.measurableSet]
      have hfun : (cube 1).indicator (fun x : Space 1 =>
          totalScore x * K.indicator (fun _ => (1 : ℝ)) x) =
          fun x => ((Icc (-p) p).indicator (fun t : ℝ => 3 * t ^ 2 - 1)) (e x) := by
        ext x
        have htot : totalScore x = 3 * (e x) ^ 2 - 1 := by
          simp [totalScore, coordScore, e]
        by_cases hxK : x ∈ K
        · have hxQ : x ∈ cube 1 := hK_sub hxK
          rw [indicator_of_mem hxQ, indicator_of_mem hxK, mul_one, htot,
            indicator_of_mem (show e x ∈ Icc (-p) p from hxK)]
        · have hne : e x ∉ Icc (-p) p := hxK
          by_cases hxQ : x ∈ cube 1
          · rw [indicator_of_mem hxQ, indicator_of_notMem hxK, mul_zero, indicator_of_notMem hne]
          · rw [indicator_of_notMem hxQ, indicator_of_notMem hne]
      rw [hfun, hmp.integral_comp' (g := (Icc (-p) p).indicator (fun t : ℝ => 3 * t ^ 2 - 1)),
        integral_indicator measurableSet_Icc]
    rw [hcube1, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -p ≤ p)]
    have hint1 : IntervalIntegrable (fun t : ℝ => 3 * t ^ 2) volume (-p) p :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (-p) p :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
      integral_pow, intervalIntegral.integral_const]
    norm_num
    ring
  exact ⟨K, hK_conv, hK_sub, hmiss, htr⟩

private lemma ratioSet_nonempty_and_le_two {ρ : ℝ} (hρ : 0 < ρ) :
    (ratioSet ρ).Nonempty ∧ ∃ r ∈ ratioSet ρ, r ≤ 2 := by
  let a : ℝ := min (ρ / 2) (1 / 2)
  have ha0 : 0 < a := lt_min (by linarith) (by norm_num)
  have ha_le_ρ : a ≤ ρ := le_trans (min_le_left _ _) (by linarith)
  have ha_lt1 : a < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨K, hKc, hKsub, hmiss, htr⟩ := interval_witness_1d (p := 1 - a) (by linarith) (by linarith)
  have hmiss' : missingFrac K = a := by linarith
  have hr_mem : missingTrace K / missingFrac K ∈ ratioSet ρ :=
    ⟨1, K, le_rfl, hKc, hKsub, by rwa [hmiss'], by rwa [hmiss'], rfl⟩
  have hr_le : missingTrace K / missingFrac K ≤ 2 := by
    rw [htr, hmiss', div_le_iff₀ ha0]
    have hsq : 0 ≤ a ^ 2 := sq_nonneg a
    nlinarith
  exact ⟨⟨_, hr_mem⟩, _, hr_mem, hr_le⟩

/-- Existence of the asymptotic ratio `λ ∈ (0, 2]` and its nondecreasing modulus `ω : ℝ → ℝ`. -/
private lemma exists_opt_ratio_and_modulus (hG : Inputs.Goel278G) :
    ∃ (lam M_ω : ℝ) (ω : ℝ → ℝ),
      0 < lam ∧ lam ≤ 2 ∧ lam ≤ M_ω ∧
      (∀ s : ℝ, 0 ≤ ω s ∧ ω s ≤ M_ω) ∧
      Monotone ω ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, s ≤ δ → ω s ≤ ε) ∧
      (∀ (n : ℕ) (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
        lam * missingFrac K - missingFrac K * ω (missingFrac K) ≤ missingTrace K) ∧
      (∀ (c : ℝ) (ρ : ℝ), 0 < ρ →
        (∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
          0 < missingFrac K → missingFrac K ≤ ρ → c * missingFrac K ≤ missingTrace K) →
        c ≤ lam) := by
  obtain ⟨B_w, c_w, δ_w, hBw, hcw, hδw, hweak⟩ := WeakLower.lem_weak hG
  obtain ⟨C₀, hC₀, hglob⟩ := global_missingTrace_lower
  obtain ⟨C_m, hCm, hcent_log⟩ := sqNorm_retainedCentroid_le_log
  -- Choose ρ₀ > 0 small enough that for 0 < a ≤ ρ₀, missingTrace K ≥ (c_w / 2) * a
  let ρ₀ : ℝ := min (1 / 2) (min δ_w ((c_w / (8 * B_w * C_m + 1)) ^ 2))
  have hρ₀ : 0 < ρ₀ := lt_min (by norm_num) (lt_min hδw (by positivity))
  have hsmall_lower : ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
      0 < missingFrac K → missingFrac K ≤ ρ₀ → (c_w / 2) * missingFrac K ≤ missingTrace K := by
    intro n hn K hK hsub ha0 ha_le
    have ha_half : missingFrac K ≤ 1 / 2 := ha_le.trans (min_le_left _ _)
    have ha_δ : missingFrac K ≤ δ_w := ha_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have ha_sq : missingFrac K ≤ (c_w / (8 * B_w * C_m + 1)) ^ 2 :=
      ha_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsqrt_le : Real.sqrt (missingFrac K) ≤ c_w / (8 * B_w * C_m + 1) := by
      rw [Real.sqrt_le_left (by positivity)]; exact ha_sq
    have h1 : c_w * missingFrac K ≤ missingTrace K + B_w * volFrac K * sqNorm (FaceStrips.retainedCentroid K) :=
      hweak n hn K hK hsub ha_δ
    have h2 : volFrac K * sqNorm (FaceStrips.retainedCentroid K) ≤
        C_m * (missingFrac K) ^ 2 * Real.log (Real.exp 1 / missingFrac K) :=
      (hcent_log n hn K hK hsub ha0 ha_half).1
    have h3 : missingFrac K * Real.log (Real.exp 1 / missingFrac K) ≤ 4 * Real.sqrt (missingFrac K) :=
      mul_log_div_le_sqrt ha0
    have h4 : B_w * volFrac K * sqNorm (FaceStrips.retainedCentroid K) ≤
        (4 * B_w * C_m * Real.sqrt (missingFrac K)) * missingFrac K := by
      have h4a : B_w * (volFrac K * sqNorm (FaceStrips.retainedCentroid K)) ≤
          B_w * (C_m * (missingFrac K * (missingFrac K * Real.log (Real.exp 1 / missingFrac K)))) := by
        have : C_m * (missingFrac K) ^ 2 * Real.log (Real.exp 1 / missingFrac K) =
            C_m * (missingFrac K * (missingFrac K * Real.log (Real.exp 1 / missingFrac K))) := by ring
        rw [← this]
        exact mul_le_mul_of_nonneg_left h2 hBw.le
      have h4b : B_w * (C_m * (missingFrac K * (missingFrac K * Real.log (Real.exp 1 / missingFrac K)))) ≤
          B_w * (C_m * (missingFrac K * (4 * Real.sqrt (missingFrac K)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 ha0.le) hCm.le) hBw.le
      linarith
    have h5 : 4 * B_w * C_m * Real.sqrt (missingFrac K) ≤ c_w / 2 := by
      have hden : 0 < 8 * B_w * C_m + 1 := by positivity
      have hmul : (8 * B_w * C_m + 1) * Real.sqrt (missingFrac K) ≤ c_w := by
        rwa [le_div_iff₀' hden] at hsqrt_le
      nlinarith [Real.sqrt_nonneg (missingFrac K)]
    nlinarith
  -- Global lower bound on ratioSet ρ for ALL ρ > 0
  have hratio_bdd : ∀ ρ : ℝ, 0 < ρ → ∀ r ∈ ratioSet ρ, -(C₀ / ρ₀) ≤ r := by
    intro ρ _ r ⟨n, K, hn, hKc, hKsub, ha0, _, hr⟩
    rw [hr]
    by_cases ha_le : missingFrac K ≤ ρ₀
    · have h1 := hsmall_lower n hn K hKc hKsub ha0 ha_le
      have h2 : c_w / 2 ≤ missingTrace K / missingFrac K := (le_div_iff₀ ha0).mpr h1
      have hneg : -(C₀ / ρ₀) ≤ 0 := neg_nonpos.mpr (by positivity)
      linarith
    · push Not at ha_le
      have h1 := hglob n hn K hKc hKsub
      have h2 : -C₀ / missingFrac K ≤ missingTrace K / missingFrac K :=
        div_le_div_of_nonneg_right h1 ha0.le
      have h3 : -(C₀ / ρ₀) ≤ -C₀ / missingFrac K := by
        rw [neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hC₀.le hρ₀ ha_le.le
      linarith
  have hratio_bddBelow : ∀ ρ : ℝ, 0 < ρ → BddBelow (ratioSet ρ) := fun ρ hρ =>
    ⟨-(C₀ / ρ₀), fun r hr => hratio_bdd ρ hρ r hr⟩
  have hI_le_two : ∀ ρ : ℝ, 0 < ρ → sInf (ratioSet ρ) ≤ 2 := by
    intro ρ hρ
    obtain ⟨_, r, hr_mem, hr_le⟩ := ratioSet_nonempty_and_le_two hρ
    exact le_trans (csInf_le (hratio_bddBelow ρ hρ) hr_mem) hr_le
  have hI_anti : ∀ {ρ₁ ρ₂ : ℝ}, 0 < ρ₁ → ρ₁ ≤ ρ₂ → sInf (ratioSet ρ₂) ≤ sInf (ratioSet ρ₁) := by
    intro ρ₁ ρ₂ hρ₁ hle
    refine csInf_le_csInf (hratio_bddBelow ρ₂ (lt_of_lt_of_le hρ₁ hle))
      (ratioSet_nonempty_and_le_two hρ₁).1 ?_
    rintro r ⟨n, K, hn, hKc, hKsub, ha0, ha_le, hr⟩
    exact ⟨n, K, hn, hKc, hKsub, ha0, ha_le.trans hle, hr⟩
  have hI_pos_ρ₀ : c_w / 2 ≤ sInf (ratioSet ρ₀) := by
    refine le_csInf (ratioSet_nonempty_and_le_two hρ₀).1 ?_
    rintro r ⟨n, K, hn, hKc, hKsub, ha0, ha_le, rfl⟩
    exact (le_div_iff₀ ha0).mpr (hsmall_lower n hn K hKc hKsub ha0 ha_le)
  -- Define λ = sSup { sInf (ratioSet ρ) | ρ > 0 }
  let S_inf : Set ℝ := Set.range (fun ρ : {r : ℝ // 0 < r} => sInf (ratioSet ρ.1))
  have hS_ne : S_inf.Nonempty := ⟨sInf (ratioSet ρ₀), ⟨ρ₀, hρ₀⟩, rfl⟩
  have hS_bdd : BddAbove S_inf := ⟨2, by rintro _ ⟨⟨ρ, hρ⟩, rfl⟩; exact hI_le_two ρ hρ⟩
  let lam : ℝ := sSup S_inf
  have hlam_ge : ∀ ρ : ℝ, 0 < ρ → sInf (ratioSet ρ) ≤ lam := fun ρ hρ =>
    le_csSup hS_bdd ⟨⟨ρ, hρ⟩, rfl⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity : 0 < c_w / 2)
    (le_trans hI_pos_ρ₀ (hlam_ge ρ₀ hρ₀))
  have hlam_le_two : lam ≤ 2 := csSup_le hS_ne (by rintro _ ⟨⟨ρ, hρ⟩, rfl⟩; exact hI_le_two ρ hρ)
  -- Define M_ω and ω
  let M_ω : ℝ := 2 + C₀ / ρ₀
  have hlam_le_M : lam ≤ M_ω := by linarith [show 0 < C₀ / ρ₀ by positivity]
  let ω : ℝ → ℝ := fun s =>
    if s ≤ 0 then 0
    else if s < 1 then max 0 (lam - sInf (ratioSet s))
    else M_ω
  have hω_bd : ∀ s : ℝ, 0 ≤ ω s ∧ ω s ≤ M_ω := by
    intro s
    dsimp only [ω]
    split_ifs with h1 h2
    · exact ⟨le_rfl, by linarith⟩
    · have hs0 : 0 < s := not_le.mp h1
      have hinf_ge : -(C₀ / ρ₀) ≤ sInf (ratioSet s) :=
        le_csInf (ratioSet_nonempty_and_le_two hs0).1 (hratio_bdd s hs0)
      exact ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
    · exact ⟨by linarith, le_rfl⟩
  have hω_mono : Monotone ω := by
    intro s₁ s₂ hle
    dsimp only [ω]
    split_ifs with h1 h2 h3 h4 h5
    · exact le_rfl
    · exact le_max_left _ _
    · linarith
    · linarith
    · refine max_le_max le_rfl ?_
      have h1' : 0 < s₁ := not_le.mp h1
      linarith [hI_anti h1' hle]
    · have h1' : 0 < s₁ := not_le.mp h1
      have hinf_ge : -(C₀ / ρ₀) ≤ sInf (ratioSet s₁) :=
        le_csInf (ratioSet_nonempty_and_le_two h1').1 (hratio_bdd s₁ h1')
      exact max_le (by linarith) (by linarith)
    · linarith
    · linarith
    · exact le_rfl
  have hω_tendsto : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, s ≤ δ → ω s ≤ ε := by
    intro ε hε
    have hlt : lam - ε < sSup S_inf := by linarith
    obtain ⟨_, ⟨⟨ρ, hρ⟩, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hS_ne hlt
    refine ⟨min ρ (1 / 2), lt_min hρ (by norm_num), fun s hs => ?_⟩
    dsimp only [ω]
    split_ifs with h1 h2
    · exact hε.le
    · have hs0 : 0 < s := not_le.mp h1
      have hs_le_ρ : s ≤ ρ := hs.trans (min_le_left _ _)
      have hanti := hI_anti hs0 hs_le_ρ
      exact max_le hε.le (by linarith)
    · exfalso; linarith [hs.trans (min_le_right _ _)]
  have hω_bound : ∀ (n : ℕ) (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
      lam * missingFrac K - missingFrac K * ω (missingFrac K) ≤ missingTrace K := by
    intro n K hK hsub
    cases n with
    | zero =>
      have htr : missingTrace K = 0 := by simp [missingTrace]
      rw [htr]
      by_cases h0 : (0 : Space 0) ∈ K
      · have hK_univ : K = cube 0 := by
          ext x; simp only [Witnesses.cube_eq_pi, mem_univ_pi]
          constructor
          · intro _ i; exact Fin.elim0 i
          · intro _; convert h0
        have hm0 : missingFrac K = 0 := by rw [hK_univ, Witnesses.cube_missingFrac]
        simp [hm0]
      · have hK_emp : K = ∅ := by
          ext x; simp only [mem_empty_iff_false, iff_false]
          intro hx; apply h0; convert hx
        have hm1 : missingFrac K = 1 := by simp [missingFrac, volFrac, vol, Measure.real, hK_emp]
        rw [hm1]
        have hω1 : ω 1 = M_ω := by simp [ω]
        rw [hω1]; linarith
    | succ m =>
      have hbd := volFrac_bounds hsub
      by_cases ha0 : missingFrac K = 0
      · -- K has full measure in cube (m + 1), so missingTrace K = 0
        obtain ⟨hKcl, _, hKcsub, _, hmiss_eq, htr_eq, _⟩ := closure_invariants hK hsub
        rw [htr_eq, ha0, mul_zero, zero_mul, sub_zero]
        have hm0 : missingFrac (closure K) = 0 := hmiss_eq.symm.trans ha0
        have hprob0 : (cubeProb (m + 1)).real (closure K)ᶜ = 0 := by
          have := integral_compl_indicator_one_eq_missingFrac hKcl.measurableSet hKcsub
          rw [show (fun _ : Space (m + 1) => (1 : ℝ)) = 1 from rfl,
            integral_indicator_one hKcl.measurableSet.compl] at this
          linarith
        have hmeas0 : cubeProb (m + 1) (closure K)ᶜ = 0 := by
          have := cubeProb_isProbabilityMeasure (m + 1)
          unfold Measure.real at hprob0
          exact (ENNReal.toReal_eq_zero_iff _).mp hprob0 |>.resolve_right (measure_ne_top _ _)
        have hae0 : (closure K)ᶜ.indicator (fun _ => (1 : ℝ)) =ᵐ[cubeProb (m + 1)] (fun _ => (0 : ℝ)) := by
          rw [Filter.EventuallyEq, ae_iff]
          refine measure_mono_null (fun x hx => ?_) hmeas0
          by_contra hnot; exact hx (by simp [indicator_of_notMem hnot])
        rw [missingTrace_eq_integral_totalScore hKcl.measurableSet]
        have h0 : (fun x => totalScore x * (closure K)ᶜ.indicator (fun _ => (1 : ℝ)) x) =ᵐ[cubeProb (m + 1)] (fun _ => (0 : ℝ)) := by
          filter_upwards [hae0] with x hx; simp [hx]
        rw [integral_congr_ae h0, integral_zero]
      · by_cases ha1 : missingFrac K = 1
        · obtain ⟨hKcl, _, hKcsub, hvol_eq, hmiss_eq, htr_eq, _⟩ := closure_invariants hK hsub
          rw [htr_eq, ha1]
          have hω1 : ω 1 = M_ω := by simp [ω]
          rw [hω1]
          have hvol0 : volFrac (closure K) = 0 := by
            have : missingFrac (closure K) = 1 := hmiss_eq.symm.trans ha1
            unfold missingFrac at this; linarith
          have hmeas0 : cubeProb (m + 1) (closure K) = 0 := by
            have := cubeProb_isProbabilityMeasure (m + 1)
            have h1 : (cubeProb (m + 1)).real (closure K) = 0 := by rwa [← volFrac_eq_cubeProb hKcsub]
            unfold Measure.real at h1
            exact (ENNReal.toReal_eq_zero_iff _).mp h1 |>.resolve_right (measure_ne_top _ _)
          have hae0 : (closure K).indicator (fun _ => (1 : ℝ)) =ᵐ[cubeProb (m + 1)] (fun _ => (0 : ℝ)) := by
            rw [Filter.EventuallyEq, ae_iff]
            refine measure_mono_null (fun x hx => ?_) hmeas0
            by_contra hnot; exact hx (by simp [indicator_of_notMem hnot])
          rw [missingTrace_eq_neg_integral_totalScore hKcl.measurableSet]
          have h0 : (fun x => totalScore x * (closure K).indicator (fun _ => (1 : ℝ)) x) =ᵐ[cubeProb (m + 1)] (fun _ => (0 : ℝ)) := by
            filter_upwards [hae0] with x hx; simp [hx]
          rw [integral_congr_ae h0, integral_zero, neg_zero]
          linarith
        · have ha_pos : 0 < missingFrac K := lt_of_le_of_ne hbd.2.2.1 (Ne.symm ha0)
          have ha_lt1 : missingFrac K < 1 := lt_of_le_of_ne hbd.2.2.2 ha1
          have hr_mem : missingTrace K / missingFrac K ∈ ratioSet (missingFrac K) :=
            ⟨m + 1, K, by omega, hK, hsub, ha_pos, le_rfl, rfl⟩
          have hinf_le : sInf (ratioSet (missingFrac K)) ≤ missingTrace K / missingFrac K :=
            csInf_le (hratio_bddBelow (missingFrac K) ha_pos) hr_mem
          have hω_eq : ω (missingFrac K) = max 0 (lam - sInf (ratioSet (missingFrac K))) := by
            simp [ω, not_le.mpr ha_pos, ha_lt1]
          have hle_diff : lam - ω (missingFrac K) ≤ sInf (ratioSet (missingFrac K)) := by
            rw [hω_eq]; linarith [le_max_right (0 : ℝ) (lam - sInf (ratioSet (missingFrac K)))]
          have hmul : (lam - ω (missingFrac K)) * missingFrac K ≤ missingTrace K :=
            (le_div_iff₀ ha_pos).mp (hle_diff.trans hinf_le)
          linarith
  have hlam_ge_unif : ∀ (c ρ : ℝ), 0 < ρ →
      (∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
        0 < missingFrac K → missingFrac K ≤ ρ → c * missingFrac K ≤ missingTrace K) →
      c ≤ lam := by
    intro c ρ hρ hbound
    refine le_trans ?_ (hlam_ge ρ hρ)
    refine le_csInf (ratioSet_nonempty_and_le_two hρ).1 ?_
    rintro r ⟨n, K, hn, hKc, hKsub, ha0, ha_le, rfl⟩
    exact (le_div_iff₀ ha0).mpr (hbound n hn K hKc hKsub ha0 ha_le)
  exact ⟨lam, M_ω, ω, hlam_pos, hlam_le_two, hlam_le_M, hω_bd, hω_mono, hω_tendsto, hω_bound,
    hlam_ge_unif⟩

/-! ### Section 4: Coordinate splitting, section sets, and binomial weights -/

/-- Equivalence splitting `Fin n` into `J` and `Jᶜ`. -/
private def splitIdx {n : ℕ} (J : Finset (Fin n)) : (Fin J.card ⊕ Fin Jᶜ.card) ≃ Fin n :=
  let eJ := J.orderIsoOfFin rfl
  let eJc := Jᶜ.orderIsoOfFin rfl
  { toFun := Sum.elim (fun j => (eJ j).1) (fun j => (eJc j).1)
    invFun := fun i =>
      if h : i ∈ J then Sum.inl (eJ.symm ⟨i, h⟩)
      else Sum.inr (eJc.symm ⟨i, Finset.mem_compl.mpr h⟩)
    left_inv := fun s => by
      rcases s with j | j
      · have hj : (eJ j).1 ∈ J := (eJ j).2
        simp [hj]
      · have hj : (eJc j).1 ∉ J := Finset.mem_compl.mp (eJc j).2
        simp [hj]
    right_inv := fun i => by
      by_cases h : i ∈ J
      · simp [h]
      · simp [h] }

private lemma splitIdx_inl_mem {n : ℕ} (J : Finset (Fin n)) (j : Fin J.card) :
    splitIdx J (Sum.inl j) ∈ J := (J.orderIsoOfFin rfl j).2

private lemma splitIdx_inr_notMem {n : ℕ} (J : Finset (Fin n)) (j : Fin Jᶜ.card) :
    splitIdx J (Sum.inr j) ∉ J := Finset.mem_compl.mp (Jᶜ.orderIsoOfFin rfl j).2

private lemma splitIdx_eq_of_symm_eq {n : ℕ} {J : Finset (Fin n)} {i : Fin n}
    {s : Fin J.card ⊕ Fin Jᶜ.card} (h : (splitIdx J).symm i = s) :
    splitIdx J s = i := by
  rw [← h, Equiv.apply_symm_apply]

/-- Measurable equivalence splitting `Space n ≃ᵐ Space J.card × Space Jᶜ.card`. -/
private def splitEquiv {n : ℕ} (J : Finset (Fin n)) :
    Space n ≃ᵐ Space J.card × Space Jᶜ.card :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (splitIdx J).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin J.card ⊕ Fin Jᶜ.card => ℝ))

private lemma splitEquiv_fst_apply {n : ℕ} (J : Finset (Fin n)) (z : Space n) (j : Fin J.card) :
    (splitEquiv J z).1 j = z (splitIdx J (Sum.inl j)) := by
  change (Equiv.piCongrLeft (fun _ => ℝ) (splitIdx J).symm z) (Sum.inl j) = _
  simp [Equiv.piCongrLeft_apply_eq_cast]

private lemma splitEquiv_snd_apply {n : ℕ} (J : Finset (Fin n)) (z : Space n) (j : Fin Jᶜ.card) :
    (splitEquiv J z).2 j = z (splitIdx J (Sum.inr j)) := by
  change (Equiv.piCongrLeft (fun _ => ℝ) (splitIdx J).symm z) (Sum.inr j) = _
  simp [Equiv.piCongrLeft_apply_eq_cast]

private lemma splitEquiv_symm_apply {n : ℕ} (J : Finset (Fin n))
    (x : Space J.card) (y : Space Jᶜ.card) (i : Fin n) :
    (splitEquiv J).symm (x, y) i = Sum.elim x y ((splitIdx J).symm i) := by
  have h1 := splitEquiv_fst_apply J ((splitEquiv J).symm (x, y))
  have h2 := splitEquiv_snd_apply J ((splitEquiv J).symm (x, y))
  cases hs : (splitIdx J).symm i with
  | inl j =>
    have hi : i = splitIdx J (Sum.inl j) := (splitIdx_eq_of_symm_eq hs).symm
    rw [hi, ← h1 j, MeasurableEquiv.apply_symm_apply]; rfl
  | inr j =>
    have hi : i = splitIdx J (Sum.inr j) := (splitIdx_eq_of_symm_eq hs).symm
    rw [hi, ← h2 j, MeasurableEquiv.apply_symm_apply]; rfl

private lemma splitEquiv_symm_linear {n : ℕ} (J : Finset (Fin n))
    (a b : ℝ) (x₁ x₂ : Space J.card) (y₁ y₂ : Space Jᶜ.card) :
    (splitEquiv J).symm (a • x₁ + b • x₂, a • y₁ + b • y₂) =
      a • (splitEquiv J).symm (x₁, y₁) + b • (splitEquiv J).symm (x₂, y₂) := by
  ext i
  simp only [splitEquiv_symm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  cases (splitIdx J).symm i <;> rfl

private lemma splitEquiv_symm_mem_cube {n : ℕ} (J : Finset (Fin n))
    (x : Space J.card) (y : Space Jᶜ.card) :
    (splitEquiv J).symm (x, y) ∈ cube n ↔ x ∈ cube J.card ∧ y ∈ cube Jᶜ.card := by
  simp only [Witnesses.cube_eq_pi, mem_univ_pi, splitEquiv_symm_apply]
  constructor
  · intro h
    refine ⟨fun j => ?_, fun j => ?_⟩
    · simpa using h (splitIdx J (Sum.inl j))
    · simpa using h (splitIdx J (Sum.inr j))
  · rintro ⟨hx, hy⟩ i
    cases (splitIdx J).symm i with
    | inl j => exact hx j
    | inr j => exact hy j

private lemma splitEquiv_measurePreserving_volume {n : ℕ} (J : Finset (Fin n)) :
    MeasurePreserving (splitEquiv J) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (splitIdx J).symm)
      volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) (splitIdx J).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin J.card ⊕ Fin Jᶜ.card => ℝ))
      volume volume :=
    volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin J.card ⊕ Fin Jᶜ.card => ℝ)
  exact h2.comp h1

private lemma splitEquiv_measurePreserving_cubeProb {n : ℕ} (J : Finset (Fin n)) :
    MeasurePreserving (splitEquiv J) (cubeProb n)
      ((cubeProb J.card).prod (cubeProb Jᶜ.card)) := by
  have hmp_vol := splitEquiv_measurePreserving_volume J
  have hcard : J.card + Jᶜ.card = n := by simp [Finset.card_add_card_compl]
  have hcube_pre : (splitEquiv J) ⁻¹' (cube J.card ×ˢ cube Jᶜ.card) = cube n := by
    ext z
    simp only [mem_preimage, mem_prod]
    have := splitEquiv_symm_mem_cube J (splitEquiv J z).1 (splitEquiv J z).2
    simpa [MeasurableEquiv.symm_apply_apply] using this.symm
  refine ⟨(splitEquiv J).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (splitEquiv J).measurable hs]
  have hprod_eq : (cubeProb J.card).prod (cubeProb Jᶜ.card) =
      ((2 : ℝ≥0∞) ^ n)⁻¹ • (volume.prod volume).restrict (cube J.card ×ˢ cube Jᶜ.card) := by
    unfold cubeProb
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      Measure.prod_restrict, ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
      ← pow_add, hcard]
  rw [hprod_eq, smul_apply, cubeProb, smul_apply]
  congr 1
  rw [Measure.restrict_apply ((splitEquiv J).measurable hs),
    Measure.restrict_apply hs, ← hcube_pre, ← preimage_inter,
    ← Measure.volume_eq_prod]
  exact hmp_vol.measure_preimage_emb (splitEquiv J).measurableEmbedding _

/-- Section of `K ⊆ Space n` over coordinates `Jᶜ` at fixed `x : Space J.card`. -/
private def sectionSet {n : ℕ} (K : Set (Space n)) (J : Finset (Fin n))
    (x : Space J.card) : Set (Space Jᶜ.card) :=
  { y : Space Jᶜ.card | (splitEquiv J).symm (x, y) ∈ K }

/-- Conditional missing fraction `R_J(x) = missingFrac (sectionSet K J x)`. -/
private def R_J {n : ℕ} (K : Set (Space n)) (J : Finset (Fin n))
    (x : Space J.card) : ℝ :=
  missingFrac (sectionSet K J x)

private lemma sectionSet_properties {n : ℕ} {K : Set (Space n)}
    (hKcl : IsClosed K) (hKc : Convex ℝ K) (hKsub : K ⊆ cube n)
    (J : Finset (Fin n)) (x : Space J.card) :
    IsClosed (sectionSet K J x) ∧ Convex ℝ (sectionSet K J x) ∧
    sectionSet K J x ⊆ cube Jᶜ.card := by
  have hcont : Continuous (fun y : Space Jᶜ.card => (splitEquiv J).symm (x, y)) := by
    refine continuous_pi fun i => ?_
    simp_rw [splitEquiv_symm_apply]
    cases (splitIdx J).symm i with
    | inl j => exact continuous_const
    | inr j => exact continuous_apply j
  refine ⟨hKcl.preimage hcont, ?_, ?_⟩
  · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    change (splitEquiv J).symm (x, a • y₁ + b • y₂) ∈ K
    have hx : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
    rw [← hx, splitEquiv_symm_linear]
    exact hKc hy₁ hy₂ ha hb hab
  · intro y hy
    exact ((splitEquiv_symm_mem_cube J x y).mp (hKsub hy)).2

/-- Express `R_J K J x` as the slice integral of `1_{Kᶜ}`. -/
private lemma R_J_eq_integral_clean {n : ℕ} {K : Set (Space n)} (hKcl : IsClosed K) (hKsub : K ⊆ cube n)
    (J : Finset (Fin n)) (x : Space J.card) :
    R_J K J x = ∫ y : Space Jᶜ.card,
      Kᶜ.indicator (fun _ => (1 : ℝ)) ((splitEquiv J).symm (x, y)) ∂(cubeProb Jᶜ.card) := by
  have hcont : Continuous (fun y : Space Jᶜ.card => (splitEquiv J).symm (x, y)) := by
    refine continuous_pi fun i => ?_
    simp_rw [splitEquiv_symm_apply]
    cases (splitIdx J).symm i with
    | inl j => exact continuous_const
    | inr j => exact continuous_apply j
  have hsm : MeasurableSet (sectionSet K J x) := (hKcl.preimage hcont).measurableSet
  have hsub : sectionSet K J x ⊆ cube Jᶜ.card := fun y hy =>
    ((splitEquiv_symm_mem_cube J x y).mp (hKsub hy)).2
  rw [R_J, ← integral_compl_indicator_one_eq_missingFrac hsm hsub]
  rfl

private lemma R_J_measurable_and_bounds {n : ℕ} {K : Set (Space n)}
    (hKcl : IsClosed K) (hKsub : K ⊆ cube n) (J : Finset (Fin n)) :
    Measurable (R_J K J) ∧
    (∀ x : Space J.card, 0 ≤ R_J K J x ∧ R_J K J x ≤ 1) ∧
    (∫ x : Space J.card, R_J K J x ∂(cubeProb J.card)) = missingFrac K := by
  have := cubeProb_isProbabilityMeasure J.card
  have := cubeProb_isProbabilityMeasure Jᶜ.card
  have hjoint_m : Measurable (fun p : Space J.card × Space Jᶜ.card =>
      Kᶜ.indicator (fun _ => (1 : ℝ)) ((splitEquiv J).symm p)) :=
    (measurable_const.indicator hKcl.measurableSet.compl).comp (splitEquiv J).symm.measurable
  have hR_eq : R_J K J = fun x => ∫ y : Space Jᶜ.card,
      Kᶜ.indicator (fun _ => (1 : ℝ)) ((splitEquiv J).symm (x, y)) ∂(cubeProb Jᶜ.card) :=
    funext fun x => R_J_eq_integral_clean hKcl hKsub J x
  have hR_m : Measurable (R_J K J) := by
    rw [hR_eq]
    exact hjoint_m.stronglyMeasurable.integral_prod_right.measurable
  have hR_bd : ∀ x : Space J.card, 0 ≤ R_J K J x ∧ R_J K J x ≤ 1 := by
    intro x
    have hsub : sectionSet K J x ⊆ cube Jᶜ.card := fun y hy =>
      ((splitEquiv_symm_mem_cube J x y).mp (hKsub hy)).2
    have hb := volFrac_bounds hsub
    exact ⟨hb.2.2.1, hb.2.2.2⟩
  have hR_avg : (∫ x : Space J.card, R_J K J x ∂(cubeProb J.card)) = missingFrac K := by
    rw [hR_eq]
    have hjoint_int : Integrable (fun p : Space J.card × Space Jᶜ.card =>
        Kᶜ.indicator (fun _ => (1 : ℝ)) ((splitEquiv J).symm p))
        ((cubeProb J.card).prod (cubeProb Jᶜ.card)) :=
      Integrable.of_bound hjoint_m.aestronglyMeasurable 1 (Eventually.of_forall fun p => by
        by_cases h : (splitEquiv J).symm p ∈ K <;> simp [h])
    rw [← integral_prod _ hjoint_int]
    have hmp := (splitEquiv_measurePreserving_cubeProb J).symm
    rw [hmp.integral_comp' (g := Kᶜ.indicator (fun _ => (1 : ℝ))),
      integral_compl_indicator_one_eq_missingFrac hKcl.measurableSet hKsub]
  exact ⟨hR_m, hR_bd, hR_avg⟩

/-- Fubini identity: average of `missingTrace (sectionSet K J x)` over `x` equals `∑_{i ∈ Jᶜ} T_i`. -/
private lemma integral_missingTrace_sectionSet {n : ℕ} {K : Set (Space n)}
    (hKcl : IsClosed K) (J : Finset (Fin n)) :
    Integrable (fun x : Space J.card => missingTrace (sectionSet K J x)) (cubeProb J.card) ∧
    (∫ x : Space J.card, missingTrace (sectionSet K J x) ∂(cubeProb J.card)) =
      ∑ i ∈ Jᶜ, missingTraceCoord K i := by
  have := cubeProb_isProbabilityMeasure J.card
  have := cubeProb_isProbabilityMeasure Jᶜ.card
  have hcoord : ∀ j : Fin Jᶜ.card,
      Integrable (fun x : Space J.card => missingTraceCoord (sectionSet K J x) j) (cubeProb J.card) ∧
      (∫ x : Space J.card, missingTraceCoord (sectionSet K J x) j ∂(cubeProb J.card)) =
        missingTraceCoord K (splitIdx J (Sum.inr j)) := by
    intro j
    let i : Fin n := splitIdx J (Sum.inr j)
    let G : Space J.card × Space Jᶜ.card → ℝ := fun p =>
      Kᶜ.indicator (coordScore i) ((splitEquiv J).symm p)
    have hG_m : Measurable G :=
      ((by unfold coordScore; fun_prop : Continuous (coordScore i)).measurable.indicator
        hKcl.measurableSet.compl).comp (splitEquiv J).symm.measurable
    have hG_int : Integrable G ((cubeProb J.card).prod (cubeProb Jᶜ.card)) := by
      have hmp := (splitEquiv_measurePreserving_cubeProb J).symm
      exact (hmp.integrable_comp_emb (splitEquiv J).symm.measurableEmbedding).mpr
        ((integrable_coordScore_cubeProb n i).indicator hKcl.measurableSet.compl)
    have hpt : ∀ x : Space J.card,
        missingTraceCoord (sectionSet K J x) j = ∫ y : Space Jᶜ.card, G (x, y) ∂(cubeProb Jᶜ.card) := by
      intro x
      unfold missingTraceCoord
      congr 1; ext y
      have hcoord_eq : coordScore i ((splitEquiv J).symm (x, y)) = coordScore j y := by
        simp [coordScore, i, splitEquiv_symm_apply]
      by_cases hy : (splitEquiv J).symm (x, y) ∈ K
      · simp [G, sectionSet, hy]
      · simp [G, sectionSet, hy, hcoord_eq]
    simp_rw [hpt]
    refine ⟨hG_int.integral_prod_left, ?_⟩
    rw [← integral_prod G hG_int]
    have hmp := (splitEquiv_measurePreserving_cubeProb J).symm
    exact hmp.integral_comp' (g := Kᶜ.indicator (coordScore i))
  have hint : Integrable (fun x : Space J.card => missingTrace (sectionSet K J x)) (cubeProb J.card) :=
    integrable_finset_sum_local Finset.univ (fun j x => missingTraceCoord (sectionSet K J x) j)
      fun j _ => (hcoord j).1
  refine ⟨hint, ?_⟩
  unfold missingTrace
  rw [integral_finset_sum_local Finset.univ (fun j x => missingTraceCoord (sectionSet K J x) j)
    fun j _ => (hcoord j).1]
  simp_rw [fun j => (hcoord j).2]
  refine Finset.sum_bij (fun j _ => splitIdx J (Sum.inr j))
    (fun j _ => Finset.mem_compl.mpr (splitIdx_inr_notMem J j))
    (fun j₁ _ j₂ _ h => Sum.inr.inj ((splitIdx J).injective h))
    (fun i hi => by
      have hni : i ∉ J := Finset.mem_compl.mp hi
      cases hs : (splitIdx J).symm i with
      | inl j =>
        exfalso; apply hni
        rw [← splitIdx_eq_of_symm_eq hs]; exact splitIdx_inl_mem J j
      | inr j =>
        exact ⟨j, Finset.mem_univ j, splitIdx_eq_of_symm_eq hs⟩)
    (fun _ _ => rfl)

/-- Fubini identity: `∫ totalScore * R_J = ∑_{i ∈ J} T_i`. -/
private lemma integral_totalScore_mul_R_J {n : ℕ} {K : Set (Space n)}
    (hKcl : IsClosed K) (hKsub : K ⊆ cube n) (J : Finset (Fin n)) :
    (∫ x : Space J.card, totalScore x * R_J K J x ∂(cubeProb J.card)) =
      ∑ i ∈ J, missingTraceCoord K i := by
  have := cubeProb_isProbabilityMeasure J.card
  have := cubeProb_isProbabilityMeasure Jᶜ.card
  have hR_info := R_J_measurable_and_bounds hKcl hKsub J
  have hcoord : ∀ j : Fin J.card,
      Integrable (fun x : Space J.card => coordScore j x * R_J K J x) (cubeProb J.card) ∧
      (∫ x : Space J.card, coordScore j x * R_J K J x ∂(cubeProb J.card)) =
        missingTraceCoord K (splitIdx J (Sum.inl j)) := by
    intro j
    let i : Fin n := splitIdx J (Sum.inl j)
    let G : Space J.card × Space Jᶜ.card → ℝ := fun p =>
      Kᶜ.indicator (coordScore i) ((splitEquiv J).symm p)
    have hG_int : Integrable G ((cubeProb J.card).prod (cubeProb Jᶜ.card)) := by
      have hmp := (splitEquiv_measurePreserving_cubeProb J).symm
      exact (hmp.integrable_comp_emb (splitEquiv J).symm.measurableEmbedding).mpr
        ((integrable_coordScore_cubeProb n i).indicator hKcl.measurableSet.compl)
    have hpt : ∀ x : Space J.card,
        coordScore j x * R_J K J x = ∫ y : Space Jᶜ.card, G (x, y) ∂(cubeProb Jᶜ.card) := by
      intro x
      rw [R_J_eq_integral_clean hKcl hKsub J x, ← integral_const_mul]
      congr 1; ext y
      have hcoord_eq : coordScore i ((splitEquiv J).symm (x, y)) = coordScore j x := by
        simp [coordScore, i, splitEquiv_symm_apply]
      by_cases hy : (splitEquiv J).symm (x, y) ∈ K
      · simp [G, hy]
      · simp [G, hy, hcoord_eq]
    simp_rw [hpt]
    refine ⟨hG_int.integral_prod_left, ?_⟩
    rw [← integral_prod G hG_int]
    have hmp := (splitEquiv_measurePreserving_cubeProb J).symm
    exact hmp.integral_comp' (g := Kᶜ.indicator (coordScore i))
  have hsum_pt : (fun x : Space J.card => totalScore x * R_J K J x) =
      fun x => ∑ j : Fin J.card, coordScore j x * R_J K J x := by
    ext x; simp [totalScore, Finset.sum_mul]
  rw [hsum_pt, integral_finset_sum_local Finset.univ _ fun j _ => (hcoord j).1]
  simp_rw [fun j => (hcoord j).2]
  refine Finset.sum_bij (fun j _ => splitIdx J (Sum.inl j))
    (fun j _ => splitIdx_inl_mem J j)
    (fun j₁ _ j₂ _ h => Sum.inl.inj ((splitIdx J).injective h))
    (fun i hi => by
      cases hs : (splitIdx J).symm i with
      | inl j =>
        exact ⟨j, Finset.mem_univ j, splitIdx_eq_of_symm_eq hs⟩
      | inr j =>
        exfalso
        exact splitIdx_inr_notMem J j ((splitIdx_eq_of_symm_eq hs).symm ▸ hi))
    (fun _ _ => rfl)

/-- Binomial weight `w θ J = θ^|J| * (1 - θ)^(n - |J|)` for `J : Finset (Fin n)`. -/
private def binomWeight {n : ℕ} (θ : ℝ) (J : Finset (Fin n)) : ℝ :=
  θ ^ J.card * (1 - θ) ^ (n - J.card)

private lemma binomWeight_nonneg {n : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (J : Finset (Fin n)) :
    0 ≤ binomWeight θ J := by
  unfold binomWeight
  exact mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

/-- For any `S : Finset (Fin n)`, `∑_{J : S ⊆ J} w θ J = θ^|S|`. -/
private lemma sum_binomWeight_superset {n : ℕ} (θ : ℝ) (S : Finset (Fin n)) :
    (∑ J : Finset (Fin n), if S ⊆ J then binomWeight θ J else 0) = θ ^ S.card := by
  have hbij : (∑ J : Finset (Fin n), if S ⊆ J then binomWeight θ J else 0) =
      ∑ U ∈ Sᶜ.powerset, binomWeight θ (S ∪ U) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun J _ => J \ S)
      (fun J _ => Finset.mem_powerset.mpr (fun x hx =>
        Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2))
      (fun J₁ hJ₁ J₂ hJ₂ h => by
        have h1 : S ⊆ J₁ := (Finset.mem_filter.mp hJ₁).2
        have h2 : S ⊆ J₂ := (Finset.mem_filter.mp hJ₂).2
        rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, h])
      (fun U hU => by
        have hdisj : Disjoint S U := Finset.disjoint_right.mpr fun x hx =>
          Finset.mem_compl.mp (Finset.mem_powerset.mp hU hx)
        refine ⟨S ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
        exact Finset.union_sdiff_cancel_left hdisj)
      (fun J hJ => by
        have h1 : S ⊆ J := (Finset.mem_filter.mp hJ).2
        rw [Finset.union_sdiff_of_subset h1])
  rw [hbij]
  have hterm : ∀ U ∈ Sᶜ.powerset,
      binomWeight θ (S ∪ U) = θ ^ S.card * (θ ^ U.card * (1 - θ) ^ (Sᶜ.card - U.card)) := by
    intro U hU
    have hUsub : U ⊆ Sᶜ := Finset.mem_powerset.mp hU
    have hdisj : Disjoint S U := Finset.disjoint_right.mpr fun x hx =>
      Finset.mem_compl.mp (hUsub hx)
    have hcard_u : (S ∪ U).card = S.card + U.card := Finset.card_union_of_disjoint hdisj
    have hcard_c : n - (S ∪ U).card = Sᶜ.card - U.card := by
      have hsc : S.card + Sᶜ.card = n := by simp [Finset.card_add_card_compl]
      omega
    unfold binomWeight
    rw [hcard_c, hcard_u, pow_add]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  -- Evaluate ∑ U ∈ Sᶜ.powerset, θ^|U| * (1-θ)^(|Sᶜ| - |U|) = (θ + (1-θ))^|Sᶜ| = 1
  have hpow : ∀ A : Finset (Fin n),
      (∑ U ∈ A.powerset, θ ^ U.card * (1 - θ) ^ (A.card - U.card)) = 1 := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a B ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · have h1 : (∑ U ∈ B.powerset, θ ^ U.card * (1 - θ) ^ ((insert a B).card - U.card)) =
            (1 - θ) * ∑ U ∈ B.powerset, θ ^ U.card * (1 - θ) ^ (B.card - U.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun U hU => ?_
          have hle : U.card ≤ B.card := Finset.card_le_card (Finset.mem_powerset.mp hU)
          rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hle, pow_succ]; ring
        have h2 : (∑ U ∈ B.powerset.image (insert a),
            θ ^ U.card * (1 - θ) ^ ((insert a B).card - U.card)) =
            θ * ∑ U ∈ B.powerset, θ ^ U.card * (1 - θ) ^ (B.card - U.card) := by
          rw [Finset.sum_image (fun U₁ hU₁ U₂ hU₂ heq => by
            have ha1 : a ∉ U₁ := fun h => ha (Finset.mem_powerset.mp hU₁ h)
            have ha2 : a ∉ U₂ := fun h => ha (Finset.mem_powerset.mp hU₂ h)
            have := congrArg (fun X => X.erase a) heq
            simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun U hU => ?_
          have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
          rw [Finset.card_insert_of_notMem haU, Finset.card_insert_of_notMem ha,
            Nat.succ_sub_succ, pow_succ]; ring
        rw [h1, h2, ih]; ring
      · rw [Finset.disjoint_left]
        intro U hU hU'
        obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hU'
        exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a V))
  rw [hpow Sᶜ, mul_one]

private lemma sum_binomWeight_eq_one {n : ℕ} (θ : ℝ) :
    (∑ J : Finset (Fin n), binomWeight θ J) = 1 := by
  have h := sum_binomWeight_superset (n := n) θ ∅
  simpa using h

private lemma sum_binomWeight_mem {n : ℕ} (θ : ℝ) (i : Fin n) :
    (∑ J : Finset (Fin n), if i ∈ J then binomWeight θ J else 0) = θ := by
  have h := sum_binomWeight_superset (n := n) θ {i}
  simpa [Finset.singleton_subset_iff] using h

private lemma sum_binomWeight_notMem {n : ℕ} (θ : ℝ) (i : Fin n) :
    (∑ J : Finset (Fin n), if i ∉ J then binomWeight θ J else 0) = 1 - θ := by
  have h1 := sum_binomWeight_eq_one (n := n) θ
  have h2 := sum_binomWeight_mem (n := n) θ i
  have hsplit : (∑ J : Finset (Fin n), binomWeight θ J) =
      (∑ J : Finset (Fin n), if i ∈ J then binomWeight θ J else 0) +
      (∑ J : Finset (Fin n), if i ∉ J then binomWeight θ J else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => by by_cases h : i ∈ J <;> simp [h]
  linarith

/-! ### Section 5: Estimate 1 (`eq:random1`) — averaging the `ω`-bound on sections -/

private lemma estimate_random1 {n : ℕ} {K : Set (Space n)}
    (hKcl : IsClosed K) (hKc : Convex ℝ K) (hKsub : K ⊆ cube n)
    {lam M_ω : ℝ} {ω : ℝ → ℝ}
    (hω_bd : ∀ s : ℝ, 0 ≤ ω s ∧ ω s ≤ M_ω)
    (hω_mono : Monotone ω)
    (hω_bound : ∀ (m : ℕ) (S : Set (Space m)), Convex ℝ S → S ⊆ cube m →
      lam * missingFrac S - missingFrac S * ω (missingFrac S) ≤ missingTrace S)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    lam * missingFrac K -
      (∑ J : Finset (Fin n), binomWeight θ J *
        ∫ x : Space J.card, R_J K J x * ω (R_J K J x) ∂(cubeProb J.card)) ≤
      (1 - θ) * missingTrace K := by
  have hJ : ∀ J : Finset (Fin n),
      lam * missingFrac K -
        (∫ x : Space J.card, R_J K J x * ω (R_J K J x) ∂(cubeProb J.card)) ≤
      ∑ i ∈ Jᶜ, missingTraceCoord K i := by
    intro J
    have := cubeProb_isProbabilityMeasure J.card
    obtain ⟨hRm, hRbd, hRavg⟩ := R_J_measurable_and_bounds hKcl hKsub J
    obtain ⟨hT_int, hT_eq⟩ := integral_missingTrace_sectionSet hKcl J
    have hR_int : Integrable (R_J K J) (cubeProb J.card) :=
      Integrable.of_bound hRm.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hRbd x).1]; exact (hRbd x).2)
    have hRω_int : Integrable (fun x => R_J K J x * ω (R_J K J x)) (cubeProb J.card) :=
      Integrable.of_bound (hRm.mul (hω_mono.measurable.comp hRm)).aestronglyMeasurable (max M_ω 0)
        (Eventually.of_forall fun x => by
          have h1 := hRbd x
          have h2 := hω_bd (R_J K J x)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
          exact le_trans (mul_le_of_le_one_left h2.1 h1.2) (le_trans h2.2 (le_max_left _ _)))
    have hpt : ∀ x : Space J.card,
        lam * R_J K J x - R_J K J x * ω (R_J K J x) ≤ missingTrace (sectionSet K J x) := by
      intro x
      have hsec := sectionSet_properties hKcl hKc hKsub J x
      exact hω_bound Jᶜ.card (sectionSet K J x) hsec.2.1 hsec.2.2
    have hint_le := integral_mono ((hR_int.const_mul lam).sub hRω_int) hT_int hpt
    simp only [Pi.sub_apply] at hint_le
    rw [integral_sub (hR_int.const_mul lam) hRω_int, integral_const_mul, hRavg, hT_eq] at hint_le
    exact hint_le
  have hsum := Finset.sum_le_sum fun J (_ : J ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hJ J) (binomWeight_nonneg hθ0 hθ1 J)
  have hlhs : (∑ J : Finset (Fin n), binomWeight θ J *
      (lam * missingFrac K - ∫ x : Space J.card, R_J K J x * ω (R_J K J x) ∂(cubeProb J.card))) =
      lam * missingFrac K -
        (∑ J : Finset (Fin n), binomWeight θ J *
          ∫ x : Space J.card, R_J K J x * ω (R_J K J x) ∂(cubeProb J.card)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_binomWeight_eq_one, one_mul]
  have hrhs : (∑ J : Finset (Fin n), binomWeight θ J * ∑ i ∈ Jᶜ, missingTraceCoord K i) =
      (1 - θ) * missingTrace K := by
    simp_rw [Finset.mul_sum]
    have hrew : ∀ J : Finset (Fin n),
        (∑ i ∈ Jᶜ, binomWeight θ J * missingTraceCoord K i) =
          ∑ i : Fin n, if i ∉ J then binomWeight θ J * missingTraceCoord K i else 0 := by
      intro J
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin n,
        (∑ J : Finset (Fin n), if i ∉ J then binomWeight θ J * missingTraceCoord K i else 0) =
          (1 - θ) * missingTraceCoord K i := by
      intro i
      have hite : ∀ J : Finset (Fin n),
          (if i ∉ J then binomWeight θ J * missingTraceCoord K i else 0) =
            (if i ∉ J then binomWeight θ J else 0) * missingTraceCoord K i := by
        intro J; split_ifs <;> ring
      simp_rw [hite, ← Finset.sum_mul, sum_binomWeight_notMem]
    simp_rw [hinner, ← Finset.mul_sum]; rfl
  linarith

/-! ### Section 6: Estimate 2 (`eq:random2`) — orthogonal ANOVA decomposition & `lem_centroid` -/

/-- Bounded measurable real function on `Space n`. -/
private def BoundedMeas {n : ℕ} (f : Space n → ℝ) : Prop :=
  Measurable f ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Space n, |f x| ≤ B

private lemma BoundedMeas.integrable {n : ℕ} {f : Space n → ℝ} (hf : BoundedMeas f) :
    Integrable f (cubeProb n) := by
  have := cubeProb_isProbabilityMeasure n
  obtain ⟨hm, B, _, hB⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hB x)

private lemma BoundedMeas.mul {n : ℕ} {f g : Space n → ℝ}
    (hf : BoundedMeas f) (hg : BoundedMeas g) : BoundedMeas (fun x => f x * g x) := by
  obtain ⟨hfm, Bf, hBf0, hBf⟩ := hf
  obtain ⟨hgm, Bg, hBg0, hBg⟩ := hg
  refine ⟨hfm.mul hgm, Bf * Bg, mul_nonneg hBf0 hBg0, fun x => ?_⟩
  rw [abs_mul]; exact mul_le_mul (hBf x) (hBg x) (abs_nonneg _) hBf0

private lemma BoundedMeas.sub {n : ℕ} {f g : Space n → ℝ}
    (hf : BoundedMeas f) (hg : BoundedMeas g) : BoundedMeas (fun x => f x - g x) := by
  obtain ⟨hfm, Bf, hBf0, hBf⟩ := hf
  obtain ⟨hgm, Bg, hBg0, hBg⟩ := hg
  refine ⟨hfm.sub hgm, Bf + Bg, add_nonneg hBf0 hBg0, fun x => ?_⟩
  calc |f x - g x| ≤ |f x| + |g x| := abs_sub _ _
    _ ≤ Bf + Bg := add_le_add (hBf x) (hBg x)

/-- Single-coordinate averaging operator `(P_i f)(x) = E_{t ~ mu1}[f(update x i t)]`. -/
private def avgCoord {n : ℕ} (i : Fin n) (f : Space n → ℝ) (x : Space n) : ℝ :=
  ∫ t, f (Function.update x i t) ∂mu1

private lemma continuous_update_pair {n : ℕ} (i : Fin n) :
    Continuous (fun p : Space n × ℝ => Function.update p.1 i p.2) := by
  refine continuous_pi fun k => ?_
  by_cases h : k = i
  · subst h; simp only [Function.update_self]; exact continuous_snd
  · simp only [Function.update_of_ne h]; exact (continuous_apply k).comp continuous_fst

private lemma BoundedMeas.avgCoord {n : ℕ} {f : Space n → ℝ} (hf : BoundedMeas f) (i : Fin n) :
    BoundedMeas (avgCoord i f) := by
  have := mu1_isProbabilityMeasure
  obtain ⟨hfm, B, hB0, hB⟩ := hf
  have hcomp : Measurable (fun p : Space n × ℝ => f (Function.update p.1 i p.2)) :=
    hfm.comp (continuous_update_pair i).measurable
  refine ⟨hcomp.stronglyMeasurable.integral_prod_right.measurable, B, hB0, fun x => ?_⟩
  unfold RandomRestrict.avgCoord
  calc |∫ t, f (Function.update x i t) ∂mu1|
      ≤ ∫ t, |f (Function.update x i t)| ∂mu1 := abs_integral_le_integral_abs
    _ ≤ ∫ _t, B ∂mu1 := by
        refine integral_mono ?_ (integrable_const B) (fun t => hB _)
        exact Integrable.of_bound (continuous_abs.measurable.comp (hfm.comp ((continuous_update_pair i).comp
          (continuous_const.prodMk continuous_id)).measurable)).aestronglyMeasurable B
          (Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_abs]; exact hB _)
    _ = B := by simp

private lemma avgCoord_idem {n : ℕ} (i : Fin n) (f : Space n → ℝ) :
    avgCoord i (avgCoord i f) = avgCoord i f := by
  have := mu1_isProbabilityMeasure
  ext x
  simp only [avgCoord, Function.update_idem, integral_const, probReal_univ, one_smul]

private lemma avgCoord_comm {n : ℕ} (i j : Fin n) {f : Space n → ℝ} (hf : BoundedMeas f) :
    avgCoord i (avgCoord j f) = avgCoord j (avgCoord i f) := by
  by_cases hij : i = j
  · subst hij; rfl
  have := mu1_isProbabilityMeasure
  obtain ⟨hfm, B, _, hB⟩ := hf
  ext x
  simp only [avgCoord]
  have hupd : ∀ s t : ℝ,
      Function.update (Function.update x i t) j s =
        Function.update (Function.update x j s) i t := fun s t =>
    Function.update_comm hij t s x
  simp_rw [hupd]
  have hcont_pair : Continuous (fun p : ℝ × ℝ => Function.update (Function.update x j p.2) i p.1) := by
    refine continuous_pi fun k => ?_
    by_cases hki : k = i
    · subst hki; simp [Function.update_self]; exact continuous_fst
    · by_cases hkj : k = j
      · subst hkj; simp [Function.update_of_ne hki, Function.update_self]; exact continuous_snd
      · simp [Function.update_of_ne hki, Function.update_of_ne hkj]; exact continuous_const
  have hint : Integrable (fun p : ℝ × ℝ => f (Function.update (Function.update x j p.2) i p.1))
      (mu1.prod mu1) :=
    Integrable.of_bound (hfm.comp hcont_pair.measurable).aestronglyMeasurable B
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hB _)
  exact integral_integral_swap hint

private lemma avgCoord_sub {n : ℕ} (i : Fin n) {f g : Space n → ℝ}
    (hf : BoundedMeas f) (hg : BoundedMeas g) :
    avgCoord i (fun x => f x - g x) = fun x => avgCoord i f x - avgCoord i g x := by
  have := mu1_isProbabilityMeasure
  obtain ⟨hfm, Bf, _, hBf⟩ := hf
  obtain ⟨hgm, Bg, _, hBg⟩ := hg
  ext x
  unfold avgCoord
  have hcont : Continuous (fun t : ℝ => Function.update x i t) :=
    (continuous_update_pair i).comp (continuous_const.prodMk continuous_id)
  have hf_int : Integrable (fun t => f (Function.update x i t)) mu1 :=
    Integrable.of_bound (hfm.comp hcont.measurable).aestronglyMeasurable Bf
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hBf _)
  have hg_int : Integrable (fun t => g (Function.update x i t)) mu1 :=
    Integrable.of_bound (hgm.comp hcont.measurable).aestronglyMeasurable Bg
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hBg _)
  exact integral_sub hf_int hg_int

private lemma avgCoord_add {n : ℕ} (i : Fin n) {f g : Space n → ℝ}
    (hf : BoundedMeas f) (hg : BoundedMeas g) :
    avgCoord i (fun x => f x + g x) = fun x => avgCoord i f x + avgCoord i g x := by
  have := mu1_isProbabilityMeasure
  obtain ⟨hfm, Bf, _, hBf⟩ := hf
  obtain ⟨hgm, Bg, _, hBg⟩ := hg
  ext x
  unfold avgCoord
  have hcont : Continuous (fun t : ℝ => Function.update x i t) :=
    (continuous_update_pair i).comp (continuous_const.prodMk continuous_id)
  have hf_int : Integrable (fun t => f (Function.update x i t)) mu1 :=
    Integrable.of_bound (hfm.comp hcont.measurable).aestronglyMeasurable Bf
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hBf _)
  have hg_int : Integrable (fun t => g (Function.update x i t)) mu1 :=
    Integrable.of_bound (hgm.comp hcont.measurable).aestronglyMeasurable Bg
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hBg _)
  exact integral_add hf_int hg_int

private lemma avgCoord_finset_sum {n : ℕ} {β : Type*} (i : Fin n) (s : Finset β)
    (F : β → Space n → ℝ) (hF : ∀ b ∈ s, BoundedMeas (F b)) :
    avgCoord i (fun x => ∑ b ∈ s, F b x) = fun x => ∑ b ∈ s, avgCoord i (F b) x := by
  classical
  have := mu1_isProbabilityMeasure
  ext x
  unfold avgCoord
  have hcont : Continuous (fun t : ℝ => Function.update x i t) :=
    (continuous_update_pair i).comp (continuous_const.prodMk continuous_id)
  refine integral_finset_sum_local s (fun b t => F b (Function.update x i t)) fun b hb => ?_
  obtain ⟨hm, B, _, hB⟩ := hF b hb
  exact Integrable.of_bound (hm.comp hcont.measurable).aestronglyMeasurable B
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hB _)

private lemma avgCoord_selfAdjoint {n : ℕ} (i : Fin n) {f g : Space n → ℝ}
    (hf : BoundedMeas f) (hg : BoundedMeas g) :
    (∫ x, g x * avgCoord i f x ∂(cubeProb n)) = ∫ x, avgCoord i g x * f x ∂(cubeProb n) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have := mu1_isProbabilityMeasure
    have := cubeProb_isProbabilityMeasure m
    have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i)
        (cubeProb (m + 1)) (mu1.prod (cubeProb m)) := by
      have h := measurePreserving_piFinSuccAbove (α := fun _ : Fin (m + 1) => ℝ) (fun _ => mu1) i
      simpa only [cubeProb_eq_pi] using h
    have hupd : ∀ (s t : ℝ) (y : Space m),
        Function.update (i.insertNth (α := fun _ => ℝ) s y) i t =
          i.insertNth (α := fun _ => ℝ) t y := by
      intro s t y; ext k
      by_cases hk : k = i
      · subst hk; simp [Function.update_self, Fin.insertNth_apply_same]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        simp [Fin.insertNth_apply_succAbove]
    have hrewrite : ∀ (u v : Space (m + 1) → ℝ), BoundedMeas u → BoundedMeas v →
        (∫ x, u x * avgCoord i v x ∂(cubeProb (m + 1))) =
          ∫ y : Space m, (∫ s, u (i.insertNth (α := fun _ => ℝ) s y) ∂mu1) *
            (∫ t, v (i.insertNth (α := fun _ => ℝ) t y) ∂mu1) ∂(cubeProb m) := by
      intro u v hu hv
      have huv := hu.mul (hv.avgCoord i)
      rw [← hmp.symm.integral_comp' (g := fun x => u x * avgCoord i v x)]
      have hint_prod : Integrable (fun p : ℝ × Space m =>
          u (i.insertNth (α := fun _ => ℝ) p.1 p.2) *
            avgCoord i v (i.insertNth (α := fun _ => ℝ) p.1 p.2))
          (mu1.prod (cubeProb m)) := by
        obtain ⟨hm_uv, B, _, hB⟩ := huv
        have hins_m : Measurable (fun p : ℝ × Space m => i.insertNth (α := fun _ => ℝ) p.1 p.2) :=
          (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurable
        exact Integrable.of_bound (hm_uv.comp hins_m).aestronglyMeasurable B
          (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hB _)
      have hsymm_eq : (fun p : ℝ × Space m =>
          (fun x => u x * avgCoord i v x)
            ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm p)) =
          fun p => u (i.insertNth (α := fun _ => ℝ) p.1 p.2) *
            avgCoord i v (i.insertNth (α := fun _ => ℝ) p.1 p.2) := by
        ext p; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [hsymm_eq, integral_prod_symm _ hint_prod]
      congr 1; ext y
      have hconst : ∀ s : ℝ, avgCoord i v (i.insertNth (α := fun _ => ℝ) s y) =
          ∫ t, v (i.insertNth (α := fun _ => ℝ) t y) ∂mu1 := by
        intro s; simp only [avgCoord, hupd]
      simp_rw [hconst, integral_mul_const]
    rw [hrewrite g f hg hf]
    have hcomm : (∫ x, avgCoord i g x * f x ∂(cubeProb (m + 1))) =
        ∫ x, f x * avgCoord i g x ∂(cubeProb (m + 1)) := by
      congr 1; ext x; ring
    rw [hcomm, hrewrite f g hf hg]
    congr 1; ext y; ring

/-- Orthogonal coordinate projection `coordOp i true = I - P_i`, `coordOp i false = P_i`. -/
private def coordOp {n : ℕ} (i : Fin n) (b : Bool) (f : Space n → ℝ) : Space n → ℝ :=
  if b then fun x => f x - avgCoord i f x else avgCoord i f

private lemma BoundedMeas.coordOp {n : ℕ} {f : Space n → ℝ} (hf : BoundedMeas f)
    (i : Fin n) (b : Bool) : BoundedMeas (coordOp i b f) := by
  cases b
  · exact hf.avgCoord i
  · exact hf.sub (hf.avgCoord i)

private lemma coordOp_selfAdjoint {n : ℕ} (i : Fin n) (b : Bool) {f g : Space n → ℝ}
    (hf : BoundedMeas f) (hg : BoundedMeas g) :
    (∫ x, g x * coordOp i b f x ∂(cubeProb n)) =
      ∫ x, coordOp i b g x * f x ∂(cubeProb n) := by
  cases b
  · exact avgCoord_selfAdjoint i hf hg
  · simp only [coordOp, ↓reduceIte, mul_sub, sub_mul]
    rw [integral_sub (hg.mul hf).integrable (hg.mul (hf.avgCoord i)).integrable,
      integral_sub (hg.mul hf).integrable ((hg.avgCoord i).mul hf).integrable,
      avgCoord_selfAdjoint i hf hg]

private lemma coordOp_idem {n : ℕ} (i : Fin n) (b : Bool) {f : Space n → ℝ} (hf : BoundedMeas f) :
    coordOp i b (coordOp i b f) = coordOp i b f := by
  cases b
  · exact avgCoord_idem i f
  · ext x
    simp only [coordOp, ↓reduceIte]
    rw [avgCoord_sub i hf (hf.avgCoord i), avgCoord_idem i f]
    ring

private lemma coordOp_orth {n : ℕ} (i : Fin n) {b₁ b₂ : Bool} (hne : b₁ ≠ b₂)
    {f : Space n → ℝ} (hf : BoundedMeas f) :
    coordOp i b₁ (coordOp i b₂ f) = fun _ => 0 := by
  cases b₁ <;> cases b₂
  · exact (hne rfl).elim
  · ext x
    simp only [coordOp, Bool.false_eq_true, ↓reduceIte]
    rw [avgCoord_sub i hf (hf.avgCoord i), avgCoord_idem i f]
    ring
  · ext x
    simp only [coordOp, Bool.false_eq_true, ↓reduceIte]
    rw [avgCoord_idem i f]
    ring
  · exact (hne rfl).elim

private lemma coordOp_comm {n : ℕ} (i j : Fin n) (b₁ b₂ : Bool)
    {f : Space n → ℝ} (hf : BoundedMeas f) :
    coordOp i b₁ (coordOp j b₂ f) = coordOp j b₂ (coordOp i b₁ f) := by
  cases b₁ <;> cases b₂
  · exact avgCoord_comm i j hf
  · ext x
    simp only [coordOp, Bool.false_eq_true, ↓reduceIte]
    rw [avgCoord_sub i hf (hf.avgCoord j), avgCoord_comm i j hf]
  · ext x
    simp only [coordOp, Bool.false_eq_true, ↓reduceIte]
    rw [avgCoord_sub j hf (hf.avgCoord i), avgCoord_comm i j hf]
  · ext x
    simp only [coordOp, ↓reduceIte]
    rw [avgCoord_sub i hf (hf.avgCoord j), avgCoord_sub j hf (hf.avgCoord i),
      avgCoord_comm i j hf]
    ring

/-- Apply `coordOp ⟨j, _⟩ (mask ⟨j, _⟩)` for `0 ≤ j < k`. -/
private def applyMask {n : ℕ} : (k : ℕ) → k ≤ n → (Fin n → Bool) → (Space n → ℝ) → (Space n → ℝ)
  | 0, _, _, f => f
  | k + 1, hk, mask, f =>
    coordOp ⟨k, hk⟩ (mask ⟨k, hk⟩) (applyMask k (Nat.le_of_succ_le hk) mask f)

private lemma BoundedMeas.applyMask {n : ℕ} (k : ℕ) (hk : k ≤ n) (mask : Fin n → Bool)
    {f : Space n → ℝ} (hf : BoundedMeas f) :
    BoundedMeas (applyMask k hk mask f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact (ih (Nat.le_of_succ_le hk)).coordOp ⟨k, hk⟩ (mask ⟨k, hk⟩)

private lemma applyMask_congr {n : ℕ} (k : ℕ) (hk : k ≤ n) {m₁ m₂ : Fin n → Bool}
    (h : ∀ j : Fin n, j.1 < k → m₁ j = m₂ j) (f : Space n → ℝ) :
    applyMask k hk m₁ f = applyMask k hk m₂ f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [applyMask]
    rw [h ⟨k, hk⟩ (Nat.lt_succ_self k),
      ih (Nat.le_of_succ_le hk) (fun j hj => h j (Nat.lt_succ_of_lt hj))]

private lemma coordOp_applyMask_comm {n : ℕ} (k : ℕ) (hk : k ≤ n) (i : Fin n) (b : Bool)
    (mask : Fin n → Bool) {f : Space n → ℝ} (hf : BoundedMeas f) :
    coordOp i b (applyMask k hk mask f) = applyMask k hk mask (coordOp i b f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [applyMask]
    rw [coordOp_comm i ⟨k, hk⟩ b (mask ⟨k, hk⟩) (hf.applyMask k _ mask),
      ih (Nat.le_of_succ_le hk)]

private lemma applyMask_orth {n : ℕ} (k : ℕ) (hk : k ≤ n) {m₁ m₂ : Fin n → Bool}
    (hdiff : ∃ j : Fin n, j.1 < k ∧ m₁ j ≠ m₂ j)
    {f g : Space n → ℝ} (hf : BoundedMeas f) (hg : BoundedMeas g) :
    (∫ x, applyMask k hk m₁ f x * applyMask k hk m₂ g x ∂(cubeProb n)) = 0 := by
  induction k generalizing g with
  | zero =>
    obtain ⟨j, hj, _⟩ := hdiff
    omega
  | succ k ih =>
    simp only [applyMask]
    have h1 := hf.applyMask k (Nat.le_of_succ_le hk) m₁
    have h2 := hg.applyMask k (Nat.le_of_succ_le hk) m₂
    rw [← coordOp_selfAdjoint ⟨k, hk⟩ (m₁ ⟨k, hk⟩) (h2.coordOp ⟨k, hk⟩ (m₂ ⟨k, hk⟩)) h1]
    by_cases hkeq : m₁ ⟨k, hk⟩ = m₂ ⟨k, hk⟩
    · rw [hkeq, coordOp_idem ⟨k, hk⟩ (m₂ ⟨k, hk⟩) h2,
        coordOp_applyMask_comm k (Nat.le_of_succ_le hk) ⟨k, hk⟩ (m₂ ⟨k, hk⟩) m₂ hg]
      have hdiff' : ∃ j : Fin n, j.1 < k ∧ m₁ j ≠ m₂ j := by
        obtain ⟨j, hj, hne⟩ := hdiff
        refine ⟨j, ?_, hne⟩
        by_contra hge
        have hjk : j = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
        exact hne (hjk ▸ hkeq)
      exact ih (Nat.le_of_succ_le hk) hdiff' (hg.coordOp ⟨k, hk⟩ (m₂ ⟨k, hk⟩))
    · rw [coordOp_orth ⟨k, hk⟩ hkeq h2]
      simp

/-- Apply `avgCoord ⟨j, _⟩` for `0 ≤ j < k` with `⟨j, _⟩ ∉ J`. -/
private def condExpMask {n : ℕ} : (k : ℕ) → k ≤ n → Finset (Fin n) → (Space n → ℝ) → (Space n → ℝ)
  | 0, _, _, f => f
  | k + 1, hk, J, f =>
    if ⟨k, hk⟩ ∈ J then condExpMask k (Nat.le_of_succ_le hk) J f
    else avgCoord ⟨k, hk⟩ (condExpMask k (Nat.le_of_succ_le hk) J f)

private lemma condExpMask_eq_sum_applyMask {n : ℕ} (k : ℕ) (hk : k ≤ n) (J : Finset (Fin n))
    {f : Space n → ℝ} (hf : BoundedMeas f) :
    ∀ x : Space n,
      condExpMask k hk J f x =
        ∑ S ∈ (J.filter (fun i : Fin n => i.1 < k)).powerset,
          applyMask k hk (fun i => decide (i ∈ S)) f x := by
  induction k with
  | zero =>
    intro x
    simp [condExpMask, applyMask]
  | succ k ih =>
    intro x
    let idx : Fin n := ⟨k, hk⟩
    let Jk : Finset (Fin n) := J.filter (fun i : Fin n => i.1 < k)
    let Jk1 : Finset (Fin n) := J.filter (fun i : Fin n => i.1 < k + 1)
    have hidx_not : idx ∉ Jk := by simp [Jk, idx]
    by_cases hmem : idx ∈ J
    · have hJk1 : Jk1 = insert idx Jk := by
        ext i; simp only [Jk1, Jk, Finset.mem_filter, Finset.mem_insert, idx]
        constructor
        · rintro ⟨hiJ, hilt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with hlt | heq
          · exact Or.inr ⟨hiJ, hlt⟩
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | ⟨hiJ, hlt⟩)
          · exact ⟨hmem, Nat.lt_succ_self k⟩
          · exact ⟨hiJ, Nat.lt_succ_of_lt hlt⟩
      simp only [condExpMask, idx, hmem, ↓reduceIte]
      rw [ih (Nat.le_of_succ_le hk) x]
      change ∑ S ∈ Jk.powerset, applyMask k (Nat.le_of_succ_le hk) (fun i => decide (i ∈ S)) f x =
        ∑ S ∈ Jk1.powerset, applyMask (k + 1) hk (fun i => decide (i ∈ S)) f x
      rw [hJk1, Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (fun S₁ hS₁ S₂ hS₂ heq => by
          have ha1 : idx ∉ S₁ := fun h => hidx_not (Finset.mem_powerset.mp hS₁ h)
          have ha2 : idx ∉ S₂ := fun h => hidx_not (Finset.mem_powerset.mp hS₂ h)
          have := congrArg (fun X => X.erase idx) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this)]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hnotS : idx ∉ S := fun h => hidx_not (Finset.mem_powerset.mp hS h)
        have hcongr : applyMask k (Nat.le_of_succ_le hk) (fun i => decide (i ∈ insert idx S)) f =
            applyMask k (Nat.le_of_succ_le hk) (fun i => decide (i ∈ S)) f := by
          refine applyMask_congr k (Nat.le_of_succ_le hk) (fun j hj => ?_) f
          have hne : j ≠ idx := fun h => by subst h; simp only [idx] at hj; omega
          simp [hne]
        simp only [applyMask, idx, hnotS, Finset.mem_insert_self, decide_false, decide_true,
          coordOp, Bool.false_eq_true, ↓reduceIte]
        rw [hcongr]
        ring
      · rw [Finset.disjoint_left]
        intro U hU hU'
        obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hU'
        exact hidx_not (Finset.mem_powerset.mp hU (Finset.mem_insert_self idx V))
    · have hJk1 : Jk1 = Jk := by
        ext i; simp only [Jk1, Jk, Finset.mem_filter]
        constructor
        · rintro ⟨hiJ, hilt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with hlt | heq
          · exact ⟨hiJ, hlt⟩
          · exfalso
            have hidx_eq : i = idx := Fin.ext heq
            exact hmem (hidx_eq ▸ hiJ)
        · rintro ⟨hiJ, hlt⟩
          exact ⟨hiJ, Nat.lt_succ_of_lt hlt⟩
      simp only [condExpMask, idx, hmem, ↓reduceIte]
      have hfun_eq : condExpMask k (Nat.le_of_succ_le hk) J f =
          fun y => ∑ S ∈ Jk.powerset, applyMask k (Nat.le_of_succ_le hk) (fun i => decide (i ∈ S)) f y :=
        funext (ih (Nat.le_of_succ_le hk))
      rw [hfun_eq]
      have havg_sum := congrFun (avgCoord_finset_sum idx Jk.powerset
        (fun S => applyMask k (Nat.le_of_succ_le hk) (fun i => decide (i ∈ S)) f)
        (fun S _ => hf.applyMask k (Nat.le_of_succ_le hk) _)) x
      rw [havg_sum]
      change ∑ S ∈ Jk.powerset, avgCoord idx (applyMask k (Nat.le_of_succ_le hk) (fun i => decide (i ∈ S)) f) x =
        ∑ S ∈ Jk1.powerset, applyMask (k + 1) hk (fun i => decide (i ∈ S)) f x
      rw [hJk1]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hnotS : idx ∉ S := fun h => hidx_not (Finset.mem_powerset.mp hS h)
      simp [applyMask, idx, hnotS, coordOp]

/-- Conditional expectation averaging `f` over coordinates `Aᶜ`. -/
private def avgSet {n : ℕ} (A : Finset (Fin n)) (f : Space n → ℝ) (x : Space n) : ℝ :=
  ∫ y : Space Aᶜ.card, f ((splitEquiv A).symm ((splitEquiv A x).1, y)) ∂(cubeProb Aᶜ.card)

private lemma avgSet_univ {n : ℕ} (f : Space n → ℝ) (x : Space n) :
    avgSet Finset.univ f x = f x := by
  have := cubeProb_isProbabilityMeasure (Finset.univ : Finset (Fin n))ᶜ.card
  unfold avgSet
  have hcard : (Finset.univ : Finset (Fin n))ᶜ.card = 0 := by simp
  have hconst : ∀ y : Space (Finset.univ : Finset (Fin n))ᶜ.card,
      (splitEquiv (Finset.univ : Finset (Fin n))).symm
        ((splitEquiv (Finset.univ : Finset (Fin n)) x).1, y) = x := by
    intro y
    have hy : y = (splitEquiv (Finset.univ : Finset (Fin n)) x).2 := by
      ext j; exact Fin.elim0 (hcard ▸ j)
    rw [hy, Prod.mk.eta, MeasurableEquiv.symm_apply_apply]
  simp_rw [hconst, integral_const, probReal_univ, one_smul]

private lemma avgCoord_avgSet {n : ℕ} {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A)
    {f : Space n → ℝ} (hf : BoundedMeas f) (x : Space n) :
    avgCoord i (avgSet (insert i A) f) x = avgSet A f x := by
  have := mu1_isProbabilityMeasure
  have := cubeProb_isProbabilityMeasure (insert i A)ᶜ.card
  have := cubeProb_isProbabilityMeasure Aᶜ.card
  -- Aᶜ has card = (insert i A)ᶜ.card + 1, with i ∈ Aᶜ and Aᶜ \ {i} = (insert i A)ᶜ
  have hiAc : i ∈ Aᶜ := Finset.mem_compl.mpr hi
  have hAc_eq : Aᶜ = insert i (insert i A)ᶜ := by
    ext k; by_cases hki : k = i <;> simp [hki, hi]
  have hi_not : i ∉ (insert i A)ᶜ := by simp
  have hcard : Aᶜ.card = (insert i A)ᶜ.card + 1 := by
    rw [hAc_eq, Finset.card_insert_of_notMem hi_not]
  -- Find the index j₀ : Fin Aᶜ.card corresponding to i
  have hsymm_i : ∃ j₀ : Fin Aᶜ.card, splitIdx A (Sum.inr j₀) = i := by
    cases hs : (splitIdx A).symm i with
    | inl j =>
      exfalso; apply hi
      rw [← splitIdx_eq_of_symm_eq hs]; exact splitIdx_inl_mem A j
    | inr j =>
      exact ⟨j, splitIdx_eq_of_symm_eq hs⟩
  obtain ⟨j₀, hj₀⟩ := hsymm_i
  -- Build equivalence e : (ℝ × Space (insert i A)ᶜ.card) ≃ᵐ Space Aᶜ.card preserving cubeProb!
  let m := (insert i A)ᶜ.card
  -- Map Fin m → Fin Aᶜ.card avoiding j₀, via matching elements of (insert i A)ᶜ inside Aᶜ
  have hmem_Ac : ∀ k : Fin m, splitIdx (insert i A) (Sum.inr k) ∈ Aᶜ := fun k => by
    have hk := splitIdx_inr_notMem (insert i A) k
    simp only [Finset.mem_insert, not_or] at hk
    exact Finset.mem_compl.mpr hk.2
  have hne_i : ∀ k : Fin m, splitIdx (insert i A) (Sum.inr k) ≠ i := fun k => by
    have hk := splitIdx_inr_notMem (insert i A) k
    simp only [Finset.mem_insert, not_or] at hk
    exact hk.1
  -- Build bijection α : (Unit ⊕ Fin m) ≃ Fin Aᶜ.card sending inl () ↦ j₀ and inr k ↦ index of splitIdx (insert i A) (inr k) in Aᶜ
  let toAc : Fin m → Fin Aᶜ.card := fun k =>
    (Aᶜ.orderIsoOfFin rfl).symm ⟨splitIdx (insert i A) (Sum.inr k), hmem_Ac k⟩
  have htoAc_spec : ∀ k : Fin m, splitIdx A (Sum.inr (toAc k)) = splitIdx (insert i A) (Sum.inr k) := by
    intro k
    change ((Aᶜ.orderIsoOfFin rfl) ((Aᶜ.orderIsoOfFin rfl).symm ⟨splitIdx (insert i A) (Sum.inr k), hmem_Ac k⟩)).1 = _
    rw [OrderIso.apply_symm_apply]
  have htoAc_ne : ∀ k : Fin m, toAc k ≠ j₀ := by
    intro k h
    have := congrArg (fun j => splitIdx A (Sum.inr j)) h
    rw [htoAc_spec k, hj₀] at this
    exact hne_i k this
  let α : (Unit ⊕ Fin m) ≃ Fin Aᶜ.card :=
    { toFun := Sum.elim (fun _ => j₀) toAc
      invFun := fun j =>
        if h : j = j₀ then Sum.inl ()
        else
          have hmem : splitIdx A (Sum.inr j) ∈ (insert i A)ᶜ := by
            rw [Finset.mem_compl, Finset.mem_insert, not_or]
            refine ⟨fun heq => h (Sum.inr.inj ((splitIdx A).injective (heq.trans hj₀.symm))),
              splitIdx_inr_notMem A j⟩
          Sum.inr (((insert i A)ᶜ.orderIsoOfFin rfl).symm ⟨splitIdx A (Sum.inr j), hmem⟩)
      left_inv := fun s => by
        rcases s with ⟨⟩ | k
        · simp
        · dsimp only [Sum.elim]
          rw [dite_eq_right (htoAc_ne k)]
          congr 1
          have h1 : splitIdx A (Sum.inr (toAc k)) = ((insert i A)ᶜ.orderIsoOfFin rfl k).1 := by
            rw [htoAc_spec k]; rfl
          apply ((insert i A)ᶜ.orderIsoOfFin rfl).injective
          rw [OrderIso.apply_symm_apply]
          exact Subtype.ext h1
      right_inv := fun j => by
        by_cases h : j = j₀
        · simp [h]
        · simp only [dite_eq_right h, Sum.elim_inr]
          apply Sum.inr.inj
          apply (splitIdx A).injective
          rw [htoAc_spec]
          change (((insert i A)ᶜ.orderIsoOfFin rfl) (((insert i A)ᶜ.orderIsoOfFin rfl).symm _)).1 = _
          rw [OrderIso.apply_symm_apply] }
  let e1 : (Unit ⊕ Fin m → ℝ) ≃ᵐ Space Aᶜ.card := MeasurableEquiv.piCongrLeft (fun _ => ℝ) α
  let e2 : (Unit → ℝ) × Space m ≃ᵐ (Unit ⊕ Fin m → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Fin m => ℝ)).symm
  let e3 : ℝ × Space m ≃ᵐ (Unit → ℝ) × Space m :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique Unit ℝ).symm (MeasurableEquiv.refl (Space m))
  let e : ℝ × Space m ≃ᵐ Space Aᶜ.card := (e3.trans e2).trans e1
  have hmp_e : MeasurePreserving e (mu1.prod (cubeProb m)) (cubeProb Aᶜ.card) := by
    have h1 : MeasurePreserving e1 (Measure.pi fun _ : Unit ⊕ Fin m => mu1) (cubeProb Aᶜ.card) := by
      rw [← cubeProb_eq_pi Aᶜ.card]
      exact measurePreserving_piCongrLeft (fun _ : Fin Aᶜ.card => mu1) α
    have h2 : MeasurePreserving e2
        ((Measure.pi fun _ : Unit => mu1).prod (cubeProb m))
        (Measure.pi fun _ : Unit ⊕ Fin m => mu1) := by
      rw [← cubeProb_eq_pi m]
      exact (measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ Fin m => mu1)).symm
    have h3 : MeasurePreserving e3 (mu1.prod (cubeProb m))
        ((Measure.pi fun _ : Unit => mu1).prod (cubeProb m)) :=
      (measurePreserving_funUnique (α := Unit) (β := ℝ) mu1).symm.prod (MeasurePreserving.id _)
    exact h1.comp (h2.comp h3)
  -- Pointwise identity relating (splitEquiv (insert i A)).symm and (splitEquiv A).symm ∘ e
  have hpt : ∀ (t : ℝ) (y : Space m),
      (splitEquiv (insert i A)).symm ((splitEquiv (insert i A) (Function.update x i t)).1, y) =
        (splitEquiv A).symm ((splitEquiv A x).1, e (t, y)) := by
    intro t y
    ext k
    rw [splitEquiv_symm_apply, splitEquiv_symm_apply]
    by_cases hkA : k ∈ A
    · have hkIA : k ∈ insert i A := Finset.mem_insert_of_mem hkA
      have hne : k ≠ i := fun h => hi (h ▸ hkA)
      cases hs1 : (splitIdx (insert i A)).symm k with
      | inr j =>
        exfalso
        exact splitIdx_inr_notMem (insert i A) j ((splitIdx_eq_of_symm_eq hs1).symm ▸ hkIA)
      | inl j1 =>
        cases hs2 : (splitIdx A).symm k with
        | inr j =>
          exfalso
          exact splitIdx_inr_notMem A j ((splitIdx_eq_of_symm_eq hs2).symm ▸ hkA)
        | inl j2 =>
          simp only [Sum.elim_inl, splitEquiv_fst_apply]
          rw [splitIdx_eq_of_symm_eq hs1, splitIdx_eq_of_symm_eq hs2, Function.update_of_ne hne]
    · by_cases hki : k = i
      · subst hki
        have hkIA : k ∈ insert k A := Finset.mem_insert_self k A
        cases hs1 : (splitIdx (insert k A)).symm k with
        | inr j =>
          exfalso
          exact splitIdx_inr_notMem (insert k A) j ((splitIdx_eq_of_symm_eq hs1).symm ▸ hkIA)
        | inl j1 =>
          have h1 : splitIdx (insert k A) (Sum.inl j1) = k := splitIdx_eq_of_symm_eq hs1
          have h2 : (splitIdx A).symm k = Sum.inr j₀ := by
            rw [← hj₀, Equiv.symm_apply_apply]
          rw [h2]
          simp only [Sum.elim_inl, Sum.elim_inr, splitEquiv_fst_apply, h1, Function.update_self]
          have he_j0 : e (t, y) j₀ = t := by
            change e1 (e2 (e3 (t, y))) (α (Sum.inl ())) = t
            simp only [e1, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk,
              Equiv.piCongrLeft_apply_apply]
            rfl
          exact he_j0.symm
      · have hkIA : k ∉ insert i A := by simp [hki, hkA]
        cases hs1 : (splitIdx (insert i A)).symm k with
        | inl j =>
          exfalso
          exact hkIA ((splitIdx_eq_of_symm_eq hs1).symm ▸ splitIdx_inl_mem (insert i A) j)
        | inr j1 =>
          have h1 : splitIdx (insert i A) (Sum.inr j1) = k := splitIdx_eq_of_symm_eq hs1
          have h2 : (splitIdx A).symm k = Sum.inr (toAc j1) := by
            rw [← h1, ← htoAc_spec j1, Equiv.symm_apply_apply]
          rw [h2]
          simp only [Sum.elim_inr]
          have he_j1 : e (t, y) (toAc j1) = y j1 := by
            change e1 (e2 (e3 (t, y))) (α (Sum.inr j1)) = y j1
            simp only [e1, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk,
              Equiv.piCongrLeft_apply_apply]
            rfl
          exact he_j1.symm
  -- Apply Fubini + measure-preserving e!
  unfold avgCoord avgSet
  simp_rw [hpt]
  obtain ⟨hfm, B, _, hB⟩ := hf
  have hcomp_m : Measurable (fun p : ℝ × Space m =>
      f ((splitEquiv A).symm ((splitEquiv A x).1, e p))) :=
    hfm.comp ((splitEquiv A).symm.measurable.comp (measurable_const.prodMk e.measurable))
  have hint_prod : Integrable (fun p : ℝ × Space m =>
      f ((splitEquiv A).symm ((splitEquiv A x).1, e p))) (mu1.prod (cubeProb m)) :=
    Integrable.of_bound hcomp_m.aestronglyMeasurable B
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hB _)
  rw [← integral_prod _ hint_prod]
  exact hmp_e.integral_comp' (g := fun z : Space Aᶜ.card =>
    f ((splitEquiv A).symm ((splitEquiv A x).1, z)))

private lemma condExpMask_eq_avgSet {n : ℕ} (k : ℕ) (hk : k ≤ n) (J : Finset (Fin n))
    {f : Space n → ℝ} (hf : BoundedMeas f) :
    condExpMask k hk J f = avgSet (J ∪ Finset.univ.filter (fun i : Fin n => k ≤ i.1)) f := by
  induction k with
  | zero =>
    ext x
    have huniv : J ∪ Finset.univ.filter (fun i : Fin n => 0 ≤ i.1) = Finset.univ := by
      ext i; simp
    rw [huniv, avgSet_univ]; rfl
  | succ k ih =>
    let idx : Fin n := ⟨k, hk⟩
    let Ak : Finset (Fin n) := J ∪ Finset.univ.filter (fun i : Fin n => k ≤ i.1)
    let Ak1 : Finset (Fin n) := J ∪ Finset.univ.filter (fun i : Fin n => k + 1 ≤ i.1)
    by_cases hmem : idx ∈ J
    · have hAk_eq : Ak = Ak1 := by
        ext i; simp only [Ak, Ak1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (hiJ | hge)
          · exact Or.inl hiJ
          · rcases Nat.eq_or_lt_of_le hge with heq | hlt
            · have hidx_eq : i = idx := Fin.ext heq.symm
              exact Or.inl (hidx_eq ▸ hmem)
            · exact Or.inr hlt
        · rintro (hiJ | hge)
          · exact Or.inl hiJ
          · exact Or.inr (Nat.le_of_succ_le hge)
      simp only [condExpMask, idx, hmem, ↓reduceIte]
      rw [ih (Nat.le_of_succ_le hk)]
      exact congrArg (fun S => avgSet S f) hAk_eq
    · have hnot : idx ∉ Ak1 := by
        simp only [Ak1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, idx]
        push Not; exact ⟨hmem, by omega⟩
      have hAk_eq : Ak = insert idx Ak1 := by
        ext i; simp only [Ak, Ak1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, idx]
        constructor
        · rintro (hiJ | hge)
          · exact Or.inr (Or.inl hiJ)
          · rcases Nat.eq_or_lt_of_le hge with heq | hlt
            · exact Or.inl (Fin.ext heq.symm)
            · exact Or.inr (Or.inr hlt)
        · rintro (rfl | hiJ | hge)
          · exact Or.inr le_rfl
          · exact Or.inl hiJ
          · exact Or.inr (Nat.le_of_succ_le hge)
      simp only [condExpMask, idx, hmem, ↓reduceIte]
      rw [ih (Nat.le_of_succ_le hk)]
      change avgCoord idx (avgSet Ak f) = avgSet Ak1 f
      rw [hAk_eq]
      exact funext fun x => avgCoord_avgSet hnot hf x

/-- Helper: relate `R_J K {i}` to `condMissingProb K i` via the 1D equivalence `e1`. -/
private lemma R_J_singleton_eq_condMissingProb {m : ℕ} (K : Set (Space (m + 1))) (i : Fin (m + 1)) :
    let hcard1 : ({i} : Finset (Fin (m + 1))).card = 1 := Finset.card_singleton i
    let e1 : Space ({i} : Finset (Fin (m + 1))).card ≃ᵐ ℝ :=
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr hcard1)).trans
        (MeasurableEquiv.funUnique (Fin 1) ℝ)
    MeasurePreserving e1 (cubeProb ({i} : Finset (Fin (m + 1))).card) mu1 ∧
    ∀ x : Space ({i} : Finset (Fin (m + 1))).card, R_J K {i} x = condMissingProb K i (e1 x) := by
  have := mu1_isProbabilityMeasure
  have hcard1 : ({i} : Finset (Fin (m + 1))).card = 1 := Finset.card_singleton i
  let e1 : Space ({i} : Finset (Fin (m + 1))).card ≃ᵐ ℝ :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr hcard1)).trans
      (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp1 : MeasurePreserving e1 (cubeProb ({i} : Finset (Fin (m + 1))).card) mu1 := by
    have ha : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr hcard1))
        (cubeProb ({i} : Finset (Fin (m + 1))).card) (cubeProb 1) := by
      rw [← cubeProb_eq_pi, ← cubeProb_eq_pi]
      exact measurePreserving_piCongrLeft (fun _ => mu1) (finCongr hcard1)
    have hb : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) (cubeProb 1) mu1 := by
      rw [← cubeProb_eq_pi]
      exact measurePreserving_funUnique (α := Fin 1) (β := ℝ) mu1
    exact hb.comp ha
  have he1_val : ∀ x : Space ({i} : Finset (Fin (m + 1))).card, e1 x = x ⟨0, by omega⟩ := by
    intro x
    change (Equiv.piCongrLeft (fun _ => ℝ) (finCongr hcard1) x) 0 = x ⟨0, by omega⟩
    rw [Equiv.piCongrLeft_apply_eq_cast]
    exact congrArg x (Fin.ext (by simp [finCongr]))
  refine ⟨hmp1, fun x => ?_⟩
  rw [he1_val x]
  unfold R_J missingFrac volFrac vol condMissingProb
  have hc2 : ({i} : Finset (Fin (m + 1)))ᶜ.card = m := by
    have h : ({i} : Finset (Fin (m + 1))).card + ({i} : Finset (Fin (m + 1)))ᶜ.card = m + 1 := by
      simpa using Finset.card_add_card_compl ({i} : Finset (Fin (m + 1)))
    rw [hcard1] at h; omega
  rw [show (2 : ℝ) ^ ({i} : Finset (Fin (m + 1)))ᶜ.card = (2 : ℝ) ^ m by rw [hc2],
    Nat.add_sub_cancel]
  congr 2
  let idx : Fin ({i} : Finset (Fin (m + 1)))ᶜ.card ≃ {j : Fin (m + 1) // j ≠ i} :=
    { toFun := fun j => ⟨splitIdx {i} (Sum.inr j), by
        have h := splitIdx_inr_notMem {i} j; simpa using h⟩
      invFun := fun j =>
        (({i} : Finset (Fin (m + 1)))ᶜ.orderIsoOfFin rfl).symm
          ⟨j.1, Finset.mem_compl.mpr (by simpa using j.2)⟩
      left_inv := fun j => by
        apply (({i} : Finset (Fin (m + 1)))ᶜ.orderIsoOfFin rfl).injective
        rw [OrderIso.apply_symm_apply]; rfl
      right_inv := fun j => Subtype.ext (by
        change ((({i} : Finset (Fin (m + 1)))ᶜ.orderIsoOfFin rfl)
          ((({i} : Finset (Fin (m + 1)))ᶜ.orderIsoOfFin rfl).symm _)).1 = j.1
        rw [OrderIso.apply_symm_apply]) }
  let e2 : Space ({i} : Finset (Fin (m + 1)))ᶜ.card ≃ᵐ ({j : Fin (m + 1) // j ≠ i} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) idx
  have hmp2 : MeasurePreserving e2 volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) idx
  have hpre : sectionSet K {i} x = e2 ⁻¹' coordSlice K i (x ⟨0, by omega⟩) := by
    ext y; simp only [sectionSet, coordSlice, mem_ofPred_eq, mem_preimage]
    have hvec : insertCoord i (x ⟨0, by omega⟩) (e2 y) = (splitEquiv {i}).symm (x, y) := by
      ext k; rw [splitEquiv_symm_apply]
      by_cases hki : k = i
      · subst hki; simp only [insertCoord, ↓reduceDIte]
        cases hs : (splitIdx {k}).symm k with
        | inl j =>
          simp only [Sum.elim_inl]
          exact congrArg x (Fin.ext (by dsimp only; omega))
        | inr j =>
          exfalso
          exact splitIdx_inr_notMem {k} j ((splitIdx_eq_of_symm_eq hs).symm ▸ Finset.mem_singleton_self k)
      · simp only [insertCoord, dite_eq_right hki]
        cases hs : (splitIdx {i}).symm k with
        | inl j =>
          exfalso
          exact hki (Finset.mem_singleton.mp ((splitIdx_eq_of_symm_eq hs).symm ▸ splitIdx_inl_mem {i} j))
        | inr j =>
          have hk_eq : splitIdx {i} (Sum.inr j) = k := splitIdx_eq_of_symm_eq hs
          simp only [Sum.elim_inr]
          have hinv : idx.symm ⟨k, hki⟩ = j := by
            apply idx.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext hk_eq.symm
          simp [e2, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, hinv]
    rw [hvec]
  rw [Measure.real, Measure.real, hpre, hmp2.measure_preimage_emb e2.measurableEmbedding]

/-- Helper: for closed `K ⊆ cube (m + 1)`, if `condMissingProb K i t ≤ τ` a.e. on `[-1, 1]`,
then `missingFrac K ≤ τ`. -/
private lemma missingFrac_le_of_condMissingProb_le {m : ℕ} {K : Set (Space (m + 1))}
    (hKcl : IsClosed K) (hKsub : K ⊆ cube (m + 1)) (i : Fin (m + 1)) {τ : ℝ}
    (hcond : ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)), condMissingProb K i t ≤ τ) :
    missingFrac K ≤ τ := by
  have hcard1 : ({i} : Finset (Fin (m + 1))).card = 1 := Finset.card_singleton i
  let e1 : Space ({i} : Finset (Fin (m + 1))).card ≃ᵐ ℝ :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr hcard1)).trans
      (MeasurableEquiv.funUnique (Fin 1) ℝ)
  obtain ⟨hmp1, hRi⟩ := R_J_singleton_eq_condMissingProb K i
  have havg : (∫ t in Icc (-1 : ℝ) 1, condMissingProb K i t) / 2 = missingFrac K := by
    have h := (R_J_measurable_and_bounds hKcl hKsub {i}).2.2
    rw [show R_J K {i} = fun x => condMissingProb K i (e1 x) from funext hRi,
      hmp1.integral_comp' (g := condMissingProb K i), integral_mu1_eq] at h
    exact h
  have hcond_eq : ∀ t : ℝ, condMissingProb K i t = R_J K {i} (e1.symm t) := fun t => by
    rw [hRi (e1.symm t), MeasurableEquiv.apply_symm_apply]
  have hRm := (R_J_measurable_and_bounds hKcl hKsub {i}).1
  have hRbd := (R_J_measurable_and_bounds hKcl hKsub {i}).2.1
  have : IsFiniteMeasure (volume.restrict (Icc (-1 : ℝ) 1)) :=
    ⟨by simp⟩
  have hint : IntegrableOn (condMissingProb K i) (Icc (-1 : ℝ) 1) volume := by
    refine Integrable.of_bound
      ((show condMissingProb K i = fun t => R_J K {i} (e1.symm t) from funext hcond_eq) ▸
        (hRm.comp e1.symm.measurable).aestronglyMeasurable)
      1 (Eventually.of_forall fun t => ?_)
    rw [hcond_eq t, Real.norm_eq_abs, abs_of_nonneg (hRbd _).1]
    exact (hRbd _).2
  have hle : (∫ t in Icc (-1 : ℝ) 1, condMissingProb K i t) ≤ ∫ _t in Icc (-1 : ℝ) 1, τ :=
    integral_mono_ae hint (integrableOn_const (C := τ) (hs := by simp)) hcond
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc] at hle
  norm_num at hle
  linarith

/-- Estimate 2 (`eq:random2`): second moment of `R_J` via ANOVA + `CentroidMove.lem_centroid`. -/
private lemma estimate_random2 (hG : Inputs.Goel278G) :
    ∃ (C_T2 C_L2 τ_var : ℝ), 0 < C_T2 ∧ 0 < C_L2 ∧ 0 < τ_var ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)),
        IsClosed K → Convex ℝ K → K ⊆ cube n →
        0 < missingFrac K →
        ∀ (τ : ℝ), 0 < τ → τ ≤ τ_var →
        (∀ i : Fin n, ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
          condMissingProb K i t ≤ τ) →
        ∀ (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
        (∑ J : Finset (Fin n), binomWeight θ J *
          ∫ x : Space J.card, (R_J K J x) ^ 2 ∂(cubeProb J.card)) ≤
          (missingFrac K) ^ 2 +
            θ * (C_T2 * τ * missingTrace K +
              C_L2 * (missingFrac K) ^ 2 * Real.log (Real.exp 1 / missingFrac K)) +
            θ ^ 2 * missingFrac K := by
  obtain ⟨B₀, C_cent, hB₀, hC_cent, hcent⟩ := CentroidMove.lem_centroid hG
  obtain ⟨_, hcent_eps⟩ := hcent B₀ le_rfl
  obtain ⟨τ₀, hτ₀, hcent_half⟩ := hcent_eps 1 zero_lt_one
  obtain ⟨C_m, hCm, hcent_log⟩ := sqNorm_retainedCentroid_le_log
  let τ_var : ℝ := min τ₀ (1 / 2)
  let C_T2 : ℝ := C_cent
  let C_L2 : ℝ := C_cent * (B₀ * C_m + 2 * C_m)
  have hτ_var : 0 < τ_var := lt_min hτ₀ (by norm_num)
  have hC_T2 : 0 < C_T2 := hC_cent
  have hC_L2 : 0 < C_L2 := by positivity
  refine ⟨C_T2, C_L2, τ_var, hC_T2, hC_L2, hτ_var,
    fun n hn K hKcl hKc hKsub ha0 τ hτ0 hτ_le hcond θ hθ0 hθ1 => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let M : Space (m + 1) → ℝ := Kᶜ.indicator (fun _ => (1 : ℝ))
  have hM : BoundedMeas M :=
    ⟨measurable_const.indicator hKcl.measurableSet.compl, 1, zero_le_one, fun x => by
      by_cases hx : x ∈ K <;> simp [M, hx]⟩
  let anova : Finset (Fin (m + 1)) → Space (m + 1) → ℝ :=
    fun S => applyMask (m + 1) le_rfl (fun i => decide (i ∈ S)) M
  let σ2 : Finset (Fin (m + 1)) → ℝ :=
    fun S => ∫ z, (anova S z) ^ 2 ∂(cubeProb (m + 1))
  have hσ2_nn : ∀ S, 0 ≤ σ2 S := fun S => integral_nonneg fun _ => sq_nonneg _
  have hanova_bm : ∀ S, BoundedMeas (anova S) := fun S => hM.applyMask (m + 1) le_rfl _
  -- Step A: For every J, condExpMask (m+1) J M = avgSet J M, and ∫ (R_J)^2 = ∑_{S ⊆ J} σ2 S
  have hcond_eq_avg : ∀ J : Finset (Fin (m + 1)),
      condExpMask (m + 1) le_rfl J M = avgSet J M := by
    intro J
    have h := condExpMask_eq_avgSet (m + 1) le_rfl J hM
    have hfilt : Finset.univ.filter (fun i : Fin (m + 1) => m + 1 ≤ i.1) = ∅ := by
      ext i; simp; omega
    rw [hfilt, Finset.union_empty] at h
    exact h
  have havg_eq_R : ∀ (J : Finset (Fin (m + 1))) (z : Space (m + 1)),
      avgSet J M z = R_J K J (splitEquiv J z).1 := fun J z =>
    (R_J_eq_integral_clean hKcl hKsub J (splitEquiv J z).1).symm
  have hJ_lift : ∀ J : Finset (Fin (m + 1)),
      (∫ x : Space J.card, (R_J K J x) ^ 2 ∂(cubeProb J.card)) =
        ∫ z : Space (m + 1), (condExpMask (m + 1) le_rfl J M z) ^ 2 ∂(cubeProb (m + 1)) := by
    intro J
    have := cubeProb_isProbabilityMeasure J.card
    have := cubeProb_isProbabilityMeasure Jᶜ.card
    simp_rw [hcond_eq_avg J, havg_eq_R J]
    have hmp := splitEquiv_measurePreserving_cubeProb J
    have h1 := (hmp.integral_comp' (g := fun p : Space J.card × Space Jᶜ.card => (R_J K J p.1) ^ 2)).symm
    rw [← h1]
    obtain ⟨hRm, hRbd, _⟩ := R_J_measurable_and_bounds hKcl hKsub J
    have hint : Integrable (fun p : Space J.card × Space Jᶜ.card => (R_J K J p.1) ^ 2)
        ((cubeProb J.card).prod (cubeProb Jᶜ.card)) :=
      Integrable.of_bound ((hRm.comp measurable_fst).pow_const 2).aestronglyMeasurable 1
        (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hb := hRbd p.1; nlinarith)
    rw [integral_prod _ hint]
    simp [integral_const, probReal_univ]
  have hJ_sq : ∀ J : Finset (Fin (m + 1)),
      (∫ x : Space J.card, (R_J K J x) ^ 2 ∂(cubeProb J.card)) =
        ∑ S ∈ J.powerset, σ2 S := by
    intro J
    rw [hJ_lift J]
    -- Expand (∑_{S ⊆ J} anova S z)^2 and use orthogonality!
    have hexp : ∀ z : Space (m + 1),
        (condExpMask (m + 1) le_rfl J M z) ^ 2 =
          ∑ S₁ ∈ J.powerset, ∑ S₂ ∈ J.powerset, anova S₁ z * anova S₂ z := by
      intro z
      have hsum := condExpMask_eq_sum_applyMask (m + 1) le_rfl J hM z
      have hfilt : J.filter (fun i : Fin (m + 1) => i.1 < m + 1) = J := by
        ext i; simp; exact fun _ => Nat.le_of_lt_succ i.2
      rw [hfilt] at hsum
      rw [hsum, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S₁ _ => Finset.mul_sum _ _ _
    simp_rw [hexp]
    rw [integral_finset_sum_local J.powerset _ fun S₁ _ =>
      integrable_finset_sum_local J.powerset _ fun S₂ _ =>
        ((hanova_bm S₁).mul (hanova_bm S₂)).integrable]
    refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
    rw [integral_finset_sum_local J.powerset _ fun S₂ _ =>
      ((hanova_bm S₁).mul (hanova_bm S₂)).integrable]
    rw [Finset.sum_eq_single S₁]
    · simp only [σ2, sq]
    · intro S₂ _ hne
      have hdiff : ∃ j : Fin (m + 1), j.1 < m + 1 ∧ decide (j ∈ S₁) ≠ decide (j ∈ S₂) := by
        by_contra hall; push Not at hall
        apply hne; ext j
        have := hall j j.2
        simp only [decide_eq_decide] at this
        exact this.symm
      exact applyMask_orth (m + 1) le_rfl hdiff hM hM
    · intro h; exact (h hS₁).elim
  -- Step B: Special cases: ∑_S σ2 S = a, σ2 ∅ = a^2, σ2 {i} = Var(r_i)
  have hsum_all : (∑ S : Finset (Fin (m + 1)), σ2 S) = missingFrac K := by
    have h := hJ_sq Finset.univ
    have hpow : (Finset.univ : Finset (Fin (m + 1))).powerset = Finset.univ := by
      ext S; simp
    rw [hpow] at h
    rw [← h, hJ_lift Finset.univ, hcond_eq_avg Finset.univ]
    have hM2 : (fun z : Space (m + 1) => (avgSet Finset.univ M z) ^ 2) = M := by
      ext z; rw [avgSet_univ]
      by_cases hz : z ∈ K <;> simp [M, hz]
    rw [hM2]
    exact integral_compl_indicator_one_eq_missingFrac hKcl.measurableSet hKsub
  have hσ2_empty : σ2 ∅ = (missingFrac K) ^ 2 := by
    have h := hJ_sq ∅
    simp only [Finset.powerset_empty, Finset.sum_singleton] at h
    rw [← h]
    have := cubeProb_isProbabilityMeasure (∅ : Finset (Fin (m + 1))).card
    have hR0 : ∀ x : Space (∅ : Finset (Fin (m + 1))).card, R_J K ∅ x = missingFrac K := by
      intro x
      have havg := (R_J_measurable_and_bounds hKcl hKsub ∅).2.2
      have hcard0 : (∅ : Finset (Fin (m + 1))).card = 0 := Finset.card_empty
      have hconst : ∀ y : Space (∅ : Finset (Fin (m + 1))).card, R_J K ∅ y = R_J K ∅ x := by
        intro y; congr 1; ext j; exact Fin.elim0 (hcard0 ▸ j)
      simp_rw [hconst, integral_const, probReal_univ, one_smul] at havg
      exact havg
    simp_rw [hR0, integral_const, probReal_univ, one_smul]
  have hσ2_single : ∀ i : Fin (m + 1),
      σ2 {i} = (∫ t in Icc (-1 : ℝ) 1, (condMissingProb K i t - missingFrac K) ^ 2) / 2 := by
    intro i
    have := mu1_isProbabilityMeasure
    have h1 := hJ_sq {i}
    have hpow : ({i} : Finset (Fin (m + 1))).powerset = {∅, {i}} := by
      ext S; simp [Finset.subset_singleton_iff]
    rw [hpow, Finset.sum_pair (Finset.singleton_nonempty i).ne_empty.symm] at h1
    have hcard1 : ({i} : Finset (Fin (m + 1))).card = 1 := Finset.card_singleton i
    let e1 : Space ({i} : Finset (Fin (m + 1))).card ≃ᵐ ℝ :=
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr hcard1)).trans
        (MeasurableEquiv.funUnique (Fin 1) ℝ)
    obtain ⟨hmp1, hRi⟩ := R_J_singleton_eq_condMissingProb K i
    have hR_comp : (fun x : Space ({i} : Finset (Fin (m + 1))).card => R_J K {i} x) =
        fun x => condMissingProb K i (e1 x) := funext hRi
    have havg1 : (∫ t, condMissingProb K i t ∂mu1) = missingFrac K := by
      have h := (R_J_measurable_and_bounds hKcl hKsub {i}).2.2
      rw [hR_comp, hmp1.integral_comp' (g := condMissingProb K i)] at h
      exact h
    have hsq1 : (∫ t, (condMissingProb K i t) ^ 2 ∂mu1) = σ2 ∅ + σ2 {i} := by
      rw [← h1]
      have hcomp2 : (fun x : Space ({i} : Finset (Fin (m + 1))).card => (R_J K {i} x) ^ 2) =
          fun x => (condMissingProb K i (e1 x)) ^ 2 := by
        ext x; rw [hRi x]
      rw [hcomp2, hmp1.integral_comp' (g := fun t => (condMissingProb K i t) ^ 2)]
    -- Variance identity: ∫ (r - a)^2 = ∫ r^2 - a^2
    have hr_m : Measurable (condMissingProb K i) := by
      have hRm := (R_J_measurable_and_bounds hKcl hKsub {i}).1
      have hinv : condMissingProb K i = fun t => R_J K {i} (e1.symm t) := by
        ext t; rw [hRi (e1.symm t), MeasurableEquiv.apply_symm_apply]
      rw [hinv]; exact hRm.comp e1.symm.measurable
    have hr_bd : ∀ t : ℝ, 0 ≤ condMissingProb K i t ∧ condMissingProb K i t ≤ 1 := by
      intro t
      have hinv : condMissingProb K i t = R_J K {i} (e1.symm t) := by
        rw [hRi (e1.symm t), MeasurableEquiv.apply_symm_apply]
      rw [hinv]; exact (R_J_measurable_and_bounds hKcl hKsub {i}).2.1 (e1.symm t)
    have hr_int : Integrable (condMissingProb K i) mu1 :=
      Integrable.of_bound hr_m.aestronglyMeasurable 1 (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hr_bd t).1]; exact (hr_bd t).2)
    have hr2_int : Integrable (fun t => (condMissingProb K i t) ^ 2) mu1 :=
      Integrable.of_bound (hr_m.pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [hr_bd t])
    rw [← integral_mu1_eq]
    have hexp : (fun t : ℝ => (condMissingProb K i t - missingFrac K) ^ 2) =
        fun t => (condMissingProb K i t) ^ 2 - (2 * missingFrac K) * condMissingProb K i t +
          (missingFrac K) ^ 2 := by ext t; ring
    have hsub_int : Integrable (fun t : ℝ =>
        (condMissingProb K i t) ^ 2 - (2 * missingFrac K) * condMissingProb K i t) mu1 :=
      hr2_int.sub (hr_int.const_mul _)
    rw [hexp, integral_add hsub_int (integrable_const _),
      integral_sub hr2_int (hr_int.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul, havg1, hsq1, hσ2_empty]
    ring
  -- Step C: Sum over J with weights binomWeight θ J
  have hsum_J : (∑ J : Finset (Fin (m + 1)), binomWeight θ J *
      ∫ x : Space J.card, (R_J K J x) ^ 2 ∂(cubeProb J.card)) =
      ∑ S : Finset (Fin (m + 1)), θ ^ S.card * σ2 S := by
    simp_rw [hJ_sq, Finset.mul_sum]
    have hrew : ∀ J : Finset (Fin (m + 1)),
        (∑ S ∈ J.powerset, binomWeight θ J * σ2 S) =
          ∑ S : Finset (Fin (m + 1)), if S ⊆ J then binomWeight θ J * σ2 S else 0 := by
      intro J
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hite : ∀ J : Finset (Fin (m + 1)),
        (if S ⊆ J then binomWeight θ J * σ2 S else 0) =
          (if S ⊆ J then binomWeight θ J else 0) * σ2 S := by
      intro J; split_ifs <;> ring
    simp_rw [hite, ← Finset.sum_mul, sum_binomWeight_superset]
  -- Split ∑ S, θ^|S| * σ2 S into |S| = 0, |S| = 1, |S| ≥ 2
  have hsplit_S : (∑ S : Finset (Fin (m + 1)), θ ^ S.card * σ2 S) ≤
      σ2 ∅ + θ * (∑ i : Fin (m + 1), σ2 {i}) + θ ^ 2 * (∑ S : Finset (Fin (m + 1)), σ2 S) := by
    let singletons : Finset (Finset (Fin (m + 1))) := Finset.univ.image (fun i => ({i} : Finset _))
    have hterm_le : ∀ S : Finset (Fin (m + 1)),
        θ ^ S.card * σ2 S ≤
          (if S = ∅ then σ2 ∅ else 0) +
          (if S ∈ singletons then θ * σ2 S else 0) +
          θ ^ 2 * σ2 S := by
      intro S
      by_cases h0 : S = ∅
      · subst h0
        have hns : (∅ : Finset (Fin (m + 1))) ∉ singletons := by
          simp [singletons]
        simp only [Finset.card_empty, pow_zero, one_mul, ↓reduceIte, hns, add_zero]
        nlinarith [sq_nonneg θ, hσ2_nn ∅]
      · by_cases h1 : S ∈ singletons
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          simp only [h0, h1, ↓reduceIte, Finset.card_singleton, pow_one, zero_add]
          nlinarith [sq_nonneg θ, hσ2_nn {i}]
        · have hge2 : 2 ≤ S.card := by
            have hne0 : S.card ≠ 0 := fun hc => h0 (Finset.card_eq_zero.mp hc)
            have hne1 : S.card ≠ 1 := fun hc => by
              obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
              exact h1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
            omega
          simp only [h0, h1, ↓reduceIte, zero_add]
          have hpow_le : θ ^ S.card ≤ θ ^ 2 :=
            pow_le_pow_of_le_one hθ0 hθ1 hge2
          exact mul_le_mul_of_nonneg_right hpow_le (hσ2_nn S)
    calc (∑ S : Finset (Fin (m + 1)), θ ^ S.card * σ2 S)
        ≤ ∑ S : Finset (Fin (m + 1)),
            ((if S = ∅ then σ2 ∅ else 0) +
             (if S ∈ singletons then θ * σ2 S else 0) +
             θ ^ 2 * σ2 S) := Finset.sum_le_sum fun S _ => hterm_le S
      _ = (∑ S : Finset (Fin (m + 1)), if S = ∅ then σ2 ∅ else 0) +
          (∑ S : Finset (Fin (m + 1)), if S ∈ singletons then θ * σ2 S else 0) +
          (∑ S : Finset (Fin (m + 1)), θ ^ 2 * σ2 S) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = σ2 ∅ + θ * (∑ i : Fin (m + 1), σ2 {i}) + θ ^ 2 * (∑ S : Finset (Fin (m + 1)), σ2 S) := by
          rw [Finset.sum_ite_eq' Finset.univ ∅ (fun _ => σ2 ∅), ite_eq_left (Finset.mem_univ _),
            ← Finset.mul_sum]
          congr 1; congr 1
          rw [← Finset.sum_filter,
            show Finset.univ.filter (· ∈ singletons) = singletons by ext S; simp,
            Finset.sum_image (fun i _ j _ h => Finset.singleton_injective h),
            ← Finset.mul_sum]
  -- Step D: Plug in CentroidMove.lem_centroid and centroid log bound!
  have hτ_le_τ0 : τ ≤ τ₀ := hτ_le.trans (min_le_left _ _)
  have hτ_le_half : τ ≤ 1 / 2 := hτ_le.trans (min_le_right _ _)
  have ha_le_τ : missingFrac K ≤ τ := missingFrac_le_of_condMissingProb_le hKcl hKsub 0 (hcond 0)
  have ha_le_half : missingFrac K ≤ 1 / 2 := ha_le_τ.trans hτ_le_half
  have hvar := (hcent_half m K hKc hKsub τ hτ0 hτ_le_τ0 hcond).2
  have hcm := hcent_log (m + 1) (by omega) K hKc hKsub ha0 ha_le_half
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 / missingFrac K) := by
    apply Real.log_nonneg
    rw [one_le_div ha0]
    exact le_trans (by linarith) (Real.one_le_exp zero_le_one)
  have hvar_bound : (∑ i : Fin (m + 1), σ2 {i}) ≤
      C_T2 * τ * missingTrace K +
        C_L2 * (missingFrac K) ^ 2 * Real.log (Real.exp 1 / missingFrac K) := by
    simp_rw [hσ2_single]
    have hH : FaceStrips.correctedTrace B₀ K =
        missingTrace K + B₀ * (volFrac K * sqNorm (FaceStrips.retainedCentroid K)) := by
      unfold FaceStrips.correctedTrace; ring
    rw [hH] at hvar
    have hτ1 : τ ≤ 1 := by linarith
    have h1 : τ * (B₀ * (volFrac K * sqNorm (FaceStrips.retainedCentroid K))) ≤
        B₀ * C_m * (missingFrac K) ^ 2 * Real.log (Real.exp 1 / missingFrac K) := by
      have haa : volFrac K * sqNorm (FaceStrips.retainedCentroid K) ≤
          C_m * (missingFrac K) ^ 2 * Real.log (Real.exp 1 / missingFrac K) := hcm.1
      have hnn : 0 ≤ B₀ * (C_m * (missingFrac K) ^ 2 * Real.log (Real.exp 1 / missingFrac K)) :=
        by positivity
      calc τ * (B₀ * (volFrac K * sqNorm (FaceStrips.retainedCentroid K)))
          ≤ τ * (B₀ * (C_m * (missingFrac K) ^ 2 * Real.log (Real.exp 1 / missingFrac K))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haa hB₀.le) hτ0.le
        _ ≤ 1 * (B₀ * (C_m * (missingFrac K) ^ 2 * Real.log (Real.exp 1 / missingFrac K))) :=
            mul_le_mul_of_nonneg_right hτ1 hnn
        _ = B₀ * C_m * (missingFrac K) ^ 2 * Real.log (Real.exp 1 / missingFrac K) := by ring
    have h2 : τ * missingTrace K + τ * (B₀ * (volFrac K * sqNorm (FaceStrips.retainedCentroid K))) +
        sqNorm (FaceStrips.retainedCentroid K) ≤
        τ * missingTrace K + (B₀ * C_m + 2 * C_m) * (missingFrac K) ^ 2 * Real.log (Real.exp 1 / missingFrac K) := by
      linarith [hcm.2]
    have h3 : C_cent * (τ * (missingTrace K + B₀ * (volFrac K * sqNorm (FaceStrips.retainedCentroid K))) +
          sqNorm (FaceStrips.retainedCentroid K)) ≤
        C_cent * (τ * missingTrace K +
          (B₀ * C_m + 2 * C_m) * (missingFrac K) ^ 2 * Real.log (Real.exp 1 / missingFrac K)) :=
      mul_le_mul_of_nonneg_left (by linarith) hC_cent.le
    dsimp only [C_T2, C_L2]
    linarith
  rw [hsum_J]
  have h4 := hsplit_S
  rw [hσ2_empty, hsum_all] at h4
  have h5 := mul_le_mul_of_nonneg_left hvar_bound hθ0
  linarith

/-! ### Section 7: Estimate 3 (`eq:random3`) — projected level sets and truncated log-concavity -/

/-- Elementary weighted AM-GM inequality: `(u - c)^(1-t) * (v - c)^t + c ≤ u^(1-t) * v^t`
for `0 < c < u, v` and `0 < t < 1`. -/
private lemma rpow_sub_const_add_le {c u v t : ℝ}
    (hc0 : 0 < c) (hcu : c < u) (hcv : c < v) (ht0 : 0 < t) (ht1 : t < 1) :
    (u - c) ^ (1 - t) * (v - c) ^ t + c ≤ u ^ (1 - t) * v ^ t := by
  have hu0 : 0 < u := lt_trans hc0 hcu
  have hv0 : 0 < v := lt_trans hc0 hcv
  have h1t : 0 < 1 - t := by linarith
  have h1 := Real.geom_mean_le_arith_mean2_weighted h1t.le ht0.le
    (div_nonneg (by linarith : 0 ≤ u - c) hu0.le)
    (div_nonneg (by linarith : 0 ≤ v - c) hv0.le) (by ring)
  have h2 := Real.geom_mean_le_arith_mean2_weighted h1t.le ht0.le
    (div_nonneg hc0.le hu0.le) (div_nonneg hc0.le hv0.le) (by ring)
  have hsum : ((u - c) / u) ^ (1 - t) * ((v - c) / v) ^ t +
      (c / u) ^ (1 - t) * (c / v) ^ t ≤ 1 := by
    have hcomb : (1 - t) * ((u - c) / u) + t * ((v - c) / v) +
        ((1 - t) * (c / u) + t * (c / v)) = 1 := by
      field_simp [hu0.ne', hv0.ne']; ring
    linarith
  have hden : 0 < u ^ (1 - t) * v ^ t :=
    mul_pos (Real.rpow_pos_of_pos hu0 _) (Real.rpow_pos_of_pos hv0 _)
  have hmul := mul_le_mul_of_nonneg_right hsum hden.le
  rw [one_mul, add_mul] at hmul
  have hterm1 : ((u - c) / u) ^ (1 - t) * ((v - c) / v) ^ t * (u ^ (1 - t) * v ^ t) =
      (u - c) ^ (1 - t) * (v - c) ^ t := by
    rw [Real.div_rpow (by linarith) hu0.le, Real.div_rpow (by linarith) hv0.le]
    have hup : u ^ (1 - t) ≠ 0 := (Real.rpow_pos_of_pos hu0 _).ne'
    have hvp : v ^ t ≠ 0 := (Real.rpow_pos_of_pos hv0 _).ne'
    field_simp [hup, hvp]
  have hterm2 : (c / u) ^ (1 - t) * (c / v) ^ t * (u ^ (1 - t) * v ^ t) = c := by
    rw [Real.div_rpow hc0.le hu0.le, Real.div_rpow hc0.le hv0.le]
    have hup : u ^ (1 - t) ≠ 0 := (Real.rpow_pos_of_pos hu0 _).ne'
    have hvp : v ^ t ≠ 0 := (Real.rpow_pos_of_pos hv0 _).ne'
    have hcp : c ^ (1 - t) * c ^ t = c := by
      rw [← Real.rpow_add hc0, show (1 - t) + t = 1 by ring, Real.rpow_one]
    calc c ^ (1 - t) / u ^ (1 - t) * (c ^ t / v ^ t) * (u ^ (1 - t) * v ^ t)
        = c ^ (1 - t) * c ^ t := by field_simp [hup, hvp]
      _ = c := hcp
  linarith

/-- Log-concavity of `q x = 1 - R_J K J x` on `cube J.card` via Prékopa–Leindler. -/
private lemma one_sub_R_J_logConcave {n : ℕ} {K : Set (Space n)}
    (hKcl : IsClosed K) (hKc : Convex ℝ K) (hKsub : K ⊆ cube n)
    (J : Finset (Fin n)) :
    ∀ x ∈ cube J.card, ∀ y ∈ cube J.card, ∀ t : ℝ, 0 < t → t < 1 →
      (1 - R_J K J x) ^ (1 - t) * (1 - R_J K J y) ^ t ≤
        1 - R_J K J ((1 - t) • x + t • y) := by
  intro x _ y _ t ht0 ht1
  have h1t : 0 < 1 - t := by linarith
  have hq : ∀ u : Space J.card, 1 - R_J K J u = volFrac (sectionSet K J u) := fun u => by
    unfold R_J missingFrac; ring
  simp_rw [hq]
  set m := Jᶜ.card
  let S₁ := sectionSet K J x
  let S₂ := sectionSet K J y
  let S₃ := sectionSet K J ((1 - t) • x + t • y)
  have hS₁ := sectionSet_properties hKcl hKc hKsub J x
  have hS₂ := sectionSet_properties hKcl hKc hKsub J y
  have hS₃ := sectionSet_properties hKcl hKc hKsub J ((1 - t) • x + t • y)
  let φ₁ : Space m → ℝ≥0∞ := S₁.indicator (fun _ => 1)
  let φ₂ : Space m → ℝ≥0∞ := S₂.indicator (fun _ => 1)
  let φ₃ : Space m → ℝ≥0∞ := S₃.indicator (fun _ => 1)
  have hPL := PDE.PrekopaLeindlerProof.ennreal_vec m h1t (by linarith : 1 - t < 1)
    (f := φ₁) (g := φ₂) (k := φ₃)
    (measurable_const.indicator hS₁.1.measurableSet)
    (measurable_const.indicator hS₂.1.measurableSet)
    (measurable_const.indicator hS₃.1.measurableSet)
    (fun u v => by
      have h11 : 1 - (1 - t) = t := by ring
      rw [h11]
      by_cases hu : u ∈ S₁
      · by_cases hv : v ∈ S₂
        · have huv : (1 - t) • u + t • v ∈ S₃ := by
            change (splitEquiv J).symm ((1 - t) • x + t • y, (1 - t) • u + t • v) ∈ K
            rw [splitEquiv_symm_linear]
            exact hKc hu hv h1t.le ht0.le (by ring)
          simp [φ₁, φ₂, φ₃, hu, hv, huv]
        · simp [φ₂, indicator_of_notMem hv, ENNReal.zero_rpow_of_pos ht0]
      · simp [φ₁, indicator_of_notMem hu, ENNReal.zero_rpow_of_pos h1t])
  have h11 : 1 - (1 - t) = t := by ring
  rw [h11] at hPL
  have hlint : ∀ (S : Set (Space m)), MeasurableSet S →
      (∫⁻ u : Space m, S.indicator (fun _ => (1 : ℝ≥0∞)) u) = volume S := fun S hSm => by
    rw [show (fun _ : Space m => (1 : ℝ≥0∞)) = 1 from rfl, lintegral_indicator_one hSm]
  rw [show φ₁ = S₁.indicator (fun _ => 1) from rfl,
    show φ₂ = S₂.indicator (fun _ => 1) from rfl,
    show φ₃ = S₃.indicator (fun _ => 1) from rfl,
    hlint S₁ hS₁.1.measurableSet, hlint S₂ hS₂.1.measurableSet,
    hlint S₃ hS₃.1.measurableSet] at hPL
  have hfin : ∀ (S : Set (Space m)), S ⊆ cube m → volume S ≠ ⊤ := fun S hS =>
    ne_top_of_le_ne_top (Witnesses.cube_symmBody m).compact.measure_lt_top.ne (measure_mono hS)
  have hvol_le : (vol S₁) ^ (1 - t) * (vol S₂) ^ t ≤ vol S₃ := by
    have htoReal := ENNReal.toReal_mono (hfin S₃ hS₃.2.2) hPL
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htoReal
    exact htoReal
  change (vol S₁ / (2 : ℝ) ^ m) ^ (1 - t) * (vol S₂ / (2 : ℝ) ^ m) ^ t ≤ vol S₃ / (2 : ℝ) ^ m
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hvol_nn : ∀ S : Set (Space m), 0 ≤ vol S := fun _ => ENNReal.toReal_nonneg
  rw [Real.div_rpow (hvol_nn S₁) h2pos.le,
    Real.div_rpow (hvol_nn S₂) h2pos.le,
    div_mul_div_comm, ← Real.rpow_add h2pos, show (1 - t) + t = 1 by ring, Real.rpow_one]
  exact div_le_div_of_nonneg_right hvol_le h2pos.le

set_option maxHeartbeats 600000 in
/-- Per-subset helper for Estimate 3 (`eq:random3`): for fixed nonempty `J`,
`(lam / 2) * E[(R_J - √a)_+] ≤ (∑_{i ∈ J} T_i) + 2 C₁ C₂^2 a^(3/2) log(e/a)`. -/
private lemma estimate_random3_perJ
    {lam C₁ C₂ : ℝ} {ω : ℝ → ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hLC : ∀ (m : ℕ), 1 ≤ m → ∀ (f : Space m → ℝ),
      (∀ x ∈ cube m, 0 ≤ f x) → Measurable f →
      (∀ x ∈ cube m, ∀ y ∈ cube m, ∀ t : ℝ, 0 < t → t < 1 →
        f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)) →
      Integrable f (cubeProb m) → 0 < (∫ x, f x ∂(cubeProb m)) →
      -C₁ * (∑ i : Fin m, (∫ x, x i * f x ∂(cubeProb m)) ^ 2) / (∫ x, f x ∂(cubeProb m)) ≤
        -(∫ x, totalScore x * f x ∂(cubeProb m)))
    (hBM : ∀ (m : ℕ), 1 ≤ m → ∀ (h : Space m → ℝ),
      Measurable h → (∀ x ∈ cube m, 0 ≤ h x ∧ h x ≤ 1) →
      let b : ℝ := ∫ x, h x ∂(cubeProb m)
      0 < b → ∑ i : Fin m, (∫ x, x i * h x ∂(cubeProb m)) ^ 2 ≤
        (C₂ * b * Real.sqrt (Real.log (Real.exp 1 / b))) ^ 2)
    (hω_mono : Monotone ω)
    (hω_bound : ∀ (m : ℕ) (S : Set (Space m)), Convex ℝ S → S ⊆ cube m →
      lam * missingFrac S - missingFrac S * ω (missingFrac S) ≤ missingTrace S)
    {n : ℕ} {K : Set (Space n)} (hKcl : IsClosed K) (hKc : Convex ℝ K) (hKsub : K ⊆ cube n)
    (ha0 : 0 < missingFrac K) (ha_q : missingFrac K ≤ 1 / 4)
    (hω_s : ω (Real.sqrt (missingFrac K)) ≤ lam / 2)
    (J : Finset (Fin n)) :
    (lam / 2) * (∫ x : Space J.card, max 0 (R_J K J x - Real.sqrt (missingFrac K)) ∂(cubeProb J.card)) ≤
      (∑ i ∈ J, missingTraceCoord K i) +
        2 * C₁ * C₂ ^ 2 * (missingFrac K) ^ ((3 : ℝ) / 2) * Real.log (Real.exp 1 / missingFrac K) := by
  set a := missingFrac K
  set s := Real.sqrt a
  have hs0 : 0 < s := Real.sqrt_pos.mpr ha0
  have hs_half : s ≤ 1 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hs_lt1 : s < 1 := by linarith
  have ha_le_s : a ≤ s := by
    have h1 : a ≤ Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha0.le).ge
    nlinarith
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 / a) := by
    apply Real.log_nonneg; rw [one_le_div ha0]
    exact le_trans (by linarith : a ≤ 1) (Real.one_le_exp zero_le_one)
  by_cases hJemp : J = ∅
  · subst hJemp
    have := cubeProb_isProbabilityMeasure (∅ : Finset (Fin n)).card
    have hR0 : ∀ x : Space (∅ : Finset (Fin n)).card, R_J K ∅ x = a := by
      intro x
      have havg := (R_J_measurable_and_bounds hKcl hKsub ∅).2.2
      have hcard0 : (∅ : Finset (Fin n)).card = 0 := Finset.card_empty
      have hconst : ∀ y : Space (∅ : Finset (Fin n)).card, R_J K ∅ y = R_J K ∅ x := by
        intro y; congr 1; ext j; exact Fin.elim0 (hcard0 ▸ j)
      simp_rw [hconst, integral_const, probReal_univ, one_smul] at havg
      exact havg
    have hzero : ∀ x : Space (∅ : Finset (Fin n)).card, max 0 (R_J K ∅ x - s) = 0 := fun x => by
      rw [hR0 x]; exact max_eq_left (by linarith)
    simp_rw [hzero, integral_zero, mul_zero, Finset.sum_empty, zero_add]
    positivity
  set k := J.card
  have hk1 : 1 ≤ k := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hJemp)
  have := cubeProb_isProbabilityMeasure k
  obtain ⟨hRm, hRbd, hRavg⟩ := R_J_measurable_and_bounds hKcl hKsub J
  change (∫ x : Space k, R_J K J x ∂(cubeProb k)) = a at hRavg
  have hq_lc := one_sub_R_J_logConcave hKcl hKc hKsub J
  -- Part A: Level sets L_t = {x ∈ cube k | R_J x ≤ t} for t ∈ [s, 1]
  let L : ℝ → Set (Space k) := fun t => { x ∈ cube k | R_J K J x ≤ t }
  have hL_props : ∀ t ∈ Icc s 1,
      MeasurableSet (L t) ∧ Convex ℝ (L t) ∧ L t ⊆ cube k ∧ missingFrac (L t) ≤ s := by
    intro t ht
    have hLm : MeasurableSet (L t) :=
      (Witnesses.cube_symmBody k).compact.isClosed.measurableSet.inter
        (measurableSet_Iic.preimage hRm)
    have hLsub : L t ⊆ cube k := fun _ hx => hx.1
    have hLc : Convex ℝ (L t) := by
      intro x hx y hy α β hα hβ hαβ
      refine ⟨(Witnesses.cube_symmBody k).convex hx.1 hy.1 hα hβ hαβ, ?_⟩
      by_cases hα0 : α = 0
      · subst hα0; have hβ1 : β = 1 := by linarith
        subst hβ1; simpa using hy.2
      · by_cases hβ0 : β = 0
        · subst hβ0; have hα1 : α = 1 := by linarith
          subst hα1; simpa using hx.2
        · have hβp : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
          have hβ1 : β < 1 := by linarith [lt_of_le_of_ne hα (Ne.symm hα0)]
          have hαeq : α = 1 - β := by linarith
          rw [hαeq]
          have hlc := hq_lc x hx.1 y hy.1 β hβp hβ1
          have h1t : 0 ≤ 1 - t := by linarith [ht.2]
          have hx1 : 1 - t ≤ 1 - R_J K J x := by linarith [hx.2]
          have hy1 : 1 - t ≤ 1 - R_J K J y := by linarith [hy.2]
          have hprod : (1 - t) ^ (1 - β) * (1 - t) ^ β ≤
              (1 - R_J K J x) ^ (1 - β) * (1 - R_J K J y) ^ β :=
            mul_le_mul (Real.rpow_le_rpow h1t hx1 (by linarith))
              (Real.rpow_le_rpow h1t hy1 hβp.le)
              (Real.rpow_nonneg h1t _) (Real.rpow_nonneg (by linarith [(hRbd x).2]) _)
          have hpow : (1 - t) ^ (1 - β) * (1 - t) ^ β = 1 - t := by
            by_cases ht1 : t = 1
            · subst ht1; simp [Real.zero_rpow hβp.ne']
            · have h1tp : 0 < 1 - t := lt_of_le_of_ne h1t (fun h => ht1 (by linarith))
              rw [← Real.rpow_add h1tp, show (1 - β) + β = 1 by ring, Real.rpow_one]
          linarith
    have hLmiss : missingFrac (L t) ≤ s := by
      have ht_pos : 0 < t := lt_of_lt_of_le hs0 ht.1
      have hmarkov : t * missingFrac (L t) ≤ a := by
        rw [← integral_compl_indicator_one_eq_missingFrac hLm hLsub, ← integral_const_mul, ← hRavg]
        refine integral_mono_ae ?_ ?_ ?_
        · exact ((integrable_const 1).indicator hLm.compl).const_mul t
        · exact Integrable.of_bound hRm.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hRbd x).1]; exact (hRbd x).2)
        · filter_upwards [ae_cubeProb_mem k] with x hx
          by_cases hxL : x ∈ L t
          · simp [hxL, (hRbd x).1]
          · simp only [mem_compl_iff, hxL, not_false_eq_true, indicator_of_mem, mul_one]
            have : ¬(R_J K J x ≤ t) := fun h => hxL ⟨hx, h⟩
            linarith
      have hdiv : missingFrac (L t) ≤ a / t := (le_div_iff₀' ht_pos).mpr hmarkov
      have hdiv2 : a / t ≤ a / s := div_le_div_of_nonneg_left ha0.le hs0 ht.1
      have has : a / s = s := by
        rw [div_eq_iff hs0.ne']; exact (Real.mul_self_sqrt ha0.le).symm
      linarith
    exact ⟨hLm, hLc, hLsub, hLmiss⟩
  -- Layer-cake Fubini on Icc s 1 × Space k
  have : IsFiniteMeasure (volume.restrict (Icc s 1)) := ⟨by simp⟩
  let μs : Measure ℝ := volume.restrict (Icc s 1)
  let ind : ℝ × Space k → ℝ := fun p => (L p.1)ᶜ.indicator (fun _ => (1 : ℝ)) p.2
  have hind_m : Measurable ind := by
    have hset : MeasurableSet { p : ℝ × Space k | p.2 ∈ (L p.1)ᶜ } := by
      have h1 : { p : ℝ × Space k | p.2 ∈ (L p.1)ᶜ } =
          ({ p : ℝ × Space k | p.2 ∈ cube k } ∩ { p : ℝ × Space k | R_J K J p.2 ≤ p.1 })ᶜ := by
        ext ⟨t, x⟩; simp only [L, mem_compl_iff, mem_ofPred_eq, mem_inter_iff]
      rw [h1]
      exact (((Witnesses.cube_symmBody k).compact.isClosed.measurableSet.preimage measurable_snd).inter
        (measurableSet_le (hRm.comp measurable_snd) measurable_fst)).compl
    have hfun : ind = { p : ℝ × Space k | p.2 ∈ (L p.1)ᶜ }.indicator (fun _ => (1 : ℝ)) := by
      ext p
      by_cases h : p.2 ∈ (L p.1)ᶜ
      · dsimp only [ind]
        rw [indicator_of_mem h, indicator_of_mem (show p ∈ { p : ℝ × Space k | p.2 ∈ (L p.1)ᶜ } from h)]
      · dsimp only [ind]
        rw [indicator_of_notMem h, indicator_of_notMem (show p ∉ { p : ℝ × Space k | p.2 ∈ (L p.1)ᶜ } from h)]
    rw [hfun]; exact measurable_const.indicator hset
  have hind_int : Integrable ind (μs.prod (cubeProb k)) :=
    Integrable.of_bound hind_m.aestronglyMeasurable 1 (Eventually.of_forall fun p => by
      by_cases h : p.2 ∈ (L p.1)ᶜ <;> simp [ind, h])
  have hind_score_int : Integrable (fun p : ℝ × Space k => totalScore p.2 * ind p)
      (μs.prod (cubeProb k)) := by
    have htot_m : Measurable (fun p : ℝ × Space k => totalScore p.2) :=
      (by unfold totalScore coordScore; fun_prop : Continuous (totalScore (n := k))).measurable.comp
        measurable_snd
    refine Integrable.of_bound (htot_m.mul hind_m).aestronglyMeasurable (2 * (k : ℝ)) ?_
    have hae_prod : ∀ᵐ p : ℝ × Space k ∂(μs.prod (cubeProb k)), p.2 ∈ cube k :=
      Measure.quasiMeasurePreserving_snd.ae (ae_cubeProb_mem k)
    filter_upwards [hae_prod] with p hp
    rw [Real.norm_eq_abs, abs_mul]
    have hsc : |totalScore p.2| ≤ 2 * (k : ℝ) := by
      unfold totalScore
      calc |∑ j : Fin k, coordScore j p.2|
          ≤ ∑ j : Fin k, |coordScore j p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k, (2 : ℝ) := Finset.sum_le_sum fun j _ => by
            have hxj : |p.2 j| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi k ▸ hp) j (mem_univ j))
            have hsq : (p.2 j) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p.2 j)]
            rw [abs_le]; unfold coordScore; constructor <;> nlinarith [sq_nonneg (p.2 j)]
        _ = 2 * (k : ℝ) := by simp; ring
    have hi1 : |ind p| ≤ 1 := by by_cases h : p.2 ∈ (L p.1)ᶜ <;> simp [ind, h]
    nlinarith [abs_nonneg (totalScore p.2), abs_nonneg (ind p)]
  -- Inner t-integral for x ∈ cube k equals max 0 (R_J x - s)
  have hlayer_x : ∀ x ∈ cube k, (∫ t, ind (t, x) ∂μs) = max 0 (R_J K J x - s) := by
    intro x hx
    by_cases hle : R_J K J x ≤ s
    · rw [max_eq_left (by linarith)]
      have h0 : ∀ t ∈ Icc s 1, ind (t, x) = 0 := fun t ht => by
        have : x ∈ L t := ⟨hx, hle.trans ht.1⟩
        simp [ind, this]
      exact setIntegral_eq_zero_of_forall_eq_zero h0
    · push Not at hle
      rw [max_eq_right (by linarith)]
      have hset : ∀ t ∈ Icc s 1, ind (t, x) = (Ico s (R_J K J x)).indicator (fun _ => (1 : ℝ)) t := by
        intro t ht
        by_cases hlt : t < R_J K J x
        · have hnx : x ∉ L t := fun h => by linarith [h.2]
          simp [ind, hnx, ht.1, hlt]
        · have hxL : x ∈ L t := ⟨hx, not_lt.mp hlt⟩
          have hnt : t ∉ Ico s (R_J K J x) := fun h => hlt h.2
          simp [ind, hxL, hnt]
      rw [setIntegral_congr_fun measurableSet_Icc hset,
        setIntegral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one]
      have hinter : Icc s 1 ∩ Ico s (R_J K J x) = Ico s (R_J K J x) := by
        ext t; simp only [mem_inter_iff, mem_Icc, mem_Ico]
        exact ⟨fun h => h.2, fun h => ⟨⟨h.1, le_trans h.2.le (hRbd x).2⟩, h⟩⟩
      rw [hinter, Real.volume_real_Ico, max_eq_left (by linarith)]
  have hlayer_pos : (∫ t, missingFrac (L t) ∂μs) =
      ∫ x : Space k, max 0 (R_J K J x - s) ∂(cubeProb k) := by
    have ht_eq : ∀ᵐ t ∂μs, missingFrac (L t) = ∫ x : Space k, ind (t, x) ∂(cubeProb k) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hp := hL_props t ht
      exact (integral_compl_indicator_one_eq_missingFrac hp.1 hp.2.2.1).symm
    rw [integral_congr_ae ht_eq, integral_integral_swap hind_int]
    refine integral_congr_ae ?_
    filter_upwards [ae_cubeProb_mem k] with x hx
    exact hlayer_x x hx
  have hlayer_score : (∫ t, missingTrace (L t) ∂μs) =
      ∫ x : Space k, totalScore x * max 0 (R_J K J x - s) ∂(cubeProb k) := by
    have ht_eq : ∀ᵐ t ∂μs, missingTrace (L t) =
        ∫ x : Space k, totalScore x * ind (t, x) ∂(cubeProb k) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hp := hL_props t ht
      exact missingTrace_eq_integral_totalScore hp.1
    rw [integral_congr_ae ht_eq, integral_integral_swap hind_score_int]
    refine integral_congr_ae ?_
    filter_upwards [ae_cubeProb_mem k] with x hx
    rw [integral_const_mul, hlayer_x x hx]
  have hpartA : (lam / 2) * (∫ x : Space k, max 0 (R_J K J x - s) ∂(cubeProb k)) ≤
      ∫ x : Space k, totalScore x * max 0 (R_J K J x - s) ∂(cubeProb k) := by
    rw [← hlayer_pos, ← hlayer_score, ← integral_const_mul]
    have hint1 : Integrable (fun t => missingFrac (L t)) μs :=
      hind_int.integral_prod_left.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hp := hL_props t ht
        exact integral_compl_indicator_one_eq_missingFrac hp.1 hp.2.2.1)
    have hint2 : Integrable (fun t => missingTrace (L t)) μs :=
      hind_score_int.integral_prod_left.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact (missingTrace_eq_integral_totalScore (hL_props t ht).1).symm)
    refine integral_mono_ae (hint1.const_mul (lam / 2)) hint2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hp := hL_props t ht
    have hwb := hω_bound k (L t) hp.2.1 hp.2.2.1
    have hω_le : ω (missingFrac (L t)) ≤ lam / 2 := le_trans (hω_mono hp.2.2.2) hω_s
    have hmf_nn : 0 ≤ missingFrac (L t) := (volFrac_bounds hp.2.2.1).2.2.1
    nlinarith
  -- Part B: Truncated function f(x) = max 0 (s - R_J x) is log-concave
  let f : Space k → ℝ := fun x => max 0 (s - R_J K J x)
  let h : Space k → ℝ := fun x => min s (R_J K J x)
  have hfh : ∀ x : Space k, f x = s - h x := fun x => by
    dsimp only [f, h]
    rcases le_total (R_J K J x) s with hle | hle
    · rw [max_eq_right (by linarith), min_eq_right hle]
    · rw [max_eq_left (by linarith), min_eq_left hle]; ring
  have hR_split : ∀ x : Space k, R_J K J x = max 0 (R_J K J x - s) + h x := fun x => by
    dsimp only [h]
    rcases le_total (R_J K J x) s with hle | hle
    · rw [max_eq_left (by linarith), min_eq_right hle]; ring
    · rw [max_eq_right (by linarith), min_eq_left hle]; ring
  have hf_m : Measurable f := measurable_const.max (measurable_const.sub hRm)
  have hh_m : Measurable h := measurable_const.min hRm
  have hf_bd : ∀ x : Space k, 0 ≤ f x ∧ f x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [(hRbd x).1])⟩
  have hh_bd : ∀ x : Space k, 0 ≤ h x ∧ h x ≤ 1 := fun x =>
    ⟨le_min hs0.le (hRbd x).1, le_trans (min_le_right _ _) (hRbd x).2⟩
  have hf_int : Integrable f (cubeProb k) :=
    Integrable.of_bound hf_m.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_bd x).1]; exact (hf_bd x).2)
  have hh_int : Integrable h (cubeProb k) :=
    Integrable.of_bound hh_m.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hh_bd x).1]; exact (hh_bd x).2)
  have hf_mean_ge : s / 2 ≤ ∫ x, f x ∂(cubeProb k) := by
    have hge : ∀ x : Space k, s - R_J K J x ≤ f x := fun x => le_max_right _ _
    have hR_int : Integrable (R_J K J) (cubeProb k) :=
      Integrable.of_bound hRm.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hRbd x).1]; exact (hRbd x).2)
    have h1 := integral_mono ((integrable_const s).sub hR_int) hf_int hge
    simp only [Pi.sub_apply] at h1
    rw [integral_sub (integrable_const s) hR_int, integral_const, probReal_univ, one_smul,
      hRavg] at h1
    have hsa : a ≤ s / 2 := by
      have hsq : s * s = a := Real.mul_self_sqrt ha0.le
      nlinarith
    linarith
  have hf_mean_pos : 0 < ∫ x, f x ∂(cubeProb k) := lt_of_lt_of_le (by positivity) hf_mean_ge
  have hf_lc : ∀ x ∈ cube k, ∀ y ∈ cube k, ∀ t : ℝ, 0 < t → t < 1 →
      f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y) := by
    intro x hx y hy t ht0 ht1
    by_cases hfx : f x = 0
    · rw [hfx, Real.zero_rpow (by linarith : 1 - t ≠ 0), zero_mul]; exact (hf_bd _).1
    · by_cases hfy : f y = 0
      · rw [hfy, Real.zero_rpow ht0.ne', mul_zero]; exact (hf_bd _).1
      · have hfxp : 0 < f x := lt_of_le_of_ne (hf_bd x).1 (Ne.symm hfx)
        have hfyp : 0 < f y := lt_of_le_of_ne (hf_bd y).1 (Ne.symm hfy)
        have hfx_eq : f x = (1 - R_J K J x) - (1 - s) := by
          dsimp only [f] at hfxp ⊢
          rw [max_eq_right (by by_contra h; push Not at h; rw [max_eq_left h.le] at hfxp; linarith)]
          ring
        have hfy_eq : f y = (1 - R_J K J y) - (1 - s) := by
          dsimp only [f] at hfyp ⊢
          rw [max_eq_right (by by_contra h; push Not at h; rw [max_eq_left h.le] at hfyp; linarith)]
          ring
        have h1s : 0 < 1 - s := by linarith
        have hcu : 1 - s < 1 - R_J K J x := by linarith
        have hcv : 1 - s < 1 - R_J K J y := by linarith
        have hmain := rpow_sub_const_add_le h1s hcu hcv ht0 ht1
        have hqlc := hq_lc x hx y hy t ht0 ht1
        rw [hfx_eq, hfy_eq]
        have hle : (1 - R_J K J x - (1 - s)) ^ (1 - t) * (1 - R_J K J y - (1 - s)) ^ t ≤
            s - R_J K J ((1 - t) • x + t • y) := by linarith
        exact le_trans hle (le_max_right _ _)
  have hLC_f := hLC k hk1 f (fun x _ => (hf_bd x).1) hf_m hf_lc hf_int hf_mean_pos
  have hfmom : ∀ j : Fin k,
      (∫ x, x j * f x ∂(cubeProb k)) = -(∫ x, x j * h x ∂(cubeProb k)) := by
    intro j
    have hx_int : Integrable (fun x : Space k => x j) (cubeProb k) :=
      Integrable.of_bound (continuous_apply j).aestronglyMeasurable 1 (by
        filter_upwards [ae_cubeProb_mem k] with x hx
        rw [Real.norm_eq_abs]; exact abs_le.mpr ((Witnesses.cube_eq_pi k ▸ hx) j (mem_univ j)))
    have hxh_int : Integrable (fun x : Space k => x j * h x) (cubeProb k) :=
      Integrable.of_bound ((continuous_apply j).measurable.mul hh_m).aestronglyMeasurable 1 (by
        filter_upwards [ae_cubeProb_mem k] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_bd x).1]
        have hxj : |x j| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi k ▸ hx) j (mem_univ j))
        nlinarith [abs_nonneg (x j), (hh_bd x).2])
    have hpt : (fun x : Space k => x j * f x) = fun x => s * x j - x j * h x := by
      ext x; rw [hfh x]; ring
    rw [hpt, integral_sub (hx_int.const_mul s) hxh_int, integral_const_mul,
      integral_coord_cubeProb k j, mul_zero, zero_sub]
  have htot_fh : -(∫ x, totalScore x * f x ∂(cubeProb k)) =
      ∫ x, totalScore x * h x ∂(cubeProb k) := by
    have hth_int : Integrable (fun x : Space k => totalScore x * h x) (cubeProb k) :=
      Integrable.of_bound
        ((by unfold totalScore coordScore; fun_prop : Continuous (totalScore (n := k))).measurable.mul hh_m).aestronglyMeasurable
        (2 * (k : ℝ)) (by
          filter_upwards [ae_cubeProb_mem k] with x hx
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_bd x).1]
          have hsc : |totalScore x| ≤ 2 * (k : ℝ) := by
            unfold totalScore
            calc |∑ j : Fin k, coordScore j x|
                ≤ ∑ j : Fin k, |coordScore j x| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j : Fin k, (2 : ℝ) := Finset.sum_le_sum fun j _ => by
                  have hxj : |x j| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi k ▸ hx) j (mem_univ j))
                  have hsq : (x j) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x j)]
                  rw [abs_le]; unfold coordScore; constructor <;> nlinarith [sq_nonneg (x j)]
              _ = 2 * (k : ℝ) := by simp; ring
          nlinarith [abs_nonneg (totalScore x), (hh_bd x).2])
    have hpt : (fun x : Space k => totalScore x * f x) =
        fun x => s * totalScore x - totalScore x * h x := by
      ext x; rw [hfh x]; ring
    rw [hpt, integral_sub ((integrable_totalScore_cubeProb k).const_mul s) hth_int,
      integral_const_mul, integral_totalScore_cubeProb k, mul_zero, zero_sub, neg_neg]
  have hmom_le : (∑ j : Fin k, (∫ x, x j * f x ∂(cubeProb k)) ^ 2) ≤
      C₂ ^ 2 * a ^ 2 * Real.log (Real.exp 1 / a) := by
    simp_rw [hfmom, neg_sq]
    set b := ∫ x, h x ∂(cubeProb k)
    have hb_nn : 0 ≤ b := integral_nonneg fun x => (hh_bd x).1
    have hb_le_a : b ≤ a := by
      rw [← hRavg]
      have hR_int : Integrable (R_J K J) (cubeProb k) :=
        Integrable.of_bound hRm.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hRbd x).1]; exact (hRbd x).2)
      exact integral_mono hh_int hR_int fun x => min_le_right _ _
    by_cases hb0 : b = 0
    · have hae0 : h =ᵐ[cubeProb k] (fun _ => (0 : ℝ)) :=
        (integral_eq_zero_iff_of_nonneg (fun x => (hh_bd x).1) hh_int).mp hb0
      have hterm0 : ∀ j : Fin k, (∫ x, x j * h x ∂(cubeProb k)) = 0 := fun j => by
        have : (fun x : Space k => x j * h x) =ᵐ[cubeProb k] (fun _ => (0 : ℝ)) := by
          filter_upwards [hae0] with x hx; simp [hx]
        rw [integral_congr_ae this, integral_zero]
      simp_rw [hterm0, sq, mul_zero, Finset.sum_const_zero]
      positivity
    · have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
      have hbm := hBM k hk1 h hh_m (fun x _ => hh_bd x) hb_pos
      have hblog_nn : 0 ≤ Real.log (Real.exp 1 / b) := by
        apply Real.log_nonneg; rw [one_le_div hb_pos]
        exact le_trans (by linarith : b ≤ 1) (Real.one_le_exp zero_le_one)
      have hsq_b : (C₂ * b * Real.sqrt (Real.log (Real.exp 1 / b))) ^ 2 =
          C₂ ^ 2 * (b ^ 2 * Real.log (Real.exp 1 / b)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hblog_nn]; ring
      rw [hsq_b] at hbm
      have hmono := sq_mul_log_div_mono hb_pos hb_le_a (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hmono (sq_nonneg C₂)
      linarith
  have hpartB : -(2 * C₁ * C₂ ^ 2 * a ^ ((3 : ℝ) / 2) * Real.log (Real.exp 1 / a)) ≤
      ∫ x, totalScore x * h x ∂(cubeProb k) := by
    rw [htot_fh] at hLC_f
    have hdiv_le : (∑ j : Fin k, (∫ x, x j * f x ∂(cubeProb k)) ^ 2) / (∫ x, f x ∂(cubeProb k)) ≤
        (C₂ ^ 2 * a ^ 2 * Real.log (Real.exp 1 / a)) / (s / 2) :=
      div_le_div₀ (by positivity) hmom_le (by positivity) hf_mean_ge
    have hpow32 : a ^ 2 / s = a ^ ((3 : ℝ) / 2) := by
      rw [div_eq_iff hs0.ne', show s = a ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow a,
        ← Real.rpow_add ha0, show (3 : ℝ) / 2 + 1 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hsimp : C₁ * ((C₂ ^ 2 * a ^ 2 * Real.log (Real.exp 1 / a)) / (s / 2)) =
        2 * C₁ * C₂ ^ 2 * a ^ ((3 : ℝ) / 2) * Real.log (Real.exp 1 / a) := by
      rw [← hpow32]; ring
    have h1 : -(C₁ * ((∑ j : Fin k, (∫ x, x j * f x ∂(cubeProb k)) ^ 2) /
        (∫ x, f x ∂(cubeProb k)))) =
        -C₁ * (∑ j : Fin k, (∫ x, x j * f x ∂(cubeProb k)) ^ 2) /
          (∫ x, f x ∂(cubeProb k)) := by ring
    nlinarith [hLC_f, hdiv_le, hsimp, h1]
  have htot_split : (∫ x : Space k, totalScore x * R_J K J x ∂(cubeProb k)) =
      (∫ x : Space k, totalScore x * max 0 (R_J K J x - s) ∂(cubeProb k)) +
      (∫ x : Space k, totalScore x * h x ∂(cubeProb k)) := by
    have hpt : (fun x : Space k => totalScore x * R_J K J x) =
        fun x => totalScore x * max 0 (R_J K J x - s) + totalScore x * h x := by
      ext x; rw [← mul_add, ← hR_split x]
    have htot_c : Continuous (totalScore (n := k)) := by unfold totalScore coordScore; fun_prop
    have hint_sc : ∀ g : Space k → ℝ, Measurable g → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
        Integrable (fun x : Space k => totalScore x * g x) (cubeProb k) := fun g hgm hgb =>
      Integrable.of_bound (htot_c.measurable.mul hgm).aestronglyMeasurable (2 * (k : ℝ)) (by
        filter_upwards [ae_cubeProb_mem k] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgb x).1]
        have hsc : |totalScore x| ≤ 2 * (k : ℝ) := by
          unfold totalScore
          calc |∑ j : Fin k, coordScore j x|
              ≤ ∑ j : Fin k, |coordScore j x| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin k, (2 : ℝ) := Finset.sum_le_sum fun j _ => by
                have hxj : |x j| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi k ▸ hx) j (mem_univ j))
                have hsq : (x j) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x j)]
                rw [abs_le]; unfold coordScore; constructor <;> nlinarith [sq_nonneg (x j)]
            _ = 2 * (k : ℝ) := by simp; ring
        nlinarith [abs_nonneg (totalScore x), (hgb x).2])
    have hmax_m : Measurable (fun x : Space k => max 0 (R_J K J x - s)) :=
      measurable_const.max (hRm.sub measurable_const)
    rw [hpt, integral_add
      (hint_sc (fun x => max 0 (R_J K J x - s)) hmax_m fun x =>
        ⟨le_max_left _ _, max_le zero_le_one (by linarith [(hRbd x).2])⟩)
      (hint_sc h hh_m hh_bd)]
  rw [integral_totalScore_mul_R_J hKcl hKsub J] at htot_split
  linarith

/-- Estimate 3 (`eq:random3`): projected level sets + truncated log-concavity. -/
private lemma estimate_random3
    {lam : ℝ} {ω : ℝ → ℝ}
    (hlam_pos : 0 < lam)
    (hω_mono : Monotone ω)
    (hω_bound : ∀ (m : ℕ) (S : Set (Space m)), Convex ℝ S → S ⊆ cube m →
      lam * missingFrac S - missingFrac S * ω (missingFrac S) ≤ missingTrace S) :
    ∃ C_T3 C_L3 : ℝ, 0 < C_T3 ∧ 0 < C_L3 ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)),
        IsClosed K → Convex ℝ K → K ⊆ cube n →
        0 < missingFrac K → missingFrac K ≤ 1 / 4 →
        ω (Real.sqrt (missingFrac K)) ≤ lam / 2 →
        ∀ (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
        (∑ J : Finset (Fin n), binomWeight θ J *
          ∫ x : Space J.card, max 0 (R_J K J x - Real.sqrt (missingFrac K)) ∂(cubeProb J.card)) ≤
          C_T3 * θ * missingTrace K +
            C_L3 * (missingFrac K) ^ ((3 : ℝ) / 2) * Real.log (Real.exp 1 / missingFrac K) := by
  obtain ⟨C₁, hC₁, hLC⟩ := ScalarMarginals.cube_logConcave_trace_lower
  obtain ⟨C₂, hC₂, hBM⟩ := ScalarMarginals.cube_bounded_first_moment
  let C_T3 : ℝ := 2 / lam
  let C_L3 : ℝ := 4 * C₁ * C₂ ^ 2 / lam
  have hC_T3 : 0 < C_T3 := by positivity
  have hC_L3 : 0 < C_L3 := by positivity
  refine ⟨C_T3, C_L3, hC_T3, hC_L3, fun n hn K hKcl hKc hKsub ha0 ha_q hω_s θ hθ0 hθ1 => ?_⟩
  set a := missingFrac K
  set s := Real.sqrt a
  have hperJ : ∀ J : Finset (Fin n),
      (lam / 2) * (∫ x : Space J.card, max 0 (R_J K J x - s) ∂(cubeProb J.card)) ≤
        (∑ i ∈ J, missingTraceCoord K i) +
          2 * C₁ * C₂ ^ 2 * a ^ ((3 : ℝ) / 2) * Real.log (Real.exp 1 / a) :=
    estimate_random3_perJ hC₁ hC₂ hLC hBM hω_mono hω_bound hKcl hKc hKsub ha0 ha_q hω_s
  -- Sum hperJ over all J with weights binomWeight θ J
  have hsum := Finset.sum_le_sum fun J (_ : J ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hperJ J) (binomWeight_nonneg hθ0 hθ1 J)
  have hlhs : (∑ J : Finset (Fin n), binomWeight θ J *
      ((lam / 2) * ∫ x : Space J.card, max 0 (R_J K J x - s) ∂(cubeProb J.card))) =
      (lam / 2) * ∑ J : Finset (Fin n), binomWeight θ J *
        ∫ x : Space J.card, max 0 (R_J K J x - s) ∂(cubeProb J.card) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => by ring
  have hrhs : (∑ J : Finset (Fin n), binomWeight θ J *
      ((∑ i ∈ J, missingTraceCoord K i) +
        2 * C₁ * C₂ ^ 2 * a ^ ((3 : ℝ) / 2) * Real.log (Real.exp 1 / a))) =
      θ * missingTrace K + 2 * C₁ * C₂ ^ 2 * a ^ ((3 : ℝ) / 2) * Real.log (Real.exp 1 / a) := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_binomWeight_eq_one, one_mul]
    congr 1
    simp_rw [Finset.mul_sum]
    have hrew : ∀ J : Finset (Fin n),
        (∑ i ∈ J, binomWeight θ J * missingTraceCoord K i) =
          ∑ i : Fin n, if i ∈ J then binomWeight θ J * missingTraceCoord K i else 0 := by
      intro J; rw [← Finset.sum_filter]; refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin n,
        (∑ J : Finset (Fin n), if i ∈ J then binomWeight θ J * missingTraceCoord K i else 0) =
          θ * missingTraceCoord K i := by
      intro i
      have hite : ∀ J : Finset (Fin n),
          (if i ∈ J then binomWeight θ J * missingTraceCoord K i else 0) =
            (if i ∈ J then binomWeight θ J else 0) * missingTraceCoord K i := by
        intro J; split_ifs <;> ring
      simp_rw [hite, ← Finset.sum_mul, sum_binomWeight_mem]
    simp_rw [hinner, ← Finset.mul_sum]; rfl
  rw [hlhs, hrhs] at hsum
  have hdiv : (∑ J : Finset (Fin n), binomWeight θ J *
      ∫ x : Space J.card, max 0 (R_J K J x - s) ∂(cubeProb J.card)) ≤
      (2 / lam) * (θ * missingTrace K) +
      (4 * C₁ * C₂ ^ 2 / lam) * (a ^ ((3 : ℝ) / 2) * Real.log (Real.exp 1 / a)) := by
    have h1 := (le_div_iff₀' (by positivity : 0 < lam / 2)).mpr hsum
    have h2 : (θ * missingTrace K + 2 * C₁ * C₂ ^ 2 * a ^ ((3 : ℝ) / 2) * Real.log (Real.exp 1 / a)) /
        (lam / 2) =
        (2 / lam) * (θ * missingTrace K) +
          (4 * C₁ * C₂ ^ 2 / lam) * (a ^ ((3 : ℝ) / 2) * Real.log (Real.exp 1 / a)) := by
      field_simp [hlam_pos.ne']; ring
    linarith
  dsimp only [C_T3, C_L3]
  linarith

/-! ### Section 8: Three-range split and strict improvement over `λ` (`lem:diffuse`) -/

private lemma three_range_pointwise {M_ω η s r : ℝ} {ω : ℝ → ℝ}
    (hω_bd : ∀ u : ℝ, 0 ≤ ω u ∧ ω u ≤ M_ω) (hω_mono : Monotone ω)
    (hη : 0 < η) (hs : 0 < s) (hr : 0 ≤ r) :
    r * ω r ≤ r * ω (2 * s) + 2 * ω η * max 0 (r - s) + (M_ω / η) * r ^ 2 := by
  have hM0 : 0 ≤ M_ω := le_trans (hω_bd 0).1 (hω_bd 0).2
  have hterm1 : 0 ≤ r * ω (2 * s) := mul_nonneg hr (hω_bd _).1
  have hterm2 : 0 ≤ 2 * ω η * max 0 (r - s) :=
    mul_nonneg (mul_nonneg (by norm_num) (hω_bd η).1) (le_max_left _ _)
  have hterm3 : 0 ≤ (M_ω / η) * r ^ 2 := mul_nonneg (div_nonneg hM0 hη.le) (sq_nonneg r)
  by_cases h1 : r ≤ 2 * s
  · have hle : r * ω r ≤ r * ω (2 * s) := mul_le_mul_of_nonneg_left (hω_mono h1) hr
    linarith
  · push Not at h1
    by_cases h2 : r ≤ η
    · have hmax : max 0 (r - s) = r - s := max_eq_right (by linarith)
      have hr_le : r ≤ 2 * max 0 (r - s) := by rw [hmax]; linarith
      have hω_le : ω r ≤ ω η := hω_mono h2
      have hle : r * ω r ≤ 2 * ω η * max 0 (r - s) := by
        calc r * ω r ≤ (2 * max 0 (r - s)) * ω η :=
              mul_le_mul hr_le hω_le (hω_bd r).1 (by linarith [le_max_left (0 : ℝ) (r - s)])
          _ = 2 * ω η * max 0 (r - s) := by ring
      linarith
    · push Not at h2
      have hr_sq : r ≤ r ^ 2 / η := by
        rw [le_div_iff₀ hη]; nlinarith
      have hle : r * ω r ≤ (M_ω / η) * r ^ 2 := by
        calc r * ω r ≤ (r ^ 2 / η) * M_ω :=
              mul_le_mul hr_sq (hω_bd r).2 (hω_bd r).1 (div_nonneg (sq_nonneg r) hη.le)
          _ = (M_ω / η) * r ^ 2 := by ring
      linarith

set_option maxHeartbeats 600000 in
/-- Strict improvement over `λ` under uniform slice smallness `condMissingProb K i ≤ τs`. -/
private lemma lem_diffuse_lam (hG : Inputs.Goel278G)
    {lam M_ω : ℝ} {ω : ℝ → ℝ}
    (hlam_pos : 0 < lam) (hlam_le_two : lam ≤ 2) (hlam_le_M : lam ≤ M_ω)
    (hω_bd : ∀ s : ℝ, 0 ≤ ω s ∧ ω s ≤ M_ω)
    (hω_mono : Monotone ω)
    (hω_tendsto : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, s ≤ δ → ω s ≤ ε)
    (hω_bound : ∀ (m : ℕ) (S : Set (Space m)), Convex ℝ S → S ⊆ cube m →
      lam * missingFrac S - missingFrac S * ω (missingFrac S) ≤ missingTrace S) :
    ∃ τs κ : ℝ, 0 < τs ∧ 0 < κ ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
        (∀ i : Fin n, ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
          condMissingProb K i t ≤ τs) →
        (lam + κ) * missingFrac K ≤ missingTrace K := by
  obtain ⟨C_T2, C_L2, τ_var, hCT2, hCL2, hτ_var, hest2⟩ := estimate_random2 hG
  obtain ⟨C_T3, C_L3, hCT3, hCL3, hest3⟩ := estimate_random3 hlam_pos hω_mono hω_bound
  have hM_pos : 0 < M_ω := lt_of_lt_of_le hlam_pos hlam_le_M
  -- Step 1: Choose η > 0 so that 6 * C_T3 * ω η ≤ lam / 8
  obtain ⟨η, hη0, hη_bound⟩ := hω_tendsto (lam / (48 * C_T3)) (by positivity)
  have hωη_small : 6 * C_T3 * ω η ≤ lam / 8 := by
    have h1 : ω η ≤ lam / (48 * C_T3) := hη_bound η le_rfl
    have h2 : (48 * C_T3) * ω η ≤ lam := (le_div_iff₀' (by positivity)).mp h1
    linarith
  -- Step 2: Choose θ ∈ (0, 1/8] so that (M_ω / η) * θ ≤ lam / 8
  let θ : ℝ := min (1 / 8) (lam * η / (8 * M_ω))
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le_eighth : θ ≤ 1 / 8 := min_le_left _ _
  have hθ1 : θ ≤ 1 := by linarith
  have hθ_small : (M_ω / η) * θ ≤ lam / 8 := by
    have h1 : θ ≤ lam * η / (8 * M_ω) := min_le_right _ _
    have h2 : θ * (8 * M_ω) ≤ lam * η := (le_div_iff₀ (by positivity)).mp h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hη0]
    linarith
  -- Step 3: Choose τ_* > 0 small enough (depending on η, θ) so the 5 vanishing error terms each ≤ lam * θ / 20
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hω_tendsto (lam / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := hω_tendsto (lam * θ / 20) (by positivity)
  let B₁ : ℝ := 16 * ω η * C_L3 + 1
  let B₂ : ℝ := (M_ω / η) * (1 + 3 * C_T2 * θ)
  let B₃ : ℝ := (M_ω / η) * C_L2 * θ * 4 + 1
  have hB₁ : 0 < B₁ := by have := (hω_bd η).1; positivity
  have hB₂ : 0 < B₂ := by positivity
  have hB₃ : 0 < B₃ := by positivity
  let τs : ℝ :=
    min τ_var (min (1 / 4) (min (δ₁ ^ 2) (min ((δ₂ / 2) ^ 2)
      (min ((lam * θ / (20 * B₁)) ^ 4) (min (lam * θ / (20 * B₂)) ((lam * θ / (20 * B₃)) ^ 2))))))
  have hτs : 0 < τs := by
    refine lt_min hτ_var (lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  let κ : ℝ := lam * θ / 2
  have hκ0 : 0 < κ := by positivity
  refine ⟨τs, κ, hτs, hκ0, fun n hn K hKc hKsub hcond => ?_⟩
  -- Replace K by closure K
  obtain ⟨hKcl, hKcc, hKcsub, _, hmiss_eq, htr_eq, _, hcond_eq⟩ := closure_invariants hKc hKsub
  set Kc := closure K
  rw [hmiss_eq, htr_eq]
  have hcond_c : ∀ i : Fin n, ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      condMissingProb Kc i t ≤ τs := fun i => by
    filter_upwards [hcond i, hcond_eq i] with t ht heq
    rwa [← heq]
  set a := missingFrac Kc
  set T := missingTrace Kc
  have ha_nn : 0 ≤ a := (volFrac_bounds hKcsub).2.2.1
  -- Edge case 1: a = 0
  by_cases ha0_eq : a = 0
  · rw [ha0_eq, mul_zero]
    have hwb := hω_bound n Kc hKcc hKcsub
    rw [show missingFrac Kc = a from rfl, ha0_eq, mul_zero, zero_mul, sub_zero] at hwb
    exact hwb
  have ha0 : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0_eq)
  -- Edge case 2: T > 3 * a
  by_cases hT_big : 3 * a < T
  · have hlamκ : lam + κ ≤ 3 := by dsimp only [κ]; nlinarith
    nlinarith
  push Not at hT_big
  -- Main case: 0 < a ≤ τs and T ≤ 3 * a
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have ha_le_τ : a ≤ τs := missingFrac_le_of_condMissingProb_le hKcl hKcsub 0 (hcond_c 0)
  have hτ_le_var : τs ≤ τ_var := min_le_left _ _
  have hτ_le_q : τs ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ_le_d1 : τs ≤ δ₁ ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ_le_d2 : τs ≤ (δ₂ / 2) ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτ_le_b1 : τs ≤ (lam * θ / (20 * B₁)) ^ 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hτ_le_b2 : τs ≤ lam * θ / (20 * B₂) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hτ_le_b3 : τs ≤ (lam * θ / (20 * B₃)) ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have ha_le_q : a ≤ 1 / 4 := ha_le_τ.trans hτ_le_q
  have hsqrt_le_d1 : Real.sqrt a ≤ δ₁ := by
    rw [Real.sqrt_le_left hδ₁.le]; exact ha_le_τ.trans hτ_le_d1
  have hω_s : ω (Real.sqrt a) ≤ lam / 2 := hδ₁_spec (Real.sqrt a) hsqrt_le_d1
  -- Invoke the three estimates!
  have h1 := estimate_random1 hKcl hKcc hKcsub hω_bd hω_mono hω_bound hθ0.le hθ1
  have h2 := hest2 (m + 1) (by omega) Kc hKcl hKcc hKcsub ha0 τs hτs hτ_le_var hcond_c θ hθ0.le hθ1
  have h3 := hest3 (m + 1) (by omega) Kc hKcl hKcc hKcsub ha0 ha_le_q hω_s θ hθ0.le hθ1
  -- Integrate the three-range pointwise inequality over x and sum over J!
  have hrange : (∑ J : Finset (Fin (m + 1)), binomWeight θ J *
      ∫ x : Space J.card, R_J Kc J x * ω (R_J Kc J x) ∂(cubeProb J.card)) ≤
      a * ω (2 * Real.sqrt a) +
      2 * ω η * (∑ J : Finset (Fin (m + 1)), binomWeight θ J *
        ∫ x : Space J.card, max 0 (R_J Kc J x - Real.sqrt a) ∂(cubeProb J.card)) +
      (M_ω / η) * (∑ J : Finset (Fin (m + 1)), binomWeight θ J *
        ∫ x : Space J.card, (R_J Kc J x) ^ 2 ∂(cubeProb J.card)) := by
    have hperJ : ∀ J : Finset (Fin (m + 1)),
        (∫ x : Space J.card, R_J Kc J x * ω (R_J Kc J x) ∂(cubeProb J.card)) ≤
          a * ω (2 * Real.sqrt a) +
          2 * ω η * (∫ x : Space J.card, max 0 (R_J Kc J x - Real.sqrt a) ∂(cubeProb J.card)) +
          (M_ω / η) * (∫ x : Space J.card, (R_J Kc J x) ^ 2 ∂(cubeProb J.card)) := by
      intro J
      have := cubeProb_isProbabilityMeasure J.card
      obtain ⟨hRm, hRbd, hRavg⟩ := R_J_measurable_and_bounds hKcl hKcsub J
      have hR_int : Integrable (R_J Kc J) (cubeProb J.card) :=
        Integrable.of_bound hRm.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hRbd x).1]; exact (hRbd x).2)
      have hRω_int : Integrable (fun x => R_J Kc J x * ω (R_J Kc J x)) (cubeProb J.card) :=
        Integrable.of_bound (hRm.mul (hω_mono.measurable.comp hRm)).aestronglyMeasurable M_ω
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hRbd x).1 (hω_bd _).1)]
            exact le_trans (mul_le_of_le_one_left (hω_bd _).1 (hRbd x).2) (hω_bd _).2)
      have hmax_int : Integrable (fun x => max 0 (R_J Kc J x - Real.sqrt a)) (cubeProb J.card) :=
        Integrable.of_bound (measurable_const.max (hRm.sub measurable_const)).aestronglyMeasurable 1
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
            exact max_le zero_le_one (by linarith [(hRbd x).2, Real.sqrt_nonneg a]))
      have hsq_int : Integrable (fun x => (R_J Kc J x) ^ 2) (cubeProb J.card) :=
        Integrable.of_bound (hRm.pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [hRbd x])
      have hpt : ∀ x : Space J.card,
          R_J Kc J x * ω (R_J Kc J x) ≤
            R_J Kc J x * ω (2 * Real.sqrt a) +
            2 * ω η * max 0 (R_J Kc J x - Real.sqrt a) +
            (M_ω / η) * (R_J Kc J x) ^ 2 := fun x =>
        three_range_pointwise hω_bd hω_mono hη0 (Real.sqrt_pos.mpr ha0) (hRbd x).1
      have hle := integral_mono hRω_int
        (((hR_int.mul_const _).add (hmax_int.const_mul _)).add (hsq_int.const_mul _)) hpt
      simp only [Pi.add_apply] at hle
      have hint12 : Integrable (fun x : Space J.card =>
          R_J Kc J x * ω (2 * Real.sqrt a) + 2 * ω η * max 0 (R_J Kc J x - Real.sqrt a))
          (cubeProb J.card) := (hR_int.mul_const _).add (hmax_int.const_mul _)
      rw [integral_add hint12 (hsq_int.const_mul _),
        integral_add (hR_int.mul_const _) (hmax_int.const_mul _),
        integral_mul_const, integral_const_mul, integral_const_mul, hRavg] at hle
      exact hle
    have hsum := Finset.sum_le_sum fun J (_ : J ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hperJ J) (binomWeight_nonneg hθ0.le hθ1 J)
    have hrhs_eq : (∑ J : Finset (Fin (m + 1)), binomWeight θ J *
        (a * ω (2 * Real.sqrt a) +
         2 * ω η * (∫ x : Space J.card, max 0 (R_J Kc J x - Real.sqrt a) ∂(cubeProb J.card)) +
         (M_ω / η) * (∫ x : Space J.card, (R_J Kc J x) ^ 2 ∂(cubeProb J.card)))) =
        a * ω (2 * Real.sqrt a) +
        2 * ω η * (∑ J : Finset (Fin (m + 1)), binomWeight θ J *
          ∫ x : Space J.card, max 0 (R_J Kc J x - Real.sqrt a) ∂(cubeProb J.card)) +
        (M_ω / η) * (∑ J : Finset (Fin (m + 1)), binomWeight θ J *
          ∫ x : Space J.card, (R_J Kc J x) ^ 2 ∂(cubeProb J.card)) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, sum_binomWeight_eq_one,
        one_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1; · congr 1; refine Finset.sum_congr rfl fun J _ => by ring
      · refine Finset.sum_congr rfl fun J _ => by ring
    linarith
  -- Bound each piece of hrange so total ≤ (lam / 2) * θ * a
  have hpart1 : ω (2 * Real.sqrt a) ≤ lam * θ / 20 := by
    refine hδ₂_spec (2 * Real.sqrt a) ?_
    have hsq : Real.sqrt a ≤ δ₂ / 2 := by
      rw [Real.sqrt_le_left (by positivity)]; exact ha_le_τ.trans hτ_le_d2
    linarith
  have ha32 : a ^ ((3 : ℝ) / 2) = a * Real.sqrt a := by
    calc a ^ ((3 : ℝ) / 2) = a ^ ((1 : ℝ) + 1 / 2) := by norm_num
      _ = a ^ (1 : ℝ) * a ^ ((1 : ℝ) / 2) := Real.rpow_add ha0 1 (1 / 2)
      _ = a * Real.sqrt a := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
  have ha14 : a ^ ((1 : ℝ) / 4) ≤ lam * θ / (20 * B₁) := by
    have h1 : a ^ ((1 : ℝ) / 4) ≤ ((lam * θ / (20 * B₁)) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow ha0.le (ha_le_τ.trans hτ_le_b1) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    simpa using h1
  have hpart2 : 2 * ω η * (C_T3 * θ * T + C_L3 * a ^ ((3 : ℝ) / 2) * Real.log (Real.exp 1 / a)) ≤
      (lam / 8 + lam / 20) * θ * a := by
    have ht1 : 2 * ω η * (C_T3 * θ * T) ≤ (lam / 8) * θ * a := by
      have : 2 * ω η * (C_T3 * θ * T) ≤ 2 * ω η * (C_T3 * θ * (3 * a)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT_big (by positivity))
          (mul_nonneg (by norm_num) (hω_bd η).1)
      have hrew : 2 * ω η * (C_T3 * θ * (3 * a)) = (6 * C_T3 * ω η) * (θ * a) := by ring
      rw [hrew] at this
      have hmul := mul_le_mul_of_nonneg_right hωη_small (mul_nonneg hθ0.le ha0.le)
      linarith
    have ht2 : 2 * ω η * (C_L3 * a ^ ((3 : ℝ) / 2) * Real.log (Real.exp 1 / a)) ≤
        (lam / 20) * θ * a := by
      have hlog := sqrt_mul_log_div_le_rpow ha0
      have hrew : 2 * ω η * (C_L3 * a ^ ((3 : ℝ) / 2) * Real.log (Real.exp 1 / a)) =
          (2 * ω η * C_L3 * a) * (Real.sqrt a * Real.log (Real.exp 1 / a)) := by
        rw [ha32]; ring
      rw [hrew]
      have hle1 : (2 * ω η * C_L3 * a) * (Real.sqrt a * Real.log (Real.exp 1 / a)) ≤
          (2 * ω η * C_L3 * a) * (8 * a ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hlog (by have := (hω_bd η).1; positivity)
      have hle2 : 16 * ω η * C_L3 * a ^ ((1 : ℝ) / 4) ≤ B₁ * (lam * θ / (20 * B₁)) := by
        have hB_le : 16 * ω η * C_L3 ≤ B₁ := by dsimp only [B₁]; linarith
        calc 16 * ω η * C_L3 * a ^ ((1 : ℝ) / 4)
            ≤ B₁ * a ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_right hB_le (Real.rpow_nonneg ha0.le _)
          _ ≤ B₁ * (lam * θ / (20 * B₁)) := mul_le_mul_of_nonneg_left ha14 hB₁.le
      have hsimp : B₁ * (lam * θ / (20 * B₁)) = lam * θ / 20 := by field_simp [hB₁.ne']
      rw [hsimp] at hle2
      have hle3 := mul_le_mul_of_nonneg_right hle2 ha0.le
      linarith
    linarith
  have hpart3 : (M_ω / η) * (a ^ 2 + θ * (C_T2 * τs * T + C_L2 * a ^ 2 * Real.log (Real.exp 1 / a)) +
      θ ^ 2 * a) ≤ (lam / 8 + lam / 20 + lam / 20) * θ * a := by
    have ht_theta2 : (M_ω / η) * (θ ^ 2 * a) ≤ (lam / 8) * θ * a := by
      have hrew : (M_ω / η) * (θ ^ 2 * a) = ((M_ω / η) * θ) * (θ * a) := by ring
      rw [hrew]
      have := mul_le_mul_of_nonneg_right hθ_small (mul_nonneg hθ0.le ha0.le)
      linarith
    have ht_lin : (M_ω / η) * (a ^ 2 + θ * (C_T2 * τs * T)) ≤ (lam / 20) * θ * a := by
      have hT_bound : C_T2 * τs * T ≤ C_T2 * τs * (3 * a) :=
        mul_le_mul_of_nonneg_left hT_big (by positivity)
      have ha2_bound : a ^ 2 ≤ τs * a := by nlinarith
      have hcomb : (M_ω / η) * (a ^ 2 + θ * (C_T2 * τs * T)) ≤ (B₂ * τs) * a := by
        have h1 : a ^ 2 + θ * (C_T2 * τs * T) ≤ (1 + 3 * C_T2 * θ) * τs * a := by
          have := mul_le_mul_of_nonneg_left hT_bound hθ0.le
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hM_pos.le hη0.le)
        dsimp only [B₂]; linarith
      have hB2_le : B₂ * τs ≤ lam * θ / 20 := by
        have := mul_le_mul_of_nonneg_left hτ_le_b2 hB₂.le
        have hsimp : B₂ * (lam * θ / (20 * B₂)) = lam * θ / 20 := by field_simp [hB₂.ne']
        linarith
      have h3 := mul_le_mul_of_nonneg_right hB2_le ha0.le
      linarith
    have ht_log : (M_ω / η) * (θ * (C_L2 * a ^ 2 * Real.log (Real.exp 1 / a))) ≤
        (lam / 20) * θ * a := by
      have hlog := mul_log_div_le_sqrt ha0
      have hrew : (M_ω / η) * (θ * (C_L2 * a ^ 2 * Real.log (Real.exp 1 / a))) =
          ((M_ω / η) * C_L2 * θ * a) * (a * Real.log (Real.exp 1 / a)) := by ring
      rw [hrew]
      have h1 : ((M_ω / η) * C_L2 * θ * a) * (a * Real.log (Real.exp 1 / a)) ≤
          ((M_ω / η) * C_L2 * θ * a) * (4 * Real.sqrt a) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have hsqrt_le : Real.sqrt a ≤ lam * θ / (20 * B₃) := by
        rw [Real.sqrt_le_left (by positivity)]; exact ha_le_τ.trans hτ_le_b3
      have hB3_le : (M_ω / η) * C_L2 * θ * 4 * Real.sqrt a ≤ lam * θ / 20 := by
        have hle1 : (M_ω / η) * C_L2 * θ * 4 ≤ B₃ := by dsimp only [B₃]; linarith
        calc (M_ω / η) * C_L2 * θ * 4 * Real.sqrt a
            ≤ B₃ * Real.sqrt a := mul_le_mul_of_nonneg_right hle1 (Real.sqrt_nonneg a)
          _ ≤ B₃ * (lam * θ / (20 * B₃)) := mul_le_mul_of_nonneg_left hsqrt_le hB₃.le
          _ = lam * θ / 20 := by field_simp [hB₃.ne']
      have h2 := mul_le_mul_of_nonneg_right hB3_le ha0.le
      linarith
    linarith
  have hE_Rω : (∑ J : Finset (Fin (m + 1)), binomWeight θ J *
      ∫ x : Space J.card, R_J Kc J x * ω (R_J Kc J x) ∂(cubeProb J.card)) ≤
      (lam / 2) * θ * a := by
    have h2' := mul_le_mul_of_nonneg_left h2 (div_nonneg hM_pos.le hη0.le)
    have h3' := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hω_bd η).1)
    have hp1' := mul_le_mul_of_nonneg_left hpart1 ha0.le
    -- Total budget: lam * θ * (1/20 + 1/8 + 1/20 + 1/8 + 1/20 + 1/20) = (9/20) * lam * θ ≤ (1/2) * lam * θ!
    have hpos_la : 0 ≤ lam * θ * a := by positivity
    linarith
  -- Conclude (lam + κ) * a ≤ T from (1 - θ) * T ≥ lam * a - (lam / 2) * θ * a!
  have hT_lower : lam * a - (lam / 2) * θ * a ≤ (1 - θ) * T := by linarith
  have h1θ_pos : 0 < 1 - θ := by linarith
  have hprod_le : (1 - θ) * ((lam + κ) * a) ≤ (1 - θ) * T := by
    have hquad : (1 - θ) * (lam + κ) ≤ lam - (lam / 2) * θ := by
      dsimp only [κ]
      nlinarith [sq_nonneg θ]
    have := mul_le_mul_of_nonneg_right hquad ha0.le
    linarith
  exact le_of_mul_le_mul_left hprod_le h1θ_pos

/-! ### Section 9: Trimming bootstrap (`λ = 2`) and Theorem 1.3 (`th:full`) -/

/-- **Lemma 5.1 & Theorem 1.3 (`lem:diffuse` + `th:full`, §5).**
Given `Inputs.Goel278G`, proves both parts of Theorem 1.3:
1. `∃ C > 0, ∀ n ≥ 1, ∀ K ⊆ Q_n convex, 2 * missingFrac K - C * (missingFrac K)^(9/8) ≤ missingTrace K`.
2. `∃ τ c > 0, ∀ n ≥ 1, ∀ K ⊆ Q_n convex, (∀ i, ∀ᵐ t ∈ [-1,1], condMissingProb K i t ≤ τ) → (2 + c) * missingFrac K ≤ missingTrace K`. -/
theorem theorem_1_3_proof (hG : Inputs.Goel278G) :
    (∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
        2 * missingFrac K - C * (missingFrac K) ^ ((9 : ℝ) / 8) ≤ missingTrace K) ∧
    (∃ τ c : ℝ, 0 < τ ∧ 0 < c ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
        (∀ i : Fin n, ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
          condMissingProb K i t ≤ τ) →
        (2 + c) * missingFrac K ≤ missingTrace K) := by
  obtain ⟨lam, M_ω, ω, hlam_pos, hlam_le_two, hlam_le_M, hω_bd, hω_mono, hω_tendsto,
    hω_bound, hlam_ge_unif⟩ := exists_opt_ratio_and_modulus hG
  obtain ⟨τs, κ, hτs, hκ, hdiffuse⟩ :=
    lem_diffuse_lam hG hlam_pos hlam_le_two hlam_le_M hω_bd hω_mono hω_tendsto hω_bound
  obtain ⟨a₀, C_trim, ha₀, hC_trim, htrim⟩ := FaceStrips.lem_trim_summary
  obtain ⟨C₀, hC₀, hglob⟩ := global_missingTrace_lower
  -- Threshold a₁ > 0 where strip trimming produces a rescaled inner set satisfying condMissingProb ≤ τs
  let a₁ : ℝ := min a₀ ((τs / 2) ^ (6 : ℕ))
  have ha₁ : 0 < a₁ := lt_min ha₀ (by positivity)
  have htrim_bound : ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
      0 < missingFrac K → missingFrac K ≤ a₁ →
      ∃ (v A a' : ℝ), 0 < v ∧ 0 ≤ A ∧ 0 ≤ a' ∧
        missingFrac K = A + v * a' ∧
        (lam + κ) * (v * a') + (2 - C_trim * (missingFrac K) ^ ((1 : ℝ) / 8)) * A ≤
          missingTrace K := by
    intro n hn K hKc hKsub ha_pos ha_le
    have ha_le_a0 : missingFrac K ≤ a₀ := ha_le.trans (min_le_left _ _)
    obtain ⟨K', v, A, L, hK'c, hK'sub, hv0, hv1, hA0, hL0, _, _, hsplit, hcond', htr_le, _⟩ :=
      htrim n hn K hKc hKsub ha_pos ha_le_a0
    have h2tau_le : 2 * (missingFrac K) ^ ((1 : ℝ) / 6) ≤ τs := by
      have h1 : (missingFrac K) ^ ((1 : ℝ) / 6) ≤ ((τs / 2) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) :=
        Real.rpow_le_rpow ha_pos.le (ha_le.trans (min_le_right _ _)) (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      have h2 : (missingFrac K) ^ ((1 : ℝ) / 6) ≤ τs / 2 := by simpa using h1
      linarith
    have hcond_star : ∀ i : Fin n, ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
        condMissingProb K' i t ≤ τs := fun i =>
      (hcond' i).mono fun t ht => ht.trans h2tau_le
    have hT' := hdiffuse n hn K' hK'c hK'sub hcond_star
    have ha'0 : 0 ≤ missingFrac K' := (volFrac_bounds hK'sub).2.2.1
    have hvT' : v * ((lam + κ) * missingFrac K') ≤ v * missingTrace K' :=
      mul_le_mul_of_nonneg_left hT' hv0.le
    refine ⟨v, A, missingFrac K', hv0, hA0, ha'0, hsplit, ?_⟩
    linarith
  -- Deduce lam = 2!
  have hlam_eq_two : lam = 2 := by
    by_contra hne
    have hlt : lam < 2 := lt_of_le_of_ne hlam_le_two hne
    let ε : ℝ := min κ (2 - lam)
    have hε0 : 0 < ε := lt_min hκ (by linarith)
    let ρ : ℝ := min a₁ ((ε / (2 * C_trim)) ^ (8 : ℕ))
    have hρ0 : 0 < ρ := lt_min ha₁ (by positivity)
    have hbound_ρ : ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
        0 < missingFrac K → missingFrac K ≤ ρ →
        (lam + ε / 2) * missingFrac K ≤ missingTrace K := by
      intro n hn K hKc hKsub ha_pos ha_le
      obtain ⟨v, A, a', hv0, hA0, ha'0, hsplit, htr⟩ :=
        htrim_bound n hn K hKc hKsub ha_pos (ha_le.trans (min_le_left _ _))
      have ha18 : (missingFrac K) ^ ((1 : ℝ) / 8) ≤ ε / (2 * C_trim) := by
        have h1 : (missingFrac K) ^ ((1 : ℝ) / 8) ≤ ((ε / (2 * C_trim)) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) :=
          Real.rpow_le_rpow ha_pos.le (ha_le.trans (min_le_right _ _)) (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
        simpa using h1
      have hCerr : C_trim * (missingFrac K) ^ ((1 : ℝ) / 8) ≤ ε / 2 := by
        have h1 := mul_le_mul_of_nonneg_left ha18 hC_trim.le
        have hsimp : C_trim * (ε / (2 * C_trim)) = ε / 2 := by field_simp [hC_trim.ne']
        linarith
      have hcoef1 : lam + ε / 2 ≤ lam + κ := by linarith [min_le_left κ (2 - lam)]
      have hcoef2 : lam + ε / 2 ≤ 2 - C_trim * (missingFrac K) ^ ((1 : ℝ) / 8) := by
        linarith [min_le_right κ (2 - lam)]
      have hva' : 0 ≤ v * a' := mul_nonneg hv0.le ha'0
      rw [hsplit]
      nlinarith
    have hle := hlam_ge_unif (lam + ε / 2) ρ hρ0 hbound_ρ
    linarith
  -- Substitute lam = 2 to prove both parts of Theorem 1.3!
  subst hlam_eq_two
  constructor
  · -- Part 1: ∀ n ≥ 1, ∀ K ⊆ Q_n convex, 2 * a - C * a^(9/8) ≤ T
    let C : ℝ := max C_trim ((2 + C₀) / a₁ ^ ((9 : ℝ) / 8))
    have hC0 : 0 < C := lt_of_lt_of_le hC_trim (le_max_left _ _)
    refine ⟨C, hC0, fun n hn K hKc hKsub => ?_⟩
    set a := missingFrac K
    have ha_bd := volFrac_bounds hKsub
    by_cases ha0 : a = 0
    · rw [ha0, mul_zero, Real.zero_rpow (by norm_num), mul_zero, sub_zero]
      have hwb := hω_bound n K hKc hKsub
      rw [show missingFrac K = a from rfl, ha0, mul_zero, zero_mul, sub_zero] at hwb
      exact hwb
    have ha_pos : 0 < a := lt_of_le_of_ne ha_bd.2.2.1 (Ne.symm ha0)
    by_cases ha_le : a ≤ a₁
    · obtain ⟨v, A, a', hv0, hA0, ha'0, hsplit, htr⟩ :=
        htrim_bound n hn K hKc hKsub ha_pos ha_le
      change a = A + v * a' at hsplit
      have hva' : 0 ≤ v * a' := mul_nonneg hv0.le ha'0
      have hA_le_a : A ≤ a := by linarith
      have ha98 : a ^ ((1 : ℝ) / 8) * a = a ^ ((9 : ℝ) / 8) := by
        calc a ^ ((1 : ℝ) / 8) * a = a ^ ((1 : ℝ) / 8) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = a ^ ((1 : ℝ) / 8 + 1) := (Real.rpow_add ha_pos (1 / 8) 1).symm
          _ = a ^ ((9 : ℝ) / 8) := by norm_num
      have hC_ge : C_trim ≤ C := le_max_left _ _
      have ha18_nn : 0 ≤ a ^ ((1 : ℝ) / 8) := Real.rpow_nonneg ha_pos.le _
      have ha98_nn : 0 ≤ a ^ ((9 : ℝ) / 8) := Real.rpow_nonneg ha_pos.le _
      calc 2 * a - C * a ^ ((9 : ℝ) / 8)
          ≤ 2 * a - C_trim * a ^ ((9 : ℝ) / 8) := by nlinarith
        _ = 2 * a - C_trim * a ^ ((1 : ℝ) / 8) * a := by rw [← ha98]; ring
        _ ≤ 2 * a - C_trim * a ^ ((1 : ℝ) / 8) * A := by
            have := mul_le_mul_of_nonneg_left hA_le_a (mul_nonneg hC_trim.le ha18_nn)
            linarith
        _ = 2 * (v * a') + (2 - C_trim * a ^ ((1 : ℝ) / 8)) * A := by rw [hsplit]; ring
        _ ≤ (2 + κ) * (v * a') + (2 - C_trim * a ^ ((1 : ℝ) / 8)) * A := by nlinarith
        _ ≤ missingTrace K := htr
    · push Not at ha_le
      have hT_glob := hglob n hn K hKc hKsub
      have hC_ge : (2 + C₀) / a₁ ^ ((9 : ℝ) / 8) ≤ C := le_max_right _ _
      have ha1_pos : 0 < a₁ ^ ((9 : ℝ) / 8) := Real.rpow_pos_of_pos ha₁ _
      have ha_pow : a₁ ^ ((9 : ℝ) / 8) ≤ a ^ ((9 : ℝ) / 8) :=
        Real.rpow_le_rpow ha₁.le ha_le.le (by norm_num)
      have hCa : 2 + C₀ ≤ C * a ^ ((9 : ℝ) / 8) := by
        have h1 : 2 + C₀ ≤ C * a₁ ^ ((9 : ℝ) / 8) := (div_le_iff₀ ha1_pos).mp hC_ge
        have h2 : C * a₁ ^ ((9 : ℝ) / 8) ≤ C * a ^ ((9 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_left ha_pow hC0.le
        linarith
      linarith [ha_bd.2.2.2]
  · -- Part 2: ∃ τ c > 0, uniform slice condition → (2 + c) * a ≤ T
    exact ⟨τs, κ, hτs, hκ, hdiffuse⟩

end CubeTV.Proofs.RandomRestrict
