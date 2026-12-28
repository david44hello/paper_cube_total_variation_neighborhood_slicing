-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.CentroidMove

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeTV.Proofs.FaceStrips CubeTV.Proofs.CentroidMove
open scoped ENNReal Topology
namespace CubeTV.Proofs.WeakLower

/-!
# Lemma 4.1 (`lem:weak`, §4)

First linear lower bound `correctedTrace B K ≥ c * missingFrac K` for convex subsets `K ⊆ Q_n`
with small missing fraction `missingFrac K ≤ δ`. Proved by induction on `n` combining
`CentroidMove.lem_centroid` and `FaceStrips.lem_trim_summary`.
-/

/-- The quadratic lower barrier `F(s) = ε * s * (ρ - s)`. -/
private def barrier (ε ρ s : ℝ) : ℝ := ε * s * (ρ - s)

private lemma integral_finset_sum_local {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  suffices h : Integrable (fun x => ∑ i ∈ s, f i x) μ ∧
      (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ from h.2
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using integrable_zero α ℝ μ, by simp⟩
  | @insert a t ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add ht_int, by rw [integral_add ha_int ht_int, ht_eq]⟩

/-- On `Space 0`, every subset `K ⊆ cube 0` has `missingFrac K ∈ {0, 1}` and `correctedTrace B K = 0`. -/
private lemma space0_barrier {B ε ρ : ℝ} (hε : 0 < ε) (hρ : ρ ≤ 1) (K : Set (Space 0)) :
    barrier ε ρ (missingFrac K) ≤ correctedTrace B K := by
  have htr : missingTrace K = 0 := by simp [missingTrace]
  have hsq : sqNorm (retainedCentroid K) = 0 := by simp [sqNorm]
  have hH : correctedTrace B K = 0 := by simp [correctedTrace, htr, hsq]
  rw [hH]
  have hvol_cases : volFrac K = 0 ∨ volFrac K = 1 := by
    by_cases h0 : (0 : Space 0) ∈ K
    · right
      have hK_univ : K = Set.univ := by
        ext x; simp only [mem_univ, iff_true]
        convert h0
      rw [volFrac, hK_univ, pow_zero, div_one]
      have hcube : (Set.univ : Set (Space 0)) = cube 0 := by
        ext x; simp [Witnesses.cube_eq_pi]
      rw [hcube, Witnesses.vol_cube]; norm_num
    · left
      have hK_emp : K = ∅ := by
        ext x; simp only [mem_empty_iff_false, iff_false]
        intro hx; apply h0; convert hx
      simp [volFrac, vol, Measure.real, hK_emp]
  rcases hvol_cases with h | h
  · simp only [barrier, missingFrac, h, sub_zero, mul_one]
    exact mul_nonpos_of_nonneg_of_nonpos hε.le (by linarith)
  · simp [barrier, missingFrac, h]

/-- `sliceInCube K i t` is convex and contained in `cube n` whenever `K ⊆ cube (n + 1)` is convex. -/
private lemma sliceInCube_convex_sub {n : ℕ} {K : Set (Space (n + 1))}
    (hK : Convex ℝ K) (hsub : K ⊆ cube (n + 1)) (i : Fin (n + 1)) (t : ℝ) :
    Convex ℝ (sliceInCube K i t) ∧ sliceInCube K i t ⊆ cube n := by
  constructor
  · intro x hx y hy a b ha hb hab
    change i.insertNth t (a • x + b • y) ∈ K
    have hlin : i.insertNth t (a • x + b • y) = a • i.insertNth t x + b • i.insertNth t y := by
      ext k
      by_cases hki : k = i
      · subst hki
        simp only [Fin.insertNth_apply_same, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -t * hab
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        simp only [Fin.insertNth_apply_succAbove, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hlin]
    exact hK hx hy ha hb hab
  · intro y hy
    rw [Witnesses.cube_eq_pi]; intro j
    have h1 := (Witnesses.cube_eq_pi (n + 1) ▸ hsub hy) (i.succAbove j)
    simpa [Fin.insertNth_apply_succAbove] using h1

/-- `missingFrac (sliceInCube K i t) = condMissingProb K i t`. -/
private lemma missingFrac_sliceInCube_eq {n : ℕ} (K : Set (Space (n + 1))) (i : Fin (n + 1)) (t : ℝ) :
    missingFrac (sliceInCube K i t) = condMissingProb K i t := by
  simp only [missingFrac, volFrac, vol, condMissingProb, Nat.add_sub_cancel]
  congr 2
  -- Show volume (sliceInCube K i t) = volume (coordSlice K i t) via Fin.succAboveEquiv i
  let idx : Fin n ≃ {j : Fin (n + 1) // j ≠ i} :=
    { toFun := fun j => ⟨i.succAbove j, Fin.succAbove_ne i j⟩
      invFun := fun j => (Fin.exists_succAbove_eq j.2).choose
      left_inv := fun j => by
        have hspec := (Fin.exists_succAbove_eq (Fin.succAbove_ne i j)).choose_spec
        exact Fin.succAbove_right_injective hspec
      right_inv := fun j => Subtype.ext (Fin.exists_succAbove_eq j.2).choose_spec }
  let e : (Space n) ≃ᵐ ({j : Fin (n + 1) // j ≠ i} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) idx
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) idx
  have hpre : sliceInCube K i t = e ⁻¹' coordSlice K i t := by
    ext y
    simp only [sliceInCube, coordSlice, mem_ofPred_eq, mem_preimage]
    have hvec : insertCoord i t (e y) = i.insertNth t y := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [insertCoord, Fin.insertNth_apply_same]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        have hinv : idx.symm ⟨i.succAbove j, hki⟩ = j := idx.symm_apply_apply j
        simp only [insertCoord, dif_neg hki, Fin.insertNth_apply_succAbove, e,
          MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk, Equiv.piCongrLeft_apply_eq_cast,
          cast_eq, hinv]
    rw [hvec]
  rw [Measure.real, Measure.real, hpre, hmp.measure_preimage_emb e.measurableEmbedding]

/-- Basic properties of `missingFrac K` and `condMissingProb K i t` for convex `K ⊆ cube (n + 1)`:
`0 ≤ missingFrac K ≤ 1`, `condMissingProb K i` is integrable on `Icc (-1) 1` with average `missingFrac K`,
and `t ↦ correctedTrace B (sliceInCube K i t)` is integrable on `Icc (-1) 1`. -/
private lemma slice_integrability_and_avg {n : ℕ} {K : Set (Space (n + 1))}
    (hK : Convex ℝ K) (hsub : K ⊆ cube (n + 1)) (B : ℝ) (i : Fin (n + 1)) :
    0 ≤ missingFrac K ∧ missingFrac K ≤ 1 ∧
    IntegrableOn (fun t => condMissingProb K i t) (Icc (-1 : ℝ) 1) volume ∧
    IntegrableOn (fun t => (condMissingProb K i t - missingFrac K) ^ 2) (Icc (-1 : ℝ) 1) volume ∧
    (∫ t in Icc (-1 : ℝ) 1, condMissingProb K i t) / 2 = missingFrac K ∧
    IntegrableOn (fun t => correctedTrace B (sliceInCube K i t)) (Icc (-1 : ℝ) 1) volume := by
  have hK_nm : NullMeasurableSet K volume := hK.nullMeasurableSet (μ := volume)
  have hvol_le : vol K ≤ (2 : ℝ) ^ (n + 1) := by
    have h1 : vol K ≤ vol (cube (n + 1)) :=
      ENNReal.toReal_mono (Witnesses.cube_symmBody (n + 1)).compact.measure_lt_top.ne (measure_mono hsub)
    rwa [Witnesses.vol_cube] at h1
  have hvf0 : 0 ≤ volFrac K := div_nonneg ENNReal.toReal_nonneg (by positivity)
  have hvf1 : volFrac K ≤ 1 := (div_le_one (by positivity)).mpr hvol_le
  have ha0 : 0 ≤ missingFrac K := by simp [missingFrac]; linarith
  have ha1 : missingFrac K ≤ 1 := by simp [missingFrac]; linarith
  -- Split Space (n + 1) ≃ᵐ ℝ × Space n via piFinSuccAbove i
  let e : Space (n + 1) ≃ᵐ ℝ × Space n := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  -- Use a measurable set K₀ =ᵐ K inside cube (n + 1) so indicator Fubini works cleanly!
  obtain ⟨K₀, hK₀_sub, hK₀_m, hK₀_ae⟩ := hK_nm.exists_measurable_subset_ae_eq
  let E : Set (ℝ × Space n) := e.symm ⁻¹' K₀
  have hEm : MeasurableSet E := hK₀_m.preimage e.symm.measurable
  have hE_sub : E ⊆ Icc (-1 : ℝ) 1 ×ˢ cube n := by
    rintro ⟨t, y⟩ hy
    have hyK : e.symm (t, y) ∈ cube (n + 1) := hsub (hK₀_sub hy)
    have hpi := Witnesses.cube_eq_pi (n + 1) ▸ hyK
    have he0 : e.symm (t, y) i = t := by simp [e]
    have hej : ∀ j : Fin n, e.symm (t, y) (i.succAbove j) = y j := fun j => by simp [e]
    exact ⟨by simpa [he0] using hpi i, by rw [Witnesses.cube_eq_pi]; intro j; simpa [hej j] using hpi (i.succAbove j)⟩
  have hE_fin : (volume.prod volume) E < ⊤ :=
    lt_of_le_of_lt (measure_mono hE_sub)
      (by rw [Measure.prod_prod]; exact ENNReal.mul_lt_top isCompact_Icc.measure_lt_top (Witnesses.cube_symmBody n).compact.measure_lt_top)
  -- Almost every slice of E agrees with sliceInCube K i t a.e. in Space n!
  have hae_K_K₀ : (K : Set (Space (n + 1))) =ᵐ[volume] K₀ := hK₀_ae.symm
  have hae_E_slice : ∀ᵐ t ∂volume, {y : Space n | (t, y) ∈ E} =ᵐ[volume] sliceInCube K i t := by
    have hdiff_null : volume (symmDiff (e.symm ⁻¹' K) E) = 0 := by
      have hpre_sd : symmDiff (e.symm ⁻¹' K) E = e.symm ⁻¹' (K \ K₀ ∪ K₀ \ K) := rfl
      rw [hpre_sd, hmp.symm.measure_preimage_emb e.symm.measurableEmbedding]
      exact measure_union_null (ae_eq_set.mp hae_K_K₀).1 (ae_eq_set.mp hae_K_K₀).2
    have hzero_prod : (volume.prod volume) (symmDiff (e.symm ⁻¹' K) E) = 0 := by
      rwa [← Measure.volume_eq_prod]
    obtain ⟨N, hN_sub, hNm, hN_zero⟩ := exists_measurable_superset_of_null hzero_prod
    have hlint : ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' N) = 0 := by
      rw [← Measure.prod_apply hNm, hN_zero]
    have hae_N : ∀ᵐ t ∂volume, volume (Prod.mk t ⁻¹' N) = 0 :=
      (lintegral_eq_zero_iff (measurable_measure_prodMk_left hNm)).mp hlint
    filter_upwards [hae_N] with t ht
    have he_eq : ∀ y : Space n, e.symm (t, y) = i.insertNth t y := fun y => by ext k; simp [e]
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun y hy => hN_sub ?_) ht, measure_mono_null (fun y hy => hN_sub ?_) ht⟩
    · right; exact ⟨hy.1, by change e.symm (t, y) ∉ K; rw [he_eq]; exact hy.2⟩
    · left; exact ⟨by change e.symm (t, y) ∈ K; rw [he_eq]; exact hy.1, hy.2⟩
  -- Helper: Fubini for any continuous function g : Space n → ℝ
  have hfub_slice : ∀ (g : Space n → ℝ), Continuous g →
      AEStronglyMeasurable (fun t => ∫ y in sliceInCube K i t, g y) (volume.restrict (Icc (-1 : ℝ) 1)) ∧
      (∫ t in Icc (-1 : ℝ) 1, ∫ y in sliceInCube K i t, g y) =
        ∫ x in K, g (fun j => x (i.succAbove j)) := by
    intro g hg
    have hintE : Integrable (E.indicator fun q : ℝ × Space n => g q.2) (volume.prod volume) := by
      rw [integrable_indicator_iff hEm]
      exact (hg.comp continuous_snd).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (Witnesses.cube_symmBody n).compact) |>.mono_set hE_sub
    have hmeas_E : Integrable (fun t : ℝ => ∫ y : Space n, E.indicator (fun q : ℝ × Space n => g q.2) (t, y)) volume :=
      hintE.integral_prod_left
    have hae_eq_fn : (fun t : ℝ => ∫ y : Space n, E.indicator (fun q : ℝ × Space n => g q.2) (t, y)) =ᵐ[volume]
        fun t => ∫ y in sliceInCube K i t, g y := by
      filter_upwards [hae_E_slice] with t ht
      have h1 : (fun y : Space n => E.indicator (fun q : ℝ × Space n => g q.2) (t, y)) =
          fun y => {y : Space n | (t, y) ∈ E}.indicator g y := by ext y; by_cases hy : (t, y) ∈ E <;> simp [hy]
      have hEt_m : MeasurableSet {y : Space n | (t, y) ∈ E} := hEm.preimage measurable_prodMk_left
      rw [h1, integral_indicator hEt_m]
      exact setIntegral_congr_set ht
    have hmeas_slice : AEStronglyMeasurable (fun t => ∫ y in sliceInCube K i t, g y)
        (volume.restrict (Icc (-1 : ℝ) 1)) :=
      (hmeas_E.aestronglyMeasurable.congr hae_eq_fn).restrict
    refine ⟨hmeas_slice, ?_⟩
    -- Equality of integrals: ∫_{Icc (-1) 1} = ∫_ℝ (since E ⊆ Icc (-1) 1 ×ˢ cube n) = ∫_{E} = ∫_{K₀} = ∫_{K}!
    have hzero_out : ∀ t ∉ Icc (-1 : ℝ) 1, (∫ y : Space n, E.indicator (fun q : ℝ × Space n => g q.2) (t, y)) = 0 := by
      intro t ht
      have h0 : (fun y : Space n => E.indicator (fun q : ℝ × Space n => g q.2) (t, y)) = 0 := by
        ext y; have hnot : (t, y) ∉ E := fun hm => ht (hE_sub hm).1; simp [hnot]
      simp [h0]
    have hIcc_eq_univ : (∫ t in Icc (-1 : ℝ) 1, ∫ y in sliceInCube K i t, g y) =
        ∫ t : ℝ, ∫ y : Space n, E.indicator (fun q : ℝ × Space n => g q.2) (t, y) := by
      rw [integral_congr_ae hae_eq_fn.restrict.symm, ← integral_indicator measurableSet_Icc]
      congr 1; ext t; by_cases ht : t ∈ Icc (-1 : ℝ) 1 <;> simp [ht, hzero_out]
    rw [hIcc_eq_univ, ← integral_prod _ hintE, ← Measure.volume_eq_prod]
    have hrew : (fun x : Space (n + 1) => E.indicator (fun q : ℝ × Space n => g q.2) (e x)) =
        K₀.indicator (fun x => g (fun j => x (i.succAbove j))) := by
      ext x
      have hx : e x ∈ E ↔ x ∈ K₀ := by simp [E]
      by_cases hmem : x ∈ K₀
      · rw [indicator_of_mem hmem, indicator_of_mem (hx.mpr hmem)]; rfl
      · rw [indicator_of_notMem hmem, indicator_of_notMem (mt hx.mp hmem)]
    rw [← hmp.integral_comp e.measurableEmbedding (E.indicator fun q : ℝ × Space n => g q.2), hrew,
      integral_indicator hK₀_m]
    exact setIntegral_congr_set hae_K_K₀.symm
  -- 1. volFrac (sliceInCube K i t) = 1 - condMissingProb K i t is integrable and averages to volFrac K!
  obtain ⟨hmeas_vol, hint_vol⟩ := hfub_slice (fun _ => (1 : ℝ)) continuous_const
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hmeas_vol hint_vol
  have hr_eq : ∀ t, condMissingProb K i t = 1 - vol (sliceInCube K i t) / (2 : ℝ) ^ n := fun t => by
    rw [← missingFrac_sliceInCube_eq, missingFrac, volFrac]
  have hr_meas : AEStronglyMeasurable (fun t => condMissingProb K i t) (volume.restrict (Icc (-1 : ℝ) 1)) := by
    have : (fun t => condMissingProb K i t) = fun t => 1 - (volume.real (sliceInCube K i t)) * ((2 : ℝ) ^ n)⁻¹ := by
      ext t; rw [hr_eq t, vol, div_eq_mul_inv]
    rw [this]
    exact aestronglyMeasurable_const.sub (hmeas_vol.mul_const _)
  have hr_bd : ∀ t, 0 ≤ condMissingProb K i t ∧ condMissingProb K i t ≤ 1 := by
    intro t
    rw [hr_eq t]
    have h1 : 0 ≤ vol (sliceInCube K i t) / (2 : ℝ) ^ n := div_nonneg ENNReal.toReal_nonneg (by positivity)
    have h2 : vol (sliceInCube K i t) / (2 : ℝ) ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hle : vol (sliceInCube K i t) ≤ vol (cube n) :=
        ENNReal.toReal_mono (Witnesses.cube_symmBody n).compact.measure_lt_top.ne
          (measure_mono (sliceInCube_convex_sub hK hsub i t).2)
      rwa [Witnesses.vol_cube] at hle
    exact ⟨by linarith, by linarith⟩
  have hr_int : IntegrableOn (fun t => condMissingProb K i t) (Icc (-1 : ℝ) 1) volume :=
    Integrable.of_bound hr_meas 1 (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
      rw [Real.norm_eq_abs, abs_of_nonneg (hr_bd t).1]; exact (hr_bd t).2)
  have hr2_int : IntegrableOn (fun t => (condMissingProb K i t - missingFrac K) ^ 2) (Icc (-1 : ℝ) 1) volume :=
    Integrable.of_bound ((hr_meas.sub aestronglyMeasurable_const).pow 2) 1 (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := hr_bd t
      nlinarith [ha0, ha1])
  have hr_avg : (∫ t in Icc (-1 : ℝ) 1, condMissingProb K i t) / 2 = missingFrac K := by
    have hrew : (fun t => condMissingProb K i t) = fun t => 1 - vol (sliceInCube K i t) / (2 : ℝ) ^ n :=
      funext hr_eq
    have hvol_int : IntegrableOn (fun t => vol (sliceInCube K i t)) (Icc (-1 : ℝ) 1) volume :=
      Integrable.of_bound hmeas_vol ((2 : ℝ) ^ n) (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
        have hvol_nn : 0 ≤ vol (sliceInCube K i t) := ENNReal.toReal_nonneg
        rw [Real.norm_eq_abs, abs_of_nonneg hvol_nn]
        have hle : vol (sliceInCube K i t) ≤ vol (cube n) :=
          ENNReal.toReal_mono (Witnesses.cube_symmBody n).compact.measure_lt_top.ne
            (measure_mono (sliceInCube_convex_sub hK hsub i t).2)
        rwa [Witnesses.vol_cube] at hle)
    rw [hrew, integral_sub (integrableOn_const (C := (1 : ℝ)) (hs := by simp)) (hvol_int.div_const _),
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc, integral_div]
    change (max (1 - -1) 0 - (∫ t in Icc (-1 : ℝ) 1, volume.real (sliceInCube K i t)) / (2 : ℝ) ^ n) / 2 = missingFrac K
    rw [hint_vol]
    rw [missingFrac, volFrac, vol, pow_succ]
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    norm_num; field_simp [h2ne]
  -- 2. Integrability of t ↦ correctedTrace B (sliceInCube K i t) on Icc (-1) 1
  have hH_int : IntegrableOn (fun t => correctedTrace B (sliceInCube K i t)) (Icc (-1 : ℝ) 1) volume := by
    -- Express missingTrace (sliceInCube K i t) = (n * vol(slice) - 3 * ∫_{slice} sqNorm) / 2^n!
    have htr_eq : ∀ t, missingTrace (sliceInCube K i t) =
        ((n : ℝ) * vol (sliceInCube K i t) - 3 * ∫ y in sliceInCube K i t, sqNorm y) / (2 : ℝ) ^ n := by
      intro t
      set S := sliceInCube K i t
      have hSc : Convex ℝ S := (sliceInCube_convex_sub hK hsub i t).1
      have hSs : S ⊆ cube n := (sliceInCube_convex_sub hK hsub i t).2
      have hSnm : NullMeasurableSet S volume := hSc.nullMeasurableSet (μ := volume)
      obtain ⟨S₀, hS₀_sub, hS₀_m, hS₀_ae⟩ := hSnm.exists_measurable_subset_ae_eq
      have hS₀_subQ : S₀ ⊆ cube n := Subset.trans hS₀_sub hSs
      have hae_cp : (S : Set (Space n)) =ᵐ[cubeProb n] S₀ := by
        have hvol0 := ae_eq_set.mp hS₀_ae
        rw [ae_eq_set]; unfold cubeProb
        exact ⟨by rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
            measure_mono_null inter_subset_left hvol0.2, smul_zero],
          by rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
            measure_mono_null inter_subset_left hvol0.1, smul_zero]⟩
      have hcoord_tr : ∀ j : Fin n, missingTraceCoord S j =
          ((2 : ℝ) ^ n)⁻¹ * (vol S₀ - 3 * ∫ y in S₀, (y j) ^ 2) := by
        intro j
        unfold missingTraceCoord
        have hae_ind : Sᶜ.indicator (coordScore j) =ᵐ[cubeProb n] S₀ᶜ.indicator (coordScore j) :=
          hae_cp.mono fun x hx => by by_cases h : x ∈ S <;> simp [h, ← hx]
        rw [integral_congr_ae hae_ind]
        unfold cubeProb
        rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul]
        congr 1
        have hcj_cont : Continuous (coordScore j) := by unfold coordScore; fun_prop
        have hQ_int : IntegrableOn (coordScore j) (cube n) volume :=
          hcj_cont.continuousOn.integrableOn_compact (Witnesses.cube_symmBody n).compact
        have hS₀_int : IntegrableOn (S₀.indicator (coordScore j)) (cube n) volume := hQ_int.indicator hS₀_m
        have hS₀c_int : IntegrableOn (S₀ᶜ.indicator (coordScore j)) (cube n) volume := hQ_int.indicator hS₀_m.compl
        have hadd_fn : (fun y => S₀.indicator (coordScore j) y + S₀ᶜ.indicator (coordScore j) y) = coordScore j := by
          ext y; by_cases hy : y ∈ S₀ <;> simp [hy]
        have hQ_zero : (∫ y in cube n, coordScore j y) = 0 := by
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos j).ne'
          let ej : Space (m' + 1) ≃ᵐ ℝ × Space m' := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j
          have hmpj : MeasurePreserving ej volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) j
          have hpre_Q : cube (m' + 1) = ej ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ cube m') := by
            ext x
            have hej_app : ej x = (x j, fun l => x (j.succAbove l)) := by
              simp only [ej, MeasurableEquiv.piFinSuccAbove_apply]; rfl
            simp only [mem_preimage, hej_app, mem_prod, mem_Icc, Witnesses.cube_eq_pi, mem_univ_pi]
            constructor
            · intro hx; exact ⟨hx j, fun l => hx (j.succAbove l)⟩
            · rintro ⟨hxj, hrest⟩ k
              by_cases hkj : k = j
              · subst hkj; exact hxj
              · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hkj; exact hrest l
          have hQm : MeasurableSet (Icc (-1 : ℝ) 1 ×ˢ cube m') :=
            measurableSet_Icc.prod (Witnesses.cube_symmBody m').compact.isClosed.measurableSet
          rw [← integral_indicator (Witnesses.cube_symmBody (m' + 1)).compact.isClosed.measurableSet]
          have hrew_Q : (cube (m' + 1)).indicator (coordScore j) =
              fun x => (Icc (-1 : ℝ) 1 ×ˢ cube m').indicator (fun q : ℝ × Space m' => (3 * q.1 ^ 2 - 1) * (1 : ℝ)) (ej x) := by
            ext x
            have hiff : x ∈ cube (m' + 1) ↔ ej x ∈ Icc (-1 : ℝ) 1 ×ˢ cube m' := by rw [hpre_Q]; rfl
            by_cases hx : x ∈ cube (m' + 1)
            · rw [indicator_of_mem hx, indicator_of_mem (hiff.mp hx)]
              have hej1 : (ej x).1 = x j := rfl
              simp [coordScore, hej1]
            · rw [indicator_of_notMem hx, indicator_of_notMem (mt hiff.mpr hx)]
          rw [hrew_Q, hmpj.integral_comp ej.measurableEmbedding _, integral_indicator hQm,
            Measure.volume_eq_prod, setIntegral_prod_mul (f := fun t : ℝ => 3 * t ^ 2 - 1) (g := fun _ : Space m' => (1 : ℝ))]
          have h1d0 : (∫ t in Icc (-1 : ℝ) 1, (3 * t ^ 2 - 1 : ℝ)) = 0 := by
            rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
              intervalIntegral.integral_sub
                ((by fun_prop : Continuous fun t : ℝ => 3 * t ^ 2).intervalIntegrable _ _)
                (continuous_const.intervalIntegrable _ _),
              intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
            norm_num
          rw [h1d0, zero_mul]
        have hneg : (∫ y in cube n, S₀ᶜ.indicator (coordScore j) y) =
            -(∫ y in cube n, S₀.indicator (coordScore j) y) := by
          have := integral_add hS₀_int hS₀c_int
          rw [hadd_fn, hQ_zero] at this; linarith
        rw [hneg, setIntegral_indicator hS₀_m, inter_eq_right.mpr hS₀_subQ]
        unfold coordScore
        have h1 : IntegrableOn (fun y : Space n => 3 * (y j) ^ 2) S₀ volume :=
          ((by fun_prop : Continuous fun y : Space n => 3 * (y j) ^ 2).continuousOn.integrableOn_compact
            (Witnesses.cube_symmBody n).compact).mono_set hS₀_subQ
        have h2 : IntegrableOn (fun _ : Space n => (1 : ℝ)) S₀ volume :=
          (continuousOn_const.integrableOn_compact (Witnesses.cube_symmBody n).compact).mono_set hS₀_subQ
        rw [integral_sub h1 h2, integral_const_mul, setIntegral_const, smul_eq_mul, mul_one]
        change -(3 * (∫ y in S₀, y j ^ 2) - vol S₀) = _
        ring
      unfold missingTrace
      simp_rw [hcoord_tr, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hsq_sum : (∑ j : Fin n, ∫ y in S₀, (y j) ^ 2) = ∫ y in S₀, sqNorm y := by
        unfold sqNorm
        exact (integral_finset_sum_local (μ := volume.restrict S₀) Finset.univ (fun j (y : Space n) => (y j) ^ 2) fun j _ =>
          (by fun_prop : Continuous fun y : Space n => (y j) ^ 2).continuousOn.integrableOn_compact
            (Witnesses.cube_symmBody n).compact |>.mono_set hS₀_subQ).symm
      have hvol_eq : vol S₀ = vol S := by
        unfold vol; rw [Measure.real, Measure.real, measure_congr hS₀_ae]
      have hsq_ae : (∫ y in S₀, sqNorm y) = ∫ y in S, sqNorm y := setIntegral_congr_set hS₀_ae
      rw [hsq_sum, hvol_eq, hsq_ae]; ring
    have hcent_eq : ∀ t, volFrac (sliceInCube K i t) * sqNorm (retainedCentroid (sliceInCube K i t)) =
        if vol (sliceInCube K i t) = 0 then 0
        else (∑ j : Fin n, (∫ y in sliceInCube K i t, y j) ^ 2) / ((2 : ℝ) ^ n * vol (sliceInCube K i t)) := by
      intro t
      set S := sliceInCube K i t
      have hSs : S ⊆ cube n := (sliceInCube_convex_sub hK hsub i t).2
      have hSnm : NullMeasurableSet S volume := (sliceInCube_convex_sub hK hsub i t).1.nullMeasurableSet (μ := volume)
      obtain ⟨S₀, hS₀_sub, hS₀_m, hS₀_ae⟩ := hSnm.exists_measurable_subset_ae_eq
      have hS₀_subQ : S₀ ⊆ cube n := Subset.trans hS₀_sub hSs
      have hae_cp : (S : Set (Space n)) =ᵐ[cubeProb n] S₀ := by
        have hvol0 := ae_eq_set.mp hS₀_ae
        rw [ae_eq_set]; unfold cubeProb
        exact ⟨by rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
            measure_mono_null inter_subset_left hvol0.2, smul_zero],
          by rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
            measure_mono_null inter_subset_left hvol0.1, smul_zero]⟩
      have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      by_cases hv0 : vol S = 0
      · simp [volFrac, hv0]
      · have hvf_ne : volFrac S ≠ 0 := div_ne_zero hv0 h2ne
        rw [if_neg hv0]
        simp only [retainedCentroid, if_neg hvf_ne, sqNorm]
        have hcoord : ∀ j : Fin n, (∫ y, S.indicator (fun z => z j) y ∂(cubeProb n)) / volFrac S =
            (∫ y in S, y j) / vol S := by
          intro j
          rw [integral_congr_ae (show S.indicator (fun z : Space n => z j) =ᵐ[cubeProb n]
            S₀.indicator (fun z : Space n => z j) from hae_cp.mono fun x hx => by by_cases h : x ∈ S <;> simp [h, ← hx])]
          unfold cubeProb volFrac
          rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul,
            setIntegral_indicator hS₀_m, inter_eq_right.mpr hS₀_subQ, setIntegral_congr_set hS₀_ae]
          field_simp [h2ne, hv0]
        simp_rw [hcoord, div_pow, ← Finset.sum_div]
        unfold volFrac
        field_simp [h2ne, hv0]
    obtain ⟨hmeas_sq, _⟩ := hfub_slice (sqNorm (n := n)) (by unfold sqNorm; fun_prop)
    have hmeas_tr : AEStronglyMeasurable (fun t => missingTrace (sliceInCube K i t))
        (volume.restrict (Icc (-1 : ℝ) 1)) := by
      rw [show (fun t => missingTrace (sliceInCube K i t)) =
          fun t => ((n : ℝ) * volume.real (sliceInCube K i t) - 3 * ∫ y in sliceInCube K i t, sqNorm y) *
            ((2 : ℝ) ^ n)⁻¹ from by ext t; rw [htr_eq t, vol, div_eq_mul_inv]]
      exact ((hmeas_vol.const_mul (n : ℝ)).sub (hmeas_sq.const_mul 3)).mul_const _
    have hmeas_cent : AEStronglyMeasurable
        (fun t => volFrac (sliceInCube K i t) * sqNorm (retainedCentroid (sliceInCube K i t)))
        (volume.restrict (Icc (-1 : ℝ) 1)) := by
      rw [show (fun t => volFrac (sliceInCube K i t) * sqNorm (retainedCentroid (sliceInCube K i t))) =
          fun t => (∑ j : Fin n, (∫ y in sliceInCube K i t, y j) ^ 2) *
            ((2 : ℝ) ^ n * volume.real (sliceInCube K i t))⁻¹ from by
        ext t; rw [hcent_eq t, vol]; by_cases hv : volume.real (sliceInCube K i t) = 0 <;> simp [hv, div_eq_mul_inv]]
      have hmeas_num : AEStronglyMeasurable (fun t => ∑ j : Fin n, (∫ y in sliceInCube K i t, y j) ^ 2)
          (volume.restrict (Icc (-1 : ℝ) 1)) :=
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
          (hfub_slice (fun y : Space n => y j) (continuous_apply j)).1.pow 2
      exact hmeas_num.mul ((hmeas_vol.const_mul ((2 : ℝ) ^ n)).aemeasurable.inv.aestronglyMeasurable)
    have hmeas_H : AEStronglyMeasurable (fun t => correctedTrace B (sliceInCube K i t))
        (volume.restrict (Icc (-1 : ℝ) 1)) := by
      have : (fun t => correctedTrace B (sliceInCube K i t)) =
          fun t => missingTrace (sliceInCube K i t) +
            B * (volFrac (sliceInCube K i t) * sqNorm (retainedCentroid (sliceInCube K i t))) := by
        ext t; simp [correctedTrace, mul_assoc]
      rw [this]
      exact hmeas_tr.add (hmeas_cent.const_mul B)
    refine Integrable.of_bound hmeas_H (4 * (n : ℝ) + |B| * (n : ℝ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
    set S := sliceInCube K i t
    have hSs : S ⊆ cube n := (sliceInCube_convex_sub hK hsub i t).2
    have hvolS_le : vol S ≤ (2 : ℝ) ^ n := by
      have hle : vol S ≤ vol (cube n) :=
        ENNReal.toReal_mono (Witnesses.cube_symmBody n).compact.measure_lt_top.ne (measure_mono hSs)
      rwa [Witnesses.vol_cube] at hle
    have hsqS_nn : 0 ≤ ∫ y in S, sqNorm y := setIntegral_nonneg_of_ae (Eventually.of_forall fun y => by
      unfold sqNorm; exact Finset.sum_nonneg fun j _ => sq_nonneg _)
    have hae_cube : ∀ᵐ y ∂(volume.restrict S), y ∈ cube n :=
      ae_mono (Measure.restrict_mono hSs le_rfl)
        (ae_restrict_mem (Witnesses.cube_symmBody n).compact.isClosed.measurableSet)
    have hsqS_le : (∫ y in S, sqNorm y) ≤ (n : ℝ) * vol S := by
      have h1 : (∫ y in S, sqNorm y) ≤ ∫ _y in S, (n : ℝ) := by
        refine integral_mono_ae
          (((by unfold sqNorm; fun_prop : Continuous (sqNorm (n := n))).continuousOn.integrableOn_compact
            (Witnesses.cube_symmBody n).compact).mono_set hSs)
          ((continuousOn_const.integrableOn_compact (Witnesses.cube_symmBody n).compact).mono_set hSs) ?_
        filter_upwards [hae_cube] with y hy
        unfold sqNorm
        calc ∑ j : Fin n, (y j) ^ 2 ≤ ∑ _j : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ => by
                have h1 : |y j| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hy) j (mem_univ j))
                nlinarith [sq_abs (y j), abs_nonneg (y j)]
          _ = (n : ℝ) := by simp
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      exact h1
    have htr_abs : |missingTrace S| ≤ 4 * (n : ℝ) := by
      rw [htr_eq t, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
      have hnum : |(n : ℝ) * vol S - 3 * ∫ y in S, sqNorm y| ≤ 4 * (n : ℝ) * vol S := by
        rw [abs_le]; constructor <;> nlinarith [ENNReal.toReal_nonneg (a := volume S)]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hcent_abs : |volFrac S * sqNorm (retainedCentroid S)| ≤ (n : ℝ) := by
      rw [hcent_eq t]
      by_cases hv0 : vol S = 0
      · rw [if_pos hv0, abs_zero]; exact Nat.cast_nonneg n
      · rw [if_neg hv0]
        have hv_pos : 0 < vol S := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hv0)
        have hcoord_le : ∀ j : Fin n, (∫ y in S, y j) ^ 2 ≤ (vol S) ^ 2 := by
          intro j
          have h1 : |∫ y in S, y j| ≤ vol S := by
            calc |∫ y in S, y j| ≤ ∫ y in S, |y j| := abs_integral_le_integral_abs
              _ ≤ ∫ _y in S, (1 : ℝ) := by
                refine integral_mono_ae
                  (((continuous_apply j).abs.continuousOn.integrableOn_compact
                    (Witnesses.cube_symmBody n).compact).mono_set hSs)
                  ((continuousOn_const.integrableOn_compact (Witnesses.cube_symmBody n).compact).mono_set hSs) ?_
                filter_upwards [hae_cube] with y hy
                exact abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hy) j (mem_univ j))
              _ = vol S := by rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
          nlinarith [sq_abs (∫ y in S, y j), abs_nonneg (∫ y in S, y j)]
        have hsum_le : (∑ j : Fin n, (∫ y in S, y j) ^ 2) ≤ (n : ℝ) * (vol S) ^ 2 := by
          calc ∑ j : Fin n, (∫ y in S, y j) ^ 2 ≤ ∑ _j : Fin n, (vol S) ^ 2 :=
                Finset.sum_le_sum fun j _ => hcoord_le j
            _ = (n : ℝ) * (vol S) ^ 2 := by simp
        have hnn : 0 ≤ (∑ j : Fin n, (∫ y in S, y j) ^ 2) / ((2 : ℝ) ^ n * vol S) :=
          div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        rw [abs_of_nonneg hnn, div_le_iff₀ (by positivity)]
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
    rw [Real.norm_eq_abs, correctedTrace, mul_assoc]
    calc |missingTrace S + B * (volFrac S * sqNorm (retainedCentroid S))|
        ≤ |missingTrace S| + |B * (volFrac S * sqNorm (retainedCentroid S))| := abs_add_le _ _
      _ = |missingTrace S| + |B| * |volFrac S * sqNorm (retainedCentroid S)| := by rw [abs_mul]
      _ ≤ 4 * (n : ℝ) + |B| * (n : ℝ) := by nlinarith [abs_nonneg B]
  exact ⟨ha0, ha1, hr_int, hr2_int, hr_avg, hH_int⟩

set_option maxHeartbeats 600000 in
/-- **Lemma 4.1 (§4 `lem:weak`).**
Given `Inputs.Goel278G`, there exist absolute constants `B > 0`, `c > 0`, `δ > 0` such that
every `n ≥ 1` and every convex `K ⊆ Q_n` with `missingFrac K ≤ δ` satisfies
`c * missingFrac K ≤ correctedTrace B K`. -/
theorem lem_weak (hG : Inputs.Goel278G) :
    ∃ B c δ : ℝ, 0 < B ∧ 0 < c ∧ 0 < δ ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
        missingFrac K ≤ δ → c * missingFrac K ≤ correctedTrace B K := by
  obtain ⟨B₀, C_cent, hB₀, hC_cent, hcent⟩ := CentroidMove.lem_centroid hG
  obtain ⟨a₀, C_trim, ha₀, hC_trim, htrim⟩ := FaceStrips.lem_trim_summary
  let B : ℝ := B₀
  have hB : 0 < B := hB₀
  obtain ⟨hH_ge_cent, hcent_eps⟩ := hcent B le_rfl
  obtain ⟨τ₀, hτ₀, hcent_half⟩ := hcent_eps (1 / 2) (by norm_num)
  -- Choose ε and ρ small enough for both cases of the induction!
  let ε : ℝ := min 1 (1 / (6 * C_cent + 2))
  have hε0 : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεC : 3 * C_cent * ε ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (6 * C_cent + 2) := min_le_right _ _
    have h2 : ε * (6 * C_cent + 2) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  -- Choose ρ > 0 small enough that:
  -- (1) ρ ≤ min (1/2) (min a₀ (min (τ₀ / 2) ((τ₀ / 2) ^ 6)))
  -- (2) C_trim * ρ^(1/2) ≤ 1
  -- (3) C_trim * ρ^(1/8) + B * C_trim * √(ρ * log(e / ρ)) ≤ 1 (since √(s log(e/s)) ≤ √(e^(1/2)) * s^(1/4)!)
  -- Using the elementary bound log(e / s) ≤ e / s^(1/2) (actually log u ≤ u^(1/2) * 2 for all u > 0:
  -- log(u) = 2 * log(u^(1/2)) ≤ 2 * (u^(1/2) - 1) ≤ 2 * u^(1/2)!),
  -- so s * log(e / s) ≤ 2 * √e * s^(1/2), hence √(s * log(e / s)) ≤ 2 * s^(1/4)!
  let M_err : ℝ := C_trim + 3 * B * C_trim + 1
  have hM_err : 0 < M_err := by positivity
  let ρ : ℝ := min (1 / 2) (min a₀ (min ((1 / 4 : ℝ) ^ 6) (min ((τ₀ / 2) ^ 6) ((1 / (2 * M_err)) ^ 8))))
  have hρ0 : 0 < ρ := by
    refine lt_min (by norm_num) (lt_min ha₀ (lt_min (by norm_num) (lt_min (by positivity) (by positivity))))
  have hρ_half : ρ ≤ 1 / 2 := min_le_left _ _
  have hρ_a0 : ρ ≤ a₀ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ_q6 : ρ ≤ (1 / 4 : ℝ) ^ 6 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hρ_tau6 : ρ ≤ (τ₀ / 2) ^ 6 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hρ_err8 : ρ ≤ (1 / (2 * M_err)) ^ 8 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  -- Prove barrier ε ρ (missingFrac K) ≤ correctedTrace B K for ALL n : ℕ and ALL convex K ⊆ cube n!
  have hind : ∀ (n : ℕ) (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
      barrier ε ρ (missingFrac K) ≤ correctedTrace B K := by
    intro n
    induction n with
    | zero =>
      intro K _ _
      exact space0_barrier hε0 (by linarith) K
    | succ m ih =>
      -- Step 1: Prove the small-conditional-loss case first!
      have hsmall : ∀ (K : Set (Space (m + 1))), Convex ℝ K → K ⊆ cube (m + 1) →
          (∀ i : Fin (m + 1), ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
            condMissingProb K i t ≤ min τ₀ (1 / 2)) →
          barrier ε ρ (missingFrac K) ≤ correctedTrace B K := by
        intro K hK hsub hcond
        have hτ'_pos : 0 < min τ₀ (1 / 2) := lt_min hτ₀ (by norm_num)
        have hτ'_le : min τ₀ (1 / 2) ≤ τ₀ := min_le_left _ _
        obtain ⟨hsum_H, hsum_var⟩ := hcent_half m K hK hsub (min τ₀ (1 / 2)) hτ'_pos hτ'_le hcond
        -- Show missingFrac K ≤ 1 / 2 (so volFrac K ≥ 1 / 2)
        have ha_le_half : missingFrac K ≤ 1 / 2 := by
          have hinfo := slice_integrability_and_avg hK hsub B 0
          rw [← hinfo.2.2.2.2.1]
          have hle : (∫ t in Icc (-1 : ℝ) 1, condMissingProb K 0 t) ≤ ∫ _t in Icc (-1 : ℝ) 1, (1 / 2 : ℝ) := by
            refine integral_mono_ae hinfo.2.2.1 (integrableOn_const (C := (1 / 2 : ℝ)) (hs := by simp)) ?_
            exact (hcond 0).mono fun t ht => le_trans ht (min_le_right _ _)
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc] at hle
          norm_num at hle; linarith
        have hp_ge_half : (1 / 2 : ℝ) ≤ volFrac K := by
          simp only [missingFrac] at ha_le_half; linarith
        have hH_nn : 0 ≤ correctedTrace B K := by
          have h1 := hH_ge_cent (m + 1) (by omega) K hK hsub
          have h2 : 0 ≤ volFrac K * sqNorm (retainedCentroid K) :=
            mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          linarith
        have hcent_le_2H : sqNorm (retainedCentroid K) ≤ 2 * correctedTrace B K := by
          have h1 := hH_ge_cent (m + 1) (by omega) K hK hsub
          have hsq_nn : 0 ≤ sqNorm (retainedCentroid K) := Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith
        -- By IH on each slice: barrier ε ρ (r_i(t)) ≤ correctedTrace B (sliceInCube K i t)
        have hslice_avg : ∀ i : Fin (m + 1),
            barrier ε ρ (missingFrac K) -
              ε * ((∫ t in Icc (-1 : ℝ) 1, (condMissingProb K i t - missingFrac K) ^ 2) / 2) ≤
            (∫ t in Icc (-1 : ℝ) 1, correctedTrace B (sliceInCube K i t)) / 2 := by
          intro i
          have hinfo := slice_integrability_and_avg hK hsub B i
          have hpt : ∀ t, barrier ε ρ (condMissingProb K i t) ≤ correctedTrace B (sliceInCube K i t) := by
            intro t
            rw [← missingFrac_sliceInCube_eq]
            exact ih (sliceInCube K i t) (sliceInCube_convex_sub hK hsub i t).1
              (sliceInCube_convex_sub hK hsub i t).2
          have hbar_expand : ∀ t, barrier ε ρ (condMissingProb K i t) =
              barrier ε ρ (missingFrac K) +
              ε * (ρ - 2 * missingFrac K) * (condMissingProb K i t - missingFrac K) -
              ε * (condMissingProb K i t - missingFrac K) ^ 2 := by
            intro t; unfold barrier; ring
          have hbar_int : IntegrableOn (fun t => barrier ε ρ (condMissingProb K i t)) (Icc (-1 : ℝ) 1) volume := by
            rw [show (fun t => barrier ε ρ (condMissingProb K i t)) =
                fun t => barrier ε ρ (missingFrac K) +
                  ε * (ρ - 2 * missingFrac K) * (condMissingProb K i t - missingFrac K) -
                  ε * (condMissingProb K i t - missingFrac K) ^ 2 from funext hbar_expand]
            exact ((integrableOn_const (hs := by simp)).add
              ((hinfo.2.2.1.sub (integrableOn_const (hs := by simp))).const_mul _)).sub
              (hinfo.2.2.2.1.const_mul ε)
          have hmono := integral_mono_ae hbar_int hinfo.2.2.2.2.2 (Eventually.of_forall hpt)
          rw [show (fun t => barrier ε ρ (condMissingProb K i t)) =
              fun t => barrier ε ρ (missingFrac K) +
                ε * (ρ - 2 * missingFrac K) * (condMissingProb K i t - missingFrac K) -
                ε * (condMissingProb K i t - missingFrac K) ^ 2 from funext hbar_expand] at hmono
          have hint_lin : (∫ t in Icc (-1 : ℝ) 1,
              (barrier ε ρ (missingFrac K) +
                ε * (ρ - 2 * missingFrac K) * (condMissingProb K i t - missingFrac K) -
                ε * (condMissingProb K i t - missingFrac K) ^ 2)) =
              2 * barrier ε ρ (missingFrac K) -
              ε * ∫ t in Icc (-1 : ℝ) 1, (condMissingProb K i t - missingFrac K) ^ 2 := by
            have hlin_int : IntegrableOn (fun t => ε * (ρ - 2 * missingFrac K) * (condMissingProb K i t - missingFrac K))
                (Icc (-1 : ℝ) 1) volume :=
              (hinfo.2.2.1.sub (integrableOn_const (hs := by simp))).const_mul _
            have h1 : IntegrableOn (fun t => barrier ε ρ (missingFrac K) +
                ε * (ρ - 2 * missingFrac K) * (condMissingProb K i t - missingFrac K)) (Icc (-1 : ℝ) 1) volume :=
              (integrableOn_const (hs := by simp)).add hlin_int
            rw [integral_sub h1 (hinfo.2.2.2.1.const_mul ε),
              integral_add (integrableOn_const (hs := by simp)) hlin_int,
              integral_const_mul, integral_const_mul,
              integral_sub hinfo.2.2.1 (integrableOn_const (hs := by simp)),
              setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Real.volume_real_Icc]
            have havg2 : (∫ t in Icc (-1 : ℝ) 1, condMissingProb K i t) = 2 * missingFrac K := by
              linarith [hinfo.2.2.2.2.1]
            rw [havg2]; norm_num
          rw [hint_lin] at hmono
          linarith
        have hsum_low := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hslice_avg i
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum] at hsum_low
        have hvar_bound : (∑ i : Fin (m + 1), (∫ t in Icc (-1 : ℝ) 1,
            (condMissingProb K i t - missingFrac K) ^ 2) / 2) ≤ 3 * C_cent * correctedTrace B K := by
          have hτ1 : min τ₀ (1 / 2) ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
          have hτH : min τ₀ (1 / 2) * correctedTrace B K ≤ correctedTrace B K := by nlinarith
          nlinarith [hsum_var, hcent_le_2H, hτH, hC_cent]
        have hfinal : ((m + 1 : ℕ) : ℝ) * barrier ε ρ (missingFrac K) ≤
            ((m + 1 : ℕ) : ℝ) * correctedTrace B K := by
          push_cast at hsum_low ⊢
          nlinarith [hsum_low, hsum_H, hvar_bound, hεC, hH_nn]
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        exact le_of_mul_le_mul_left hfinal hm_pos
      -- Step 2: General convex K ⊆ cube (m + 1)
      intro K hK hsub
      have hH_nn : 0 ≤ correctedTrace B K := by
        have h1 := hH_ge_cent (m + 1) (by omega) K hK hsub
        have h2 : 0 ≤ volFrac K * sqNorm (retainedCentroid K) :=
          mul_nonneg (div_nonneg ENNReal.toReal_nonneg (by positivity))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        linarith
      have ha0 : 0 ≤ missingFrac K := (slice_integrability_and_avg hK hsub B 0).1
      -- Boundary cases: missingFrac K = 0 or missingFrac K ≥ ρ
      by_cases ha_zero : missingFrac K = 0
      · simp [barrier, ha_zero, hH_nn]
      by_cases ha_ge : ρ ≤ missingFrac K
      · have : barrier ε ρ (missingFrac K) ≤ 0 := by
          unfold barrier; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hε0.le ha0) (by linarith)
        linarith
      push_neg at ha_ge
      have ha_pos : 0 < missingFrac K := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
      have ha_a0 : missingFrac K ≤ a₀ := le_trans ha_ge.le hρ_a0
      -- Apply FaceStrips.lem_trim_summary!
      obtain ⟨K', v, A, L, hK', hK'_sub, hv0, hv1, hA0, hL0, hL_bd, h1v_L, ha_split, hcond', htr_trim, hcent_trim⟩ :=
        htrim (m + 1) (by omega) K hK hsub ha_pos ha_a0
      -- Check 2 * a^(1/6) ≤ min τ₀ (1 / 2)!
      set a := missingFrac K with ha_def
      have ha_pow8 : a ^ ((1 : ℝ) / 8) ≤ 1 / (2 * M_err) := by
        have h1 : a ≤ (1 / (2 * M_err)) ^ (8 : ℝ) := by
          rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact le_trans ha_ge.le hρ_err8
        have := Real.rpow_le_rpow ha0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rwa [← Real.rpow_mul (by positivity), show (8 : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at this
      have h2tau : 2 * a ^ ((1 : ℝ) / 6) ≤ min τ₀ (1 / 2) := by
        have hpow6 : a ^ ((1 : ℝ) / 6) ≤ min (τ₀ / 2) (1 / 4) := by
          refine le_min ?_ ?_
          · have h1 : a ≤ (τ₀ / 2) ^ (6 : ℝ) := by
              rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              exact le_trans ha_ge.le hρ_tau6
            have := Real.rpow_le_rpow ha0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
            rwa [← Real.rpow_mul (half_pos hτ₀).le, show (6 : ℝ) * (1 / 6) = 1 by norm_num, Real.rpow_one] at this
          · have h1 : a ≤ (1 / 4 : ℝ) ^ (6 : ℝ) := by
              rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              exact le_trans ha_ge.le hρ_q6
            have := Real.rpow_le_rpow ha0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
            rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
              show (6 : ℝ) * (1 / 6) = 1 by norm_num, Real.rpow_one] at this
        have h1 := le_min_iff.mp hpow6
        exact le_min (by linarith [h1.1]) (by linarith [h1.2])
      -- Apply hsmall to K'!
      have hH'_ge : barrier ε ρ (missingFrac K') ≤ correctedTrace B K' :=
        hsmall K' hK' hK'_sub fun i => (hcond' i).mono fun t ht => le_trans ht h2tau
      -- Show a' = missingFrac K' ≤ a via a * (1 - v) ≤ a * L ≤ C_trim * a^(1/2) * A ≤ A!
      have ha'_le : missingFrac K' ≤ a := by
        have htau3 : (a ^ ((1 : ℝ) / 6)) ^ (3 : ℕ) = a ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ha0]; norm_num
        have ha_half_le : a ^ ((1 : ℝ) / 2) ≤ a ^ ((1 : ℝ) / 8) :=
          Real.rpow_le_rpow_of_exponent_ge ha_pos (le_trans ha_ge.le (by linarith)) (by norm_num)
        have hCa_le1 : C_trim * a ^ ((1 : ℝ) / 2) ≤ 1 := by
          have h1 : M_err * a ^ ((1 : ℝ) / 8) ≤ 1 / 2 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M_err)).mp ha_pow8
            linarith
          have hCM : C_trim ≤ M_err := by dsimp only [M_err]; linarith [mul_pos hB hC_trim]
          nlinarith [Real.rpow_nonneg ha0 ((1 : ℝ) / 2), Real.rpow_nonneg ha0 ((1 : ℝ) / 8)]
        have hAL : a * L ≤ A := by
          have htau_pos : 0 < a ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos ha_pos _
          rw [htau3] at hL_bd
          have h1 : a * L ≤ a * (C_trim * A / a ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hL_bd ha0
          have h2 : a * (C_trim * A / a ^ ((1 : ℝ) / 2)) = (C_trim * a ^ ((1 : ℝ) / 2)) * A := by
            have hsq : a / a ^ ((1 : ℝ) / 2) = a ^ ((1 : ℝ) / 2) := by
              rw [div_eq_iff htau_pos.ne', ← Real.rpow_add ha_pos]; norm_num
            calc a * (C_trim * A / a ^ ((1 : ℝ) / 2))
                = C_trim * (a / a ^ ((1 : ℝ) / 2)) * A := by ring
              _ = (C_trim * a ^ ((1 : ℝ) / 2)) * A := by rw [hsq]
          nlinarith
        have hv_split : v * missingFrac K' = a - A := by linarith
        have ha1v : a * (1 - v) ≤ A := le_trans (mul_le_mul_of_nonneg_left h1v_L ha0) hAL
        have : v * missingFrac K' ≤ v * a := by nlinarith
        exact le_of_mul_le_mul_left this hv0
      -- Show √(a * log(e / a)) ≤ 3 * a^(1/8)
      have hsqrt_log : Real.sqrt (a * Real.log (Real.exp 1 / a)) ≤ 3 * a ^ ((1 : ℝ) / 8) := by
        have hea : 0 < Real.exp 1 / a := div_pos (Real.exp_pos 1) ha_pos
        have hlog_le : Real.log (Real.exp 1 / a) ≤ 4 * (Real.exp 1 / a) ^ ((1 : ℝ) / 4) := by
          have hq : Real.log ((Real.exp 1 / a) ^ ((1 : ℝ) / 4)) ≤ (Real.exp 1 / a) ^ ((1 : ℝ) / 4) - 1 :=
            Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hea _)
          rw [Real.log_rpow hea] at hq
          linarith
        have hexp4 : (Real.exp 1) ^ ((1 : ℝ) / 4) ≤ 2 := by
          have he4 : Real.exp 1 ≤ (2 : ℝ) ^ (4 : ℝ) := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
            have hpos_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
              have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
              nlinarith [Real.exp_pos (1 / 2 : ℝ)]
            have he1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by rw [← Real.exp_add]; norm_num
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          have := Real.rpow_le_rpow (Real.exp_pos 1).le he4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at this
        have hprod_le : a * Real.log (Real.exp 1 / a) ≤ 9 * a ^ ((1 : ℝ) / 4) := by
          have h1 : a * (4 * (Real.exp 1 / a) ^ ((1 : ℝ) / 4)) =
              4 * (Real.exp 1) ^ ((1 : ℝ) / 4) * a ^ ((3 : ℝ) / 4) := by
            rw [Real.div_rpow (Real.exp_pos 1).le ha0]
            have ha34 : a / a ^ ((1 : ℝ) / 4) = a ^ ((3 : ℝ) / 4) := by
              rw [div_eq_iff (Real.rpow_pos_of_pos ha_pos _).ne', ← Real.rpow_add ha_pos]; norm_num
            calc a * (4 * (Real.exp 1 ^ ((1 : ℝ) / 4) / a ^ ((1 : ℝ) / 4)))
                = 4 * Real.exp 1 ^ ((1 : ℝ) / 4) * (a / a ^ ((1 : ℝ) / 4)) := by ring
              _ = 4 * Real.exp 1 ^ ((1 : ℝ) / 4) * a ^ ((3 : ℝ) / 4) := by rw [ha34]
          have ha34_le : a ^ ((3 : ℝ) / 4) ≤ a ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_ge ha_pos (le_trans ha_ge.le (by linarith)) (by norm_num)
          have h2 : a * Real.log (Real.exp 1 / a) ≤ a * (4 * (Real.exp 1 / a) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hlog_le ha0
          nlinarith [Real.rpow_nonneg ha0 ((3 : ℝ) / 4), Real.rpow_nonneg ha0 ((1 : ℝ) / 4)]
        calc Real.sqrt (a * Real.log (Real.exp 1 / a))
            ≤ Real.sqrt (9 * a ^ ((1 : ℝ) / 4)) := Real.sqrt_le_sqrt hprod_le
          _ = 3 * a ^ ((1 : ℝ) / 8) := by
            rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) (Real.rpow_nonneg ha0 _),
              ← Real.rpow_mul ha0, show (1 / 4 : ℝ) * (1 / 2) = 1 / 8 by norm_num]
            have h9 : (9 : ℝ) ^ ((1 : ℝ) / 2) = 3 := by
              rw [← Real.sqrt_eq_rpow]; norm_num
            rw [h9]
      -- Combine trace and centroid bounds to get correctedTrace B K ≥ v * correctedTrace B K' + A!
      have hH_step : v * correctedTrace B K' + A ≤ correctedTrace B K := by
        have hcent_low : v * volFrac K' * sqNorm (retainedCentroid K') -
            C_trim * A * Real.sqrt (a * Real.log (Real.exp 1 / a)) ≤
            volFrac K * sqNorm (retainedCentroid K) := by
          linarith [(abs_le.mp hcent_trim).1]
        have herr_le1 : C_trim * a ^ ((1 : ℝ) / 8) +
            B * C_trim * Real.sqrt (a * Real.log (Real.exp 1 / a)) ≤ 1 := by
          have h1 : M_err * a ^ ((1 : ℝ) / 8) ≤ 1 / 2 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M_err)).mp ha_pow8
            linarith
          have h2 : C_trim * a ^ ((1 : ℝ) / 8) + B * C_trim * Real.sqrt (a * Real.log (Real.exp 1 / a)) ≤
              M_err * a ^ ((1 : ℝ) / 8) := by
            dsimp only [M_err]
            nlinarith [hsqrt_log, mul_pos hB hC_trim, Real.rpow_nonneg ha0 ((1 : ℝ) / 8)]
          linarith
        have hA_term : A ≤ (2 - C_trim * a ^ ((1 : ℝ) / 8)) * A -
            B * (C_trim * A * Real.sqrt (a * Real.log (Real.exp 1 / a))) := by
          have hrew : (2 - C_trim * a ^ ((1 : ℝ) / 8)) * A -
              B * (C_trim * A * Real.sqrt (a * Real.log (Real.exp 1 / a))) =
              (2 - (C_trim * a ^ ((1 : ℝ) / 8) + B * C_trim * Real.sqrt (a * Real.log (Real.exp 1 / a)))) * A := by ring
          rw [hrew]; nlinarith
        unfold correctedTrace
        nlinarith [htr_trim, hcent_low, hB, hA_term]
      -- Conclude barrier ε ρ a ≤ v * barrier ε ρ a' + A ≤ correctedTrace B K!
      have hbar_step : barrier ε ρ a ≤ v * barrier ε ρ (missingFrac K') + A := by
        unfold barrier
        have ha'_nn : 0 ≤ missingFrac K' := (slice_integrability_and_avg hK' hK'_sub B 0).1
        have h1 : ε * (ρ - a) * (v * missingFrac K') ≤ v * (ε * missingFrac K' * (ρ - missingFrac K')) := by
          have : 0 ≤ ε * v * missingFrac K' := by positivity
          nlinarith [ha'_le]
        have h2 : ε * (ρ - a) * A ≤ A := by
          have : ε * (ρ - a) ≤ 1 := by nlinarith
          nlinarith
        have h3 : ε * a * (ρ - a) = ε * (ρ - a) * (v * missingFrac K') + ε * (ρ - a) * A := by
          rw [ha_split]; ring
        linarith
      nlinarith [hH'_ge, hH_step, hbar_step, hv0]
  refine ⟨B, ε * ρ / 2, ρ / 2, hB, by positivity, half_pos hρ0, fun n hn K hK hsub hle => ?_⟩
  have h1 := hind n K hK hsub
  have ha0 : 0 ≤ missingFrac K := by
    have : vol K ≤ vol (cube n) :=
      ENNReal.toReal_mono (Witnesses.cube_symmBody n).compact.measure_lt_top.ne (measure_mono hsub)
    rw [Witnesses.vol_cube] at this
    have : volFrac K ≤ 1 := (div_le_one (by positivity)).mpr this
    simp [missingFrac]; linarith
  have h2 : (ε * ρ / 2) * missingFrac K ≤ barrier ε ρ (missingFrac K) := by
    unfold barrier
    have hstep : ρ / 2 ≤ ρ - missingFrac K := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep (mul_nonneg hε0.le ha0)
    linarith
  exact le_trans h2 h1

end CubeTV.Proofs.WeakLower
