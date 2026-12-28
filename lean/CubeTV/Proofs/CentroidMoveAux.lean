-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.FaceStrips
public import CubeTV.Inputs.Published

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeTV.Proofs.FaceStrips
open scoped ENNReal Topology
namespace CubeTV.Proofs.CentroidMove

/-- Slice convex set `coordSlice K i t` viewed in `Space (n - 1)` for `n ≥ 1`. -/
def sliceInCube {n : ℕ} (K : Set (Space (n + 1))) (i : Fin (n + 1)) (t : ℝ) : Set (Space n) :=
  {y : Space n | i.insertNth t y ∈ K}

/-! ### Module 1: Basic measure, cube, slice, and closure helpers -/

lemma ae_cubeProb_mem (n : ℕ) : ∀ᵐ x ∂(cubeProb n), x ∈ cube n := by
  rw [ae_iff]; unfold cubeProb
  rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet]
  have h : {a : Space n | a ∉ cube n} ∩ cube n = ∅ := by ext a; simp
  rw [h, measure_empty, smul_zero]

lemma integral_finset_sum_local {α β : Type*} [MeasurableSpace α] {μ : Measure α}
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

lemma integrable_finset_sum_local {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma unifInterval_isProbabilityMeasure : IsProbabilityMeasure Inputs.unifInterval := by
  constructor
  rw [Inputs.unifInterval, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num [ENNReal.inv_mul_cancel]

lemma ae_unifInterval_mem : ∀ᵐ t ∂Inputs.unifInterval, t ∈ Ioo (-1 : ℝ) 1 := by
  rw [ae_iff, Inputs.unifInterval, smul_apply, Measure.restrict_apply' measurableSet_Ioo]
  have h : {t : ℝ | t ∉ Ioo (-1 : ℝ) 1} ∩ Ioo (-1 : ℝ) 1 = ∅ := by ext t; simp
  rw [h, measure_empty, smul_zero]

lemma integral_unifInterval_eq (g : ℝ → ℝ) :
    (∫ t, g t ∂Inputs.unifInterval) = (∫ t in Icc (-1 : ℝ) 1, g t) / 2 := by
  rw [Inputs.unifInterval, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul, setIntegral_congr_set Ioo_ae_eq_Icc, div_eq_mul_inv, mul_comm]

lemma integrable_unifInterval_iff (g : ℝ → ℝ) :
    Integrable g Inputs.unifInterval ↔ IntegrableOn g (Icc (-1 : ℝ) 1) volume := by
  rw [Inputs.unifInterval, integrable_smul_measure (by simp) (by simp)]
  exact integrableOn_congr_set_ae Ioo_ae_eq_Icc

lemma integral_unifInterval_one : (∫ _t : ℝ, (1 : ℝ) ∂Inputs.unifInterval) = 1 := by
  haveI := unifInterval_isProbabilityMeasure
  simp

lemma integral_unifInterval_id : (∫ t : ℝ, t ∂Inputs.unifInterval) = 0 := by
  rw [integral_unifInterval_eq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp

lemma integral_unifInterval_sq : (∫ t : ℝ, t ^ 2 ∂Inputs.unifInterval) = 1 / 3 := by
  rw [integral_unifInterval_eq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
  norm_num

lemma integral_unifInterval_score :
    (∫ t : ℝ, (3 * t ^ 2 - 1 : ℝ) ∂Inputs.unifInterval) = 0 := by
  haveI := unifInterval_isProbabilityMeasure
  have h1 : Integrable (fun t : ℝ => t ^ 2) Inputs.unifInterval :=
    (integrable_unifInterval_iff _).mpr ((continuous_pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  rw [integral_sub (h1.const_mul 3) (integrable_const 1), integral_const_mul,
    integral_unifInterval_sq, integral_unifInterval_one]
  norm_num

lemma integral_unifInterval_score_mul_id :
    (∫ t : ℝ, (3 * t ^ 2 - 1) * t ∂Inputs.unifInterval) = 0 := by
  rw [integral_unifInterval_eq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hfun : (fun t : ℝ => (3 * t ^ 2 - 1) * t) = fun t => 3 * t ^ 3 - t := by ext t; ring
  rw [hfun, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t : ℝ => 3 * t ^ 3).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => t).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_id]
  norm_num

lemma convex_ae_eq_closure {n : ℕ} {K : Set (Space n)} (hK : Convex ℝ K) :
    K =ᵐ[volume] closure K := by
  rw [ae_eq_set]
  constructor
  · have h0 : K \ closure K = ∅ := by
      ext x; simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false]
      exact fun ⟨hx, hnc⟩ => hnc (subset_closure hx)
    rw [h0, measure_empty]
  · refine measure_mono_null (fun x hx => ?_) (hK.addHaar_frontier volume)
    exact ⟨hx.1, fun hxint => hx.2 (interior_subset hxint)⟩

lemma ae_eq_cubeProb_of_ae_eq_volume {n : ℕ} {s t : Set (Space n)}
    (h : s =ᵐ[volume] t) : s =ᵐ[cubeProb n] t := by
  rw [ae_eq_set] at h ⊢
  unfold cubeProb
  constructor
  · rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
      measure_mono_null inter_subset_left h.1, smul_zero]
  · rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
      measure_mono_null inter_subset_left h.2, smul_zero]

lemma invariants_of_ae_eq {n : ℕ} {S T : Set (Space n)} (h : S =ᵐ[volume] T) :
    volFrac S = volFrac T ∧
    missingFrac S = missingFrac T ∧
    missingTrace S = missingTrace T ∧
    retainedCentroid S = retainedCentroid T := by
  have haeP : S =ᵐ[cubeProb n] T := ae_eq_cubeProb_of_ae_eq_volume h
  have hvol : volFrac S = volFrac T := by
    unfold volFrac vol Measure.real
    rw [measure_congr h]
  have hmiss : missingFrac S = missingFrac T := by
    unfold missingFrac; rw [hvol]
  have htrace : missingTrace S = missingTrace T := by
    unfold missingTrace missingTraceCoord
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [haeP.compl] with x hx
    change (x ∈ Sᶜ ↔ x ∈ Tᶜ) at hx
    by_cases h1 : x ∈ Sᶜ
    · rw [indicator_of_mem h1, indicator_of_mem (hx.mp h1)]
    · rw [indicator_of_notMem h1, indicator_of_notMem (mt hx.mpr h1)]
  have hcent : retainedCentroid S = retainedCentroid T := by
    unfold retainedCentroid; rw [hvol]
    split_ifs with h0
    · rfl
    · ext i; congr 1; refine integral_congr_ae ?_
      filter_upwards [haeP] with x hx
      change (x ∈ S ↔ x ∈ T) at hx
      by_cases h1 : x ∈ S
      · rw [indicator_of_mem h1, indicator_of_mem (hx.mp h1)]
      · rw [indicator_of_notMem h1, indicator_of_notMem (mt hx.mpr h1)]
  exact ⟨hvol, hmiss, htrace, hcent⟩

lemma closure_invariants {n : ℕ} {K : Set (Space n)} (hK : Convex ℝ K) (hsub : K ⊆ cube n) :
    IsClosed (closure K) ∧ Convex ℝ (closure K) ∧ closure K ⊆ cube n ∧
    volFrac K = volFrac (closure K) ∧
    missingFrac K = missingFrac (closure K) ∧
    missingTrace K = missingTrace (closure K) ∧
    retainedCentroid K = retainedCentroid (closure K) := by
  obtain ⟨h1, h2, h3, h4⟩ := invariants_of_ae_eq (convex_ae_eq_closure hK)
  exact ⟨isClosed_closure, hK.closure,
    closure_minimal hsub (Witnesses.cube_symmBody n).compact.isClosed, h1, h2, h3, h4⟩

def succAboveEquiv {m : ℕ} (i : Fin (m + 1)) : Fin m ≃ {j : Fin (m + 1) // j ≠ i} :=
  Equiv.ofBijective (fun j => ⟨i.succAbove j, i.succAbove_ne j⟩)
    ⟨fun a b hab => i.succAbove_right_injective (congrArg Subtype.val hab),
     fun ⟨k, hk⟩ => by
       obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
       exact ⟨j, rfl⟩⟩

lemma coordSlice_vol_eq_sliceInCube {m : ℕ} (K : Set (Space (m + 1))) (i : Fin (m + 1))
    (t : ℝ) :
    volume.real (coordSlice K i t) = volume.real (sliceInCube K i t) := by
  let e_sub : ({j : Fin (m + 1) // j ≠ i} → ℝ) ≃ᵐ Space m :=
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
        Set.univ.pi (fun k : {j : Fin (m + 1) // j ≠ i} => s ((succAboveEquiv i).symm k)) := by
      ext z; simp only [mem_preimage, mem_univ_pi, e_sub, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      constructor
      · intro h k; simpa using h ((succAboveEquiv i).symm k)
      · intro h j; simpa using h (succAboveEquiv i j)
    rw [hpre, show (volume : Measure ({j : Fin (m + 1) // j ≠ i} → ℝ)) =
        Measure.pi (fun _ => volume) from rfl, Measure.pi_pi]
    exact Fintype.prod_equiv (succAboveEquiv i).symm _ _ fun _ => rfl
  have hpre : e_sub ⁻¹' (sliceInCube K i t) = coordSlice K i t := by
    ext z
    simp only [mem_preimage, sliceInCube, mem_setOf_eq, coordSlice]
    have heq : i.insertNth t (e_sub z) = insertCoord i t z := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [insertCoord]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        simp only [insertCoord, hki, ↓reduceDIte]
        rw [Fin.insertNth_apply_succAbove]
        rfl
    rw [heq]
  unfold Measure.real
  rw [← hpre, hmp.measure_preimage_equiv]

lemma sliceInCube_eq_piFinSuccAbove {m : ℕ} (K : Set (Space (m + 1))) (i : Fin (m + 1))
    (t : ℝ) :
    sliceInCube K i t =
      {y : Space m | (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (t, y) ∈ K} := by
  ext y
  simp [sliceInCube, MeasurableEquiv.piFinSuccAbove_symm_apply]

lemma volFrac_sliceInCube_eq {m : ℕ} (K : Set (Space (m + 1))) (i : Fin (m + 1)) (t : ℝ) :
    volFrac (sliceInCube K i t) = 1 - condMissingProb K i t := by
  unfold volFrac vol condMissingProb
  rw [show m + 1 - 1 = m by omega, coordSlice_vol_eq_sliceInCube]
  ring

lemma sliceInCube_subset_cube {m : ℕ} {K : Set (Space (m + 1))} (hsub : K ⊆ cube (m + 1))
    (i : Fin (m + 1)) (t : ℝ) :
    sliceInCube K i t ⊆ cube m := by
  intro y hy
  have hQ := hsub hy
  rw [Witnesses.cube_eq_pi] at hQ ⊢
  intro j _
  have := hQ (i.succAbove j) (mem_univ _)
  simpa [Fin.insertNth_apply_succAbove] using this

lemma sliceInCube_convex {m : ℕ} {K : Set (Space (m + 1))} (hK : Convex ℝ K)
    (i : Fin (m + 1)) (t : ℝ) :
    Convex ℝ (sliceInCube K i t) := by
  intro x hx y hy a b ha hb hab
  change i.insertNth t (a • x + b • y) ∈ K
  have hlin : i.insertNth t (a • x + b • y) = a • i.insertNth t x + b • i.insertNth t y := by
    ext k
    by_cases hki : k = i
    · subst hki; simp; calc t = (a + b) * t := by rw [hab, one_mul]
        _ = a * t + b * t := by ring
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; simp [Fin.insertNth_apply_succAbove]
  rw [hlin]
  exact hK hx hy ha hb hab

lemma sliceInCube_isClosed {m : ℕ} {K : Set (Space (m + 1))} (hKc : IsClosed K)
    (i : Fin (m + 1)) (t : ℝ) :
    IsClosed (sliceInCube K i t) := by
  have hc : Continuous (fun y : Space m => Fin.insertNth (α := fun _ => ℝ) i t y) := by
    rw [continuous_pi_iff]
    intro k
    by_cases hki : k = i
    · subst hki; simpa using continuous_const
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
      simpa [Fin.insertNth_apply_succAbove] using continuous_apply j
  exact hKc.preimage hc

lemma closure_slice_ae {m : ℕ} {K : Set (Space (m + 1))} (hK : Convex ℝ K)
    (i : Fin (m + 1)) :
    ∀ᵐ t : ℝ ∂volume, sliceInCube K i t =ᵐ[volume] sliceInCube (closure K) i t := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  let D : Set (Space (m + 1)) := frontier K
  have hDm : MeasurableSet D := isClosed_frontier.measurableSet
  have hD0 : volume D = 0 := hK.addHaar_frontier volume
  have hpre0 : (volume.prod volume) (e.symm ⁻¹' D) = 0 := by
    have h1 : volume (e.symm ⁻¹' D) = 0 := by
      have hpre2 : e ⁻¹' (e.symm ⁻¹' D) = D := by ext x; simp
      rw [← hmp.measure_preimage (e.symm.measurable hDm).nullMeasurableSet, hpre2]
      exact hD0
    rwa [← Measure.volume_eq_prod]
  have hton := Measure.prod_apply (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Space m)))
    (e.symm.measurable hDm)
  rw [hpre0] at hton
  have hae0 : ∀ᵐ t : ℝ ∂volume, volume (Prod.mk t ⁻¹' (e.symm ⁻¹' D)) = 0 :=
    (lintegral_eq_zero_iff (measurable_measure_prodMk_left (e.symm.measurable hDm))).mp hton.symm
  filter_upwards [hae0] with t ht
  rw [ae_eq_set]
  constructor
  · have h0 : sliceInCube K i t \ sliceInCube (closure K) i t = ∅ := by
      ext y; simp only [Set.mem_sdiff, sliceInCube, mem_empty_iff_false, iff_false]
      exact fun ⟨h1, h2⟩ => h2 (subset_closure h1)
    rw [h0, measure_empty]
  · refine measure_mono_null (fun y hy => ?_) ht
    change e.symm (t, y) ∈ frontier K
    have h1 : e.symm (t, y) ∈ closure K := by
      rw [sliceInCube_eq_piFinSuccAbove] at hy; exact hy.1
    have h2 : e.symm (t, y) ∉ K := by
      rw [sliceInCube_eq_piFinSuccAbove] at hy; exact hy.2
    exact ⟨h1, fun hint => h2 (interior_subset hint)⟩

lemma convex_interior_nonempty_of_volume_pos {m : ℕ} {S : Set (Space m)}
    (hS : Convex ℝ S) (hvol : 0 < volume S) : (interior S).Nonempty := by
  -- Inductively pick a point p0 ∈ S and a basis v : Fin m → Space m with p0 + v j ∈ S
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hvol
  obtain ⟨p0, hp0⟩ := hne
  have hex : ∀ k ≤ m, ∃ v : Fin k → Space m,
      (∀ j, p0 + v j ∈ S) ∧ LinearIndependent ℝ v := by
    intro k hk
    induction k with
    | zero => exact ⟨Fin.elim0, fun j => j.elim0, linearIndependent_empty_type⟩
    | succ k ih =>
      obtain ⟨v, hvS, hvLI⟩ := ih (Nat.le_of_succ_le hk)
      let W : Submodule ℝ (Space m) := Submodule.span ℝ (Set.range v)
      have hW_ne : W ≠ ⊤ := by
        intro htop
        have hdim : Module.finrank ℝ W = m := by
          have h1 : Module.finrank ℝ (⊤ : Submodule ℝ (Space m)) = Module.finrank ℝ (Space m) :=
            LinearEquiv.finrank_eq (Submodule.topEquiv (R := ℝ) (M := Space m))
          have h2 : Module.finrank ℝ (Space m) = m := by
            simpa [Space] using Module.finrank_pi (R := ℝ) (η := Fin m)
          rw [h2] at h1
          rwa [← htop] at h1
        have hle : Module.finrank ℝ W ≤ k := by
          have h1 := finrank_span_le_card (R := ℝ) (Set.range v)
          have h2 : (Set.range v).toFinset.card ≤ k := by
            simpa [Set.toFinset_range] using Finset.card_image_le (f := v) (s := Finset.univ)
          exact h1.trans h2
        omega
      let A : AffineSubspace ℝ (Space m) := AffineSubspace.mk' p0 W
      have hA_ne : A ≠ ⊤ := by
        intro htop
        apply hW_ne
        have hdir : A.direction = ⊤ := by rw [htop]; exact AffineSubspace.direction_top ℝ (Space m) (Space m)
        simpa [A] using hdir
      have hA0 : volume (A : Set (Space m)) = 0 := Measure.addHaar_affineSubspace volume A hA_ne
      have hex_out : ∃ q ∈ S, q ∉ (A : Set (Space m)) := by
        by_contra hall; push Not at hall
        have : volume S = 0 := measure_mono_null hall hA0
        exact hvol.ne' this
      obtain ⟨q, hqS, hqA⟩ := hex_out
      let v' : Fin (k + 1) → Space m := Fin.snoc v (q - p0)
      refine ⟨v', fun j => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [v', hqS]
        · simpa [v'] using hvS i
      · have hnotmem : q - p0 ∉ W := by
          intro hmem
          apply hqA
          show q ∈ AffineSubspace.mk' p0 W
          simpa [vsub_eq_sub] using hmem
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_castSucc] at hg
        have hlast0 : g (Fin.last k) = 0 := by
          by_contra hne0
          apply hnotmem
          have h1 : q - p0 = -(g (Fin.last k))⁻¹ • ∑ i : Fin k, g i.castSucc • v i := by
            have h2 : g (Fin.last k) • (q - p0) = -(∑ i : Fin k, g i.castSucc • v i) := by
              have hsnoc : v' (Fin.last k) = q - p0 := by simp [v']
              have hcast : ∀ i : Fin k, v' i.castSucc = v i := fun i => by simp [v']
              simp_rw [hsnoc, hcast] at hg
              exact eq_neg_of_add_eq_zero_right hg
            calc q - p0 = (g (Fin.last k))⁻¹ • (g (Fin.last k) • (q - p0)) := by
                  rw [smul_smul, inv_mul_cancel₀ hne0, one_smul]
              _ = (g (Fin.last k))⁻¹ • -(∑ i : Fin k, g i.castSucc • v i) := by rw [h2]
              _ = -(g (Fin.last k))⁻¹ • ∑ i : Fin k, g i.castSucc • v i := by rw [smul_neg, neg_smul]
          rw [h1]
          exact Submodule.smul_mem W _ (Submodule.sum_mem W fun i _ =>
            Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩))
        have hsum0 : ∑ i : Fin k, g i.castSucc • v i = 0 := by
          have hcast : ∀ i : Fin k, v' i.castSucc = v i := fun i => by simp [v']
          simp_rw [hcast, hlast0, zero_smul, add_zero] at hg
          exact hg
        have hprev := Fintype.linearIndependent_iff.mp hvLI (fun i => g i.castSucc) hsum0
        intro j
        exact Fin.lastCases hlast0 hprev j
  obtain ⟨v, hvS, hvLI⟩ := hex m le_rfl
  let L : Space m →ₗ[ℝ] Space m := LinearMap.toSpanSingleton ℝ (Space m) 1 |> fun _ =>
    { toFun := fun c => ∑ j : Fin m, c j • v j
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, smul_smul] }
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have h0 := Fintype.linearIndependent_iff.mp hvLI c hc
    ext j; exact h0 j
  have hL_bij : Function.Bijective L :=
    ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  let e : Space m ≃L[ℝ] Space m :=
    (LinearEquiv.ofBijective L hL_bij).toContinuousLinearEquiv
  let U : Set (Space m) := {c : Space m | (∀ j : Fin m, 0 < c j) ∧ (∑ j : Fin m, c j) < 1}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {c : Space m | ∀ j : Fin m, 0 < c j} := by
      have heq : {c : Space m | ∀ j : Fin m, 0 < c j} = ⋂ j : Fin m, {c : Space m | 0 < c j} := by
        ext c; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
    have h2 : IsOpen {c : Space m | (∑ j : Fin m, c j) < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    exact h1.inter h2
  have hU_ne : U.Nonempty := by
    refine ⟨fun _ => 1 / ((m : ℝ) + 1), fun j => by positivity, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [mul_one_div, div_lt_one hm1]; linarith
  let V : Set (Space m) := (fun c => p0 + e c) '' U
  have hV_open : IsOpen V := by
    have hhomeo : IsOpenMap (fun c : Space m => p0 + e c) :=
      (isOpenMap_add_left p0).comp e.toHomeomorph.isOpenMap
    exact hhomeo U hU_open
  have hV_sub : V ⊆ S := by
    rintro _ ⟨c, hcU, rfl⟩
    have hc0 : ∀ j : Fin m, 0 ≤ c j := fun j => (hcU.1 j).le
    have hsum1 : 0 ≤ 1 - ∑ j : Fin m, c j := by linarith [hcU.2]
    have heq : p0 + e c = (1 - ∑ j : Fin m, c j) • p0 + ∑ j : Fin m, c j • (p0 + v j) := by
      simp only [smul_add, Finset.sum_add_distrib, sub_smul, one_smul, ← Finset.sum_smul]
      change p0 + ∑ j : Fin m, c j • v j = _
      abel
    dsimp only; rw [heq]
    let w : Fin (m + 1) → ℝ := Fin.cons (1 - ∑ j : Fin m, c j) c
    let pts : Fin (m + 1) → Space m := Fin.cons p0 (fun j => p0 + v j)
    have hw_nn : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))), 0 ≤ w k := fun k _ =>
      Fin.cases hsum1 hc0 k
    have hw_sum : ∑ k : Fin (m + 1), w k = 1 := by
      rw [Fin.sum_univ_succ]; simp [w]
    have hpts : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))), pts k ∈ S := fun k _ =>
      Fin.cases hp0 hvS k
    have hcomb := hS.sum_mem hw_nn hw_sum hpts
    rw [Fin.sum_univ_succ] at hcomb
    simpa [w, pts] using hcomb
  obtain ⟨c0, hc0⟩ := hU_ne
  exact ⟨p0 + e c0, mem_interior.mpr ⟨V, hV_sub, hV_open, ⟨c0, hc0, rfl⟩⟩⟩

lemma sliceInCube_convexBody {m : ℕ} {K : Set (Space (m + 1))} (hKc : IsClosed K)
    (hK : Convex ℝ K) (hsub : K ⊆ cube (m + 1)) (i : Fin (m + 1)) (t : ℝ)
    (hpos : 0 < volFrac (sliceInCube K i t)) :
    ConvexBody (sliceInCube K i t) := by
  have hcl : IsClosed (sliceInCube K i t) := sliceInCube_isClosed hKc i t
  have hcp : IsCompact (sliceInCube K i t) :=
    (Witnesses.cube_symmBody m).compact.of_isClosed_subset hcl (sliceInCube_subset_cube hsub i t)
  have hcv : Convex ℝ (sliceInCube K i t) := sliceInCube_convex hK i t
  have hvol_pos : 0 < volume (sliceInCube K i t) := by
    by_contra h0
    have h0' : volume (sliceInCube K i t) = 0 := le_antisymm (not_lt.mp h0) zero_le
    have hv0 : volFrac (sliceInCube K i t) = 0 := by
      unfold volFrac vol Measure.real; rw [h0']; simp
    linarith
  exact ⟨hcp, hcv, convex_interior_nonempty_of_volume_pos hcv hvol_pos⟩

lemma retainedSlice_logConcave {m : ℕ} {K : Set (Space (m + 1))}
    (hKm : MeasurableSet K) (hKc : Convex ℝ K) (hsub : K ⊆ cube (m + 1)) (i : Fin (m + 1))
    (t₁ t₂ : ℝ) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    volFrac (sliceInCube K i t₁) ^ (1 - θ) * volFrac (sliceInCube K i t₂) ^ θ ≤
      volFrac (sliceInCube K i ((1 - θ) * t₁ + θ * t₂)) := by
  have h1θ : 0 < 1 - θ := by linarith
  set t := (1 - θ) * t₁ + θ * t₂ with ht_def
  let S : ℝ → Set (Space m) := fun s => sliceInCube K i s
  have hSm : ∀ s, MeasurableSet (S s) := fun s => by
    rw [show S s = {y : Space m | (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (s, y) ∈ K}
      from sliceInCube_eq_piFinSuccAbove K i s]
    exact ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurable.comp
      (measurable_const.prodMk measurable_id)) hKm
  have hPL := PDE.PrekopaLeindlerProof.ennreal_vec m h1θ (by linarith : 1 - θ < 1)
    (f := (S t₁).indicator (1 : Space m → ℝ≥0∞))
    (g := (S t₂).indicator (1 : Space m → ℝ≥0∞))
    (k := (S t).indicator (1 : Space m → ℝ≥0∞))
    (measurable_const.indicator (hSm t₁))
    (measurable_const.indicator (hSm t₂))
    (measurable_const.indicator (hSm t))
    (fun x y => by
      have h11 : 1 - (1 - θ) = θ := by ring
      rw [h11]
      by_cases hx : x ∈ S t₁
      · by_cases hy : y ∈ S t₂
        · have hlin : i.insertNth t ((1 - θ) • x + θ • y) =
              (1 - θ) • i.insertNth t₁ x + θ • i.insertNth t₂ y := by
            ext k
            by_cases hki : k = i
            · subst hki; simp [ht_def]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; simp [Fin.insertNth_apply_succAbove]
          have hxy : (1 - θ) • x + θ • y ∈ S t := by
            change i.insertNth t ((1 - θ) • x + θ • y) ∈ K
            rw [hlin]
            exact hKc hx hy h1θ.le hθ0.le (by ring)
          simp [hx, hy, hxy]
        · simp [hy, ENNReal.zero_rpow_of_pos hθ0]
      · simp [hx, ENNReal.zero_rpow_of_pos h1θ])
  have h11 : 1 - (1 - θ) = θ := by ring
  rw [h11] at hPL
  simp_rw [lintegral_indicator_one (hSm _)] at hPL
  have hfin : ∀ s, volume (S s) ≠ ⊤ := fun s =>
    ((measure_mono (sliceInCube_subset_cube hsub i s)).trans_lt
      (Witnesses.cube_symmBody m).compact.measure_lt_top).ne
  have hPL_real : volume.real (S t₁) ^ (1 - θ) * volume.real (S t₂) ^ θ ≤ volume.real (S t) := by
    have h1 : volume (S t₁) = ENNReal.ofReal (volume.real (S t₁)) :=
      (ENNReal.ofReal_toReal (hfin t₁)).symm
    have h2 : volume (S t₂) = ENNReal.ofReal (volume.real (S t₂)) :=
      (ENNReal.ofReal_toReal (hfin t₂)).symm
    have h3 : volume (S t) = ENNReal.ofReal (volume.real (S t)) :=
      (ENNReal.ofReal_toReal (hfin t)).symm
    rw [h1, h2, h3, ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg h1θ.le,
      ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hθ0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg measureReal_nonneg _),
      ENNReal.ofReal_le_ofReal_iff measureReal_nonneg] at hPL
    exact hPL
  unfold volFrac vol
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [Real.div_rpow measureReal_nonneg h2pos.le, Real.div_rpow measureReal_nonneg h2pos.le,
    div_mul_div_comm, ← Real.rpow_add h2pos, show (1 - θ) + θ = 1 by ring, Real.rpow_one]
  exact div_le_div_of_nonneg_right hPL_real h2pos.le

lemma retainedSlice_ge_of_ae {m : ℕ} {K : Set (Space (m + 1))}
    (hKm : MeasurableSet K) (hKc : Convex ℝ K) (hsub : K ⊆ cube (m + 1)) (i : Fin (m + 1))
    {τ : ℝ} (hτ1 : τ ≤ 1)
    (hae : ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)), condMissingProb K i t ≤ τ) :
    ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - τ ≤ volFrac (sliceInCube K i t) := by
  intro t ht
  have hae' : ∀ᵐ s ∂volume, s ∈ Icc (-1 : ℝ) 1 → 1 - τ ≤ volFrac (sliceInCube K i s) := by
    rw [ae_restrict_iff' measurableSet_Icc] at hae
    filter_upwards [hae] with s hs hsI
    rw [volFrac_sliceInCube_eq]; linarith [hs hsI]
  have hex : ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 1 →
      ∃ s ∈ Ioo a b, 1 - τ ≤ volFrac (sliceInCube K i s) := by
    intro a b ha hab hb
    by_contra hall; push_neg at hall
    have hsub_null : Ioo a b ⊆ {s : ℝ | ¬ (s ∈ Icc (-1 : ℝ) 1 → 1 - τ ≤ volFrac (sliceInCube K i s))} := by
      intro s hs h
      exact not_le.mpr (hall s hs) (h ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩)
    have h0 : volume (Ioo a b) = 0 := measure_mono_null hsub_null (ae_iff.mp hae')
    rw [Real.volume_Ioo] at h0
    have hpos : 0 < b - a := by linarith
    simp [ENNReal.ofReal_eq_zero, not_le.mpr hpos] at h0
  obtain ⟨t₁, ht₁, hq₁⟩ := hex (-1) t le_rfl ht.1 ht.2.le
  obtain ⟨t₂, ht₂, hq₂⟩ := hex t 1 ht.1.le ht.2 le_rfl
  have hd : 0 < t₂ - t₁ := by linarith [ht₁.2, ht₂.1]
  set θ := (t - t₁) / (t₂ - t₁)
  have hθ0 : 0 < θ := div_pos (by linarith [ht₁.2]) hd
  have hθ1 : θ < 1 := (div_lt_one hd).mpr (by linarith [ht₂.1])
  have ht_eq : (1 - θ) * t₁ + θ * t₂ = t := by
    dsimp only [θ]; field_simp [hd.ne']; ring
  have hlc := retainedSlice_logConcave hKm hKc hsub i t₁ t₂ θ hθ0 hθ1
  rw [ht_eq] at hlc
  have h1τ : 0 ≤ 1 - τ := by linarith
  have hpow : (1 - τ) ^ (1 - θ) * (1 - τ) ^ θ ≤
      volFrac (sliceInCube K i t₁) ^ (1 - θ) * volFrac (sliceInCube K i t₂) ^ θ :=
    mul_le_mul (Real.rpow_le_rpow h1τ hq₁ (by linarith))
      (Real.rpow_le_rpow h1τ hq₂ hθ0.le)
      (Real.rpow_nonneg h1τ _) (Real.rpow_nonneg (h1τ.trans hq₁) _)
  rcases eq_or_lt_of_le h1τ with h0 | hpos
  · rw [← h0]; exact div_nonneg measureReal_nonneg (by positivity)
  · rw [← Real.rpow_add hpos, show (1 - θ) + θ = 1 by ring, Real.rpow_one] at hpow
    exact hpow.trans hlc

lemma volFrac_le_one {n : ℕ} {K : Set (Space n)} (hsub : K ⊆ cube n) :
    volFrac K ≤ 1 := by
  unfold volFrac vol
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_one h2pos, ← Witnesses.vol_cube n, vol]
  exact measureReal_mono hsub (Witnesses.cube_symmBody n).compact.measure_lt_top.ne

lemma volFrac_nonneg {n : ℕ} (K : Set (Space n)) : 0 ≤ volFrac K :=
  div_nonneg measureReal_nonneg (by positivity)

lemma negLogSlice_convexOn {m : ℕ} {K : Set (Space (m + 1))}
    (hKm : MeasurableSet K) (hKc : Convex ℝ K) (hsub : K ⊆ cube (m + 1)) (i : Fin (m + 1))
    {τ : ℝ} (hτ : τ < 1)
    (hge : ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - τ ≤ volFrac (sliceInCube K i t)) :
    ConvexOn ℝ (Ioo (-1 : ℝ) 1) (fun t => -Real.log (volFrac (sliceInCube K i t))) := by
  refine ⟨convex_Ioo (-1) 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab => ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha0
  · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb0
  · simp [show a = 1 by linarith]
  have ha_eq : a = 1 - b := by linarith
  have hb1 : b < 1 := by linarith
  have hlc := retainedSlice_logConcave hKm hKc hsub i t₁ t₂ b hb0 hb1
  have hq1 : 0 < volFrac (sliceInCube K i t₁) := lt_of_lt_of_le (by linarith) (hge t₁ ht₁)
  have hq2 : 0 < volFrac (sliceInCube K i t₂) := lt_of_lt_of_le (by linarith) (hge t₂ ht₂)
  rw [← ha_eq] at hlc
  have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hq1 a) (Real.rpow_pos_of_pos hq2 b)) hlc
  rw [Real.log_mul (Real.rpow_pos_of_pos hq1 a).ne' (Real.rpow_pos_of_pos hq2 b).ne',
    Real.log_rpow hq1, Real.log_rpow hq2] at hlog
  simp only [smul_eq_mul]
  linarith

/-! ### Part 1: `volFrac K * sqNorm (retainedCentroid K) ≤ correctedTrace B K` -/

lemma integral_coordScore_cubeProb (n : ℕ) (i : Fin n) :
    (∫ x, coordScore i x ∂(cubeProb n)) = 0 := by
  haveI := cubeProb_isProbabilityMeasure n
  have hfun : (fun x : Space n => (x i) ^ 2) =
      fun x => ∏ k : Fin n, (if k = i then (x k) ^ 2 else 1) := by
    ext x; simp [Finset.prod_ite_eq']
  have hsq : (∫ x, (x i) ^ 2 ∂(cubeProb n)) = 1 / 3 := by
    rw [hfun]
    unfold cubeProb
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      smul_eq_mul, ← integral_indicator (Witnesses.cube_symmBody n).compact.isClosed.measurableSet]
    have hind : (cube n).indicator (fun x : Space n => ∏ k : Fin n, if k = i then x k ^ 2 else 1) =
        fun x => ∏ k : Fin n, (Icc (-1 : ℝ) 1).indicator (fun t => if k = i then t ^ 2 else 1) (x k) := by
      ext x
      by_cases hx : x ∈ cube n
      · rw [indicator_of_mem hx]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [indicator_of_mem ((Witnesses.cube_eq_pi n ▸ hx) k (mem_univ k))]
      · rw [indicator_of_notMem hx]
        have hex : ∃ k : Fin n, x k ∉ Icc (-1 : ℝ) 1 := by
          by_contra hall; push_neg at hall
          exact hx (Witnesses.cube_eq_pi n ▸ fun k _ => hall k)
        obtain ⟨k, hk⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ k) (indicator_of_notMem hk _)).symm
    rw [hind, show (volume : Measure (Space n)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) from rfl,
      MeasureTheory.integral_fintype_prod_eq_prod]
    simp_rw [integral_indicator measurableSet_Icc]
    have hterm : ∀ k : Fin n, (∫ t in Icc (-1 : ℝ) 1, if k = i then t ^ 2 else 1) =
        (if k = i then (1 / 3 : ℝ) else 1) * 2 := by
      intro k; by_cases hk : k = i
      · subst hk; simp only [↓reduceIte]
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          integral_pow]; norm_num
      · simp only [hk, ↓reduceIte, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]
        norm_num
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    simp only [Finset.mem_univ, ↓reduceIte]
    field_simp [h2ne]
  have h1 : Integrable (fun x : Space n => (x i) ^ 2) (cubeProb n) := by
    unfold cubeProb
    exact (((continuous_apply i).pow 2).continuousOn.integrableOn_compact
      (Witnesses.cube_symmBody n).compact).smul_measure (by simp)
  have hrew : coordScore i = fun x : Space n => 3 * (x i) ^ 2 - 1 := rfl
  rw [hrew, integral_sub (h1.const_mul 3) (integrable_const 1), integral_const_mul, hsq,
    integral_const]
  simp

lemma integral_totalScore_cubeProb (n : ℕ) :
    (∫ x, totalScore x ∂(cubeProb n)) = 0 := by
  unfold totalScore
  rw [integral_finset_sum_local Finset.univ (fun i x => coordScore i x)]
  · simp [integral_coordScore_cubeProb]
  · intro i _
    unfold cubeProb
    have hc : Continuous (coordScore i) := by unfold coordScore; fun_prop
    exact (hc.continuousOn.integrableOn_compact (Witnesses.cube_symmBody n).compact).smul_measure
      (by simp)

lemma lem_part1 :
    ∃ B₁ : ℝ, 0 < B₁ ∧
      ∀ (B : ℝ), B₁ ≤ B →
        ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
          volFrac K * sqNorm (retainedCentroid K) ≤ correctedTrace B K := by
  obtain ⟨C₀, hC₀, htrace_low⟩ := ScalarMarginals.cube_logConcave_trace_lower
  refine ⟨C₀ + 1, by linarith, fun B hB n hn K hK hsub => ?_⟩
  obtain ⟨hKcl, hKcv, hKsub, hvol, _, htr, hcent⟩ := closure_invariants hK hsub
  rw [correctedTrace, hvol, htr, hcent]
  set K' := closure K
  have hKm : MeasurableSet K' := hKcl.measurableSet
  haveI := cubeProb_isProbabilityMeasure n
  by_cases hv0 : volFrac K' = 0
  · have hK0 : volume K' = 0 := by
      unfold volFrac vol Measure.real at hv0
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hr0 : (volume K').toReal = 0 := (div_eq_zero_iff.mp hv0).resolve_right h2pos.ne'
      have hfin : volume K' ≠ ⊤ :=
        ((measure_mono hKsub).trans_lt (Witnesses.cube_symmBody n).compact.measure_lt_top).ne
      exact ((ENNReal.toReal_eq_zero_iff (volume K')).mp hr0).resolve_right hfin
    have hae : K'ᶜ =ᵐ[cubeProb n] Set.univ := by
      have h1 : K' =ᵐ[volume] (∅ : Set (Space n)) := by
        rw [ae_eq_set]; simp [hK0]
      have h2 := (ae_eq_cubeProb_of_ae_eq_volume h1).compl
      simpa using h2
    have hmt0 : missingTrace K' = 0 := by
      unfold missingTrace missingTraceCoord
      have hcoord : ∀ i : Fin n, (∫ x, K'ᶜ.indicator (coordScore i) x ∂(cubeProb n)) = 0 := by
        intro i
        have heq : (∫ x, K'ᶜ.indicator (coordScore i) x ∂(cubeProb n)) =
            ∫ x, coordScore i x ∂(cubeProb n) := by
          refine integral_congr_ae ?_
          filter_upwards [hae] with x hx
          have hmem : x ∈ K'ᶜ := by change (x ∈ K'ᶜ ↔ x ∈ Set.univ) at hx; exact hx.mpr trivial
          rw [indicator_of_mem hmem]
        rw [heq, integral_coordScore_cubeProb]
      simp [hcoord]
    simp [hv0, hmt0]
  · have hvpos : 0 < volFrac K' := lt_of_le_of_ne (volFrac_nonneg K') (Ne.symm hv0)
    let f : Space n → ℝ := K'.indicator (fun _ => (1 : ℝ))
    have hf0 : ∀ x ∈ cube n, 0 ≤ f x := fun x _ => by
      by_cases hx : x ∈ K' <;> simp [f, hx]
    have hfm : Measurable f := measurable_const.indicator hKm
    have hflc : ∀ x ∈ cube n, ∀ y ∈ cube n, ∀ t : ℝ, 0 < t → t < 1 →
        f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y) := by
      intro x _ y _ t ht0 ht1
      by_cases hx : x ∈ K'
      · by_cases hy : y ∈ K'
        · have hxy : (1 - t) • x + t • y ∈ K' := hKcv hx hy (by linarith) ht0.le (by ring)
          simp [f, hx, hy, hxy]
        · simp [f, hy, Real.zero_rpow ht0.ne']
          by_cases hxy : (1 - t) • x + t • y ∈ K' <;> simp [hxy]
      · simp [f, hx, Real.zero_rpow (by linarith : (1 - t : ℝ) ≠ 0)]
        by_cases hxy : (1 - t) • x + t • y ∈ K' <;> simp [hxy]
    have hfint : Integrable f (cubeProb n) := (integrable_const 1).indicator hKm
    have hfval : (∫ x, f x ∂(cubeProb n)) = volFrac K' := by
      rw [integral_indicator hKm, setIntegral_const, smul_eq_mul, mul_one]
      unfold Measure.real cubeProb volFrac vol
      rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
        inter_eq_left.mpr hKsub, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]; rfl
    have hlow := htrace_low n hn f hf0 hfm hflc hfint (by rwa [hfval])
    rw [hfval] at hlow
    have hxi : ∀ i : Fin n, (∫ x, x i * f x ∂(cubeProb n)) =
        volFrac K' * retainedCentroid K' i := by
      intro i
      have hfun : (fun x : Space n => x i * f x) = K'.indicator (fun x => x i) := by
        ext x; by_cases hx : x ∈ K' <;> simp [f, hx]
      rw [hfun]
      unfold retainedCentroid
      rw [if_neg hv0]
      field_simp [hvpos.ne']
    have hsum_xi : (∑ i : Fin n, (∫ x, x i * f x ∂(cubeProb n)) ^ 2) / volFrac K' =
        volFrac K' * sqNorm (retainedCentroid K') := by
      simp_rw [hxi, mul_pow, ← Finset.mul_sum]
      unfold sqNorm
      field_simp [hvpos.ne']
    have htot : -(∫ x, totalScore x * f x ∂(cubeProb n)) = missingTrace K' := by
      have hcont : Continuous (totalScore (n := n)) := by unfold totalScore coordScore; fun_prop
      have hint_tot : Integrable (totalScore (n := n)) (cubeProb n) := by
        unfold cubeProb
        exact (hcont.continuousOn.integrableOn_compact (Witnesses.cube_symmBody n).compact).smul_measure
          (by simp)
      have hfun : (fun x : Space n => totalScore x * f x) = K'.indicator totalScore := by
        ext x; by_cases hx : x ∈ K' <;> simp [f, hx]
      have hadd : (∫ x, K'.indicator totalScore x ∂(cubeProb n)) +
          (∫ x, K'ᶜ.indicator totalScore x ∂(cubeProb n)) =
          ∫ x, totalScore x ∂(cubeProb n) := by
        rw [← integral_add (hint_tot.indicator hKm) (hint_tot.indicator hKm.compl)]
        congr 1; ext x; by_cases hx : x ∈ K' <;> simp [hx]
      have hmt : missingTrace K' = ∫ x, K'ᶜ.indicator totalScore x ∂(cubeProb n) := by
        unfold missingTrace missingTraceCoord totalScore
        have hrew : K'ᶜ.indicator (fun x : Space n => ∑ i : Fin n, coordScore i x) =
            fun x => ∑ i : Fin n, K'ᶜ.indicator (coordScore i) x := by
          ext x; by_cases hx : x ∈ K'ᶜ <;> simp [hx]
        rw [hrew, integral_finset_sum_local Finset.univ (fun i x => K'ᶜ.indicator (coordScore i) x)]
        intro i _
        have hc : Continuous (coordScore i) := by unfold coordScore; fun_prop
        have hi : Integrable (coordScore i) (cubeProb n) := by
          unfold cubeProb
          exact (hc.continuousOn.integrableOn_compact (Witnesses.cube_symmBody n).compact).smul_measure
            (by simp)
        exact hi.indicator hKm.compl
      rw [hfun, hmt]
      linarith [integral_totalScore_cubeProb n]
    rw [htot, neg_mul, neg_div, mul_div_assoc, hsum_xi] at hlow
    have hsq_nn : 0 ≤ volFrac K' * sqNorm (retainedCentroid K') :=
      mul_nonneg hvpos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith

/-! ### Module 2: Slice Fubini, slice corrected trace identity, and `n = 0` case -/

lemma cubeProb_fubini_slice {m : ℕ} (i : Fin (m + 1)) (F : Space (m + 1) → ℝ)
    (hF : Integrable F (cubeProb (m + 1))) :
    (∫ x, F x ∂(cubeProb (m + 1))) =
      ∫ t, (∫ y, F (i.insertNth t y) ∂(cubeProb m)) ∂Inputs.unifInterval := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  let S : Set (ℝ × Space m) := Icc (-1 : ℝ) 1 ×ˢ cube m
  have hSm : MeasurableSet S := measurableSet_Icc.prod
    (Witnesses.cube_symmBody m).compact.isClosed.measurableSet
  have hpre : cube (m + 1) = e ⁻¹' S := by
    ext x; simp only [S, e, mem_preimage, mem_prod, Witnesses.cube_eq_pi, mem_univ_pi,
      MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · intro hx; exact ⟨hx i, fun j => hx (i.succAbove j)⟩
    · rintro ⟨hi, hrest⟩ k
      by_cases hki : k = i
      · subst hki; exact hi
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; exact hrest j
  have hF_on : IntegrableOn F (cube (m + 1)) volume := by
    unfold cubeProb at hF
    exact (integrable_smul_measure (by simp) (by simp)).mp hF
  have hF_ind : Integrable ((cube (m + 1)).indicator F) volume :=
    (integrable_indicator_iff (Witnesses.cube_symmBody (m + 1)).compact.isClosed.measurableSet).mpr hF_on
  have hcomp_eq : (fun q : ℝ × Space m => (cube (m + 1)).indicator F (e.symm q)) =
      S.indicator (fun q => F (e.symm q)) := by
    ext q
    have hq : e.symm q ∈ cube (m + 1) ↔ q ∈ S := by
      rw [hpre, mem_preimage, e.apply_symm_apply]
    by_cases h : q ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (hq.mpr h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hq.mp h)]
  have hintS : Integrable (S.indicator fun q : ℝ × Space m => F (e.symm q))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← hcomp_eq]
    exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_ind
  have hI_eq : (∫ x in cube (m + 1), F x) =
      ∫ t in Icc (-1 : ℝ) 1, ∫ y in cube m, F (i.insertNth t y) := by
    rw [← integral_indicator (Witnesses.cube_symmBody (m + 1)).compact.isClosed.measurableSet,
      ← hmp.symm.integral_comp e.symm.measurableEmbedding, hcomp_eq, Measure.volume_eq_prod,
      integral_prod _ hintS]
    have hinner : ∀ t : ℝ, (∫ y : Space m, S.indicator (fun q => F (e.symm q)) (t, y)) =
        (Icc (-1 : ℝ) 1).indicator (fun s => ∫ y in cube m, F (i.insertNth s y)) t := by
      intro t
      by_cases ht : t ∈ Icc (-1 : ℝ) 1
      · rw [indicator_of_mem ht, ← integral_indicator
          (Witnesses.cube_symmBody m).compact.isClosed.measurableSet]
        congr 1; ext y
        by_cases hy : y ∈ cube m
        · rw [indicator_of_mem hy, indicator_of_mem (⟨ht, hy⟩ : (t, y) ∈ S)]; rfl
        · rw [indicator_of_notMem hy, indicator_of_notMem (fun h : (t, y) ∈ S => hy h.2)]
      · rw [indicator_of_notMem ht]
        have h0 : (fun y : Space m => S.indicator (fun q => F (e.symm q)) (t, y)) = 0 := by
          ext y; simp [S, ht]
        simp [h0]
    simp_rw [hinner]
    rw [integral_indicator measurableSet_Icc]
  rw [integral_unifInterval_eq]
  unfold cubeProb
  simp_rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    smul_eq_mul]
  rw [integral_const_mul, hI_eq, pow_succ]
  have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [h2ne]

lemma cubeProb_fubini_slice_integrable {m : ℕ} (i : Fin (m + 1)) (F : Space (m + 1) → ℝ)
    (hF : Integrable F (cubeProb (m + 1))) :
    Integrable (fun t : ℝ => ∫ y, F (i.insertNth t y) ∂(cubeProb m)) Inputs.unifInterval := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  let S : Set (ℝ × Space m) := Icc (-1 : ℝ) 1 ×ˢ cube m
  have hpre : cube (m + 1) = e ⁻¹' S := by
    ext x; simp only [S, e, mem_preimage, mem_prod, Witnesses.cube_eq_pi, mem_univ_pi,
      MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · intro hx; exact ⟨hx i, fun j => hx (i.succAbove j)⟩
    · rintro ⟨hi, hrest⟩ k
      by_cases hki : k = i
      · subst hki; exact hi
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; exact hrest j
  have hF_on : IntegrableOn F (cube (m + 1)) volume := by
    unfold cubeProb at hF
    exact (integrable_smul_measure (by simp) (by simp)).mp hF
  have hF_ind : Integrable ((cube (m + 1)).indicator F) volume :=
    (integrable_indicator_iff (Witnesses.cube_symmBody (m + 1)).compact.isClosed.measurableSet).mpr hF_on
  have hcomp_eq : (fun q : ℝ × Space m => (cube (m + 1)).indicator F (e.symm q)) =
      S.indicator (fun q => F (e.symm q)) := by
    ext q
    have hq : e.symm q ∈ cube (m + 1) ↔ q ∈ S := by
      rw [hpre, mem_preimage, e.apply_symm_apply]
    by_cases h : q ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (hq.mpr h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hq.mp h)]
  have hintS : Integrable (S.indicator fun q : ℝ × Space m => F (e.symm q))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← hcomp_eq]
    exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_ind
  have hprod_int := hintS.integral_prod_left
  rw [integrable_unifInterval_iff]
  have hcongr : IntegrableOn (fun t : ℝ => ∫ y in cube m, F (i.insertNth t y)) (Icc (-1 : ℝ) 1) volume := by
    refine (hprod_int.integrableOn (s := Icc (-1 : ℝ) 1)).congr_fun (fun t ht => ?_) measurableSet_Icc
    dsimp only
    rw [← integral_indicator (Witnesses.cube_symmBody m).compact.isClosed.measurableSet]
    congr 1; funext y
    by_cases hy : y ∈ cube m
    · rw [indicator_of_mem hy, indicator_of_mem (⟨ht, hy⟩ : (t, y) ∈ S)]; rfl
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h : (t, y) ∈ S => hy h.2)]
  have hsmul : (fun t : ℝ => ∫ y, F (i.insertNth t y) ∂(cubeProb m)) =
      fun t => ((2 : ℝ) ^ m)⁻¹ * ∫ y in cube m, F (i.insertNth t y) := by
    ext t; unfold cubeProb
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      smul_eq_mul]
  rw [hsmul]
  exact hcongr.const_mul _

lemma volFrac_eq_integral_slice {m : ℕ} {K : Set (Space (m + 1))}
    (hKm : MeasurableSet K) (hsub : K ⊆ cube (m + 1)) (i : Fin (m + 1)) :
    volFrac K = ∫ t, volFrac (sliceInCube K i t) ∂Inputs.unifInterval := by
  have := cubeProb_isProbabilityMeasure (m + 1)
  have h1 : volFrac K = ∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb (m + 1)) := by
    rw [integral_indicator hKm, setIntegral_const, smul_eq_mul, mul_one]
    unfold Measure.real cubeProb volFrac vol
    rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody (m + 1)).compact.isClosed.measurableSet,
      inter_eq_left.mpr hsub, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]; rfl
  rw [h1, cubeProb_fubini_slice i _ ((integrable_const 1).indicator hKm)]
  congr 1; ext t
  have hSm : MeasurableSet (sliceInCube K i t) := by
    rw [sliceInCube_eq_piFinSuccAbove]
    exact ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurable.comp
      (measurable_const.prodMk measurable_id)) hKm
  have hfun : (fun y : Space m => K.indicator (fun _ => (1 : ℝ)) (i.insertNth t y)) =
      (sliceInCube K i t).indicator (fun _ => (1 : ℝ)) := by
    ext y; by_cases hy : i.insertNth t y ∈ K <;> simp [sliceInCube, hy]
  rw [hfun, integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_one]
  unfold Measure.real cubeProb volFrac vol
  rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody m).compact.isClosed.measurableSet,
    inter_eq_left.mpr (sliceInCube_subset_cube hsub i t), smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]; rfl

lemma slice_missingTrace_sum {m : ℕ} {K : Set (Space (m + 1))}
    (hKm : MeasurableSet K) (i : Fin (m + 1)) :
    (∫ t, missingTrace (sliceInCube K i t) ∂Inputs.unifInterval) =
      missingTrace K - missingTraceCoord K i := by
  haveI := cubeProb_isProbabilityMeasure (m + 1)
  have hcoord : ∀ j : Fin m,
      Integrable (fun t => missingTraceCoord (sliceInCube K i t) j) Inputs.unifInterval ∧
      (∫ t, missingTraceCoord (sliceInCube K i t) j ∂Inputs.unifInterval) =
        missingTraceCoord K (i.succAbove j) := by
    intro j
    have hc : Continuous (coordScore (i.succAbove j)) := by unfold coordScore; fun_prop
    have hi : Integrable (Kᶜ.indicator (coordScore (i.succAbove j))) (cubeProb (m + 1)) := by
      refine (Integrable.smul_measure ?_ (by simp)).indicator hKm.compl
      exact hc.continuousOn.integrableOn_compact (Witnesses.cube_symmBody (m + 1)).compact
    have hfun : (fun t : ℝ => missingTraceCoord (sliceInCube K i t) j) =
        fun t => ∫ y, Kᶜ.indicator (coordScore (i.succAbove j)) (i.insertNth t y) ∂(cubeProb m) := by
      ext t; unfold missingTraceCoord; congr 1; ext y
      have hmem : y ∈ (sliceInCube K i t)ᶜ ↔ i.insertNth t y ∈ Kᶜ := Iff.rfl
      by_cases hy : i.insertNth t y ∈ Kᶜ
      · rw [indicator_of_mem (hmem.mpr hy), indicator_of_mem hy]
        simp [coordScore, Fin.insertNth_apply_succAbove]
      · rw [indicator_of_notMem (mt hmem.mp hy), indicator_of_notMem hy]
    rw [hfun]
    exact ⟨cubeProb_fubini_slice_integrable i _ hi, (cubeProb_fubini_slice i _ hi).symm⟩
  unfold missingTrace
  rw [integral_finset_sum_local Finset.univ _ fun j _ => (hcoord j).1]
  simp_rw [(hcoord _).2]
  have hsplit := Fin.sum_univ_succAbove (fun k : Fin (m + 1) => missingTraceCoord K k) i
  linarith

lemma slice_centroid_integral_eq {m : ℕ} {K : Set (Space (m + 1))}
    (hKm : MeasurableSet K) (hsub : K ⊆ cube (m + 1)) (i : Fin (m + 1)) (j : Fin m) :
    (∫ t, volFrac (sliceInCube K i t) * retainedCentroid (sliceInCube K i t) j ∂Inputs.unifInterval) =
      volFrac K * retainedCentroid K (i.succAbove j) := by
  haveI := cubeProb_isProbabilityMeasure (m + 1)
  have hi : Integrable (K.indicator (fun x : Space (m + 1) => x (i.succAbove j))) (cubeProb (m + 1)) := by
    refine (Integrable.smul_measure ?_ (by simp)).indicator hKm
    exact (continuous_apply _).continuousOn.integrableOn_compact (Witnesses.cube_symmBody (m + 1)).compact
  have hlhs : ∀ t : ℝ, volFrac (sliceInCube K i t) * retainedCentroid (sliceInCube K i t) j =
      ∫ y, K.indicator (fun x : Space (m + 1) => x (i.succAbove j)) (i.insertNth t y) ∂(cubeProb m) := by
    intro t
    have hfun : (fun y : Space m => K.indicator (fun x => x (i.succAbove j)) (i.insertNth t y)) =
        (sliceInCube K i t).indicator (fun y => y j) := by
      ext y; by_cases hy : i.insertNth t y ∈ K
      · have hmem : y ∈ sliceInCube K i t := hy
        rw [indicator_of_mem hy, indicator_of_mem hmem]; simp [Fin.insertNth_apply_succAbove]
      · have hmem : y ∉ sliceInCube K i t := hy
        rw [indicator_of_notMem hy, indicator_of_notMem hmem]
    rw [hfun]
    unfold retainedCentroid
    split_ifs with h0
    · rw [h0, zero_mul]
      have hS0 : volume (sliceInCube K i t) = 0 := by
        unfold volFrac vol Measure.real at h0
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hr0 : (volume (sliceInCube K i t)).toReal = 0 := (div_eq_zero_iff.mp h0).resolve_right h2pos.ne'
        have hfin : volume (sliceInCube K i t) ≠ ⊤ :=
          ((measure_mono (sliceInCube_subset_cube hsub i t)).trans_lt
            (Witnesses.cube_symmBody m).compact.measure_lt_top).ne
        exact ((ENNReal.toReal_eq_zero_iff (volume (sliceInCube K i t))).mp hr0).resolve_right hfin
      have hae : sliceInCube K i t =ᵐ[cubeProb m] (∅ : Set (Space m)) :=
        ae_eq_cubeProb_of_ae_eq_volume (by rw [ae_eq_set]; simp [hS0])
      symm
      calc ∫ y, (sliceInCube K i t).indicator (fun y => y j) y ∂(cubeProb m)
          = ∫ _y, (0 : ℝ) ∂(cubeProb m) := by
            refine integral_congr_ae ?_
            filter_upwards [hae] with y hy
            have : y ∉ sliceInCube K i t := by
              change (y ∈ sliceInCube K i t ↔ y ∈ (∅ : Set (Space m))) at hy; simpa using hy
            simp [this]
        _ = 0 := integral_zero _ _
    · field_simp [h0]
  simp_rw [hlhs]
  rw [← cubeProb_fubini_slice i _ hi]
  unfold retainedCentroid
  split_ifs with h0
  · rw [h0, zero_mul]
    have hK0 : volume K = 0 := by
      unfold volFrac vol Measure.real at h0
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      have hr0 : (volume K).toReal = 0 := (div_eq_zero_iff.mp h0).resolve_right h2pos.ne'
      have hfin : volume K ≠ ⊤ :=
        ((measure_mono hsub).trans_lt (Witnesses.cube_symmBody (m + 1)).compact.measure_lt_top).ne
      exact ((ENNReal.toReal_eq_zero_iff (volume K)).mp hr0).resolve_right hfin
    have hae : K =ᵐ[cubeProb (m + 1)] (∅ : Set (Space (m + 1))) :=
      ae_eq_cubeProb_of_ae_eq_volume (by rw [ae_eq_set]; simp [hK0])
    calc ∫ x, K.indicator (fun x => x (i.succAbove j)) x ∂(cubeProb (m + 1))
        = ∫ _x, (0 : ℝ) ∂(cubeProb (m + 1)) := by
          refine integral_congr_ae ?_
          filter_upwards [hae] with x hx
          have : x ∉ K := by change (x ∈ K ↔ x ∈ (∅ : Set (Space (m + 1)))) at hx; simpa using hx
          simp [this]
      _ = 0 := integral_zero _ _
  · field_simp [h0]

lemma retainedCentroid_coord_abs_le_one {n : ℕ} {K : Set (Space n)}
    (hKm : MeasurableSet K) (hsub : K ⊆ cube n) (i : Fin n) :
    |retainedCentroid K i| ≤ 1 := by
  unfold retainedCentroid
  split_ifs with h0
  · simp
  · have hvpos : 0 < volFrac K := lt_of_le_of_ne (volFrac_nonneg K) (Ne.symm h0)
    rw [abs_div, abs_of_pos hvpos, div_le_one hvpos]
    haveI := cubeProb_isProbabilityMeasure n
    have hi : Integrable (K.indicator (fun y : Space n => y i)) (cubeProb n) :=
      ((continuous_apply i).continuousOn.integrableOn_compact
        (Witnesses.cube_symmBody n).compact).smul_measure (by simp) |>.indicator hKm
    have h1 : Integrable (K.indicator (fun _ : Space n => (1 : ℝ))) (cubeProb n) :=
      (integrable_const 1).indicator hKm
    calc |∫ x, K.indicator (fun y => y i) x ∂(cubeProb n)|
        ≤ ∫ x, |K.indicator (fun y => y i) x| ∂(cubeProb n) := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x : Space n => K.indicator (fun y => y i) x)
      _ ≤ ∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb n) := by
          refine integral_mono_ae hi.abs h1 ?_
          filter_upwards [ae_cubeProb_mem n] with x hx
          by_cases hxK : x ∈ K
          · rw [indicator_of_mem hxK, indicator_of_mem hxK]
            exact abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i))
          · simp [hxK]
      _ = volFrac K := by
          rw [integral_indicator hKm, setIntegral_const, smul_eq_mul, mul_one]
          unfold Measure.real cubeProb volFrac vol
          rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
            inter_eq_left.mpr hsub, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
            ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]; rfl

lemma measurable_volFrac_slice {m : ℕ} {K : Set (Space (m + 1))}
    (hKm : MeasurableSet K) (hsub : K ⊆ cube (m + 1)) (i : Fin (m + 1)) :
    Measurable (fun t : ℝ => volFrac (sliceInCube K i t)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have heq : (fun t : ℝ => volFrac (sliceInCube K i t)) = fun t =>
      (∫ y : Space m, (Set.univ ×ˢ cube m).indicator
        (fun q : ℝ × Space m => K.indicator (fun _ => (1 : ℝ)) (e.symm q)) (t, y)) / (2 : ℝ) ^ m := by
    ext t
    have h1 : (fun y : Space m => (Set.univ ×ˢ cube m).indicator
        (fun q : ℝ × Space m => K.indicator (fun _ => (1 : ℝ)) (e.symm q)) (t, y)) =
        (cube m).indicator (fun y => (sliceInCube K i t).indicator (fun _ => (1 : ℝ)) y) := by
      ext y; by_cases hy : y ∈ cube m
      · rw [indicator_of_mem hy, indicator_of_mem (⟨trivial, hy⟩ : (t, y) ∈ Set.univ ×ˢ cube m)]
        change K.indicator (fun _ => (1 : ℝ)) (i.insertNth t y) =
          (sliceInCube K i t).indicator (fun _ => (1 : ℝ)) y
        by_cases hK : i.insertNth t y ∈ K
        · have hmem : y ∈ sliceInCube K i t := hK
          rw [indicator_of_mem hK, indicator_of_mem hmem]
        · have hmem : y ∉ sliceInCube K i t := hK
          rw [indicator_of_notMem hK, indicator_of_notMem hmem]
      · rw [indicator_of_notMem hy, indicator_of_notMem (fun h : (t, y) ∈ Set.univ ×ˢ cube m => hy h.2)]
    rw [h1, integral_indicator (Witnesses.cube_symmBody m).compact.isClosed.measurableSet]
    have hSm : MeasurableSet (sliceInCube K i t) := by
      rw [sliceInCube_eq_piFinSuccAbove]
      exact (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) hKm
    rw [integral_indicator hSm, Measure.restrict_restrict hSm,
      inter_eq_left.mpr (sliceInCube_subset_cube hsub i t), setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [heq]
  have hm_prod : Measurable (fun q : ℝ × Space m => (Set.univ ×ˢ cube m).indicator
      (fun q => K.indicator (fun _ => (1 : ℝ)) (e.symm q)) q) :=
    ((measurable_const.indicator hKm).comp e.symm.measurable).indicator
      (MeasurableSet.univ.prod (Witnesses.cube_symmBody m).compact.isClosed.measurableSet)
  exact (hm_prod.stronglyMeasurable.integral_prod_right'.measurable).div_const _

lemma measurable_retainedCentroid_slice {m : ℕ} {K : Set (Space (m + 1))}
    (hKm : MeasurableSet K) (hsub : K ⊆ cube (m + 1)) (i : Fin (m + 1)) (j : Fin m) :
    Measurable (fun t : ℝ => retainedCentroid (sliceInCube K i t) j) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have hm_num : Measurable (fun t : ℝ =>
      ∫ y, (sliceInCube K i t).indicator (fun z : Space m => z j) y ∂(cubeProb m)) := by
    have heq : (fun t : ℝ =>
        ∫ y, (sliceInCube K i t).indicator (fun z : Space m => z j) y ∂(cubeProb m)) = fun t =>
        ((2 : ℝ) ^ m)⁻¹ * ∫ y : Space m, (Set.univ ×ˢ cube m).indicator
          (fun q : ℝ × Space m => K.indicator (fun x => x (i.succAbove j)) (e.symm q)) (t, y) := by
      ext t; unfold cubeProb
      rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        smul_eq_mul, ← integral_indicator (Witnesses.cube_symmBody m).compact.isClosed.measurableSet]
      congr 1; congr 1; funext y
      by_cases hy : y ∈ cube m
      · rw [indicator_of_mem hy]
        have hmem_prod : (t, y) ∈ Set.univ ×ˢ cube m := ⟨trivial, hy⟩
        rw [indicator_of_mem hmem_prod]
        change (sliceInCube K i t).indicator (fun z : Space m => z j) y =
          K.indicator (fun x => x (i.succAbove j)) (i.insertNth t y)
        by_cases hK : i.insertNth t y ∈ K
        · have hmem : y ∈ sliceInCube K i t := hK
          rw [indicator_of_mem hmem, indicator_of_mem hK, Fin.insertNth_apply_succAbove]
        · have hmem : y ∉ sliceInCube K i t := hK
          rw [indicator_of_notMem hmem, indicator_of_notMem hK]
      · rw [indicator_of_notMem hy, indicator_of_notMem (fun h : (t, y) ∈ Set.univ ×ˢ cube m => hy h.2)]
    rw [heq]
    have hm_prod : Measurable (fun q : ℝ × Space m => (Set.univ ×ˢ cube m).indicator
        (fun q => K.indicator (fun x : Space (m + 1) => x (i.succAbove j)) (e.symm q)) q) :=
      (((measurable_pi_apply _).indicator hKm).comp e.symm.measurable).indicator
        (MeasurableSet.univ.prod (Witnesses.cube_symmBody m).compact.isClosed.measurableSet)
    exact measurable_const.mul hm_prod.stronglyMeasurable.integral_prod_right'.measurable
  have hm_den : Measurable (fun t : ℝ => volFrac (sliceInCube K i t)) :=
    measurable_volFrac_slice hKm hsub i
  have heq : (fun t : ℝ => retainedCentroid (sliceInCube K i t) j) = fun t =>
      (∫ y, (sliceInCube K i t).indicator (fun z : Space m => z j) y ∂(cubeProb m)) /
        volFrac (sliceInCube K i t) := by
    ext t; unfold retainedCentroid
    split_ifs with h0
    · simp [h0]
    · rfl
  rw [heq]
  exact hm_num.div hm_den

lemma slice_correctedTrace_identity {m : ℕ} {K : Set (Space (m + 1))}
    (hKm : MeasurableSet K) (hsub : K ⊆ cube (m + 1)) (B : ℝ) :
    (∑ i : Fin (m + 1), (∫ t in Icc (-1 : ℝ) 1, correctedTrace B (sliceInCube K i t)) / 2) =
      (m : ℝ) * correctedTrace B K +
        B * ∑ i : Fin (m + 1), ∫ t, volFrac (sliceInCube K i t) *
          sqNorm (fun j : Fin m =>
            retainedCentroid (sliceInCube K i t) j - retainedCentroid K (i.succAbove j))
          ∂Inputs.unifInterval := by
  haveI := unifInterval_isProbabilityMeasure
  have hsingle : ∀ i : Fin (m + 1),
      (∫ t in Icc (-1 : ℝ) 1, correctedTrace B (sliceInCube K i t)) / 2 =
        (missingTrace K - missingTraceCoord K i) +
        B * (volFrac K * (sqNorm (retainedCentroid K) - (retainedCentroid K i) ^ 2) +
          ∫ t, volFrac (sliceInCube K i t) *
            sqNorm (fun j : Fin m =>
              retainedCentroid (sliceInCube K i t) j - retainedCentroid K (i.succAbove j))
            ∂Inputs.unifInterval) := by
    intro i
    rw [← integral_unifInterval_eq]
    have hint_mt : Integrable (fun t => missingTrace (sliceInCube K i t)) Inputs.unifInterval := by
      unfold missingTrace
      refine integrable_finset_sum_local Finset.univ _ fun j _ => ?_
      have hc : Continuous (coordScore (i.succAbove j)) := by unfold coordScore; fun_prop
      have hi : Integrable (Kᶜ.indicator (coordScore (i.succAbove j))) (cubeProb (m + 1)) :=
        ((hc.continuousOn.integrableOn_compact
          (Witnesses.cube_symmBody (m + 1)).compact).smul_measure (by simp)).indicator hKm.compl
      have hfun : (fun t : ℝ => missingTraceCoord (sliceInCube K i t) j) =
          fun t => ∫ y, Kᶜ.indicator (coordScore (i.succAbove j)) (i.insertNth t y) ∂(cubeProb m) := by
        ext t; unfold missingTraceCoord; congr 1; ext y
        have hmem : y ∈ (sliceInCube K i t)ᶜ ↔ i.insertNth t y ∈ Kᶜ := Iff.rfl
        by_cases hy : i.insertNth t y ∈ Kᶜ
        · rw [indicator_of_mem (hmem.mpr hy), indicator_of_mem hy]
          simp [coordScore, Fin.insertNth_apply_succAbove]
        · rw [indicator_of_notMem (mt hmem.mp hy), indicator_of_notMem hy]
      rw [hfun]
      exact cubeProb_fubini_slice_integrable i _ hi
    have hmeas_q : Measurable (fun t => volFrac (sliceInCube K i t)) :=
      measurable_volFrac_slice hKm hsub i
    have hmeas_m : ∀ j : Fin m, Measurable (fun t => retainedCentroid (sliceInCube K i t) j) :=
      fun j => measurable_retainedCentroid_slice hKm hsub i j
    have hbd_q : ∀ t, 0 ≤ volFrac (sliceInCube K i t) ∧ volFrac (sliceInCube K i t) ≤ 1 := fun t =>
      ⟨volFrac_nonneg _, volFrac_le_one (sliceInCube_subset_cube hsub i t)⟩
    have hbd_m : ∀ t (j : Fin m), |retainedCentroid (sliceInCube K i t) j| ≤ 1 := fun t j => by
      have hSm : MeasurableSet (sliceInCube K i t) := by
        rw [sliceInCube_eq_piFinSuccAbove]
        exact ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurable.comp
          (measurable_const.prodMk measurable_id)) hKm
      exact retainedCentroid_coord_abs_le_one hSm (sliceInCube_subset_cube hsub i t) j
    have hint_q : Integrable (fun t => volFrac (sliceInCube K i t)) Inputs.unifInterval :=
      Integrable.of_bound hmeas_q.aestronglyMeasurable 1 (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbd_q t).1]; exact (hbd_q t).2)
    have hint_qj : ∀ j : Fin m,
        Integrable (fun t => volFrac (sliceInCube K i t) * (retainedCentroid (sliceInCube K i t) j) ^ 2)
          Inputs.unifInterval := fun j =>
      Integrable.of_bound (hmeas_q.mul ((hmeas_m j).pow_const 2)).aestronglyMeasurable 1
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hbd_q t).1, abs_of_nonneg (sq_nonneg _)]
          have h1 : (retainedCentroid (sliceInCube K i t) j) ^ 2 ≤ 1 := by
            have := hbd_m t j; nlinarith [sq_abs (retainedCentroid (sliceInCube K i t) j), abs_nonneg (retainedCentroid (sliceInCube K i t) j)]
          nlinarith [(hbd_q t).1, (hbd_q t).2])
    have hint_qmj : ∀ j : Fin m,
        Integrable (fun t => volFrac (sliceInCube K i t) * retainedCentroid (sliceInCube K i t) j)
          Inputs.unifInterval := fun j =>
      Integrable.of_bound (hmeas_q.mul (hmeas_m j)).aestronglyMeasurable 1
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hbd_q t).1]
          nlinarith [(hbd_q t).1, (hbd_q t).2, hbd_m t j, abs_nonneg (retainedCentroid (sliceInCube K i t) j)])
    have hint_qdiff : ∀ j : Fin m,
        Integrable (fun t => volFrac (sliceInCube K i t) *
          (retainedCentroid (sliceInCube K i t) j - retainedCentroid K (i.succAbove j)) ^ 2)
          Inputs.unifInterval := fun j =>
      Integrable.of_bound
        (hmeas_q.mul (((hmeas_m j).sub measurable_const).pow_const 2)).aestronglyMeasurable 4
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hbd_q t).1, abs_of_nonneg (sq_nonneg _)]
          have h1 : |retainedCentroid (sliceInCube K i t) j - retainedCentroid K (i.succAbove j)| ≤ 2 :=
            (abs_sub _ _).trans (by linarith [hbd_m t j, retainedCentroid_coord_abs_le_one hKm hsub (i.succAbove j)])
          have h2 : (retainedCentroid (sliceInCube K i t) j - retainedCentroid K (i.succAbove j)) ^ 2 ≤ 4 := by
            nlinarith [sq_abs (retainedCentroid (sliceInCube K i t) j - retainedCentroid K (i.succAbove j)),
              abs_nonneg (retainedCentroid (sliceInCube K i t) j - retainedCentroid K (i.succAbove j))]
          nlinarith [(hbd_q t).1, (hbd_q t).2])
    have hint_sq : Integrable (fun t => volFrac (sliceInCube K i t) *
        sqNorm (retainedCentroid (sliceInCube K i t))) Inputs.unifInterval := by
      have hrew : (fun t => volFrac (sliceInCube K i t) *
          sqNorm (retainedCentroid (sliceInCube K i t))) =
          fun t => ∑ j : Fin m, volFrac (sliceInCube K i t) * (retainedCentroid (sliceInCube K i t) j) ^ 2 := by
        ext t; simp [sqNorm, Finset.mul_sum]
      rw [hrew]; exact integrable_finset_sum_local Finset.univ _ fun j _ => hint_qj j
    have hct_rew : (fun t => correctedTrace B (sliceInCube K i t)) =
        fun t => missingTrace (sliceInCube K i t) +
          B * (volFrac (sliceInCube K i t) * sqNorm (retainedCentroid (sliceInCube K i t))) := by
      ext t; unfold correctedTrace; ring
    rw [hct_rew, integral_add hint_mt (hint_sq.const_mul B), slice_missingTrace_sum hKm i,
      integral_const_mul]
    congr 2
    have hrew1 : (fun t => volFrac (sliceInCube K i t) *
        sqNorm (retainedCentroid (sliceInCube K i t))) =
        fun t => ∑ j : Fin m, volFrac (sliceInCube K i t) * (retainedCentroid (sliceInCube K i t) j) ^ 2 := by
      ext t; simp [sqNorm, Finset.mul_sum]
    have hrew2 : (fun t => volFrac (sliceInCube K i t) *
        sqNorm (fun j : Fin m => retainedCentroid (sliceInCube K i t) j - retainedCentroid K (i.succAbove j))) =
        fun t => ∑ j : Fin m, volFrac (sliceInCube K i t) *
          (retainedCentroid (sliceInCube K i t) j - retainedCentroid K (i.succAbove j)) ^ 2 := by
      ext t; simp [sqNorm, Finset.mul_sum]
    rw [hrew1, hrew2,
      integral_finset_sum_local Finset.univ _ fun j _ => hint_qj j,
      integral_finset_sum_local Finset.univ _ fun j _ => hint_qdiff j]
    have hcoord_sq : ∀ j : Fin m,
        (∫ t, volFrac (sliceInCube K i t) * (retainedCentroid (sliceInCube K i t) j) ^ 2 ∂Inputs.unifInterval) =
          volFrac K * (retainedCentroid K (i.succAbove j)) ^ 2 +
          ∫ t, volFrac (sliceInCube K i t) *
            (retainedCentroid (sliceInCube K i t) j - retainedCentroid K (i.succAbove j)) ^ 2 ∂Inputs.unifInterval := by
      intro j
      set c := retainedCentroid K (i.succAbove j)
      have hpt : (fun t => volFrac (sliceInCube K i t) * (retainedCentroid (sliceInCube K i t) j) ^ 2) =
          fun t => (volFrac (sliceInCube K i t) * (retainedCentroid (sliceInCube K i t) j - c) ^ 2 +
            (2 * c) * (volFrac (sliceInCube K i t) * retainedCentroid (sliceInCube K i t) j)) -
            c ^ 2 * volFrac (sliceInCube K i t) := by
        ext t; ring
      have h12 : Integrable (fun t => volFrac (sliceInCube K i t) * (retainedCentroid (sliceInCube K i t) j - c) ^ 2 +
            (2 * c) * (volFrac (sliceInCube K i t) * retainedCentroid (sliceInCube K i t) j)) Inputs.unifInterval :=
        (hint_qdiff j).add ((hint_qmj j).const_mul (2 * c))
      rw [hpt, integral_sub h12 (hint_q.const_mul (c ^ 2)),
        integral_add (hint_qdiff j) ((hint_qmj j).const_mul (2 * c)),
        integral_const_mul, integral_const_mul,
        slice_centroid_integral_eq hKm hsub i j, ← volFrac_eq_integral_slice hKm hsub i]
      ring
    simp_rw [hcoord_sq, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1; congr 1
    have hsplit := Fin.sum_univ_succAbove (fun k : Fin (m + 1) => (retainedCentroid K k) ^ 2) i
    unfold sqNorm
    linarith
  simp_rw [hsingle, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_mt : (∑ i : Fin (m + 1), missingTraceCoord K i) = missingTrace K := rfl
  have hsum_m : (∑ i : Fin (m + 1), (retainedCentroid K i) ^ 2) = sqNorm (retainedCentroid K) := rfl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_mt, hsum_m]
  unfold correctedTrace
  push_cast
  ring

lemma lem_centroid_n_zero {B : ℝ}
    (hpart1 : ∀ (K : Set (Space 1)), Convex ℝ K → K ⊆ cube 1 →
      volFrac K * sqNorm (retainedCentroid K) ≤ correctedTrace B K)
    {ε τ : ℝ} (hε : 0 < ε) (hτ1 : τ < 1)
    {K : Set (Space 1)} (hK : Convex ℝ K) (hsub : K ⊆ cube 1)
    (hae : ∀ i : Fin 1, ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)), condMissingProb K i t ≤ τ) :
    (∑ i : Fin 1, (∫ t in Icc (-1 : ℝ) 1, correctedTrace B (sliceInCube K i t)) / 2) ≤
      ((0 : ℕ) + ε) * correctedTrace B K ∧
    (∑ i : Fin 1, (∫ t in Icc (-1 : ℝ) 1, (condMissingProb K i t - missingFrac K) ^ 2) / 2) = 0 := by
  have hct0 : ∀ (S : Set (Space 0)), correctedTrace B S = 0 := by
    intro S; unfold correctedTrace missingTrace sqNorm; simp
  have hH_nn : 0 ≤ correctedTrace B K :=
    le_trans (mul_nonneg (volFrac_nonneg K) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (hpart1 K hK hsub)
  constructor
  · simp [hct0]; exact mul_nonneg hε.le hH_nn
  · have hq0 : ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)), condMissingProb K 0 t = 0 := by
      filter_upwards [hae 0] with t ht
      have h01 : condMissingProb K 0 t = 0 ∨ condMissingProb K 0 t = 1 := by
        unfold condMissingProb
        rw [show (1 : ℕ) - 1 = 0 by omega, pow_zero, div_one, coordSlice_vol_eq_sliceInCube]
        by_cases hmem : (0 : Space 0) ∈ sliceInCube K 0 t
        · have heq : sliceInCube K 0 t = Set.univ := by
            ext y; simp only [mem_univ, iff_true]; rw [Subsingleton.elim y 0]; exact hmem
          have hcu : cube 0 = Set.univ := by ext y; simp [cube, Subsingleton.elim y 0]
          have hvol1 : volume.real (Set.univ : Set (Space 0)) = 1 := by
            have h := Witnesses.vol_cube 0
            rw [hcu] at h; simpa [vol] using h
          left; rw [heq, hvol1]; norm_num
        · have heq : sliceInCube K 0 t = ∅ := by
            ext y; simp only [mem_empty_iff_false, iff_false]; rw [Subsingleton.elim y 0]; exact hmem
          right; rw [heq]; simp
      rcases h01 with h | h
      · exact h
      · linarith
    obtain ⟨hKcl, hKcv, hKsub, hvol, hmiss, _, _⟩ := closure_invariants hK hsub
    have hq_cl : ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)), condMissingProb (closure K) 0 t = 0 := by
      have hae_sl := ae_restrict_of_ae (s := Icc (-1 : ℝ) 1) (closure_slice_ae hK 0)
      filter_upwards [hq0, hae_sl] with t ht hsl
      have hv := (invariants_of_ae_eq hsl).1
      rw [volFrac_sliceInCube_eq, volFrac_sliceInCube_eq] at hv
      linarith
    have hmf0 : missingFrac K = 0 := by
      rw [hmiss, missingFrac, volFrac_eq_integral_slice hKcl.measurableSet hKsub 0,
        integral_unifInterval_eq]
      have hint1 : (∫ t in Icc (-1 : ℝ) 1, volFrac (sliceInCube (closure K) 0 t)) =
          ∫ _t in Icc (-1 : ℝ) 1, (1 : ℝ) := by
        refine setIntegral_congr_ae measurableSet_Icc ?_
        rw [ae_restrict_iff' measurableSet_Icc] at hq_cl
        filter_upwards [hq_cl] with t ht htI
        rw [volFrac_sliceInCube_eq, ht htI]; norm_num
      rw [hint1, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]
      norm_num
    rw [Fin.sum_univ_one, hmf0]
    have hint0 : (∫ t in Icc (-1 : ℝ) 1, (condMissingProb K 0 t - 0) ^ 2) = 0 := by
      calc (∫ t in Icc (-1 : ℝ) 1, (condMissingProb K 0 t - 0) ^ 2)
          = ∫ _t in Icc (-1 : ℝ) 1, (0 : ℝ) := by
            refine setIntegral_congr_ae measurableSet_Icc ?_
            rw [ae_restrict_iff' measurableSet_Icc] at hq0
            filter_upwards [hq0] with t ht htI
            simp [ht htI]
        _ = 0 := integral_zero _ _
    simpa using hint0

/-! ### Module 3: 1D convex hinge inequality & marginal curvature (`eq:centroidvar`, `eq:centroidH`) -/

lemma convexOn_continuousOn_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ioo a b) f) : ContinuousOn f (Ioo a b) := by
  intro x hx
  have hxint : x ∈ interior (Ioo a b) := by rwa [isOpen_Ioo.interior_eq]
  have h1 : ContinuousWithinAt f (Ioi x) x :=
    (hf.differentiableWithinAt_Ioi_of_mem_interior hxint).continuousWithinAt
  have h2 : ContinuousWithinAt f (Iio x) x :=
    (hf.differentiableWithinAt_Iio_of_mem_interior hxint).continuousWithinAt
  have h1' : ContinuousWithinAt f (Ici x) x := by
    rw [← insert_Ioi]; exact continuousWithinAt_insert_self.mpr h1
  have h2' : ContinuousWithinAt f (Iic x) x := by
    rw [← insert_Iio]; exact continuousWithinAt_insert_self.mpr h2
  have hu : ContinuousWithinAt f (Iic x ∪ Ici x) x := h2'.union h1'
  rw [Iic_union_Ici, continuousWithinAt_univ] at hu
  exact hu.continuousWithinAt

lemma convexOn_sub_ge_rightDeriv_mul {a b : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ioo a b) f) {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    f x + derivWithin f (Ioi x) x * (y - x) ≤ f y := by
  have hxint : x ∈ interior (Ioo a b) := by rwa [isOpen_Ioo.interior_eq]
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hle1 : slope f x y ≤ derivWithin f (Iio x) x := by
      rw [hf.leftDeriv_eq_sSup_slope_of_mem_interior hxint]
      exact le_csSup (bddAbove_slope_gt_of_mem_interior hf hxint) ⟨y, ⟨hy, hlt⟩, rfl⟩
    have hle2 : derivWithin f (Iio x) x ≤ derivWithin f (Ioi x) x :=
      hf.leftDeriv_le_rightDeriv_of_mem_interior hxint
    have hle : slope f x y ≤ derivWithin f (Ioi x) x := hle1.trans hle2
    rw [slope_def_field] at hle
    have hneg : y - x < 0 := by linarith
    have hmul := mul_le_mul_of_nonpos_right hle hneg.le
    rw [div_mul_cancel₀ _ hneg.ne] at hmul
    linarith
  · simp
  · have hle : derivWithin f (Ioi x) x ≤ slope f x y := by
      rw [hf.rightDeriv_eq_sInf_slope_of_mem_interior hxint]
      exact csInf_le (bddBelow_slope_lt_of_mem_interior hf hxint) ⟨y, ⟨hy, hgt⟩, rfl⟩
    rw [slope_def_field] at hle
    have hpos : 0 < y - x := by linarith
    have hmul := mul_le_mul_of_nonneg_right hle hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    linarith

lemma convexOn_sub_eq_integral_rightDeriv {a b : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ioo a b) f) {c d : ℝ} (hac : a < c) (hcd : c ≤ d) (hdb : d < b) :
    f d - f c = ∫ t in c..d, derivWithin f (Ioi t) t := by
  have hsub : Icc c d ⊆ Ioo a b := fun t ht => ⟨hac.trans_le ht.1, ht.2.trans_lt hdb⟩
  have hcont : ContinuousOn f (Icc c d) := (convexOn_continuousOn_Ioo hf).mono hsub
  have hderiv : ∀ x ∈ Ioo c d, HasDerivWithinAt f (derivWithin f (Ioi x) x) (Ioi x) x := by
    intro x hx
    have hxint : x ∈ interior (Ioo a b) := by
      rw [isOpen_Ioo.interior_eq]; exact hsub ⟨hx.1.le, hx.2.le⟩
    exact hf.hasDerivWithinAt_rightDeriv_of_mem_interior hxint
  have hmono : MonotoneOn (fun t => derivWithin f (Ioi t) t) (uIcc c d) := by
    rw [uIcc_of_le hcd]
    have hm := hf.monotoneOn_rightDeriv
    rw [isOpen_Ioo.interior_eq] at hm
    exact hm.mono hsub
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hcd hcont hderiv
    (hmono.intervalIntegrable)).symm

lemma monotoneOn_subgraph_integral_nonneg {w g : ℝ → ℝ}
    (hw : MonotoneOn w (Icc (0 : ℝ) 1)) (hw0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t)
    (hg : IntegrableOn g (Icc (0 : ℝ) 1) volume)
    (hG : ∀ c ∈ Icc (0 : ℝ) 1, 0 ≤ ∫ t in Icc c 1, g t) :
    0 ≤ ∫ t in Icc (0 : ℝ) 1, g t * w t := by
  set M := w 1
  have hM0 : 0 ≤ M := hw0 1 ⟨by norm_num, le_rfl⟩
  let w' : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator w
  have hwm : Measurable w' := by
    let wExt : ℝ → ℝ := fun t => w (max 0 (min t 1))
    have hwExt_mono : Monotone wExt := by
      intro x y hxy
      exact hw ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
        (max_le_max_left 0 (min_le_min_right 1 hxy))
    have hEq : w' = (Icc (0 : ℝ) 1).indicator wExt := by
      ext t; by_cases ht : t ∈ Icc (0 : ℝ) 1
      · simp [w', indicator_of_mem ht, wExt, min_eq_left ht.2, max_eq_right ht.1]
      · simp [w', indicator_of_notMem ht]
    rw [hEq]
    exact hwExt_mono.measurable.indicator measurableSet_Icc
  let F : ℝ × ℝ → ℝ := fun p => if p.2 ≤ w' p.1 then g p.1 else 0
  let μ₁ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let μ₂ : Measure ℝ := volume.restrict (Icc (0 : ℝ) M)
  have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
  have : IsFiniteMeasure μ₂ := ⟨by simp [μ₂]⟩
  have hF_int : Integrable F (μ₁.prod μ₂) := by
    have hg_prod : Integrable (fun p : ℝ × ℝ => |g p.1|) (μ₁.prod μ₂) := by
      have h1 : Integrable (fun t : ℝ => |g t|) μ₁ := hg.abs
      have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) μ₂ := integrable_const 1
      simpa using h1.mul_prod h2
    have hsetm : MeasurableSet {p : ℝ × ℝ | p.2 ≤ w' p.1} :=
      measurableSet_le measurable_snd (hwm.comp measurable_fst)
    have hF_meas : AEStronglyMeasurable F (μ₁.prod μ₂) := by
      have hgm : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1) (μ₁.prod μ₂) :=
        hg.aestronglyMeasurable.comp_fst
      exact hgm.indicator hsetm
    refine hg_prod.mono' hF_meas (Eventually.of_forall fun p => ?_)
    dsimp only [F]
    split_ifs <;> simp
  have h1 : (∫ t in Icc (0 : ℝ) 1, g t * w t) = ∫ p, F p ∂(μ₁.prod μ₂) := by
    rw [integral_prod _ hF_int]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have hwt_eq : w' t = w t := indicator_of_mem ht w
    have hwt0 : 0 ≤ w t := hw0 t ht
    have hwtM : w t ≤ M := hw ht ⟨by norm_num, le_rfl⟩ ht.2
    have hinner : (∫ y in Icc (0 : ℝ) M, F (t, y)) = ∫ y in Icc (0 : ℝ) (w t), g t := by
      have hfun : (fun y : ℝ => F (t, y)) = (Iic (w t)).indicator (fun _ => g t) := by
        ext y; simp [F, hwt_eq, indicator, mem_Iic]
      rw [hfun, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have hinter : Iic (w t) ∩ Icc (0 : ℝ) M = Icc (0 : ℝ) (w t) := by
        ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hwtM⟩
      rw [hinter]
    change g t * w t = ∫ y in Icc (0 : ℝ) M, F (t, y)
    rw [hinner, setIntegral_const, smul_eq_mul, Real.volume_real_Icc, sub_zero, max_eq_left hwt0,
      mul_comm]
  rw [h1, integral_prod_symm _ hF_int]
  refine setIntegral_nonneg measurableSet_Icc fun y hy => ?_
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | y ≤ w t}
  have hfun : (∫ t in Icc (0 : ℝ) 1, F (t, y)) = ∫ t in S, g t := by
    have hSm : MeasurableSet S := by
      have hEq : S = Icc (0 : ℝ) 1 ∩ {t : ℝ | y ≤ w' t} := by
        ext t; simp only [S, mem_ofPred_eq, mem_inter_iff, w']
        constructor
        · rintro ⟨ht, hle⟩; exact ⟨ht, by rwa [indicator_of_mem ht]⟩
        · rintro ⟨ht, hle⟩; exact ⟨ht, by rwa [indicator_of_mem ht] at hle⟩
      rw [hEq]
      exact measurableSet_Icc.inter (measurableSet_le measurable_const hwm)
    have hcongr : ∀ t ∈ Icc (0 : ℝ) 1, F (t, y) = S.indicator g t := by
      intro t ht
      simp only [F, w', indicator_of_mem ht]
      by_cases hle : y ≤ w t
      · have : t ∈ S := ⟨ht, hle⟩; simp [hle, this]
      · have : t ∉ S := fun h => hle h.2; simp [hle, this]
    have hSsub : S ⊆ Icc (0 : ℝ) 1 := fun _ h => h.1
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_indicator hSm,
      Measure.restrict_restrict hSm, inter_eq_left.mpr hSsub]
  change 0 ≤ ∫ t in Icc (0 : ℝ) 1, F (t, y)
  rw [hfun]
  by_cases hSne : S.Nonempty
  · set c := sInf S
    have hS_bb : BddBelow S := ⟨0, fun _ h => h.1.1⟩
    have hc0 : 0 ≤ c := le_csInf hSne fun _ h => h.1.1
    have hc1 : c ≤ 1 := by obtain ⟨t, ht⟩ := hSne; exact (csInf_le hS_bb ht).trans ht.1.2
    have hae : S =ᵐ[volume] Icc c 1 := by
      have hsub1 : Ioc c 1 ⊆ S := by
        intro t ht
        obtain ⟨u, huS, hut⟩ := exists_lt_of_csInf_lt hSne ht.1
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hc0.trans ht.1.le, ht.2⟩
        exact ⟨htI, huS.2.trans (hw huS.1 htI hut.le)⟩
      have hsub2 : S ⊆ Icc c 1 := fun t ht => ⟨csInf_le hS_bb ht, ht.1.2⟩
      rw [ae_eq_set]
      constructor
      · exact measure_mono_null (fun t ht => absurd (hsub2 ht.1) ht.2) measure_empty
      · refine measure_mono_null (fun t ht => ?_) ((Set.finite_singleton c).measure_zero volume)
        by_contra hne
        have hlt : c < t := lt_of_le_of_ne ht.1.1 (Ne.symm hne)
        exact ht.2 (hsub1 ⟨hlt, ht.1.2⟩)
    rw [setIntegral_congr_set hae]
    exact hG c ⟨hc0, hc1⟩
  · rw [not_nonempty_iff_eq_empty.mp hSne, setIntegral_empty]

lemma convexOn_hinge_one_side {W : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hWcv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) W) (hW0 : W 0 = 0)
    (hWbd : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 ≤ W t ∧ W t ≤ M)
    (hWd0 : 0 ≤ derivWithin W (Ioi 0) 0) :
    0 ≤ (∫ x in Icc (0 : ℝ) 1, (3 * x ^ 2 - 1) * W x) ∧
    (∫ x in Icc (0 : ℝ) 1, W x) ≤ 2 * (∫ x in Icc (0 : ℝ) 1, (3 * x ^ 2 - 1) * W x) ∧
    ∀ r ∈ Ioo (0 : ℝ) 1,
      W r ≤ (4 / (1 - r ^ 2)) * (∫ x in Icc (0 : ℝ) 1, (3 * x ^ 2 - 1) * W x) := by
  let w : ℝ → ℝ := fun t => derivWithin W (Ioi t) t
  have hw_mono : MonotoneOn w (Ioo (-1 : ℝ) 1) := by
    have hm := hWcv.monotoneOn_rightDeriv
    rwa [isOpen_Ioo.interior_eq] at hm
  have hW_meas : AEStronglyMeasurable W (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hcont : ContinuousOn W (Ioo (0 : ℝ) 1) :=
      (convexOn_continuousOn_Ioo hWcv).mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  let R : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hR_mem : ∀ k, R k ∈ Ioo (0 : ℝ) 1 := fun k => by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    constructor
    · dsimp only [R]; have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hk
      linarith
    · dsimp only [R]; have : 0 < 1 / ((k : ℝ) + 2) := by positivity
      linarith
  let wk : ℕ → ℝ → ℝ := fun k t => w (min t (R k))
  let Wk : ℕ → ℝ → ℝ := fun k x => ∫ t in Icc (0 : ℝ) x, wk k t
  have hwk_mono : ∀ k, MonotoneOn (wk k) (Icc (0 : ℝ) 1) := by
    intro k x hx y hy hxy
    have hminx : -1 < min x (R k) := lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (le_min hx.1 (hR_mem k).1.le)
    have hminy : -1 < min y (R k) := lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (le_min hy.1 (hR_mem k).1.le)
    refine hw_mono ⟨hminx, lt_of_le_of_lt (min_le_right _ _) (hR_mem k).2⟩
      ⟨hminy, lt_of_le_of_lt (min_le_right _ _) (hR_mem k).2⟩
      (min_le_min_right (R k) hxy)
  have hwk_nn : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ wk k t := by
    intro k t ht
    have h0 : (0 : ℝ) ≤ min t (R k) := le_min ht.1 (hR_mem k).1.le
    exact hWd0.trans (hw_mono ⟨by norm_num, by norm_num⟩
      ⟨by linarith, lt_of_le_of_lt (min_le_right _ _) (hR_mem k).2⟩ h0)
  have hwk_meas : ∀ k, AEStronglyMeasurable (wk k) (volume.restrict (Icc (0 : ℝ) 1)) := by
    intro k
    let wExt : ℝ → ℝ := fun t => wk k (max 0 (min t 1))
    have hwExt : Monotone wExt := fun x y hxy =>
      hwk_mono k ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
        (max_le_max_left 0 (min_le_min_right 1 hxy))
    refine hwExt.measurable.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp [wExt, min_eq_left ht.2, max_eq_right ht.1]
  have hwk_int : ∀ k, IntegrableOn (wk k) (Icc (0 : ℝ) 1) volume := by
    intro k
    have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
    refine Integrable.of_bound (hwk_meas k) (wk k 1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hwk_nn k t ht)]
    exact hwk_mono k ht ⟨by norm_num, le_rfl⟩ ht.2
  have hWk_eq_le : ∀ k, ∀ x ∈ Icc (0 : ℝ) (R k), Wk k x = W x := by
    intro k x hx
    have hcongr : (∫ t in Icc (0 : ℝ) x, wk k t) = ∫ t in Icc (0 : ℝ) x, w t :=
      setIntegral_congr_fun measurableSet_Icc fun t ht => by
        simp [wk, min_eq_left (ht.2.trans hx.2)]
    dsimp only [Wk]
    rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.1,
      ← convexOn_sub_eq_integral_rightDeriv hWcv (by norm_num) hx.1 (hx.2.trans_lt (hR_mem k).2),
      hW0, sub_zero]
  have hWk_bd : ∀ k, ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ Wk k x ∧ Wk k x ≤ M := by
    intro k x hx
    constructor
    · refine setIntegral_nonneg measurableSet_Icc fun t ht =>
        hwk_nn k t ⟨ht.1, ht.2.trans hx.2.le⟩
    · rcases le_total x (R k) with hle | hge
      · rw [hWk_eq_le k x ⟨hx.1.le, hle⟩]
        exact (hWbd x ⟨by linarith [hx.1], hx.2⟩).2
      · have hsplit : Wk k x = W (R k) + w (R k) * (x - R k) := by
          dsimp only [Wk]
          have hi1 : IntervalIntegrable (wk k) volume 0 (R k) :=
            IntegrableOn.intervalIntegrable (by
              rw [uIcc_of_le (hR_mem k).1.le]
              exact (hwk_int k).mono_set (Icc_subset_Icc le_rfl (hR_mem k).2.le))
          have hi2 : IntervalIntegrable (wk k) volume (R k) x :=
            IntegrableOn.intervalIntegrable (by
              rw [uIcc_of_le hge]
              exact (hwk_int k).mono_set (Icc_subset_Icc (hR_mem k).1.le hx.2.le))
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.1.le,
            ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
          have h1 : (∫ t in (0 : ℝ)..(R k), wk k t) = W (R k) := by
            rw [intervalIntegral.integral_of_le (hR_mem k).1.le, ← integral_Icc_eq_integral_Ioc]
            exact hWk_eq_le k (R k) ⟨(hR_mem k).1.le, le_rfl⟩
          have h2 : (∫ t in (R k)..x, wk k t) = w (R k) * (x - R k) := by
            rw [intervalIntegral.integral_of_le hge, ← integral_Icc_eq_integral_Ioc]
            have hc : (∫ t in Icc (R k) x, wk k t) = ∫ _t in Icc (R k) x, w (R k) :=
              setIntegral_congr_fun measurableSet_Icc fun t ht => by simp [wk, min_eq_right ht.1]
            rw [hc, setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (by linarith),
              mul_comm]
          rw [h1, h2]
        rw [hsplit]
        have hsub := convexOn_sub_ge_rightDeriv_mul hWcv
          ⟨by linarith [(hR_mem k).1], (hR_mem k).2⟩ ⟨by linarith [hx.1], hx.2⟩
        exact hsub.trans (hWbd x ⟨by linarith [hx.1], hx.2⟩).2
  have hWk_fubini : ∀ k (φ : ℝ → ℝ), Continuous φ →
      (∫ x in Icc (0 : ℝ) 1, φ x * Wk k x) =
        ∫ t in Icc (0 : ℝ) 1, (∫ x in Icc t 1, φ x) * wk k t := by
    intro k φ hφ
    let μ := volume.restrict (Icc (0 : ℝ) 1)
    have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    let F : ℝ × ℝ → ℝ := fun p => if p.2 ≤ p.1 then φ p.1 * wk k p.2 else 0
    have hF_int : Integrable F (μ.prod μ) := by
      obtain ⟨Cφ, hCφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
      have hdom : Integrable (fun p : ℝ × ℝ => max Cφ 0 * |wk k p.2|) (μ.prod μ) := by
        have h1 : Integrable (fun _ : ℝ => max Cφ 0) μ := integrable_const _
        have h2 : Integrable (fun t : ℝ => |wk k t|) μ := (hwk_int k).abs
        exact h1.mul_prod h2
      have hFm : AEStronglyMeasurable F (μ.prod μ) := by
        have hprod : AEStronglyMeasurable (fun p : ℝ × ℝ => φ p.1 * wk k p.2) (μ.prod μ) :=
          (hφ.aestronglyMeasurable.comp_fst).mul (hwk_meas k |>.comp_snd)
        exact hprod.indicator (measurableSet_le measurable_snd measurable_fst)
      refine hdom.mono' hFm ?_
      have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Icc (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
      filter_upwards [hae] with p hp
      dsimp only [F]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul]
        have h1 : |φ p.1| ≤ max Cφ 0 :=
          (by simpa [Real.norm_eq_abs] using hCφ p.1 hp : |φ p.1| ≤ Cφ).trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      · rw [norm_zero]; exact mul_nonneg (le_max_right _ _) (abs_nonneg _)
    have hlhs : (∫ x in Icc (0 : ℝ) 1, φ x * Wk k x) = ∫ p, F p ∂(μ.prod μ) := by
      rw [integral_prod _ hF_int]
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      change φ x * ∫ t in Icc (0 : ℝ) x, wk k t = ∫ t in Icc (0 : ℝ) 1, F (x, t)
      have hfun : (fun t : ℝ => F (x, t)) = (Iic x).indicator (fun t => φ x * wk k t) := by
        ext t; simp [F, indicator, mem_Iic]
      rw [hfun, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have hinter : Iic x ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) x := by
        ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hx.2⟩
      rw [hinter, integral_const_mul]
    rw [hlhs, integral_prod_symm _ hF_int]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    change (∫ x in Icc (0 : ℝ) 1, F (x, t)) = (∫ x in Icc t 1, φ x) * wk k t
    have hfun : (fun x : ℝ => F (x, t)) = (Ici t).indicator (fun x => φ x * wk k t) := by
      ext x; simp [F, indicator, mem_Ici]
    rw [hfun, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have hinter : Ici t ∩ Icc (0 : ℝ) 1 = Icc t 1 := by
      ext x; simp only [mem_inter_iff, mem_Ici, mem_Icc]; constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, ht.1.trans h1, h2⟩
    rw [hinter, integral_mul_const]
  have hWk_score : ∀ k, (∫ x in Icc (0 : ℝ) 1, (3 * x ^ 2 - 1) * Wk k x) =
      ∫ t in Icc (0 : ℝ) 1, (t - t ^ 3) * wk k t := by
    intro k
    rw [hWk_fubini k (fun x => 3 * x ^ 2 - 1) (by fun_prop)]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ => 3 * x ^ 2).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
    simp only [smul_eq_mul, mul_one]; ring
  have hWk_mean : ∀ k, (∫ x in Icc (0 : ℝ) 1, Wk k x) =
      ∫ t in Icc (0 : ℝ) 1, (1 - t) * wk k t := by
    intro k
    have h := hWk_fubini k (fun _ => (1 : ℝ)) continuous_const
    simp only [one_mul] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc, max_eq_left (by linarith [ht.2])]
  have hstep_nn : ∀ k, 0 ≤ ∫ x in Icc (0 : ℝ) 1, (3 * x ^ 2 - 1) * Wk k x := by
    intro k; rw [hWk_score k]
    refine setIntegral_nonneg measurableSet_Icc fun t ht =>
      mul_nonneg (by nlinarith [ht.1, ht.2, sq_nonneg t]) (hwk_nn k t ht)
  have hstep_mean : ∀ k, (∫ x in Icc (0 : ℝ) 1, Wk k x) ≤
      2 * ∫ x in Icc (0 : ℝ) 1, (3 * x ^ 2 - 1) * Wk k x := by
    intro k; rw [hWk_mean k, hWk_score k]
    have hsub : 0 ≤ ∫ t in Icc (0 : ℝ) 1, (2 * (t - t ^ 3) - (1 - t)) * wk k t := by
      refine monotoneOn_subgraph_integral_nonneg (hwk_mono k) (hwk_nn k)
        ((by fun_prop : Continuous fun t : ℝ => 2 * (t - t ^ 3) - (1 - t)).continuousOn.integrableOn_compact
          isCompact_Icc) fun c hc => ?_
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc.2]
      have hrew : (fun t : ℝ => 2 * (t - t ^ 3) - (1 - t)) = fun t => 3 * t - 2 * t ^ 3 - 1 := by
        ext t; ring
      rw [hrew, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun t : ℝ => 3 * t - 2 * t ^ 3).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun t : ℝ => 3 * t).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun t : ℝ => 2 * t ^ 3).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_id, integral_pow, intervalIntegral.integral_const]
      simp only [smul_eq_mul, mul_one]
      have hfac : (3 * ((1 ^ 2 - c ^ 2) / 2) - 2 * ((1 ^ (3 + 1) - c ^ (3 + 1)) / ((3 : ℕ) + 1)) - (1 - c)) =
          (1 - c) ^ 2 * ((1 + c) ^ 2 - 1) / 2 := by push_cast; ring
      rw [hfac]
      have h1 : 0 ≤ (1 - c) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (1 + c) ^ 2 - 1 := by nlinarith [hc.1]
      positivity
    have hrew : (fun t : ℝ => (2 * (t - t ^ 3) - (1 - t)) * wk k t) =
        fun t => 2 * ((t - t ^ 3) * wk k t) - (1 - t) * wk k t := by ext t; ring
    have hint_mul : ∀ (φ : ℝ → ℝ) (Bφ : ℝ), Continuous φ →
        (∀ t ∈ Icc (0 : ℝ) 1, |φ t| ≤ Bφ) →
        IntegrableOn (fun t : ℝ => φ t * wk k t) (Icc (0 : ℝ) 1) volume := by
      intro φ Bφ hφ hBφ
      refine ((hwk_int k).abs.const_mul (max Bφ 0)).mono'
        (hφ.aestronglyMeasurable.mul (hwk_meas k)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hBφ t ht).trans (le_max_left _ _)) (abs_nonneg _)
    have hint1 := hint_mul (fun t => t - t ^ 3) 2 (by fun_prop) fun t ht => by
      rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2, sq_nonneg t]
    have hint2 := hint_mul (fun t => 1 - t) 2 (by fun_prop) fun t ht => by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [hrew, integral_sub (hint1.const_mul 2) hint2, integral_const_mul] at hsub
    linarith
  have hstep_pt : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ k, r ≤ R k →
      W r ≤ (4 / (1 - r ^ 2)) * ∫ x in Icc (0 : ℝ) 1, (3 * x ^ 2 - 1) * Wk k x := by
    intro r hr k hrR
    have hr2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hWr_eq : W r = ∫ t in Icc (0 : ℝ) 1, (Icc (0 : ℝ) r).indicator (fun _ => (1 : ℝ)) t * wk k t := by
      rw [← hWk_eq_le k r ⟨hr.1.le, hrR⟩]
      dsimp only [Wk]
      have hfun : (fun t : ℝ => (Icc (0 : ℝ) r).indicator (fun _ => (1 : ℝ)) t * wk k t) =
          (Icc (0 : ℝ) r).indicator (wk k) := by
        ext t; by_cases ht : t ∈ Icc (0 : ℝ) r <;> simp [ht]
      rw [hfun, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc le_rfl hr.2.le)]
    rw [hWr_eq, hWk_score k]
    let g3 : ℝ → ℝ := fun t => (4 / (1 - r ^ 2)) * (t - t ^ 3) -
      (Icc (0 : ℝ) r).indicator (fun _ => (1 : ℝ)) t
    have hg3_int : IntegrableOn g3 (Icc (0 : ℝ) 1) volume :=
      ((by fun_prop : Continuous fun t : ℝ => (4 / (1 - r ^ 2)) * (t - t ^ 3)).continuousOn.integrableOn_compact
        isCompact_Icc).sub ((integrableOn_const (hs := by simp)).indicator measurableSet_Icc)
    have hsub : 0 ≤ ∫ t in Icc (0 : ℝ) 1, g3 t * wk k t := by
      refine monotoneOn_subgraph_integral_nonneg (hwk_mono k) (hwk_nn k) hg3_int fun c hc => ?_
      have h1 : (∫ t in Icc c 1, (4 / (1 - r ^ 2)) * (t - t ^ 3)) =
          (1 - c ^ 2) ^ 2 / (1 - r ^ 2) := by
        rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc.2,
          intervalIntegral.integral_sub
            ((by fun_prop : Continuous fun t : ℝ => t).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun t : ℝ => t ^ 3).intervalIntegrable _ _),
          integral_id, integral_pow]
        field_simp [hr2_pos.ne']; ring
      have h2 : (∫ t in Icc c 1, (Icc (0 : ℝ) r).indicator (fun _ => (1 : ℝ)) t) = max (r - c) 0 := by
        rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
          setIntegral_const, smul_eq_mul, mul_one]
        have hinter : Icc (0 : ℝ) r ∩ Icc c 1 = Icc c r := by
          ext t; simp only [mem_inter_iff, mem_Icc]; constructor
          · rintro ⟨⟨_, h2⟩, ⟨h3, _⟩⟩; exact ⟨h3, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨hc.1.trans h1, h2⟩, ⟨h1, h2.trans hr.2.le⟩⟩
        rw [hinter, Real.volume_real_Icc]
      have hi1 : IntegrableOn (fun t : ℝ => (4 / (1 - r ^ 2)) * (t - t ^ 3)) (Icc c 1) volume :=
        (by fun_prop : Continuous fun t : ℝ => (4 / (1 - r ^ 2)) * (t - t ^ 3)).continuousOn.integrableOn_compact
          isCompact_Icc
      have hi2 : IntegrableOn ((Icc (0 : ℝ) r).indicator (fun _ => (1 : ℝ))) (Icc c 1) volume :=
        (integrableOn_const (hs := by simp)).indicator measurableSet_Icc
      rw [show g3 = fun t => (4 / (1 - r ^ 2)) * (t - t ^ 3) -
          (Icc (0 : ℝ) r).indicator (fun _ => (1 : ℝ)) t from rfl,
        integral_sub hi1 hi2, h1, h2]
      rcases le_total r c with hrc | hcr
      · rw [max_eq_right (by linarith), sub_zero]
        exact div_nonneg (sq_nonneg _) hr2_pos.le
      · rw [max_eq_left (by linarith)]
        have hcmp : (r - c) * (1 - r ^ 2) ≤ (1 - c ^ 2) ^ 2 := by
          have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
          have hrc1 : r - c ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2, hr.2]
          have hcr2 : 1 - r ^ 2 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hcr]
          nlinarith
        have := (le_div_iff₀ hr2_pos).mpr hcmp
        linarith
    have hrew : (fun t : ℝ => g3 t * wk k t) =
        fun t => (4 / (1 - r ^ 2)) * ((t - t ^ 3) * wk k t) -
          (Icc (0 : ℝ) r).indicator (fun _ => (1 : ℝ)) t * wk k t := by ext t; dsimp only [g3]; ring
    have hint1 : IntegrableOn (fun t : ℝ => (t - t ^ 3) * wk k t) (Icc (0 : ℝ) 1) volume := by
      refine ((hwk_int k).abs.const_mul 2).mono'
        ((by fun_prop : Continuous fun t : ℝ => t - t ^ 3).aestronglyMeasurable.mul (hwk_meas k)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      have hle : |t - t ^ 3| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2, sq_nonneg t]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    have hint2 : IntegrableOn (fun t : ℝ => (Icc (0 : ℝ) r).indicator (fun _ => (1 : ℝ)) t * wk k t)
        (Icc (0 : ℝ) 1) volume := by
      have hfun : (fun t : ℝ => (Icc (0 : ℝ) r).indicator (fun _ => (1 : ℝ)) t * wk k t) =
          (Icc (0 : ℝ) r).indicator (wk k) := by
        ext t; by_cases ht : t ∈ Icc (0 : ℝ) r <;> simp [ht]
      rw [hfun]; exact (hwk_int k).indicator measurableSet_Icc
    rw [hrew, integral_sub (hint1.const_mul _) hint2, integral_const_mul] at hsub
    linarith
  -- Pass to the limit k → ∞ via dominated convergence!
  have hR_tend : Tendsto R atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [R] using tendsto_const_nhds.sub hinv
  have hWk_ae_tend : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
      Tendsto (fun k => Wk k x) atTop (𝓝 (W x)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hR_tend.eventually (lt_mem_nhds hx.2)] with k hk
    exact (hWk_eq_le k x ⟨hx.1.le, hk.le⟩).symm
  have hWk_meas : ∀ k, AEStronglyMeasurable (Wk k) (volume.restrict (Icc (0 : ℝ) 1)) := by
    intro k
    have hcont : ContinuousOn (Wk k) (Icc (0 : ℝ) 1) := by
      have h1 : ∀ x ∈ Icc (0 : ℝ) 1, Wk k x = ∫ t in (0 : ℝ)..x, wk k t := fun x hx => by
        dsimp only [Wk]; rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hx.1]
      have hprim : ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, wk k t) (Icc (0 : ℝ) 1) := by
        have h := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1)
          (by rw [uIcc_of_le (by norm_num)]; exact hwk_int k)
        rwa [uIcc_of_le (by norm_num)] at h
      exact hprim.congr h1
    exact hcont.aestronglyMeasurable measurableSet_Icc
  have htend_mean : Tendsto (fun k => ∫ x in Icc (0 : ℝ) 1, Wk k x) atTop
      (𝓝 (∫ x in Icc (0 : ℝ) 1, W x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M) hWk_meas
      (integrableOn_const (hs := by simp)) (fun k => ?_) hWk_ae_tend
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hWk_bd k x hx).1]
    exact (hWk_bd k x hx).2
  have htend_score : Tendsto (fun k => ∫ x in Icc (0 : ℝ) 1, (3 * x ^ 2 - 1) * Wk k x) atTop
      (𝓝 (∫ x in Icc (0 : ℝ) 1, (3 * x ^ 2 - 1) * W x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * M)
      (fun k => (by fun_prop : Continuous fun x : ℝ => 3 * x ^ 2 - 1).aestronglyMeasurable.mul (hWk_meas k))
      (integrableOn_const (hs := by simp)) (fun k => ?_) ?_
    · rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hWk_bd k x hx).1]
      have hsc : |3 * x ^ 2 - 1| ≤ 2 := by
        rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2, sq_nonneg x]
      nlinarith [(hWk_bd k x hx).1, (hWk_bd k x hx).2, abs_nonneg (3 * x ^ 2 - 1)]
    · filter_upwards [hWk_ae_tend] with x hx
      exact tendsto_const_nhds.mul hx
  refine ⟨ge_of_tendsto htend_score (Eventually.of_forall hstep_nn),
    le_of_tendsto_of_tendsto htend_mean (htend_score.const_mul 2) (Eventually.of_forall hstep_mean),
    fun r hr => ?_⟩
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (htend_score.const_mul (4 / (1 - r ^ 2))) ?_
  filter_upwards [hR_tend.eventually (lt_mem_nhds hr.2)] with k hk
  exact hstep_pt r hr k hk.le

lemma convexOn_hinge_bounds {V : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hVcv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) V)
    (hVbd : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 ≤ V t ∧ V t ≤ M) :
    let s : ℝ := derivWithin V (Ioi 0) 0
    let W : ℝ → ℝ := fun t => V t - V 0 - s * t
    let Δ : ℝ := ∫ x, (3 * x ^ 2 - 1) * V x ∂Inputs.unifInterval
    |s| ≤ 2 * M ∧
    (∀ t ∈ Ioo (-1 : ℝ) 1, 0 ≤ W t ∧ W t ≤ 3 * M) ∧
    0 ≤ Δ ∧ Δ ≤ 2 * M ∧
    (∫ x, W x ∂Inputs.unifInterval) ≤ 2 * Δ ∧
    ∀ r ∈ Ioo (-1 : ℝ) 1, W r ≤ (8 / (1 - r ^ 2)) * Δ := by
  intro s W Δ
  have h0mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hW_nn : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 ≤ W t := fun t ht => by
    have hsub := convexOn_sub_ge_rightDeriv_mul hVcv h0mem ht
    dsimp only [W, s]; linarith
  have hs_abs : |s| ≤ 2 * M := by
    rw [abs_le]
    have hpos := hW_nn (1 / 2) ⟨by norm_num, by norm_num⟩
    have hneg := hW_nn (-(1 / 2)) ⟨by norm_num, by norm_num⟩
    have hb0 := hVbd 0 h0mem
    have hb1 := hVbd (1 / 2) ⟨by norm_num, by norm_num⟩
    have hb2 := hVbd (-(1 / 2)) ⟨by norm_num, by norm_num⟩
    dsimp only [W] at hpos hneg
    constructor <;> linarith
  have hW_bd : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 ≤ W t ∧ W t ≤ 3 * M := fun t ht => by
    refine ⟨hW_nn t ht, ?_⟩
    have hst : -s * t ≤ 2 * M := by
      have h1 : |-s * t| ≤ 2 * M := by
        rw [abs_mul, abs_neg]
        have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
        nlinarith [abs_nonneg s, abs_nonneg t]
      exact (le_abs_self _).trans h1
    dsimp only [W]; linarith [(hVbd t ht).2, (hVbd 0 h0mem).1]
  have hWcv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) W := by
    have haff : ConvexOn ℝ (Ioo (-1 : ℝ) 1) (fun t : ℝ => -V 0 - s * t) := by
      refine ⟨convex_Ioo (-1) 1, fun x _ y _ a b _ _ hab => ?_⟩
      simp only [smul_eq_mul]
      have : -V 0 - s * (a * x + b * y) = a * (-V 0 - s * x) + b * (-V 0 - s * y) := by
        calc -V 0 - s * (a * x + b * y) = (a + b) * (-V 0) - s * (a * x + b * y) := by rw [hab, one_mul]
          _ = a * (-V 0 - s * x) + b * (-V 0 - s * y) := by ring
      linarith
    have hadd := hVcv.add haff
    convert hadd using 1; ext t; simp only [W, Pi.add_apply]; ring
  have hW0 : W 0 = 0 := by simp [W]
  have hWd0 : derivWithin W (Ioi 0) 0 = 0 := by
    have h0int : (0 : ℝ) ∈ interior (Ioo (-1 : ℝ) 1) := by rw [isOpen_Ioo.interior_eq]; exact h0mem
    have h1 := hVcv.hasDerivWithinAt_rightDeriv_of_mem_interior h0int
    have h2 : HasDerivWithinAt (fun t : ℝ => V 0 + s * t) s (Ioi 0) 0 := by
      have hc := hasDerivWithinAt_const (0 : ℝ) (Ioi (0 : ℝ)) (V 0)
      have hl : HasDerivWithinAt (fun t : ℝ => s * t) s (Ioi 0) 0 := by
        simpa using (hasDerivWithinAt_id (0 : ℝ) (Ioi (0 : ℝ))).const_mul s
      convert hc.add hl using 1; ring
    have h3 : HasDerivWithinAt W (s - s) (Ioi 0) 0 := by
      convert h1.sub h2 using 1; ext t; simp only [W, Pi.sub_apply]; ring
    rw [sub_self] at h3
    exact h3.derivWithin (uniqueDiffWithinAt_Ioi 0)
  have hright := convexOn_hinge_one_side (M := 3 * M) (by linarith) hWcv hW0 hW_bd hWd0.ge
  -- Left side via Wneg t = W (-t)
  let Wneg : ℝ → ℝ := fun t => W (-t)
  have hWneg_cv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) Wneg := by
    refine ⟨convex_Ioo (-1) 1, fun x hx y hy a b ha hb hab => ?_⟩
    have hx' : -x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy' : -y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h := hWcv.2 hx' hy' ha hb hab
    simp only [smul_eq_mul, Wneg] at h ⊢
    convert h using 2; ring
  have hWneg_bd : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 ≤ Wneg t ∧ Wneg t ≤ 3 * M := fun t ht =>
    hW_bd (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hWneg_d0 : 0 ≤ derivWithin Wneg (Ioi 0) 0 := by
    have h0int : (0 : ℝ) ∈ interior (Ioo (-1 : ℝ) 1) := by rw [isOpen_Ioo.interior_eq]; exact h0mem
    have hleft_le : derivWithin W (Iio 0) 0 ≤ 0 := by
      have h := hWcv.leftDeriv_le_rightDeriv_of_mem_interior h0int
      linarith [hWd0]
    have hhd : HasDerivWithinAt Wneg (-derivWithin W (Iio 0) 0) (Ioi 0) 0 := by
      have h1 : HasDerivWithinAt W (derivWithin W (Iio 0) 0) (Iio 0) (-0) := by
        simpa using hWcv.hasDerivWithinAt_leftDeriv_of_mem_interior h0int
      have h2 : HasDerivWithinAt (fun t : ℝ => -t) (-1) (Ioi 0) 0 := (hasDerivWithinAt_id 0 (Ioi 0)).neg
      have hmaps : MapsTo (fun t : ℝ => -t) (Ioi (0 : ℝ)) (Iio 0) := fun t ht => neg_lt_zero.mpr ht
      have hcomp := h1.comp (0 : ℝ) h2 hmaps
      have hmul : derivWithin W (Iio 0) 0 * (-1) = -derivWithin W (Iio 0) 0 := by ring
      rw [hmul] at hcomp
      exact hcomp
    rw [hhd.derivWithin (uniqueDiffWithinAt_Ioi 0)]
    linarith
  have hleft := convexOn_hinge_one_side (M := 3 * M) (by linarith) hWneg_cv (by simp [Wneg, hW0])
    hWneg_bd hWneg_d0
  -- Relate integrals on [-1, 1] to sum of [0, 1] for W and Wneg!
  have hV_int : Integrable V Inputs.unifInterval := by
    have hcont : ContinuousOn V (Ioo (-1 : ℝ) 1) := convexOn_continuousOn_Ioo hVcv
    have := unifInterval_isProbabilityMeasure
    refine Integrable.of_bound ?_ M ?_
    · rw [Inputs.unifInterval]
      exact (hcont.aestronglyMeasurable measurableSet_Ioo).smul_measure _
    · filter_upwards [ae_unifInterval_mem] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hVbd x hx).1]; exact (hVbd x hx).2
  have hW_int : Integrable W Inputs.unifInterval := by
    have := unifInterval_isProbabilityMeasure
    have hid : Integrable (fun x : ℝ => x) Inputs.unifInterval :=
      (integrable_unifInterval_iff _).mpr (continuous_id.continuousOn.integrableOn_compact isCompact_Icc)
    exact (hV_int.sub (integrable_const (V 0))).sub (hid.const_mul s)
  have hΔ_eq_W : Δ = ∫ x, (3 * x ^ 2 - 1) * W x ∂Inputs.unifInterval := by
    have := unifInterval_isProbabilityMeasure
    have hsc_int : Integrable (fun x : ℝ => (3 * x ^ 2 - 1) * V x) Inputs.unifInterval := by
      refine (hV_int.abs.const_mul 2).mono'
        ((by fun_prop : Continuous fun x : ℝ => 3 * x ^ 2 - 1).aestronglyMeasurable.mul
          hV_int.aestronglyMeasurable) ?_
      filter_upwards [ae_unifInterval_mem] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      have hsc : |3 * x ^ 2 - 1| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2, sq_nonneg x]
      exact mul_le_mul_of_nonneg_right hsc (abs_nonneg _)
    have h1 : Integrable (fun x : ℝ => (3 * x ^ 2 - 1) * V 0) Inputs.unifInterval :=
      ((integrable_unifInterval_iff _).mpr
        ((by fun_prop : Continuous fun x : ℝ => 3 * x ^ 2 - 1).continuousOn.integrableOn_compact
          isCompact_Icc)).mul_const (V 0)
    have h2 : Integrable (fun x : ℝ => (3 * x ^ 2 - 1) * (s * x)) Inputs.unifInterval :=
      (integrable_unifInterval_iff _).mpr
        ((by fun_prop : Continuous fun x : ℝ => (3 * x ^ 2 - 1) * (s * x)).continuousOn.integrableOn_compact
          isCompact_Icc)
    have h12 : Integrable (fun x : ℝ => (3 * x ^ 2 - 1) * V x - (3 * x ^ 2 - 1) * V 0) Inputs.unifInterval :=
      hsc_int.sub h1
    have hrew : (fun x : ℝ => (3 * x ^ 2 - 1) * W x) =
        fun x => ((3 * x ^ 2 - 1) * V x - (3 * x ^ 2 - 1) * V 0) - (3 * x ^ 2 - 1) * (s * x) := by
      ext x; dsimp only [W]; ring
    rw [hrew, integral_sub h12 h2, integral_sub hsc_int h1, integral_mul_const,
      integral_unifInterval_score, zero_mul, sub_zero]
    have h3 : (∫ x, (3 * x ^ 2 - 1) * (s * x) ∂Inputs.unifInterval) = 0 := by
      have hr : (fun x : ℝ => (3 * x ^ 2 - 1) * (s * x)) = fun x => s * ((3 * x ^ 2 - 1) * x) := by
        ext x; ring
      rw [hr, integral_const_mul, integral_unifInterval_score_mul_id, mul_zero]
    rw [h3, sub_zero]
  have hsplit_int : ∀ (f : ℝ → ℝ), IntegrableOn f (Icc (-1 : ℝ) 1) volume →
      (∫ x in Icc (-1 : ℝ) 1, f x) =
        (∫ x in Icc (0 : ℝ) 1, f (-x)) + (∫ x in Icc (0 : ℝ) 1, f x) := by
    intro f hf
    have hi1 : IntervalIntegrable f volume (-1) 0 :=
      IntegrableOn.intervalIntegrable (by
        rw [uIcc_of_le (by norm_num)]
        exact hf.mono_set (Icc_subset_Icc le_rfl (by norm_num)))
    have hi2 : IntervalIntegrable f volume 0 1 :=
      IntegrableOn.intervalIntegrable (by
        rw [uIcc_of_le (by norm_num)]
        exact hf.mono_set (Icc_subset_Icc (by norm_num) le_rfl))
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    congr 1
    · have hcomp := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := 1)
      simp only [neg_zero] at hcomp
      rw [← hcomp, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        ← integral_Icc_eq_integral_Ioc]
    · rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
  have hW_on : IntegrableOn W (Icc (-1 : ℝ) 1) volume := (integrable_unifInterval_iff W).mp hW_int
  have hscW_on : IntegrableOn (fun x => (3 * x ^ 2 - 1) * W x) (Icc (-1 : ℝ) 1) volume := by
    refine (hW_on.abs.const_mul 2).mono'
      ((by fun_prop : Continuous fun x : ℝ => 3 * x ^ 2 - 1).aestronglyMeasurable.mul hW_on.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hsc : |3 * x ^ 2 - 1| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2, sq_nonneg x]
    exact mul_le_mul_of_nonneg_right hsc (abs_nonneg _)
  have hΔ_split : 2 * Δ = (∫ x in Icc (0 : ℝ) 1, (3 * x ^ 2 - 1) * Wneg x) +
      (∫ x in Icc (0 : ℝ) 1, (3 * x ^ 2 - 1) * W x) := by
    rw [hΔ_eq_W, integral_unifInterval_eq]
    have h := hsplit_int (fun x => (3 * x ^ 2 - 1) * W x) hscW_on
    have hneg_eq : (fun x : ℝ => (3 * (-x) ^ 2 - 1) * W (-x)) = fun x => (3 * x ^ 2 - 1) * Wneg x := by
      ext x; dsimp only [Wneg]; ring
    rw [hneg_eq] at h
    linarith
  have hW_split : 2 * (∫ x, W x ∂Inputs.unifInterval) =
      (∫ x in Icc (0 : ℝ) 1, Wneg x) + (∫ x in Icc (0 : ℝ) 1, W x) := by
    rw [integral_unifInterval_eq]
    have h := hsplit_int W hW_on
    linarith
  have hΔ_le : Δ ≤ 2 * M := by
    have := unifInterval_isProbabilityMeasure
    have hscV : Integrable (fun x : ℝ => (3 * x ^ 2 - 1) * V x) Inputs.unifInterval := by
      refine (hV_int.abs.const_mul 2).mono'
        ((by fun_prop : Continuous fun x : ℝ => 3 * x ^ 2 - 1).aestronglyMeasurable.mul
          hV_int.aestronglyMeasurable) ?_
      filter_upwards [ae_unifInterval_mem] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      have hsc : |3 * x ^ 2 - 1| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2, sq_nonneg x]
      exact mul_le_mul_of_nonneg_right hsc (abs_nonneg _)
    calc Δ = ∫ x, (3 * x ^ 2 - 1) * V x ∂Inputs.unifInterval := rfl
      _ ≤ ∫ _x, 2 * M ∂Inputs.unifInterval := by
          refine integral_mono_ae hscV (integrable_const _) ?_
          filter_upwards [ae_unifInterval_mem] with x hx
          have hsc : 3 * x ^ 2 - 1 ≤ 2 := by nlinarith [hx.1, hx.2, sq_nonneg x]
          nlinarith [(hVbd x hx).1, (hVbd x hx).2]
      _ = 2 * M := by simp
  refine ⟨hs_abs, hW_bd, by linarith [hleft.1, hright.1], hΔ_le,
    by linarith [hleft.2.1, hright.2.1], fun r hr => ?_⟩
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · have h1 := hleft.2.2 (-r) ⟨by linarith, by linarith [hr.1]⟩
    have hr2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have heq : 1 - (-r) ^ 2 = 1 - r ^ 2 := by ring
    rw [heq] at h1
    have : Wneg (-r) = W r := by simp [Wneg]
    rw [this] at h1
    have h2 : 4 / (1 - r ^ 2) * (∫ x in Icc (0 : ℝ) 1, (3 * x ^ 2 - 1) * Wneg x) ≤
        4 / (1 - r ^ 2) * (2 * Δ) :=
      mul_le_mul_of_nonneg_left (by linarith [hright.1, hΔ_split]) (by positivity)
    have h3 : 4 / (1 - r ^ 2) * (2 * Δ) = 8 / (1 - r ^ 2) * Δ := by ring
    linarith
  · rw [hW0]; exact mul_nonneg (by norm_num) (by linarith [hleft.1, hright.1])
  · have h1 := hright.2.2 r ⟨hgt, hr.2⟩
    have hr2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h2 : 4 / (1 - r ^ 2) * (∫ x in Icc (0 : ℝ) 1, (3 * x ^ 2 - 1) * W x) ≤
        4 / (1 - r ^ 2) * (2 * Δ) :=
      mul_le_mul_of_nonneg_left (by linarith [hleft.1, hΔ_split]) (by positivity)
    have h3 : 4 / (1 - r ^ 2) * (2 * Δ) = 8 / (1 - r ^ 2) * Δ := by ring
    linarith

lemma neg_log_one_sub_le {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2) :
    -Real.log (1 - τ) ≤ 2 * τ := by
  have h1 : 0 < 1 - τ := by linarith
  rw [← Real.log_inv]
  calc Real.log (1 - τ)⁻¹ ≤ (1 - τ)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
    _ = τ / (1 - τ) := by field_simp [h1.ne']; ring
    _ ≤ 2 * τ := by rw [div_le_iff₀ h1]; nlinarith

lemma exp_neg_sub_one_sub_le_sq {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.exp (-u) - (1 - u)| ≤ u ^ 2 := by
  have hlo : 0 ≤ Real.exp (-u) - (1 - u) := by linarith [Real.add_one_le_exp (-u)]
  rw [abs_of_nonneg hlo]
  rcases le_total 0 u with hu0 | hu0
  · have hmono : MonotoneOn (fun t : ℝ => 1 - t + t ^ 2 - Real.exp (-t)) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop : Continuous fun t : ℝ => 1 - t + t ^ 2 - Real.exp (-t)).continuousOn
        (by fun_prop : Differentiable ℝ fun t : ℝ => 1 - t + t ^ 2 - Real.exp (-t)).differentiableOn fun t ht => ?_
      rw [interior_Ici] at ht
      have hd : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 - Real.exp (-s)) (-1 + 2 * t + Real.exp (-t)) t := by
        have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add (hasDerivAt_pow 2 t)
        have h2 := (hasDerivAt_id t).neg.exp
        convert h1.sub h2 using 1
        · ext s; simp
        · simp
      rw [hd.deriv]
      have ht0 : 0 < t := ht
      linarith [Real.add_one_le_exp (-t)]
    have := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hu0 hu0
    simp only [sub_zero, zero_pow (by omega : 2 ≠ 0), add_zero, neg_zero, Real.exp_zero, sub_self] at this
    linarith
  · have hu_lb : -(1 / 2 : ℝ) ≤ u := (abs_le.mp hu).1
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
      linarith
    have hprime_le : ∀ t ∈ Icc (-(1 / 2 : ℝ)) 0, -1 + 2 * t + Real.exp (-t) ≤ 0 := by
      intro t ht
      have hmono : MonotoneOn (fun s : ℝ => -1 + 2 * s + Real.exp (-s)) (Icc (-(1 / 2 : ℝ)) 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (by fun_prop : Continuous fun s : ℝ => -1 + 2 * s + Real.exp (-s)).continuousOn
          (by fun_prop : Differentiable ℝ fun s : ℝ => -1 + 2 * s + Real.exp (-s)).differentiableOn fun s hs => ?_
        rw [interior_Icc] at hs
        have hd : HasDerivAt (fun r : ℝ => -1 + 2 * r + Real.exp (-r)) (2 - Real.exp (-s)) s := by
          have h1 := (hasDerivAt_const s (-1 : ℝ)).add ((hasDerivAt_id s).const_mul 2)
          have h2 := (hasDerivAt_id s).neg.exp
          convert h1.add h2 using 1
          · ext r; simp
          · simp; ring
        rw [hd.deriv]
        have : Real.exp (-s) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by linarith [hs.1])
        linarith
      have := hmono ht ⟨by norm_num, le_rfl⟩ ht.2
      simp only [mul_zero, add_zero, neg_zero, Real.exp_zero] at this
      linarith
    have hanti : AntitoneOn (fun t : ℝ => 1 - t + t ^ 2 - Real.exp (-t)) (Icc (-(1 / 2 : ℝ)) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (by fun_prop : Continuous fun t : ℝ => 1 - t + t ^ 2 - Real.exp (-t)).continuousOn
        (by fun_prop : Differentiable ℝ fun t : ℝ => 1 - t + t ^ 2 - Real.exp (-t)).differentiableOn fun t ht => ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 - Real.exp (-s)) (-1 + 2 * t + Real.exp (-t)) t := by
        have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add (hasDerivAt_pow 2 t)
        have h2 := (hasDerivAt_id t).neg.exp
        convert h1.sub h2 using 1
        · ext s; simp
        · simp
      rw [hd.deriv]
      exact hprime_le t ⟨ht.1.le, ht.2.le⟩
    have := hanti ⟨hu_lb, hu0⟩ ⟨by norm_num, le_rfl⟩ hu0
    simp only [sub_zero, zero_pow (by omega : 2 ≠ 0), add_zero, neg_zero, Real.exp_zero, sub_self] at this
    linarith

lemma exp_neg_lipschitz {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (sub_nonpos.mpr hab)]
  have h2 : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  rw [h2]
  have h3 : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith [Real.add_one_le_exp (-(b - a))]
  have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h5 : 0 ≤ 1 - Real.exp (-(b - a)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  nlinarith [Real.exp_pos (-a)]

lemma slice_coord_moment_eq {m : ℕ} {K : Set (Space (m + 1))}
    (hKm : MeasurableSet K) (hsub : K ⊆ cube (m + 1)) (i : Fin (m + 1)) (φ : ℝ → ℝ)
    (hφ : Continuous φ) :
    (∫ x, K.indicator (fun z => φ (z i)) x ∂(cubeProb (m + 1))) =
      ∫ t, φ t * volFrac (sliceInCube K i t) ∂Inputs.unifInterval := by
  have hi : Integrable (K.indicator (fun z : Space (m + 1) => φ (z i))) (cubeProb (m + 1)) :=
    (((hφ.comp (continuous_apply i)).continuousOn.integrableOn_compact
      (Witnesses.cube_symmBody (m + 1)).compact).smul_measure (by simp)).indicator hKm
  rw [cubeProb_fubini_slice i _ hi]
  congr 1; ext t
  have hSm : MeasurableSet (sliceInCube K i t) := by
    rw [sliceInCube_eq_piFinSuccAbove]
    exact ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurable.comp
      (measurable_const.prodMk measurable_id)) hKm
  have hfun : (fun y : Space m => K.indicator (fun z => φ (z i)) (i.insertNth t y)) =
      (sliceInCube K i t).indicator (fun _ => φ t) := by
    ext y; by_cases hy : i.insertNth t y ∈ K
    · have hmem : y ∈ sliceInCube K i t := hy
      rw [indicator_of_mem hy, indicator_of_mem hmem]; simp
    · have hmem : y ∉ sliceInCube K i t := hy
      rw [indicator_of_notMem hy, indicator_of_notMem hmem]
  rw [hfun, integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_comm]
  congr 1
  unfold Measure.real cubeProb volFrac vol
  rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody m).compact.isClosed.measurableSet,
    inter_eq_left.mpr (sliceInCube_subset_cube hsub i t), smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]; rfl

lemma missingTraceCoord_eq_neg_integral_slice {m : ℕ} {K : Set (Space (m + 1))}
    (hKm : MeasurableSet K) (hsub : K ⊆ cube (m + 1)) (i : Fin (m + 1)) :
    missingTraceCoord K i = -(∫ t, (3 * t ^ 2 - 1) * volFrac (sliceInCube K i t) ∂Inputs.unifInterval) := by
  have hc : Continuous (coordScore i) := by unfold coordScore; fun_prop
  have hi : Integrable (coordScore i) (cubeProb (m + 1)) :=
    (hc.continuousOn.integrableOn_compact
      (Witnesses.cube_symmBody (m + 1)).compact).smul_measure (by simp)
  have hadd : (∫ x, K.indicator (coordScore i) x ∂(cubeProb (m + 1))) +
      (∫ x, Kᶜ.indicator (coordScore i) x ∂(cubeProb (m + 1))) =
      ∫ x, coordScore i x ∂(cubeProb (m + 1)) := by
    rw [← integral_add (hi.indicator hKm) (hi.indicator hKm.compl)]
    congr 1; ext x; by_cases hx : x ∈ K <;> simp [hx]
  have hKeq := slice_coord_moment_eq hKm hsub i (fun t => 3 * t ^ 2 - 1) (by fun_prop)
  unfold missingTraceCoord
  have h0 := integral_coordScore_cubeProb (m + 1) i
  change (∫ x, K.indicator (fun z => 3 * (z i) ^ 2 - 1) x ∂cubeProb (m + 1)) = _ at hKeq
  change (∫ x, K.indicator (fun z => 3 * (z i) ^ 2 - 1) x ∂cubeProb (m + 1)) + _ = _ at hadd
  linarith

set_option maxHeartbeats 600000 in
lemma marginal_coord_estimates {m : ℕ} {K : Set (Space (m + 1))}
    (hKcl : IsClosed K) (hKcv : Convex ℝ K) (hsub : K ⊆ cube (m + 1))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ_small : τ ≤ 1 / 10000)
    (hp_ge : 1 - τ ≤ volFrac K) (i : Fin (m + 1))
    (hge : ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - τ ≤ volFrac (sliceInCube K i t)) :
    let q : ℝ → ℝ := fun t => volFrac (sliceInCube K i t)
    let V : ℝ → ℝ := fun t => -Real.log (q t)
    let Δ : ℝ := ∫ t, (3 * t ^ 2 - 1) * V t ∂Inputs.unifInterval
    0 ≤ Δ ∧ Δ ≤ 4 * τ ∧
    |retainedCentroid K i| ≤ 2 * τ ∧
    (∫ t, (condMissingProb K i t - missingFrac K) ^ 2 ∂Inputs.unifInterval) ≤
      32 * (retainedCentroid K i) ^ 2 + 1300 * τ * Δ ∧
    (1 / 2 : ℝ) * Δ - 64 * (retainedCentroid K i) ^ 2 ≤ missingTraceCoord K i := by
  intro q V Δ
  have := unifInterval_isProbabilityMeasure
  have hKm : MeasurableSet K := hKcl.measurableSet
  have hp_le1 : volFrac K ≤ 1 := volFrac_le_one hsub
  have hp_pos : 0 < volFrac K := by linarith
  have hVcv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) V :=
    negLogSlice_convexOn hKm hKcv hsub i (by linarith) hge
  have hVbd : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 ≤ V t ∧ V t ≤ 2 * τ := by
    intro t ht
    have hq1 : q t ≤ 1 := volFrac_le_one (sliceInCube_subset_cube hsub i t)
    have hq0 : 0 < q t := lt_of_lt_of_le (by linarith) (hge t ht)
    refine ⟨neg_nonneg.mpr (Real.log_nonpos hq0.le hq1), ?_⟩
    calc -Real.log (q t) ≤ -Real.log (1 - τ) := neg_le_neg (Real.log_le_log (by linarith) (hge t ht))
      _ ≤ 2 * τ := neg_log_one_sub_le hτ0.le (by linarith)
  have hhinge := convexOn_hinge_bounds (M := 2 * τ) (by linarith) hVcv hVbd
  set s := derivWithin V (Ioi 0) 0
  let W : ℝ → ℝ := fun t => V t - V 0 - s * t
  obtain ⟨hs_abs, hW_bd, hΔ_nn, hΔ_le, hW_int_le, _⟩ := hhinge
  have hV_int : Integrable V Inputs.unifInterval := by
    refine Integrable.of_bound ?_ (2 * τ) (ae_unifInterval_mem.mono fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hVbd t ht).1]; exact (hVbd t ht).2)
    rw [Inputs.unifInterval]
    exact ((convexOn_continuousOn_Ioo hVcv).aestronglyMeasurable measurableSet_Ioo).smul_measure _
  set c := ∫ t, V t ∂Inputs.unifInterval
  have hc_bd : 0 ≤ c ∧ c ≤ 2 * τ := by
    constructor
    · exact integral_nonneg_of_ae (ae_unifInterval_mem.mono fun t ht => (hVbd t ht).1)
    · calc c ≤ ∫ _t, 2 * τ ∂Inputs.unifInterval :=
            integral_mono_ae hV_int (integrable_const _) (ae_unifInterval_mem.mono fun t ht => (hVbd t ht).2)
        _ = 2 * τ := by simp
  let u : ℝ → ℝ := fun t => V t - c
  have hu_int : Integrable u Inputs.unifInterval := hV_int.sub (integrable_const c)
  have hu_bd : ∀ t ∈ Ioo (-1 : ℝ) 1, |u t| ≤ 2 * τ := fun t ht => by
    rw [abs_le]; constructor <;> linarith [(hVbd t ht).1, (hVbd t ht).2, hc_bd.1, hc_bd.2]
  have hu_sq_int : Integrable (fun t => (u t) ^ 2) Inputs.unifInterval :=
    Integrable.of_bound (hu_int.aestronglyMeasurable.pow 2) ((2 * τ) ^ 2)
      (ae_unifInterval_mem.mono fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have := hu_bd t ht; nlinarith [sq_abs (u t), abs_nonneg (u t)])
  have hW_int : Integrable W Inputs.unifInterval := by
    have hid : Integrable (fun t : ℝ => t) Inputs.unifInterval :=
      (integrable_unifInterval_iff _).mpr (continuous_id.continuousOn.integrableOn_compact isCompact_Icc)
    exact (hV_int.sub (integrable_const (V 0))).sub (hid.const_mul s)
  have hvarV_le : (∫ t, (u t) ^ 2 ∂Inputs.unifInterval) ≤ s ^ 2 + 24 * τ * Δ := by
    have hvv_int : Integrable (fun t => (V t - V 0) ^ 2) Inputs.unifInterval :=
      Integrable.of_bound ((hV_int.sub (integrable_const (V 0))).aestronglyMeasurable.pow 2) ((2 * τ) ^ 2)
        (ae_unifInterval_mem.mono fun t ht => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h0 := hVbd 0 ⟨by norm_num, by norm_num⟩
          have ht' := hVbd t ht
          have : |V t - V 0| ≤ 2 * τ := by rw [abs_le]; constructor <;> linarith
          nlinarith [sq_abs (V t - V 0), abs_nonneg (V t - V 0)])
    have hvar_min : (∫ t, (u t) ^ 2 ∂Inputs.unifInterval) ≤
        ∫ t, (V t - V 0) ^ 2 ∂Inputs.unifInterval := by
      have hrew : (fun t => (V t - V 0) ^ 2) =
          fun t => ((u t) ^ 2 + 2 * (c - V 0) * u t) + (c - V 0) ^ 2 := by
        ext t; dsimp only [u]; ring
      have h12 : Integrable (fun t => (u t) ^ 2 + 2 * (c - V 0) * u t) Inputs.unifInterval :=
        hu_sq_int.add (hu_int.const_mul _)
      rw [hrew, integral_add h12 (integrable_const _), integral_add hu_sq_int (hu_int.const_mul _),
        integral_const_mul, show (∫ t, u t ∂Inputs.unifInterval) = 0 from by
          dsimp only [u]; rw [integral_sub hV_int (integrable_const c), integral_const]; simp [c]]
      simp only [mul_zero, add_zero, integral_const, smul_eq_mul]
      have huniv : Inputs.unifInterval.real Set.univ = 1 := by simp [Measure.real]
      rw [huniv, one_mul]
      nlinarith [sq_nonneg (c - V 0)]
    have hpt : ∀ t ∈ Ioo (-1 : ℝ) 1, (V t - V 0) ^ 2 ≤ 2 * (s * t) ^ 2 + 12 * τ * W t := by
      intro t ht
      have heq : V t - V 0 = s * t + W t := by dsimp only [W]; ring
      rw [heq]
      have h2 : (s * t + W t) ^ 2 ≤ 2 * (s * t) ^ 2 + 2 * (W t) ^ 2 := by nlinarith [sq_nonneg (s * t - W t)]
      have hW2 : (W t) ^ 2 ≤ 6 * τ * W t := by
        have := hW_bd t ht; nlinarith
      linarith
    have hsq_int : Integrable (fun t : ℝ => 2 * (s * t) ^ 2) Inputs.unifInterval :=
      (integrable_unifInterval_iff _).mpr
        ((by fun_prop : Continuous fun t : ℝ => 2 * (s * t) ^ 2).continuousOn.integrableOn_compact isCompact_Icc)
    have hsq_val : (∫ t, 2 * (s * t) ^ 2 ∂Inputs.unifInterval) = (2 / 3 : ℝ) * s ^ 2 := by
      have hrew : (fun t : ℝ => 2 * (s * t) ^ 2) = fun t => (2 * s ^ 2) * t ^ 2 := by ext t; ring
      rw [hrew, integral_const_mul, integral_unifInterval_sq]; ring
    calc (∫ t, (u t) ^ 2 ∂Inputs.unifInterval)
        ≤ ∫ t, (V t - V 0) ^ 2 ∂Inputs.unifInterval := hvar_min
      _ ≤ ∫ t, (2 * (s * t) ^ 2 + 12 * τ * W t) ∂Inputs.unifInterval :=
          integral_mono_ae hvv_int (hsq_int.add (hW_int.const_mul _)) (ae_unifInterval_mem.mono hpt)
      _ = (2 / 3 : ℝ) * s ^ 2 + 12 * τ * ∫ t, W t ∂Inputs.unifInterval := by
          rw [integral_add hsq_int (hW_int.const_mul _), hsq_val, integral_const_mul]
      _ ≤ s ^ 2 + 24 * τ * Δ := by nlinarith [sq_nonneg s]
  have hq_exp : ∀ t ∈ Ioo (-1 : ℝ) 1, |q t - Real.exp (-c) * (1 - u t)| ≤ (u t) ^ 2 := by
    intro t ht
    have hq_pos : 0 < q t := lt_of_lt_of_le (by linarith) (hge t ht)
    have hq_eq : q t = Real.exp (-c) * Real.exp (-u t) := by
      rw [← Real.exp_add]
      have : -c + -u t = Real.log (q t) := by dsimp only [u, V]; ring
      rw [this, Real.exp_log hq_pos]
    rw [hq_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos (-c))]
    have hu_half : |u t| ≤ 1 / 2 := (hu_bd t ht).trans (by linarith)
    have hexp1 : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hc_bd.1])
    calc Real.exp (-c) * |Real.exp (-u t) - (1 - u t)|
        ≤ 1 * (u t) ^ 2 := mul_le_mul hexp1 (exp_neg_sub_one_sub_le_sq hu_half) (abs_nonneg _) (by norm_num)
      _ = (u t) ^ 2 := one_mul _
  have hmi_eq : volFrac K * retainedCentroid K i = ∫ t, t * q t ∂Inputs.unifInterval := by
    have h1 := slice_coord_moment_eq hKm hsub i (fun t => t) continuous_id
    change (∫ x, K.indicator (fun z => z i) x ∂cubeProb (m + 1)) = ∫ t, t * q t ∂Inputs.unifInterval at h1
    rw [← h1]
    unfold retainedCentroid
    rw [ite_eq_right (by linarith : volFrac K ≠ 0)]
    field_simp [hp_pos.ne']
  have hq_int : Integrable q Inputs.unifInterval :=
    Integrable.of_bound (measurable_volFrac_slice hKm hsub i).aestronglyMeasurable 1
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (volFrac_nonneg _)]; exact volFrac_le_one (sliceInCube_subset_cube hsub i t))
  have hmi_abs_2τ : |retainedCentroid K i| ≤ 2 * τ := by
    have h1 : (∫ t, t * q t ∂Inputs.unifInterval) = -∫ t, t * (1 - q t) ∂Inputs.unifInterval := by
      have hid : Integrable (fun t : ℝ => t) Inputs.unifInterval :=
        (integrable_unifInterval_iff _).mpr (continuous_id.continuousOn.integrableOn_compact isCompact_Icc)
      have htiq : Integrable (fun t => t * q t) Inputs.unifInterval :=
        Integrable.of_bound (continuous_id.aestronglyMeasurable.mul hq_int.aestronglyMeasurable) 1
          (ae_unifInterval_mem.mono fun t ht => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (volFrac_nonneg _)]
            have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
            nlinarith [abs_nonneg t, volFrac_nonneg (sliceInCube K i t), volFrac_le_one (sliceInCube_subset_cube hsub i t)])
      have hrew : (fun t => t * (1 - q t)) = fun t => t - t * q t := by ext t; ring
      rw [hrew, integral_sub hid htiq, integral_unifInterval_id]; ring
    have habs : |volFrac K * retainedCentroid K i| ≤ τ := by
      rw [hmi_eq, h1, abs_neg]
      have hti1q : Integrable (fun t => t * (1 - q t)) Inputs.unifInterval :=
        Integrable.of_bound
          (continuous_id.aestronglyMeasurable.mul ((integrable_const 1).sub hq_int).aestronglyMeasurable) 1
          (ae_unifInterval_mem.mono fun t ht => by
            rw [Real.norm_eq_abs, abs_mul]
            have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
            have h1q : |1 - q t| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith [volFrac_nonneg (sliceInCube K i t), volFrac_le_one (sliceInCube_subset_cube hsub i t)]
            nlinarith [abs_nonneg t, abs_nonneg (1 - q t)])
      calc |∫ t, t * (1 - q t) ∂Inputs.unifInterval|
          ≤ ∫ t, |t * (1 - q t)| ∂Inputs.unifInterval := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t => t * (1 - q t))
        _ ≤ ∫ _t, τ ∂Inputs.unifInterval := by
            refine integral_mono_ae hti1q.abs (integrable_const τ) (ae_unifInterval_mem.mono fun t ht => ?_)
            dsimp only; rw [abs_mul]
            have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
            have hq1 : 1 - q t ≤ τ := by linarith [hge t ht]
            have hq0 : 0 ≤ 1 - q t := by linarith [volFrac_le_one (sliceInCube_subset_cube hsub i t)]
            rw [abs_of_nonneg hq0]; nlinarith [abs_nonneg t]
        _ = τ := by simp
    rw [abs_mul, abs_of_pos hp_pos] at habs
    nlinarith [abs_nonneg (retainedCentroid K i)]
  have hlin_mi : |volFrac K * retainedCentroid K i + Real.exp (-c) * (s / 3)| ≤
      (∫ t, (u t) ^ 2 ∂Inputs.unifInterval) + 2 * Δ := by
    have hid : Integrable (fun t : ℝ => t) Inputs.unifInterval :=
      (integrable_unifInterval_iff _).mpr (continuous_id.continuousOn.integrableOn_compact isCompact_Icc)
    have htu : Integrable (fun t => t * u t) Inputs.unifInterval :=
      Integrable.of_bound (continuous_id.aestronglyMeasurable.mul hu_int.aestronglyMeasurable) (2 * τ)
        (ae_unifInterval_mem.mono fun t ht => by
          rw [Real.norm_eq_abs, abs_mul]
          have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
          nlinarith [abs_nonneg t, abs_nonneg (u t), hu_bd t ht])
    have htW : Integrable (fun t => t * W t) Inputs.unifInterval :=
      Integrable.of_bound (continuous_id.aestronglyMeasurable.mul hW_int.aestronglyMeasurable) (6 * τ)
        (ae_unifInterval_mem.mono fun t ht => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_bd t ht).1]
          have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
          nlinarith [abs_nonneg t, (hW_bd t ht).1, (hW_bd t ht).2])
    have htu_eq : (∫ t, t * u t ∂Inputs.unifInterval) = s / 3 + ∫ t, t * W t ∂Inputs.unifInterval := by
      have hrew : (fun t => t * u t) = fun t => ((V 0 - c) * t + s * t ^ 2) + t * W t := by
        ext t; dsimp only [u, W]; ring
      have h1 : Integrable (fun t : ℝ => (V 0 - c) * t) Inputs.unifInterval := hid.const_mul _
      have h2 : Integrable (fun t : ℝ => s * t ^ 2) Inputs.unifInterval :=
        ((integrable_unifInterval_iff _).mpr
          ((continuous_pow 2).continuousOn.integrableOn_compact isCompact_Icc)).const_mul s
      have h12 : Integrable (fun t : ℝ => (V 0 - c) * t + s * t ^ 2) Inputs.unifInterval := h1.add h2
      rw [hrew, integral_add h12 htW, integral_add h1 h2, integral_const_mul, integral_const_mul,
        integral_unifInterval_id, integral_unifInterval_sq]
      ring
    have hlin_int : (∫ t, t * (Real.exp (-c) * (1 - u t)) ∂Inputs.unifInterval) =
        -(Real.exp (-c) * (s / 3)) - Real.exp (-c) * ∫ t, t * W t ∂Inputs.unifInterval := by
      have hrew : (fun t => t * (Real.exp (-c) * (1 - u t))) =
          fun t => Real.exp (-c) * t - Real.exp (-c) * (t * u t) := by ext t; ring
      rw [hrew, integral_sub (hid.const_mul _) (htu.const_mul _), integral_const_mul, integral_const_mul,
        integral_unifInterval_id, htu_eq]; ring
    have htiq : Integrable (fun t => t * q t) Inputs.unifInterval :=
      Integrable.of_bound (continuous_id.aestronglyMeasurable.mul hq_int.aestronglyMeasurable) 1
        (ae_unifInterval_mem.mono fun t ht => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (volFrac_nonneg _)]
          have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
          nlinarith [abs_nonneg t, volFrac_nonneg (sliceInCube K i t), volFrac_le_one (sliceInCube_subset_cube hsub i t)])
    have hlin_i : Integrable (fun t => t * (Real.exp (-c) * (1 - u t))) Inputs.unifInterval := by
      have hrew : (fun t => t * (Real.exp (-c) * (1 - u t))) =
          fun t => Real.exp (-c) * t - Real.exp (-c) * (t * u t) := by ext t; ring
      rw [hrew]; exact (hid.const_mul _).sub (htu.const_mul _)
    have hdiff_le : |∫ t, (t * q t - t * (Real.exp (-c) * (1 - u t))) ∂Inputs.unifInterval| ≤
        ∫ t, (u t) ^ 2 ∂Inputs.unifInterval := by
      calc |∫ t, (t * q t - t * (Real.exp (-c) * (1 - u t))) ∂Inputs.unifInterval|
          ≤ ∫ t, |t * q t - t * (Real.exp (-c) * (1 - u t))| ∂Inputs.unifInterval := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun t => t * q t - t * (Real.exp (-c) * (1 - u t)))
        _ ≤ ∫ t, (u t) ^ 2 ∂Inputs.unifInterval := by
            refine integral_mono_ae (htiq.sub hlin_i).abs hu_sq_int (ae_unifInterval_mem.mono fun t ht => ?_)
            dsimp only; rw [← mul_sub, abs_mul]
            have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
            calc |t| * |q t - Real.exp (-c) * (1 - u t)| ≤ 1 * (u t) ^ 2 :=
                  mul_le_mul ht1 (hq_exp t ht) (abs_nonneg _) (by norm_num)
              _ = (u t) ^ 2 := one_mul _
    have htW_le : |∫ t, t * W t ∂Inputs.unifInterval| ≤ 2 * Δ := by
      calc |∫ t, t * W t ∂Inputs.unifInterval|
          ≤ ∫ t, |t * W t| ∂Inputs.unifInterval := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t => t * W t)
        _ ≤ ∫ t, W t ∂Inputs.unifInterval := by
            refine integral_mono_ae htW.abs hW_int (ae_unifInterval_mem.mono fun t ht => ?_)
            dsimp only; rw [abs_mul, abs_of_nonneg (hW_bd t ht).1]
            have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
            nlinarith [(hW_bd t ht).1, abs_nonneg t]
        _ ≤ 2 * Δ := hW_int_le
    rw [integral_sub htiq hlin_i, ← hmi_eq, hlin_int] at hdiff_le
    have hexp1 : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hc_bd.1])
    have hexp0 : 0 < Real.exp (-c) := Real.exp_pos (-c)
    have h1 : |(volFrac K * retainedCentroid K i + Real.exp (-c) * (s / 3))| ≤
        |(volFrac K * retainedCentroid K i - (-(Real.exp (-c) * (s / 3)) -
          Real.exp (-c) * ∫ t, t * W t ∂Inputs.unifInterval))| +
        |Real.exp (-c) * ∫ t, t * W t ∂Inputs.unifInterval| := by
      have hrew : volFrac K * retainedCentroid K i + Real.exp (-c) * (s / 3) =
          (volFrac K * retainedCentroid K i - (-(Real.exp (-c) * (s / 3)) -
            Real.exp (-c) * ∫ t, t * W t ∂Inputs.unifInterval)) -
          Real.exp (-c) * ∫ t, t * W t ∂Inputs.unifInterval := by ring
      rw [hrew]; exact abs_sub _ _
    rw [abs_mul, abs_of_pos hexp0] at h1
    nlinarith [abs_nonneg (∫ t, t * W t ∂Inputs.unifInterval)]
  have hs_le : |s| ≤ 4 * |retainedCentroid K i| + 12 * Δ := by
    have hexp_ge : 1 - 2 * τ ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c), hc_bd.2]
    have h1 : Real.exp (-c) * (|s| / 3) - volFrac K * |retainedCentroid K i| ≤
        |volFrac K * retainedCentroid K i + Real.exp (-c) * (s / 3)| := by
      have h2 := abs_sub_abs_le_abs_add (Real.exp (-c) * (s / 3)) (volFrac K * retainedCentroid K i)
      have hcomm : Real.exp (-c) * (s / 3) + volFrac K * retainedCentroid K i =
          volFrac K * retainedCentroid K i + Real.exp (-c) * (s / 3) := add_comm _ _
      rw [hcomm, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_mul, abs_of_pos hp_pos] at h2
      exact h2
    have hs2 : s ^ 2 ≤ 4 * τ * |s| := by
      have := sq_abs s; nlinarith [abs_nonneg s, hs_abs]
    nlinarith [abs_nonneg s, abs_nonneg (retainedCentroid K i), hΔ_nn, hvarV_le, hlin_mi]
  have hs2_le : s ^ 2 ≤ 32 * (retainedCentroid K i) ^ 2 + 1200 * τ * Δ := by
    have hsq : s ^ 2 ≤ (4 * |retainedCentroid K i| + 12 * Δ) ^ 2 := by
      rw [← sq_abs s]; nlinarith [abs_nonneg s, abs_nonneg (retainedCentroid K i), hΔ_nn]
    have h2 : (4 * |retainedCentroid K i| + 12 * Δ) ^ 2 ≤
        2 * (4 * |retainedCentroid K i|) ^ 2 + 2 * (12 * Δ) ^ 2 := by
      nlinarith [sq_nonneg (4 * |retainedCentroid K i| - 12 * Δ)]
    have h3 : (12 * Δ) ^ 2 ≤ 576 * τ * Δ := by nlinarith [hΔ_nn, hΔ_le]
    have h4 : |retainedCentroid K i| ^ 2 = (retainedCentroid K i) ^ 2 := sq_abs _
    nlinarith
  have hvarV_final : (∫ t, (u t) ^ 2 ∂Inputs.unifInterval) ≤
      32 * (retainedCentroid K i) ^ 2 + 1300 * τ * Δ := by
    nlinarith [hvarV_le, hs2_le, hΔ_nn]
  have hvar_r : (∫ t, (condMissingProb K i t - missingFrac K) ^ 2 ∂Inputs.unifInterval) ≤
      32 * (retainedCentroid K i) ^ 2 + 1300 * τ * Δ := by
    have hrew_r : (fun t => (condMissingProb K i t - missingFrac K) ^ 2) =
        fun t => (q t - volFrac K) ^ 2 := by
      ext t; unfold missingFrac; rw [show condMissingProb K i t = 1 - q t by
        dsimp only [q]; rw [volFrac_sliceInCube_eq]; ring]; ring
    rw [hrew_r]
    have hq_sq : Integrable (fun t => (q t - volFrac K) ^ 2) Inputs.unifInterval :=
      Integrable.of_bound ((hq_int.sub (integrable_const _)).aestronglyMeasurable.pow 2) 4
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have : |q t - volFrac K| ≤ 2 := by
            rw [abs_le]; constructor <;> linarith [volFrac_nonneg (sliceInCube K i t),
              volFrac_le_one (sliceInCube_subset_cube hsub i t), hp_pos, hp_le1]
          nlinarith [sq_abs (q t - volFrac K), abs_nonneg (q t - volFrac K)])
    have hq_ec : Integrable (fun t => (q t - Real.exp (-c)) ^ 2) Inputs.unifInterval :=
      Integrable.of_bound ((hq_int.sub (integrable_const _)).aestronglyMeasurable.pow 2) 4
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have : |q t - Real.exp (-c)| ≤ 2 := by
            rw [abs_le]; constructor <;> linarith [volFrac_nonneg (sliceInCube K i t),
              volFrac_le_one (sliceInCube_subset_cube hsub i t), Real.exp_pos (-c),
              Real.exp_le_one_iff.mpr (by linarith [hc_bd.1] : -c ≤ 0)]
          nlinarith [sq_abs (q t - Real.exp (-c)), abs_nonneg (q t - Real.exp (-c))])
    have hmin : (∫ t, (q t - volFrac K) ^ 2 ∂Inputs.unifInterval) ≤
        ∫ t, (q t - Real.exp (-c)) ^ 2 ∂Inputs.unifInterval := by
      have hlin_q : Integrable (fun t => 2 * (volFrac K - Real.exp (-c)) * (q t - volFrac K)) Inputs.unifInterval :=
        (hq_int.sub (integrable_const _)).const_mul _
      have h12 : Integrable (fun t => (q t - volFrac K) ^ 2 +
          2 * (volFrac K - Real.exp (-c)) * (q t - volFrac K)) Inputs.unifInterval :=
        hq_sq.add hlin_q
      have hrew : (fun t => (q t - Real.exp (-c)) ^ 2) =
          fun t => ((q t - volFrac K) ^ 2 + 2 * (volFrac K - Real.exp (-c)) * (q t - volFrac K)) +
            (volFrac K - Real.exp (-c)) ^ 2 := by ext t; ring
      rw [hrew, integral_add h12 (integrable_const _), integral_add hq_sq hlin_q,
        integral_const_mul, integral_sub hq_int (integrable_const _),
        ← volFrac_eq_integral_slice hKm hsub i]
      have huniv : Inputs.unifInterval.real Set.univ = 1 := by simp [Measure.real]
      simp only [integral_const, smul_eq_mul, huniv, one_mul, sub_self, mul_zero, add_zero]
      linarith [sq_nonneg (volFrac K - Real.exp (-c))]
    have hlip : (∫ t, (q t - Real.exp (-c)) ^ 2 ∂Inputs.unifInterval) ≤
        ∫ t, (u t) ^ 2 ∂Inputs.unifInterval := by
      refine integral_mono_ae hq_ec hu_sq_int (ae_unifInterval_mem.mono fun t ht => ?_)
      dsimp only
      have hq_pos : 0 < q t := lt_of_lt_of_le (by linarith) (hge t ht)
      have hqe : q t = Real.exp (-V t) := by dsimp only [V]; rw [neg_neg, Real.exp_log hq_pos]
      rw [hqe, ← sq_abs (Real.exp (-V t) - Real.exp (-c)), ← sq_abs (u t)]
      exact pow_le_pow_left₀ (abs_nonneg _) (exp_neg_lipschitz (hVbd t ht).1 hc_bd.1) 2
    exact (hmin.trans hlip).trans hvarV_final
  have hTi_ge : (1 / 2 : ℝ) * Δ - 64 * (retainedCentroid K i) ^ 2 ≤ missingTraceCoord K i := by
    rw [missingTraceCoord_eq_neg_integral_slice hKm hsub i]
    have hsc_q : Integrable (fun t => (3 * t ^ 2 - 1) * q t) Inputs.unifInterval :=
      Integrable.of_bound
        ((by fun_prop : Continuous fun t : ℝ => 3 * t ^ 2 - 1).aestronglyMeasurable.mul hq_int.aestronglyMeasurable) 2
        (ae_unifInterval_mem.mono fun t ht => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (volFrac_nonneg _)]
          have hsc : |3 * t ^ 2 - 1| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2, sq_nonneg t]
          nlinarith [abs_nonneg (3 * t ^ 2 - 1), volFrac_nonneg (sliceInCube K i t),
            volFrac_le_one (sliceInCube_subset_cube hsub i t)])
    have hsc_lin : Integrable (fun t => (3 * t ^ 2 - 1) * (Real.exp (-c) * (1 - u t))) Inputs.unifInterval :=
      Integrable.of_bound
        ((by fun_prop : Continuous fun t : ℝ => 3 * t ^ 2 - 1).aestronglyMeasurable.mul
          (((integrable_const 1).sub hu_int).const_mul _).aestronglyMeasurable) 4
        (ae_unifInterval_mem.mono fun t ht => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hsc : |3 * t ^ 2 - 1| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2, sq_nonneg t]
          have hexp1 : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hc_bd.1])
          have hu1 : |1 - u t| ≤ 2 := by
            have := abs_le.mp (hu_bd t ht); rw [abs_le]; constructor <;> linarith
          calc |3 * t ^ 2 - 1| * (Real.exp (-c) * |1 - u t|)
              ≤ 2 * (1 * 2) := mul_le_mul hsc (mul_le_mul hexp1 hu1 (abs_nonneg _) (by norm_num))
                (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (by norm_num)
            _ = 4 := by norm_num)
    have hlin_val : (∫ t, (3 * t ^ 2 - 1) * (Real.exp (-c) * (1 - u t)) ∂Inputs.unifInterval) =
        -(Real.exp (-c) * Δ) := by
      have hsc1 : Integrable (fun t : ℝ => (3 * t ^ 2 - 1) * (1 + c)) Inputs.unifInterval :=
        (integrable_unifInterval_iff _).mpr
          ((by fun_prop : Continuous fun t : ℝ => (3 * t ^ 2 - 1) * (1 + c)).continuousOn.integrableOn_compact isCompact_Icc)
      have hscV : Integrable (fun t => (3 * t ^ 2 - 1) * V t) Inputs.unifInterval :=
        Integrable.of_bound
          ((by fun_prop : Continuous fun t : ℝ => 3 * t ^ 2 - 1).aestronglyMeasurable.mul hV_int.aestronglyMeasurable)
          (4 * τ) (ae_unifInterval_mem.mono fun t ht => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hVbd t ht).1]
            have hsc : |3 * t ^ 2 - 1| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2, sq_nonneg t]
            nlinarith [(hVbd t ht).1, (hVbd t ht).2, abs_nonneg (3 * t ^ 2 - 1)])
      have hrew : (fun t => (3 * t ^ 2 - 1) * (Real.exp (-c) * (1 - u t))) =
          fun t => Real.exp (-c) * ((3 * t ^ 2 - 1) * (1 + c) - (3 * t ^ 2 - 1) * V t) := by
        ext t; dsimp only [u]; ring
      rw [hrew, integral_const_mul, integral_sub hsc1 hscV, integral_mul_const,
        integral_unifInterval_score, zero_mul, zero_sub]
      dsimp only [Δ]; ring
    have hdiff_le : |∫ t, ((3 * t ^ 2 - 1) * q t - (3 * t ^ 2 - 1) * (Real.exp (-c) * (1 - u t))) ∂Inputs.unifInterval| ≤
        2 * ∫ t, (u t) ^ 2 ∂Inputs.unifInterval := by
      calc |∫ t, ((3 * t ^ 2 - 1) * q t - (3 * t ^ 2 - 1) * (Real.exp (-c) * (1 - u t))) ∂Inputs.unifInterval|
          ≤ ∫ t, |(3 * t ^ 2 - 1) * q t - (3 * t ^ 2 - 1) * (Real.exp (-c) * (1 - u t))| ∂Inputs.unifInterval := by
            have h := norm_integral_le_integral_norm
              (μ := Inputs.unifInterval) (fun t => (3 * t ^ 2 - 1) * q t - (3 * t ^ 2 - 1) * (Real.exp (-c) * (1 - u t)))
            simp only [Real.norm_eq_abs] at h; exact h
        _ ≤ ∫ t, 2 * (u t) ^ 2 ∂Inputs.unifInterval := by
            refine integral_mono_ae (hsc_q.sub hsc_lin).abs (hu_sq_int.const_mul 2)
              (ae_unifInterval_mem.mono fun t ht => ?_)
            dsimp only; rw [← mul_sub, abs_mul]
            have hsc : |3 * t ^ 2 - 1| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2, sq_nonneg t]
            exact mul_le_mul hsc (hq_exp t ht) (abs_nonneg _) (by norm_num)
        _ = 2 * ∫ t, (u t) ^ 2 ∂Inputs.unifInterval := integral_const_mul 2 _
    rw [integral_sub hsc_q hsc_lin, hlin_val] at hdiff_le
    have hle_abs := (abs_le.mp hdiff_le).2
    have hexp_ge : 1 - 2 * τ ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c), hc_bd.2]
    nlinarith [hvarV_final, hΔ_nn]
  exact ⟨hΔ_nn, by linarith [hΔ_le], hmi_abs_2τ, hvar_r, hTi_ge⟩

lemma marginal_curvature_estimates {m : ℕ} {K : Set (Space (m + 1))}
    (hKcl : IsClosed K) (hKcv : Convex ℝ K) (hsub : K ⊆ cube (m + 1))
    {τ B : ℝ} (hτ0 : 0 < τ) (hτ_small : τ ≤ 1 / 10000) (hB : 200 ≤ B)
    (hge : ∀ i : Fin (m + 1), ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - τ ≤ volFrac (sliceInCube K i t)) :
    let q : Fin (m + 1) → ℝ → ℝ := fun i t => volFrac (sliceInCube K i t)
    let V : Fin (m + 1) → ℝ → ℝ := fun i t => -Real.log (q i t)
    let Δ : Fin (m + 1) → ℝ := fun i => ∫ t, (3 * t ^ 2 - 1) * V i t ∂Inputs.unifInterval
    1 - τ ≤ volFrac K ∧ volFrac K ≤ 1 ∧
    (∀ i, 0 ≤ Δ i ∧ Δ i ≤ 4 * τ) ∧
    (∀ i, |retainedCentroid K i| ≤ 2 * τ) ∧
    sqNorm (retainedCentroid K) ≤ 2 ∧
    (∀ i, (∫ t, (condMissingProb K i t - missingFrac K) ^ 2 ∂Inputs.unifInterval) ≤
      32 * (retainedCentroid K i) ^ 2 + 1300 * τ * Δ i) ∧
    (∑ i : Fin (m + 1), (Δ i + (retainedCentroid K i) ^ 2)) ≤ 2 * correctedTrace B K ∧
    (∑ i : Fin (m + 1), (∫ t in Icc (-1 : ℝ) 1, (condMissingProb K i t - missingFrac K) ^ 2) / 2) ≤
      2600 * (τ * correctedTrace B K + sqNorm (retainedCentroid K)) := by
  intro q V Δ
  have := unifInterval_isProbabilityMeasure
  have hKm : MeasurableSet K := hKcl.measurableSet
  have hp_le1 : volFrac K ≤ 1 := volFrac_le_one hsub
  have hp_ge : 1 - τ ≤ volFrac K := by
    rw [volFrac_eq_integral_slice hKm hsub 0]
    have hq_int : Integrable (q 0) Inputs.unifInterval :=
      Integrable.of_bound (measurable_volFrac_slice hKm hsub 0).aestronglyMeasurable 1
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (volFrac_nonneg _)]; exact volFrac_le_one (sliceInCube_subset_cube hsub 0 t))
    calc 1 - τ = ∫ _t, (1 - τ) ∂Inputs.unifInterval := by simp
      _ ≤ ∫ t, q 0 t ∂Inputs.unifInterval :=
        integral_mono_ae (integrable_const _) hq_int (ae_unifInterval_mem.mono fun t ht => hge 0 t ht)
  have hp_pos : 0 < volFrac K := by linarith
  have hcoord : ∀ i : Fin (m + 1),
      0 ≤ Δ i ∧ Δ i ≤ 4 * τ ∧
      |retainedCentroid K i| ≤ 2 * τ ∧
      (∫ t, (condMissingProb K i t - missingFrac K) ^ 2 ∂Inputs.unifInterval) ≤
        32 * (retainedCentroid K i) ^ 2 + 1300 * τ * Δ i ∧
      (1 / 2 : ℝ) * Δ i - 64 * (retainedCentroid K i) ^ 2 ≤ missingTraceCoord K i :=
    fun i => marginal_coord_estimates hKcl hKcv hsub hτ0 hτ_small hp_ge i (hge i)
  -- Bound sqNorm (retainedCentroid K) ≤ 2 via Cauchy-Schwarz against unit projection of X!
  have hsqNorm_le : sqNorm (retainedCentroid K) ≤ 2 := by
    set mvec := retainedCentroid K
    set r := Real.sqrt (sqNorm mvec)
    have hsq_nn : 0 ≤ sqNorm mvec := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hr_sq : r ^ 2 = sqNorm mvec := Real.sq_sqrt hsq_nn
    by_cases hr0 : r = 0
    · rw [← hr_sq, hr0]; norm_num
    · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      let Z : Space (m + 1) → ℝ := fun x => ∑ i : Fin (m + 1), mvec i * x i
      have hZ_cont : Continuous Z := by unfold Z; fun_prop
      have hZ_int : Integrable Z (cubeProb (m + 1)) :=
        (hZ_cont.continuousOn.integrableOn_compact
          (Witnesses.cube_symmBody (m + 1)).compact).smul_measure (by simp)
      have hZ_sq_int : Integrable (fun x => (Z x) ^ 2) (cubeProb (m + 1)) :=
        ((hZ_cont.pow 2).continuousOn.integrableOn_compact
          (Witnesses.cube_symmBody (m + 1)).compact).smul_measure (by simp)
      have hZK_eq : (∫ x, K.indicator Z x ∂(cubeProb (m + 1))) = volFrac K * sqNorm mvec := by
        have hrew : K.indicator Z = fun x => ∑ i : Fin (m + 1), mvec i * K.indicator (fun y => y i) x := by
          ext x; by_cases hx : x ∈ K <;> simp [Z, hx, Finset.mul_sum]
        rw [hrew, integral_finset_sum_local Finset.univ _ fun i _ => by
          have hi : Integrable (fun y : Space (m + 1) => y i) (cubeProb (m + 1)) := by
            unfold cubeProb
            exact ((continuous_apply i).continuousOn.integrableOn_compact
              (Witnesses.cube_symmBody (m + 1)).compact).smul_measure (by simp)
          exact (hi.indicator hKm).const_mul _]
        simp_rw [integral_const_mul]
        unfold sqNorm
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmi : (∫ x, K.indicator (fun y => y i) x ∂(cubeProb (m + 1))) = volFrac K * mvec i := by
          dsimp only [mvec]; unfold retainedCentroid
          rw [ite_eq_right (by linarith : volFrac K ≠ 0)]
          field_simp [hp_pos.ne']
        rw [hmi]; ring
      have hEZ2 : (∫ x, (Z x) ^ 2 ∂(cubeProb (m + 1))) = (1 / 3 : ℝ) * sqNorm mvec := by
        have hrew : (fun x : Space (m + 1) => (Z x) ^ 2) =
            fun x => ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (mvec i * mvec j) * (x i * x j) := by
          ext x; simp only [Z, sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have hij_int : ∀ i j : Fin (m + 1), Integrable (fun x : Space (m + 1) => (mvec i * mvec j) * (x i * x j)) (cubeProb (m + 1)) := by
          intro i j; unfold cubeProb
          exact ((((continuous_apply i).mul (continuous_apply j)).continuousOn.integrableOn_compact
            (Witnesses.cube_symmBody (m + 1)).compact).smul_measure (by simp)).const_mul _
        rw [hrew, integral_finset_sum_local Finset.univ _ fun i _ =>
          integrable_finset_sum_local Finset.univ _ fun j _ => hij_int i j]
        have hpair : ∀ i j : Fin (m + 1), (∫ x, x i * x j ∂(cubeProb (m + 1))) =
            if i = j then (1 / 3 : ℝ) else 0 := by
          intro i j
          unfold cubeProb
          rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
            smul_eq_mul, ← integral_indicator (Witnesses.cube_symmBody (m + 1)).compact.isClosed.measurableSet]
          let g : Fin (m + 1) → ℝ → ℝ := fun k t =>
            (Icc (-1 : ℝ) 1).indicator (fun s => (if k = i then s else 1) * (if k = j then s else 1)) t
          have hfun : (cube (m + 1)).indicator (fun x : Space (m + 1) => x i * x j) =
              fun x => ∏ k : Fin (m + 1), g k (x k) := by
            ext x
            by_cases hx : x ∈ cube (m + 1)
            · rw [indicator_of_mem hx]
              have h1 : (∏ k : Fin (m + 1), g k (x k)) =
                  ∏ k : Fin (m + 1), (if k = i then x k else 1) * (if k = j then x k else 1) :=
                Finset.prod_congr rfl fun k _ => by
                  dsimp only [g]; rw [indicator_of_mem ((Witnesses.cube_eq_pi (m + 1) ▸ hx) k (mem_univ k))]
              rw [h1, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
              simp
            · rw [indicator_of_notMem hx]
              have hex : ∃ k : Fin (m + 1), x k ∉ Icc (-1 : ℝ) 1 := by
                by_contra hall; push Not at hall
                exact hx (Witnesses.cube_eq_pi (m + 1) ▸ fun k _ => hall k)
              obtain ⟨k, hk⟩ := hex
              exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [g, hk])).symm
          rw [hfun, show (volume : Measure (Space (m + 1))) = Measure.pi (fun _ => volume) from rfl,
            MeasureTheory.integral_fintype_prod_eq_prod]
          have hI1 : (∫ t in Icc (-1 : ℝ) 1, (1 : ℝ)) = 2 := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]; norm_num
          have hIx : (∫ t in Icc (-1 : ℝ) 1, t) = 0 := by
            rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
            simp
          have hIx2 : (∫ t in Icc (-1 : ℝ) 1, t * t) = 2 / 3 := by
            have : (fun t : ℝ => t * t) = fun t => t ^ 2 := by ext t; ring
            rw [this, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
              integral_pow]; norm_num
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]
            have hterm : ∀ k : Fin (m + 1), (∫ t, g k t) = (if k = i then (1 / 3 : ℝ) else 1) * 2 := by
              intro k; dsimp only [g]; rw [integral_indicator measurableSet_Icc]
              by_cases hk : k = i
              · subst hk; simp [hIx2]; ring
              · simp [hk, hI1]
            simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_const,
              Finset.card_univ, Fintype.card_fin]
            have h2ne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
            simp only [Finset.mem_univ, ↓reduceIte]
            field_simp [h2ne]
          · simp only [hij, ↓reduceIte]
            have hgi : (∫ t, g i t) = 0 := by
              dsimp only [g]; rw [integral_indicator measurableSet_Icc]
              simpa [hij] using hIx
            rw [Finset.prod_eq_zero (Finset.mem_univ i) hgi, mul_zero]
        have hinner : ∀ i : Fin (m + 1),
            (∫ x, ∑ j : Fin (m + 1), (mvec i * mvec j) * (x i * x j) ∂(cubeProb (m + 1))) =
              (1 / 3 : ℝ) * (mvec i) ^ 2 := by
          intro i
          rw [integral_finset_sum_local Finset.univ _ fun j _ => hij_int i j]
          simp_rw [integral_const_mul, hpair]
          simp [sq, mul_comm]
        simp_rw [hinner, ← Finset.mul_sum]; rfl
      -- AM-GM: 2 * a * (1_K * Z) ≤ a^2 * 1_K + Z^2 with a = 3 * p / 2? Simply integrate (Z - 3 * p)^2 ≥ 0!
      have hquad : 0 ≤ ∫ x, (Z x - (3 * volFrac K) * K.indicator (fun _ => (1 : ℝ)) x) ^ 2 ∂(cubeProb (m + 1)) :=
        integral_nonneg fun _ => sq_nonneg _
      have h1K_int : Integrable (K.indicator (fun _ : Space (m + 1) => (1 : ℝ))) (cubeProb (m + 1)) := by
        have := cubeProb_isProbabilityMeasure (m + 1); exact (integrable_const 1).indicator hKm
      have h1K_val : (∫ x, K.indicator (fun _ : Space (m + 1) => (1 : ℝ)) x ∂(cubeProb (m + 1))) = volFrac K := by
        rw [integral_indicator hKm, setIntegral_const, smul_eq_mul, mul_one]
        unfold Measure.real cubeProb volFrac vol
        rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody (m + 1)).compact.isClosed.measurableSet,
          inter_eq_left.mpr hsub, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]; rfl
      have h0 : 0 ≤ ∫ x, (Z x - (3 / 2) * (volFrac K * 1) * K.indicator (fun _ => (1 : ℝ)) x) ^ 2 ∂(cubeProb (m + 1)) :=
        integral_nonneg fun _ => sq_nonneg _
      -- Actually use c_opt = 3 * p / (something): just use Z(x) * 1_K ≤ (3/2) * Z(x)^2 / (3) + ...
      -- Specifically: for any α > 0, 2 * α * K.indicator Z ≤ α^2 * K.indicator 1 + Z^2!
      have hcs : ∀ α : ℝ, 2 * α * (volFrac K * sqNorm mvec) ≤
          α ^ 2 * volFrac K + (1 / 3 : ℝ) * sqNorm mvec := by
        intro α
        have hle : (∫ x, (2 * α) * K.indicator Z x ∂(cubeProb (m + 1))) ≤
            ∫ x, (α ^ 2 * K.indicator (fun _ => (1 : ℝ)) x + (Z x) ^ 2) ∂(cubeProb (m + 1)) := by
          refine integral_mono ((hZ_int.indicator hKm).const_mul _) ((h1K_int.const_mul _).add hZ_sq_int) fun x => ?_
          by_cases hx : x ∈ K
          · simp only [indicator_of_mem hx]; nlinarith [sq_nonneg (α - Z x)]
          · simp only [indicator_of_notMem hx, mul_zero, zero_add]; exact sq_nonneg _
        rw [integral_const_mul, hZK_eq, integral_add (h1K_int.const_mul _) hZ_sq_int,
          integral_const_mul, h1K_val, hEZ2] at hle
        exact hle
      have hinst := hcs (sqNorm mvec)
      have hsq_pos : 0 < sqNorm mvec := by rw [← hr_sq]; positivity
      nlinarith
  -- Sum over i to get ∑ (Δ_i + m_i^2) ≤ 2 H and the variance bound!
  have hsum_Δm : (∑ i : Fin (m + 1), (Δ i + (retainedCentroid K i) ^ 2)) ≤ 2 * correctedTrace B K := by
    have hsum_T : (1 / 2 : ℝ) * (∑ i : Fin (m + 1), Δ i) - 64 * sqNorm (retainedCentroid K) ≤ missingTrace K := by
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hcoord i).2.2.2.2
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
      exact h
    rw [Finset.sum_add_distrib]
    unfold correctedTrace
    have hsq_nn : 0 ≤ sqNorm (retainedCentroid K) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hB_lb : 100 * sqNorm (retainedCentroid K) ≤ B * volFrac K * sqNorm (retainedCentroid K) := by
      have hBv : 100 ≤ B * volFrac K := by nlinarith
      exact mul_le_mul_of_nonneg_right hBv hsq_nn
    change (∑ i, Δ i) + sqNorm (retainedCentroid K) ≤ 2 * (missingTrace K + B * volFrac K * sqNorm (retainedCentroid K))
    linarith
  have hsum_var : (∑ i : Fin (m + 1), (∫ t in Icc (-1 : ℝ) 1, (condMissingProb K i t - missingFrac K) ^ 2) / 2) ≤
      2600 * (τ * correctedTrace B K + sqNorm (retainedCentroid K)) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hcoord i).2.2.2.1
    simp_rw [integral_unifInterval_eq] at h1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have hsum_Δ_le : (∑ i : Fin (m + 1), Δ i) ≤ 2 * correctedTrace B K := by
      have hsq_nn : 0 ≤ sqNorm (retainedCentroid K) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Finset.sum_add_distrib] at hsum_Δm
      change (∑ i, Δ i) + sqNorm (retainedCentroid K) ≤ 2 * correctedTrace B K at hsum_Δm
      linarith
    have hsq_nn : 0 ≤ sqNorm (retainedCentroid K) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    change _ ≤ 32 * sqNorm (retainedCentroid K) + 1300 * τ * ∑ i, Δ i at h1
    nlinarith
  exact ⟨hp_ge, hp_le1, fun i => ⟨(hcoord i).1, (hcoord i).2.1⟩, fun i => (hcoord i).2.2.1,
    hsqNorm_le, fun i => (hcoord i).2.2.2.1, hsum_Δm, hsum_var⟩

/-! ### Module 4: Efron–Stein / Orthogonal Projection Reduction (`H ≥ √τ` case) -/

lemma bessel_orthogonal_cubeProb {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : Space n → ℝ) (G : ι → Space n → ℝ)
    (hF : Integrable F (cubeProb n)) (hF2 : Integrable (fun x => (F x) ^ 2) (cubeProb n))
    (hG : ∀ a ∈ s, Integrable (G a) (cubeProb n))
    (hG2 : ∀ a ∈ s, Integrable (fun x => (G a x) ^ 2) (cubeProb n))
    (hFG : ∀ a ∈ s, Integrable (fun x => F x * G a x) (cubeProb n))
    (hGG : ∀ a ∈ s, ∀ b ∈ s, Integrable (fun x => G a x * G b x) (cubeProb n))
    (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (∫ x, G a x * G b x ∂(cubeProb n)) = 0)
    (hproj : ∀ a ∈ s, (∫ x, F x * G a x ∂(cubeProb n)) = ∫ x, (G a x) ^ 2 ∂(cubeProb n)) :
    (∑ a ∈ s, ∫ x, (G a x) ^ 2 ∂(cubeProb n)) ≤ ∫ x, (F x) ^ 2 ∂(cubeProb n) := by
  classical
  have hnonneg : 0 ≤ ∫ x, (F x - ∑ a ∈ s, G a x) ^ 2 ∂(cubeProb n) :=
    integral_nonneg fun _ => sq_nonneg _
  have hsumG2 : Integrable (fun x => (∑ a ∈ s, G a x) ^ 2) (cubeProb n) := by
    have hrew : (fun x => (∑ a ∈ s, G a x) ^ 2) =
        fun x => ∑ a ∈ s, ∑ b ∈ s, G a x * G b x := by
      ext x; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    rw [hrew]
    exact integrable_finset_sum_local s _ fun a ha =>
      integrable_finset_sum_local s _ fun b hb => hGG a ha b hb
  have hsumFG : Integrable (fun x => 2 * (F x * ∑ a ∈ s, G a x)) (cubeProb n) := by
    have hrew : (fun x => 2 * (F x * ∑ a ∈ s, G a x)) =
        fun x => ∑ a ∈ s, 2 * (F x * G a x) := by
      ext x; rw [Finset.mul_sum, Finset.mul_sum]
    rw [hrew]
    exact integrable_finset_sum_local s _ fun a ha => (hFG a ha).const_mul 2
  have hrew : (fun x => (F x - ∑ a ∈ s, G a x) ^ 2) =
      fun x => ((F x) ^ 2 - 2 * (F x * ∑ a ∈ s, G a x)) + (∑ a ∈ s, G a x) ^ 2 := by
    ext x; ring
  have hI_sumG2 : (∫ x, (∑ a ∈ s, G a x) ^ 2 ∂(cubeProb n)) =
      ∑ a ∈ s, ∫ x, (G a x) ^ 2 ∂(cubeProb n) := by
    have hr : (fun x => (∑ a ∈ s, G a x) ^ 2) = fun x => ∑ a ∈ s, ∑ b ∈ s, G a x * G b x := by
      ext x; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    rw [hr, integral_finset_sum_local s _ fun a ha =>
      integrable_finset_sum_local s _ fun b hb => hGG a ha b hb]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [integral_finset_sum_local s _ fun b hb => hGG a ha b hb,
      Finset.sum_eq_single a (fun b hb hba => horth a ha b hb (Ne.symm hba)) (fun hna => absurd ha hna)]
    simp_rw [← sq]
  have hI_FG : (∫ x, 2 * (F x * ∑ a ∈ s, G a x) ∂(cubeProb n)) =
      2 * ∑ a ∈ s, ∫ x, (G a x) ^ 2 ∂(cubeProb n) := by
    have hr : (fun x => 2 * (F x * ∑ a ∈ s, G a x)) = fun x => ∑ a ∈ s, 2 * (F x * G a x) := by
      ext x; rw [Finset.mul_sum, Finset.mul_sum]
    rw [hr, integral_finset_sum_local s _ fun a ha => (hFG a ha).const_mul 2]
    simp_rw [integral_const_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun a ha => hproj a ha]
  have h12 : Integrable (fun x => (F x) ^ 2 - 2 * (F x * ∑ a ∈ s, G a x)) (cubeProb n) :=
    hF2.sub hsumFG
  rw [hrew, integral_add h12 hsumG2, integral_sub hF2 hsumFG, hI_FG, hI_sumG2] at hnonneg
  linarith

lemma integral_cubeProb_fubini_symm {m : ℕ} (i : Fin (m + 1)) (F : Space (m + 1) → ℝ)
    (hF : Integrable F (cubeProb (m + 1))) :
    (∫ x, F x ∂(cubeProb (m + 1))) =
      ∫ y, (∫ t, F (i.insertNth t y) ∂Inputs.unifInterval) ∂(cubeProb m) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  let S : Set (ℝ × Space m) := Icc (-1 : ℝ) 1 ×ˢ cube m
  have hpre : cube (m + 1) = e ⁻¹' S := by
    ext x; simp only [S, e, mem_preimage, mem_prod, Witnesses.cube_eq_pi, mem_univ_pi,
      MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · intro hx; exact ⟨hx i, fun j => hx (i.succAbove j)⟩
    · rintro ⟨hi, hrest⟩ k
      by_cases hki : k = i
      · subst hki; exact hi
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; exact hrest j
  have hF_on : IntegrableOn F (cube (m + 1)) volume := by
    unfold cubeProb at hF
    exact (integrable_smul_measure (by simp) (by simp)).mp hF
  have hF_ind : Integrable ((cube (m + 1)).indicator F) volume :=
    (integrable_indicator_iff (Witnesses.cube_symmBody (m + 1)).compact.isClosed.measurableSet).mpr hF_on
  have hcomp_eq : (fun q : ℝ × Space m => (cube (m + 1)).indicator F (e.symm q)) =
      S.indicator (fun q => F (e.symm q)) := by
    ext q
    have hq : e.symm q ∈ cube (m + 1) ↔ q ∈ S := by rw [hpre, mem_preimage, e.apply_symm_apply]
    by_cases h : q ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (hq.mpr h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hq.mp h)]
  have hintS : Integrable (S.indicator fun q : ℝ × Space m => F (e.symm q))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← hcomp_eq]
    exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_ind
  have hI_eq : (∫ x in cube (m + 1), F x) =
      ∫ y in cube m, ∫ t in Icc (-1 : ℝ) 1, F (i.insertNth t y) := by
    rw [← integral_indicator (Witnesses.cube_symmBody (m + 1)).compact.isClosed.measurableSet,
      ← hmp.symm.integral_comp e.symm.measurableEmbedding, hcomp_eq, Measure.volume_eq_prod,
      integral_prod_symm _ hintS]
    have hinner : ∀ y : Space m, (∫ t : ℝ, S.indicator (fun q => F (e.symm q)) (t, y)) =
        (cube m).indicator (fun z => ∫ t in Icc (-1 : ℝ) 1, F (i.insertNth t z)) y := by
      intro y
      by_cases hy : y ∈ cube m
      · rw [indicator_of_mem hy, ← integral_indicator measurableSet_Icc]
        congr 1; ext t
        by_cases ht : t ∈ Icc (-1 : ℝ) 1
        · rw [indicator_of_mem ht, indicator_of_mem (⟨ht, hy⟩ : (t, y) ∈ S)]; rfl
        · rw [indicator_of_notMem ht, indicator_of_notMem (fun h : (t, y) ∈ S => ht h.1)]
      · rw [indicator_of_notMem hy]
        have h0 : (fun t : ℝ => S.indicator (fun q => F (e.symm q)) (t, y)) = 0 := by
          ext t; simp [S, hy]
        simp [h0]
    simp_rw [hinner]
    rw [integral_indicator (Witnesses.cube_symmBody m).compact.isClosed.measurableSet]
  simp_rw [integral_unifInterval_eq]
  unfold cubeProb
  rw [integral_smul_measure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    smul_eq_mul, smul_eq_mul, integral_div, hI_eq, pow_succ]
  have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [h2ne]

/-- 2-coordinate slice of `K ⊆ cube (d + 2)` at `x_i = s, x_{i.succAbove j} = t`. -/
def slice2 {d : ℕ} (K : Set (Space (d + 2))) (i : Fin (d + 2)) (j : Fin (d + 1)) (s t : ℝ) :
    Set (Space d) :=
  sliceInCube (sliceInCube K i s) j t

/-- 2-coordinate conditional retained fraction `f_{i, j}(s, t)` for `i ≠ k` (`k = i.succAbove j`). -/
def pairRetained {d : ℕ} (K : Set (Space (d + 2))) (i : Fin (d + 2)) (j : Fin (d + 1)) (s t : ℝ) :
    ℝ :=
  volFrac (slice2 K i j s t)

lemma slice2_symm_volFrac {d : ℕ} {K : Set (Space (d + 2))} (hKm : MeasurableSet K)
    (i : Fin (d + 2)) (j : Fin (d + 1)) (i' : Fin (d + 1))
    (hswap : (i.succAbove j).succAbove i' = i) (s t : ℝ) :
    volFrac (slice2 K i j s t) = volFrac (slice2 K (i.succAbove j) i' t s) := by
  let k := i.succAbove j
  have hki : k ≠ i := i.succAbove_ne j
  -- Build a coordinate permutation `σ : Equiv.Perm (Fin d)` matching `(i, k)` with `(k, i)`!
  have hmap1 : ∀ r : Fin d, i.succAbove (j.succAbove r) ≠ i ∧ i.succAbove (j.succAbove r) ≠ k := fun r =>
    ⟨i.succAbove_ne _, fun h => j.succAbove_ne r (i.succAbove_right_injective h)⟩
  have hmap2 : ∀ r : Fin d, k.succAbove (i'.succAbove r) ≠ k ∧ k.succAbove (i'.succAbove r) ≠ i := fun r =>
    ⟨k.succAbove_ne _, fun h => i'.succAbove_ne r (k.succAbove_right_injective (h.trans hswap.symm))⟩
  let toOther : Fin d → {a : Fin (d + 2) // a ≠ i ∧ a ≠ k} :=
    fun r => ⟨i.succAbove (j.succAbove r), hmap1 r⟩
  let fromOther : Fin d → {a : Fin (d + 2) // a ≠ i ∧ a ≠ k} :=
    fun r => ⟨k.succAbove (i'.succAbove r), (hmap2 r).2, (hmap2 r).1⟩
  have hbij1 : Function.Bijective toOther := by
    refine ⟨fun a b hab => ?_, fun ⟨a, hai, hak⟩ => ?_⟩
    · exact j.succAbove_right_injective (i.succAbove_right_injective (congrArg Subtype.val hab))
    · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hai
      have huj : u ≠ j := fun h => hak (by simp [k, h])
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq huj
      exact ⟨r, rfl⟩
  have hbij2 : Function.Bijective fromOther := by
    refine ⟨fun a b hab => ?_, fun ⟨a, hai, hak⟩ => ?_⟩
    · exact i'.succAbove_right_injective (k.succAbove_right_injective (congrArg Subtype.val hab))
    · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hak
      have hui : u ≠ i' := fun h => hai (by rw [h, hswap])
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hui
      exact ⟨r, rfl⟩
  let σ : Equiv.Perm (Fin d) := (Equiv.ofBijective toOther hbij1).trans (Equiv.ofBijective fromOther hbij2).symm
  let eσ : Space d ≃ᵐ Space d := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ
  have hmp : MeasurePreserving eσ volume volume := by
    refine ⟨eσ.measurable, ?_⟩
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply eσ.measurable (MeasurableSet.univ_pi hs)]
    have hpre_pi : eσ ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun r : Fin d => s (σ r)) := by
      ext z; simp only [mem_preimage, mem_univ_pi, eσ, MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply]
      constructor
      · intro h r; simpa using h (σ r)
      · intro h r; simpa using h (σ.symm r)
    rw [hpre_pi, show (volume : Measure (Space d)) = Measure.pi (fun _ => volume) from rfl,
      Measure.pi_pi]
    exact Fintype.prod_equiv σ _ _ fun _ => rfl
  have hpre : eσ ⁻¹' (slice2 K k i' t s) = slice2 K i j s t := by
    ext z
    simp only [mem_preimage, slice2, sliceInCube, mem_ofPred_eq]
    have hpt : Fin.insertNth (α := fun _ => ℝ) k t (Fin.insertNth (α := fun _ => ℝ) i' s (eσ z)) =
        Fin.insertNth (α := fun _ => ℝ) i s (Fin.insertNth (α := fun _ => ℝ) j t z) := by
      ext a
      by_cases hai : a = i
      · subst hai
        have : Fin.insertNth (α := fun _ => ℝ) k t (Fin.insertNth (α := fun _ => ℝ) i' s (eσ z)) (k.succAbove i') = s := by
          rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        rw [← hswap, this, Fin.insertNth_apply_same]
      · by_cases hak : a = k
        · subst hak
          rw [Fin.insertNth_apply_same]
          change _ = Fin.insertNth (α := fun _ => ℝ) i s (Fin.insertNth (α := fun _ => ℝ) j t z) (i.succAbove j)
          rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        · obtain ⟨r, hr⟩ := hbij1.2 ⟨a, hai, hak⟩
          have ha1 : a = i.succAbove (j.succAbove r) := (congrArg Subtype.val hr).symm
          have hσr : fromOther (σ r) = toOther r := by
            change (Equiv.ofBijective fromOther hbij2) ((Equiv.ofBijective fromOther hbij2).symm (toOther r)) = toOther r
            exact Equiv.apply_symm_apply _ _
          have ha2 : a = k.succAbove (i'.succAbove (σ r)) := ha1.trans (congrArg Subtype.val hσr).symm
          conv_lhs => rw [ha2]
          conv_rhs => rw [ha1]
          rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
            Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          simp [eσ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    rw [hpt]
  unfold volFrac vol Measure.real
  rw [← hpre, hmp.measure_preimage_equiv]

lemma measurable_pairRetained {d : ℕ} {K : Set (Space (d + 2))}
    (hKm : MeasurableSet K) (hsub : K ⊆ cube (d + 2)) (i : Fin (d + 2)) (j : Fin (d + 1)) :
    Measurable (fun p : ℝ × ℝ => pairRetained K i j p.1 p.2) := by
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j
  let g : (ℝ × ℝ) × Space d → ℝ := fun q =>
    (Set.univ ×ˢ cube d).indicator
      (fun r : (ℝ × ℝ) × Space d => K.indicator (fun _ => (1 : ℝ))
        (e1.symm (r.1.1, e2.symm (r.1.2, r.2)))) q
  have hgm : Measurable g := by
    have hcomp : Measurable (fun r : (ℝ × ℝ) × Space d =>
        e1.symm (r.1.1, e2.symm (r.1.2, r.2))) :=
      e1.symm.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
        (e2.symm.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    exact ((measurable_const.indicator hKm).comp hcomp).indicator
      (MeasurableSet.univ.prod (Witnesses.cube_symmBody d).compact.isClosed.measurableSet)
  have heq : (fun p : ℝ × ℝ => pairRetained K i j p.1 p.2) = fun p => (∫ z : Space d, g (p, z)) / (2 : ℝ) ^ d := by
    ext ⟨s, t⟩
    simp only [pairRetained, g]
    have h1 : (fun z : Space d => (Set.univ ×ˢ cube d).indicator
        (fun r : (ℝ × ℝ) × Space d => K.indicator (fun _ => (1 : ℝ))
          (e1.symm (r.1.1, e2.symm (r.1.2, r.2)))) ((s, t), z)) =
        (cube d).indicator (fun z => (slice2 K i j s t).indicator (fun _ => (1 : ℝ)) z) := by
      ext z; by_cases hz : z ∈ cube d
      · rw [indicator_of_mem hz, indicator_of_mem (⟨trivial, hz⟩ : ((s, t), z) ∈ Set.univ ×ˢ cube d)]
        change K.indicator (fun _ => (1 : ℝ)) (i.insertNth s (j.insertNth t z)) =
          (slice2 K i j s t).indicator (fun _ => (1 : ℝ)) z
        by_cases hK : i.insertNth s (j.insertNth t z) ∈ K
        · have hmem : z ∈ slice2 K i j s t := hK
          rw [indicator_of_mem hK, indicator_of_mem hmem]
        · have hmem : z ∉ slice2 K i j s t := hK
          rw [indicator_of_notMem hK, indicator_of_notMem hmem]
      · rw [indicator_of_notMem hz, indicator_of_notMem (fun h : ((s, t), z) ∈ Set.univ ×ˢ cube d => hz h.2)]
    rw [h1, integral_indicator (Witnesses.cube_symmBody d).compact.isClosed.measurableSet]
    have hSm : MeasurableSet (slice2 K i j s t) := by
      have hsub1 : MeasurableSet (sliceInCube K i s) := by
        rw [sliceInCube_eq_piFinSuccAbove]
        exact (e1.symm.measurable.comp (measurable_const.prodMk measurable_id)) hKm
      rw [slice2, sliceInCube_eq_piFinSuccAbove]
      exact (e2.symm.measurable.comp (measurable_const.prodMk measurable_id)) hsub1
    have hsub2 : slice2 K i j s t ⊆ cube d :=
      sliceInCube_subset_cube (sliceInCube_subset_cube hsub i s) j t
    rw [integral_indicator hSm, Measure.restrict_restrict hSm, inter_eq_left.mpr hsub2,
      setIntegral_const, smul_eq_mul, mul_one]; rfl
  rw [heq]
  exact (hgm.stronglyMeasurable.integral_prod_right'.measurable).div_const _

lemma pairRetained_bounds {d : ℕ} {K : Set (Space (d + 2))} (hsub : K ⊆ cube (d + 2))
    (i : Fin (d + 2)) (j : Fin (d + 1)) (s t : ℝ) :
    0 ≤ pairRetained K i j s t ∧ pairRetained K i j s t ≤ 1 :=
  ⟨volFrac_nonneg _, volFrac_le_one (sliceInCube_subset_cube (sliceInCube_subset_cube hsub i s) j t)⟩

lemma integral_pairRetained_snd {d : ℕ} {K : Set (Space (d + 2))}
    (hKm : MeasurableSet K) (hsub : K ⊆ cube (d + 2)) (i : Fin (d + 2)) (j : Fin (d + 1)) (s : ℝ) :
    (∫ t, pairRetained K i j s t ∂Inputs.unifInterval) = volFrac (sliceInCube K i s) := by
  have hSm : MeasurableSet (sliceInCube K i s) := by
    rw [sliceInCube_eq_piFinSuccAbove]
    exact ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurable.comp
      (measurable_const.prodMk measurable_id)) hKm
  exact (volFrac_eq_integral_slice hSm (sliceInCube_subset_cube hsub i s) j).symm

def pairIdx {d : ℕ} (i k : Fin (d + 2)) (h : i ≠ k) : Fin (d + 1) :=
  Classical.choose (Fin.exists_succAbove_eq (Ne.symm h))

lemma pairIdx_spec {d : ℕ} (i k : Fin (d + 2)) (h : i ≠ k) :
    i.succAbove (pairIdx i k h) = k :=
  Classical.choose_spec (Fin.exists_succAbove_eq (Ne.symm h))

def pairMissing {d : ℕ} (K : Set (Space (d + 2))) (i k : Fin (d + 2)) (h : i ≠ k)
    (s t : ℝ) : ℝ :=
  1 - pairRetained K i (pairIdx i k h) s t

def pairProj {d : ℕ} (K : Set (Space (d + 2))) (i k : Fin (d + 2)) (h : i ≠ k)
    (s t : ℝ) : ℝ :=
  pairMissing K i k h s t - (1 - volFrac (sliceInCube K i s)) -
    (1 - volFrac (sliceInCube K k t)) + missingFrac K

lemma pairMissing_symm {d : ℕ} {K : Set (Space (d + 2))} (hKm : MeasurableSet K)
    (i k : Fin (d + 2)) (h : i ≠ k) (s t : ℝ) :
    pairMissing K i k h s t = pairMissing K k i (Ne.symm h) t s := by
  unfold pairMissing pairRetained
  have h1 := slice2_symm_volFrac hKm i (pairIdx i k h) (pairIdx k i (Ne.symm h))
    (by rw [pairIdx_spec i k h, pairIdx_spec k i (Ne.symm h)]) s t
  rw [pairIdx_spec i k h] at h1
  rw [h1]

lemma pairProj_symm {d : ℕ} {K : Set (Space (d + 2))} (hKm : MeasurableSet K)
    (i k : Fin (d + 2)) (h : i ≠ k) (s t : ℝ) :
    pairProj K i k h s t = pairProj K k i (Ne.symm h) t s := by
  unfold pairProj; rw [pairMissing_symm hKm i k h s t]; ring

lemma pairProj_meas_pair {d : ℕ} {K : Set (Space (d + 2))} (hKm : MeasurableSet K)
    (hsub : K ⊆ cube (d + 2)) (i k : Fin (d + 2)) (h : i ≠ k) :
    Measurable (fun q : ℝ × ℝ => pairProj K i k h q.1 q.2) := by
  have h1 : Measurable (fun q : ℝ × ℝ => pairMissing K i k h q.1 q.2) :=
    measurable_const.sub (measurable_pairRetained hKm hsub i (pairIdx i k h))
  have h2 : Measurable (fun s => 1 - volFrac (sliceInCube K i s)) :=
    measurable_const.sub (measurable_volFrac_slice hKm hsub i)
  have h3 : Measurable (fun t => 1 - volFrac (sliceInCube K k t)) :=
    measurable_const.sub (measurable_volFrac_slice hKm hsub k)
  exact ((h1.sub (h2.comp measurable_fst)).sub (h3.comp measurable_snd)).add measurable_const

lemma pairProj_meas_snd {d : ℕ} {K : Set (Space (d + 2))} (hKm : MeasurableSet K)
    (hsub : K ⊆ cube (d + 2)) (i k : Fin (d + 2)) (h : i ≠ k) (s : ℝ) :
    Measurable (fun t : ℝ => pairProj K i k h s t) := by
  have hm : Measurable (fun t : ℝ => (s, t)) := measurable_const.prodMk measurable_id
  have hcomp : (fun t : ℝ => pairProj K i k h s t) = (fun q : ℝ × ℝ => pairProj K i k h q.1 q.2) ∘ (fun t : ℝ => (s, t)) := rfl
  rw [hcomp]
  exact (pairProj_meas_pair hKm hsub i k h).comp hm

lemma pairProj_meas_coord {d : ℕ} {K : Set (Space (d + 2))} (hKm : MeasurableSet K)
    (hsub : K ⊆ cube (d + 2)) (i k : Fin (d + 2)) (h : i ≠ k) :
    Measurable (fun x : Space (d + 2) => pairProj K i k h (x i) (x k)) := by
  have hm : Measurable (fun x : Space (d + 2) => (x i, x k)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply k)
  have hcomp : (fun x : Space (d + 2) => pairProj K i k h (x i) (x k)) =
      (fun q : ℝ × ℝ => pairProj K i k h q.1 q.2) ∘ (fun x : Space (d + 2) => (x i, x k)) := rfl
  rw [hcomp]
  exact (pairProj_meas_pair hKm hsub i k h).comp hm

lemma pairMissing_meas_snd {d : ℕ} {K : Set (Space (d + 2))} (hKm : MeasurableSet K)
    (hsub : K ⊆ cube (d + 2)) (i k : Fin (d + 2)) (h : i ≠ k) (s : ℝ) :
    Measurable (fun t : ℝ => pairMissing K i k h s t) := by
  have hm : Measurable (fun t : ℝ => (s, t)) := measurable_const.prodMk measurable_id
  have hcomp : (fun t : ℝ => pairRetained K i (pairIdx i k h) s t) =
      (fun p : ℝ × ℝ => pairRetained K i (pairIdx i k h) p.1 p.2) ∘ (fun t : ℝ => (s, t)) := rfl
  have hpr : Measurable (fun t : ℝ => pairRetained K i (pairIdx i k h) s t) := by
    rw [hcomp]; exact (measurable_pairRetained hKm hsub i (pairIdx i k h)).comp hm
  have hpm : (fun t : ℝ => pairMissing K i k h s t) = fun t => 1 - pairRetained K i (pairIdx i k h) s t := rfl
  rw [hpm]
  exact measurable_const.sub hpr

lemma pairProj_bd {d : ℕ} {K : Set (Space (d + 2))} (hsub : K ⊆ cube (d + 2))
    (i k : Fin (d + 2)) (h : i ≠ k) (s t : ℝ) :
    |pairProj K i k h s t| ≤ 4 := by
  have h1 := pairRetained_bounds hsub i (pairIdx i k h) s t
  have h2 := volFrac_nonneg (sliceInCube K i s)
  have h3 := volFrac_le_one (sliceInCube_subset_cube hsub i s)
  have h4 := volFrac_nonneg (sliceInCube K k t)
  have h5 := volFrac_le_one (sliceInCube_subset_cube hsub k t)
  have h6 := volFrac_nonneg K
  have h7 := volFrac_le_one hsub
  unfold pairProj pairMissing missingFrac
  rw [abs_le]; constructor <;> linarith

lemma pairProj_integral_snd {d : ℕ} {K : Set (Space (d + 2))} (hKm : MeasurableSet K)
    (hsub : K ⊆ cube (d + 2)) (i k : Fin (d + 2)) (h : i ≠ k) (s : ℝ) :
    (∫ t, pairProj K i k h s t ∂Inputs.unifInterval) = 0 := by
  have := unifInterval_isProbabilityMeasure
  have hpm : Measurable (fun t : ℝ => pairRetained K i (pairIdx i k h) s t) := by
    have hm : Measurable (fun t : ℝ => (s, t)) := measurable_const.prodMk measurable_id
    have hcomp : (fun t : ℝ => pairRetained K i (pairIdx i k h) s t) =
        (fun p : ℝ × ℝ => pairRetained K i (pairIdx i k h) p.1 p.2) ∘ (fun t : ℝ => (s, t)) := rfl
    rw [hcomp]; exact (measurable_pairRetained hKm hsub i (pairIdx i k h)).comp hm
  have h1 : Integrable (fun t => pairMissing K i k h s t) Inputs.unifInterval :=
    Integrable.of_bound (pairMissing_meas_snd hKm hsub i k h s).aestronglyMeasurable 1 (Eventually.of_forall fun t => by
      unfold pairMissing; rw [Real.norm_eq_abs, abs_le]; constructor <;>
        linarith [(pairRetained_bounds hsub i (pairIdx i k h) s t).1, (pairRetained_bounds hsub i (pairIdx i k h) s t).2])
  have hq : Integrable (fun t => volFrac (sliceInCube K k t)) Inputs.unifInterval :=
    Integrable.of_bound (measurable_volFrac_slice hKm hsub k).aestronglyMeasurable 1 (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (volFrac_nonneg _)]; exact volFrac_le_one (sliceInCube_subset_cube hsub k t))
  have h2 : Integrable (fun t => 1 - volFrac (sliceInCube K k t)) Inputs.unifInterval :=
    (integrable_const 1).sub hq
  have h12 : Integrable (fun t => pairMissing K i k h s t - (1 - volFrac (sliceInCube K i s))) Inputs.unifInterval :=
    h1.sub (integrable_const _)
  have h123 : Integrable (fun t => pairMissing K i k h s t - (1 - volFrac (sliceInCube K i s)) -
      (1 - volFrac (sliceInCube K k t))) Inputs.unifInterval := h12.sub h2
  have hpm_val : (∫ t, pairMissing K i k h s t ∂Inputs.unifInterval) = 1 - volFrac (sliceInCube K i s) := by
    unfold pairMissing
    rw [integral_sub (integrable_const 1) (Integrable.of_bound hpm.aestronglyMeasurable 1 (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pairRetained_bounds hsub i _ s t).1]
      exact (pairRetained_bounds hsub i _ s t).2)),
      integral_unifInterval_one, integral_pairRetained_snd hKm hsub i (pairIdx i k h) s]
  have hq_val : (∫ t, (1 - volFrac (sliceInCube K k t)) ∂Inputs.unifInterval) = missingFrac K := by
    rw [integral_sub (integrable_const 1) hq, integral_unifInterval_one,
      ← volFrac_eq_integral_slice hKm hsub k]; rfl
  unfold pairProj
  rw [integral_add h123 (integrable_const _), integral_sub h12 h2, integral_sub h1 (integrable_const _),
    hpm_val, hq_val]
  have huniv : Inputs.unifInterval.real Set.univ = 1 := by simp [Measure.real]
  simp [huniv]

lemma pairProj_integral_fst {d : ℕ} {K : Set (Space (d + 2))} (hKm : MeasurableSet K)
    (hsub : K ⊆ cube (d + 2)) (i k : Fin (d + 2)) (h : i ≠ k) (t : ℝ) :
    (∫ s, pairProj K i k h s t ∂Inputs.unifInterval) = 0 := by
  simp_rw [pairProj_symm hKm i k h _ t]
  exact pairProj_integral_snd hKm hsub k i (Ne.symm h) t

lemma missing_centered_sq_le {n : ℕ} {K : Set (Space n)} (hKm : MeasurableSet K)
    (hsub : K ⊆ cube n) :
    (∫ x, (Kᶜ.indicator (fun _ => (1 : ℝ)) x - missingFrac K) ^ 2 ∂(cubeProb n)) ≤ missingFrac K := by
  have := cubeProb_isProbabilityMeasure n
  let M : Space n → ℝ := Kᶜ.indicator (fun _ => (1 : ℝ))
  let a : ℝ := missingFrac K
  have hM_int : Integrable M (cubeProb n) := (integrable_const 1).indicator hKm.compl
  have hK_int : Integrable (K.indicator (fun _ : Space n => (1 : ℝ))) (cubeProb n) :=
    (integrable_const 1).indicator hKm
  have hM_mean : (∫ x, M x ∂(cubeProb n)) = a := by
    have hadd : (∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb n)) + (∫ x, M x ∂(cubeProb n)) = 1 := by
      rw [← integral_add hK_int hM_int]
      have h1 : (fun x : Space n => K.indicator (fun _ => (1 : ℝ)) x + M x) = fun _ => 1 := by
        ext x; by_cases hx : x ∈ K <;> simp [M, hx]
      rw [h1]; simp
    have hK_val : (∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb n)) = volFrac K := by
      rw [integral_indicator hKm, setIntegral_const, smul_eq_mul, mul_one]
      unfold Measure.real cubeProb volFrac vol
      rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
        inter_eq_left.mpr hsub, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]; rfl
    dsimp only [a]; unfold missingFrac; linarith
  have hM2 : ∀ x, (M x) ^ 2 = M x := fun x => by by_cases hx : x ∈ Kᶜ <;> simp [M, hx]
  have hrew : (fun x => (M x - a) ^ 2) = fun x => (M x - (2 * a) * M x) + a ^ 2 := by
    ext x; have := hM2 x; nlinarith
  have h12 : Integrable (fun x => M x - (2 * a) * M x) (cubeProb n) := hM_int.sub (hM_int.const_mul _)
  change (∫ x, (M x - a) ^ 2 ∂(cubeProb n)) ≤ a
  rw [hrew, integral_add h12 (integrable_const _), integral_sub hM_int (hM_int.const_mul _),
    integral_const_mul, hM_mean, integral_const, smul_eq_mul]
  have huniv : (cubeProb n).real Set.univ = 1 := by simp [Measure.real]
  rw [huniv, one_mul]; nlinarith [sq_nonneg a]

lemma efron_stein_var_r {d : ℕ} {K : Set (Space (d + 2))} (hKm : MeasurableSet K)
    (hsub : K ⊆ cube (d + 2)) :
    (∑ i : Fin (d + 2), ∫ t, ((1 - volFrac (sliceInCube K i t)) - missingFrac K) ^ 2 ∂Inputs.unifInterval) ≤
      missingFrac K := by
  have := unifInterval_isProbabilityMeasure
  have := cubeProb_isProbabilityMeasure (d + 2)
  let a := missingFrac K
  let M : Space (d + 2) → ℝ := Kᶜ.indicator (fun _ => (1 : ℝ))
  let r : Fin (d + 2) → ℝ → ℝ := fun i t => 1 - volFrac (sliceInCube K i t)
  let G1 : Fin (d + 2) → Space (d + 2) → ℝ := fun i x => r i (x i) - a
  have hM_meas : Measurable M := measurable_const.indicator hKm.compl
  have hr_meas : ∀ i, Measurable (r i) := fun i => measurable_const.sub (measurable_volFrac_slice hKm hsub i)
  have hG1_m : ∀ i, Measurable (G1 i) := fun i => ((hr_meas i).comp (measurable_pi_apply i)).sub measurable_const
  have ha_bd : 0 ≤ a ∧ a ≤ 1 := ⟨by unfold a missingFrac; linarith [volFrac_le_one hsub],
    by unfold a missingFrac; linarith [volFrac_nonneg K]⟩
  have hr_bd : ∀ i t, |r i t| ≤ 1 := fun i t => by
    rw [abs_le]; constructor <;> linarith [volFrac_nonneg (sliceInCube K i t), volFrac_le_one (sliceInCube_subset_cube hsub i t)]
  have hG1_bd : ∀ i x, |G1 i x| ≤ 2 := fun i x => by
    have := abs_le.mp (hr_bd i (x i)); rw [abs_le]; constructor <;> linarith [ha_bd.1, ha_bd.2]
  have hMa_bd : ∀ x, |M x - a| ≤ 2 := fun x => by
    by_cases hx : x ∈ Kᶜ <;> simp [M, hx] <;> rw [abs_le] <;> constructor <;> linarith [ha_bd.1, ha_bd.2]
  have hr_mean : ∀ i, (∫ t, r i t ∂Inputs.unifInterval) = a := fun i => by
    dsimp only [r, a]; unfold missingFrac
    rw [integral_sub (integrable_const 1) (Integrable.of_bound (measurable_volFrac_slice hKm hsub i).aestronglyMeasurable 1
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (volFrac_nonneg _)]; exact volFrac_le_one (sliceInCube_subset_cube hsub i t))),
      integral_unifInterval_one, ← volFrac_eq_integral_slice hKm hsub i]
  have hG1_sq_eq : ∀ i : Fin (d + 2),
      (∫ x, (G1 i x) ^ 2 ∂(cubeProb (d + 2))) = ∫ t, (r i t - a) ^ 2 ∂Inputs.unifInterval := by
    intro i
    have hint : Integrable (fun x : Space (d + 2) => (G1 i x) ^ 2) (cubeProb (d + 2)) :=
      Integrable.of_bound ((hG1_m i).pow_const 2).aestronglyMeasurable 4 (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; have := hG1_bd i x; nlinarith [sq_abs (G1 i x), abs_nonneg (G1 i x)])
    rw [cubeProb_fubini_slice i _ hint]
    congr 1; ext t
    have := cubeProb_isProbabilityMeasure (d + 1)
    simp [G1]
  have hbes : (∑ i : Fin (d + 2), ∫ x, (G1 i x) ^ 2 ∂(cubeProb (d + 2))) ≤
      ∫ x, (M x - a) ^ 2 ∂(cubeProb (d + 2)) := by
    refine bessel_orthogonal_cubeProb Finset.univ (fun x => M x - a) G1
      (Integrable.of_bound (hM_meas.sub measurable_const).aestronglyMeasurable 2 (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using hMa_bd x))
      (Integrable.of_bound ((hM_meas.sub measurable_const).pow_const 2).aestronglyMeasurable 4 (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; have := hMa_bd x; nlinarith [sq_abs (M x - a), abs_nonneg (M x - a)]))
      (fun i _ => Integrable.of_bound (hG1_m i).aestronglyMeasurable 2 (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using hG1_bd i x))
      (fun i _ => Integrable.of_bound ((hG1_m i).pow_const 2).aestronglyMeasurable 4 (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; have := hG1_bd i x; nlinarith [sq_abs (G1 i x), abs_nonneg (G1 i x)]))
      (fun i _ => Integrable.of_bound ((hM_meas.sub measurable_const).mul (hG1_m i)).aestronglyMeasurable 4 (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hMa_bd x) (hG1_bd i x) (abs_nonneg _) (by norm_num) |>.trans (by norm_num)))
      (fun i _ j _ => Integrable.of_bound ((hG1_m i).mul (hG1_m j)).aestronglyMeasurable 4 (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hG1_bd i x) (hG1_bd j x) (abs_nonneg _) (by norm_num) |>.trans (by norm_num)))
      (fun i _ j _ hij => by
        have hint : Integrable (fun x : Space (d + 2) => G1 i x * G1 j x) (cubeProb (d + 2)) :=
          Integrable.of_bound ((hG1_m i).mul (hG1_m j)).aestronglyMeasurable 4 (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hG1_bd i x) (hG1_bd j x) (abs_nonneg _) (by norm_num) |>.trans (by norm_num))
        rw [integral_cubeProb_fubini_symm i _ hint]
        have h0 : ∀ y : Space (d + 1), (∫ t, G1 i (i.insertNth t y) * G1 j (i.insertNth t y) ∂Inputs.unifInterval) = 0 := by
          intro y
          obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
          have hrew : (fun t => G1 i (i.insertNth t y) * G1 (i.succAbove j') (i.insertNth t y)) =
              fun t => (r i t - a) * (r (i.succAbove j') (y j') - a) := by
            ext t; simp [G1, Fin.insertNth_apply_succAbove]
          rw [hrew, integral_mul_const, integral_sub
            (Integrable.of_bound (hr_meas i).aestronglyMeasurable 1 (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hr_bd i t))
            (integrable_const a), hr_mean i, integral_const, smul_eq_mul]
          have huniv : Inputs.unifInterval.real Set.univ = 1 := by simp [Measure.real]
          rw [huniv, one_mul, sub_self, zero_mul]
        simp [h0])
      (fun i _ => by
        have hint : Integrable (fun x : Space (d + 2) => (M x - a) * G1 i x) (cubeProb (d + 2)) :=
          Integrable.of_bound ((hM_meas.sub measurable_const).mul (hG1_m i)).aestronglyMeasurable 4 (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hMa_bd x) (hG1_bd i x) (abs_nonneg _) (by norm_num) |>.trans (by norm_num))
        rw [cubeProb_fubini_slice i _ hint, hG1_sq_eq i]
        congr 1; ext t
        have := cubeProb_isProbabilityMeasure (d + 1)
        have hrew : (fun y : Space (d + 1) => (M (i.insertNth t y) - a) * G1 i (i.insertNth t y)) =
            fun y => (M (i.insertNth t y) - a) * (r i t - a) := by ext y; simp [G1]
        have hSm : MeasurableSet (sliceInCube K i t) := by
          rw [sliceInCube_eq_piFinSuccAbove]
          exact ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurable.comp
            (measurable_const.prodMk measurable_id)) hKm
        have hM_fun : (fun y : Space (d + 1) => M (i.insertNth t y) - a) =
            fun y => (1 - a) - (sliceInCube K i t).indicator (fun _ => (1 : ℝ)) y := by
          ext y; by_cases hy : i.insertNth t y ∈ K
          · have hmem : y ∈ sliceInCube K i t := hy; simp [M, hy, indicator_of_mem hmem]
          · have hmem : y ∉ sliceInCube K i t := hy; simp [M, hy, indicator_of_notMem hmem]
        have hv : (∫ y, (sliceInCube K i t).indicator (fun _ => (1 : ℝ)) y ∂(cubeProb (d + 1))) =
            volFrac (sliceInCube K i t) := by
          rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_one]
          unfold Measure.real cubeProb volFrac vol
          rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody (d + 1)).compact.isClosed.measurableSet,
            inter_eq_left.mpr (sliceInCube_subset_cube hsub i t), smul_eq_mul, ENNReal.toReal_mul,
            ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]; rfl
        rw [hrew, integral_mul_const, hM_fun, integral_sub (integrable_const _) ((integrable_const 1).indicator hSm), hv]
        have huniv : (cubeProb (d + 1)).real Set.univ = 1 := by simp [Measure.real]
        simp only [integral_const, smul_eq_mul, huniv, one_mul, r]
        ring)
  have hG1_sq_eq' : ∀ i : Fin (d + 2),
      (∫ x, (G1 i x) ^ 2 ∂(cubeProb (d + 2))) = ∫ t, ((1 - volFrac (sliceInCube K i t)) - missingFrac K) ^ 2 ∂Inputs.unifInterval :=
    hG1_sq_eq
  simp_rw [← hG1_sq_eq']
  exact hbes.trans (missing_centered_sq_le hKm hsub)

set_option maxHeartbeats 400000 in
lemma efron_stein_pair_bessel {d : ℕ} {K : Set (Space (d + 2))} (hKm : MeasurableSet K)
    (hsub : K ⊆ cube (d + 2)) :
    (∑ i : Fin (d + 2), ∑ j : Fin (d + 1),
      ∫ x, (pairProj K i (i.succAbove j) (i.succAbove_ne j).symm (x i) (x (i.succAbove j))) ^ 2 ∂(cubeProb (d + 2))) ≤
      2 * missingFrac K := by
  have := unifInterval_isProbabilityMeasure
  have := cubeProb_isProbabilityMeasure (d + 2)
  let a := missingFrac K
  let M : Space (d + 2) → ℝ := Kᶜ.indicator (fun _ => (1 : ℝ))
  have hM_meas : Measurable M := measurable_const.indicator hKm.compl
  have ha_bd : 0 ≤ a ∧ a ≤ 1 := ⟨by unfold a missingFrac; linarith [volFrac_le_one hsub],
    by unfold a missingFrac; linarith [volFrac_nonneg K]⟩
  have hMa_bd : ∀ x, |M x - a| ≤ 2 := fun x => by
    by_cases hx : x ∈ Kᶜ <;> simp [M, hx] <;> rw [abs_le] <;> constructor <;> linarith [ha_bd.1, ha_bd.2]
  let pairs : Finset (Fin (d + 2) × Fin (d + 2)) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 < p.2
  let G2 : (Fin (d + 2) × Fin (d + 2)) → Space (d + 2) → ℝ := fun p x =>
    if h : p.1 ≠ p.2 then pairProj K p.1 p.2 h (x p.1) (x p.2) else 0
  have hG2_m : ∀ p, Measurable (G2 p) := fun p => by
    by_cases h : p.1 ≠ p.2
    · have heq : G2 p = fun x => pairProj K p.1 p.2 h (x p.1) (x p.2) := by ext x; simp [G2, h]
      rw [heq]; exact pairProj_meas_coord hKm hsub p.1 p.2 h
    · have heq : G2 p = fun _ => 0 := by ext x; simp [G2, h]
      rw [heq]; exact measurable_const
  have hG2_bd : ∀ p x, |G2 p x| ≤ 4 := fun p x => by
    dsimp only [G2]; split_ifs with h
    · exact pairProj_bd hsub p.1 p.2 h (x p.1) (x p.2)
    · norm_num
  have hMa_meas : Measurable (fun x : Space (d + 2) => M x - a) := hM_meas.sub measurable_const
  have hMa2_meas : Measurable (fun x : Space (d + 2) => (M x - a) ^ 2) := hMa_meas.pow_const 2
  have hsum_pairs : (∑ p ∈ pairs, ∫ x, (G2 p x) ^ 2 ∂(cubeProb (d + 2))) ≤ a := by
    refine (bessel_orthogonal_cubeProb pairs (fun x => M x - a) G2
      (Integrable.of_bound hMa_meas.aestronglyMeasurable 2 (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using hMa_bd x))
      (Integrable.of_bound hMa2_meas.aestronglyMeasurable 4 (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hMa_bd x) 2).trans (by norm_num)))
      (fun p _ => Integrable.of_bound (hG2_m p).aestronglyMeasurable 4 (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using hG2_bd p x))
      (fun p _ => Integrable.of_bound ((hG2_m p).pow_const 2).aestronglyMeasurable 16 (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hG2_bd p x) 2).trans (by norm_num)))
      (fun p _ => Integrable.of_bound (hMa_meas.mul (hG2_m p)).aestronglyMeasurable 8 (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hMa_bd x) (hG2_bd p x) (abs_nonneg _) (by norm_num) |>.trans (by norm_num)))
      (fun p _ q _ => Integrable.of_bound ((hG2_m p).mul (hG2_m q)).aestronglyMeasurable 16 (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hG2_bd p x) (hG2_bd q x) (abs_nonneg _) (by norm_num) |>.trans (by norm_num)))
      (fun p hp q hq hpq => ?_)
      (fun p hp => ?_)).trans (missing_centered_sq_le hKm hsub)
    · have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      have hex_coord : (p.1 ≠ q.1 ∧ p.1 ≠ q.2) ∨ (p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∨
          (q.1 ≠ p.1 ∧ q.1 ≠ p.2) ∨ (q.2 ≠ p.1 ∧ q.2 ≠ p.2) := by
        by_contra hall; push Not at hall
        rcases hall with ⟨h1, h2, h3, h4⟩
        by_cases h11 : p.1 = q.1
        · have h22 : p.2 ≠ q.2 := fun h => hpq (Prod.ext h11 h)
          by_cases h21 : p.2 = q.1
          · exact lt_irrefl p.1 (by omega)
          · exact h22 (h2 h21)
        · have h12 : p.1 = q.2 := h1 h11
          have h21 : p.2 ≠ q.1 := fun h => lt_asymm hp_lt (by omega)
          have h22 : p.2 = q.2 := h2 h21
          exact lt_irrefl p.1 (by omega)
      have hkill : ∀ (a1 a2 b1 b2 : Fin (d + 2)) (ha : a1 ≠ a2) (hb : b1 ≠ b2),
          a1 ≠ b1 → a1 ≠ b2 →
          (∫ x, pairProj K a1 a2 ha (x a1) (x a2) * pairProj K b1 b2 hb (x b1) (x b2) ∂(cubeProb (d + 2))) = 0 := by
        intro a1 a2 b1 b2 ha hb hne1 hne2
        have hint : Integrable (fun x : Space (d + 2) =>
            pairProj K a1 a2 ha (x a1) (x a2) * pairProj K b1 b2 hb (x b1) (x b2)) (cubeProb (d + 2)) :=
          Integrable.of_bound
            ((pairProj_meas_coord hKm hsub a1 a2 ha).mul
             (pairProj_meas_coord hKm hsub b1 b2 hb)).aestronglyMeasurable
            16 (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (pairProj_bd hsub a1 a2 ha _ _) (pairProj_bd hsub b1 b2 hb _ _) (abs_nonneg _) (by norm_num) |>.trans (by norm_num))
        rw [integral_cubeProb_fubini_symm a1 _ hint]
        have h0 : ∀ y : Space (d + 1),
            (∫ t, pairProj K a1 a2 ha (Fin.insertNth (α := fun _ => ℝ) a1 t y a1) (Fin.insertNth (α := fun _ => ℝ) a1 t y a2) *
              pairProj K b1 b2 hb (Fin.insertNth (α := fun _ => ℝ) a1 t y b1) (Fin.insertNth (α := fun _ => ℝ) a1 t y b2) ∂Inputs.unifInterval) = 0 := by
          intro y
          obtain ⟨j2, hj2⟩ := Fin.exists_succAbove_eq (Ne.symm ha)
          obtain ⟨jb1, hjb1⟩ := Fin.exists_succAbove_eq (Ne.symm hne1)
          obtain ⟨jb2, hjb2⟩ := Fin.exists_succAbove_eq (Ne.symm hne2)
          have hrew : (fun t => pairProj K a1 a2 ha (Fin.insertNth (α := fun _ => ℝ) a1 t y a1) (Fin.insertNth (α := fun _ => ℝ) a1 t y a2) *
              pairProj K b1 b2 hb (Fin.insertNth (α := fun _ => ℝ) a1 t y b1) (Fin.insertNth (α := fun _ => ℝ) a1 t y b2)) =
              fun t => pairProj K a1 a2 ha t (y j2) * pairProj K b1 b2 hb (y jb1) (y jb2) := by
            ext t
            have h1 : Fin.insertNth (α := fun _ => ℝ) a1 t y a1 = t := Fin.insertNth_apply_same _ _ _
            have h2 : Fin.insertNth (α := fun _ => ℝ) a1 t y a2 = y j2 := by rw [← hj2, Fin.insertNth_apply_succAbove]
            have h3 : Fin.insertNth (α := fun _ => ℝ) a1 t y b1 = y jb1 := by rw [← hjb1, Fin.insertNth_apply_succAbove]
            have h4 : Fin.insertNth (α := fun _ => ℝ) a1 t y b2 = y jb2 := by rw [← hjb2, Fin.insertNth_apply_succAbove]
            rw [h1, h2, h3, h4]
          rw [hrew, integral_mul_const, pairProj_integral_fst hKm hsub a1 a2 ha (y j2), zero_mul]
        simp_rw [h0]; simp
      simp only [G2, dif_pos hp_lt.ne, dif_pos hq_lt.ne]
      rcases hex_coord with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hkill p.1 p.2 q.1 q.2 hp_lt.ne hq_lt.ne h1 h2
      · simp_rw [pairProj_symm hKm p.1 p.2 hp_lt.ne]; exact hkill p.2 p.1 q.1 q.2 hp_lt.ne' hq_lt.ne h1 h2
      · simp_rw [mul_comm (pairProj K p.1 p.2 hp_lt.ne _ _)]; exact hkill q.1 q.2 p.1 p.2 hq_lt.ne hp_lt.ne h1 h2
      · simp_rw [mul_comm (pairProj K p.1 p.2 hp_lt.ne _ _), pairProj_symm hKm q.1 q.2 hq_lt.ne]
        exact hkill q.2 q.1 p.1 p.2 hq_lt.ne' hp_lt.ne h1 h2
    · have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      simp only [G2, dif_pos hp_lt.ne]
      set i := p.1; set k := p.2; have hik : i ≠ k := hp_lt.ne
      set j := pairIdx i k hik
      have hj : i.succAbove j = k := pairIdx_spec i k hik
      have hint_lhs : Integrable (fun x : Space (d + 2) => (M x - a) * pairProj K i k hik (x i) (x k)) (cubeProb (d + 2)) :=
        Integrable.of_bound
          (hMa_meas.mul (pairProj_meas_coord hKm hsub i k hik)).aestronglyMeasurable 8
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hMa_bd x) (pairProj_bd hsub i k hik _ _) (abs_nonneg _) (by norm_num) |>.trans (by norm_num))
      have hint_rhs : Integrable (fun x : Space (d + 2) => (pairProj K i k hik (x i) (x k)) ^ 2) (cubeProb (d + 2)) :=
        Integrable.of_bound
          ((pairProj_meas_coord hKm hsub i k hik).pow_const 2).aestronglyMeasurable 16
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) (pairProj_bd hsub i k hik (x i) (x k)) 2).trans (by norm_num))
      have hlhs : (∫ x, (M x - a) * pairProj K i k hik (x i) (x k) ∂(cubeProb (d + 2))) =
          ∫ s, (∫ t, (pairMissing K i k hik s t - a) * pairProj K i k hik s t ∂Inputs.unifInterval) ∂Inputs.unifInterval := by
        rw [cubeProb_fubini_slice i _ hint_lhs]
        congr 1; ext s
        have := cubeProb_isProbabilityMeasure (d + 1)
        have hF2_int : Integrable (fun y : Space (d + 1) => (M (i.insertNth s y) - a) *
            pairProj K i k hik s (y j)) (cubeProb (d + 1)) := by
          refine Integrable.of_bound ?_ 8 (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hMa_bd _) (pairProj_bd hsub i k hik _ _) (abs_nonneg _) (by norm_num) |>.trans (by norm_num))
          have hcm : Measurable (fun y : Space (d + 1) => Fin.insertNth (α := fun _ => ℝ) i s y) := by
            rw [measurable_pi_iff]; intro u
            by_cases hui : u = i
            · subst hui; simpa using measurable_const
            · obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hui
              simpa [Fin.insertNth_apply_succAbove] using measurable_pi_apply v
          exact (((hM_meas.comp hcm).sub measurable_const).mul
            ((pairProj_meas_snd hKm hsub i k hik s).comp (measurable_pi_apply j))).aestronglyMeasurable
        have hrew : (fun y : Space (d + 1) => (M (Fin.insertNth (α := fun _ => ℝ) i s y) - a) *
            pairProj K i k hik (Fin.insertNth (α := fun _ => ℝ) i s y i) (Fin.insertNth (α := fun _ => ℝ) i s y k)) =
            fun y => (M (Fin.insertNth (α := fun _ => ℝ) i s y) - a) * pairProj K i k hik s (y j) := by
          ext y
          have h1 : Fin.insertNth (α := fun _ => ℝ) i s y i = s := Fin.insertNth_apply_same _ _ _
          have h2 : Fin.insertNth (α := fun _ => ℝ) i s y k = y j := by rw [← hj, Fin.insertNth_apply_succAbove]
          rw [h1, h2]
        rw [hrew, cubeProb_fubini_slice j _ hF2_int]
        congr 1; ext t
        have := cubeProb_isProbabilityMeasure d
        have hrew2 : (fun z : Space d => (M (Fin.insertNth (α := fun _ => ℝ) i s (Fin.insertNth (α := fun _ => ℝ) j t z)) - a) *
            pairProj K i k hik s (Fin.insertNth (α := fun _ => ℝ) j t z j)) =
            fun z => (M (Fin.insertNth (α := fun _ => ℝ) i s (Fin.insertNth (α := fun _ => ℝ) j t z)) - a) * pairProj K i k hik s t := by
          ext z; rw [Fin.insertNth_apply_same]
        rw [hrew2, integral_mul_const]
        congr 1
        have hSm2 : MeasurableSet (slice2 K i j s t) := by
          have hSm1 : MeasurableSet (sliceInCube K i s) := by
            rw [sliceInCube_eq_piFinSuccAbove]
            exact ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurable.comp
              (measurable_const.prodMk measurable_id)) hKm
          rw [slice2, sliceInCube_eq_piFinSuccAbove]
          exact ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm.measurable.comp
            (measurable_const.prodMk measurable_id)) hSm1
        have hM2_fun : (fun z : Space d => M (i.insertNth s (j.insertNth t z)) - a) =
            fun z => (1 - a) - (slice2 K i j s t).indicator (fun _ => (1 : ℝ)) z := by
          ext z; by_cases hz : i.insertNth s (j.insertNth t z) ∈ K
          · have hmem : z ∈ slice2 K i j s t := hz; simp [M, hz, indicator_of_mem hmem]
          · have hmem : z ∉ slice2 K i j s t := hz; simp [M, hz, indicator_of_notMem hmem]
        have hv2 : (∫ z, (slice2 K i j s t).indicator (fun _ => (1 : ℝ)) z ∂(cubeProb d)) =
            pairRetained K i j s t := by
          have hsub2 : slice2 K i j s t ⊆ cube d :=
            sliceInCube_subset_cube (sliceInCube_subset_cube hsub i s) j t
          rw [integral_indicator hSm2, setIntegral_const, smul_eq_mul, mul_one]
          unfold pairRetained Measure.real cubeProb volFrac vol
          rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody d).compact.isClosed.measurableSet,
            inter_eq_left.mpr hsub2,
            smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
            ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]; rfl
        rw [hM2_fun, integral_sub (integrable_const _) ((integrable_const 1).indicator hSm2), hv2]
        have huniv : (cubeProb d).real Set.univ = 1 := by simp [Measure.real]
        simp [huniv, pairMissing, j]; ring
      have hrhs : (∫ x, (pairProj K i k hik (x i) (x k)) ^ 2 ∂(cubeProb (d + 2))) =
          ∫ s, (∫ t, (pairProj K i k hik s t) ^ 2 ∂Inputs.unifInterval) ∂Inputs.unifInterval := by
        rw [cubeProb_fubini_slice i _ hint_rhs]
        congr 1; ext s
        have := cubeProb_isProbabilityMeasure (d + 1)
        have hF2_int : Integrable (fun y : Space (d + 1) => (pairProj K i k hik s (y j)) ^ 2) (cubeProb (d + 1)) :=
          Integrable.of_bound
            (((pairProj_meas_snd hKm hsub i k hik s).comp (measurable_pi_apply j)).pow_const 2).aestronglyMeasurable
            16 (Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact (pow_le_pow_left₀ (abs_nonneg _) (pairProj_bd hsub i k hik s (y j)) 2).trans (by norm_num))
        have hrew : (fun y : Space (d + 1) => (pairProj K i k hik (Fin.insertNth (α := fun _ => ℝ) i s y i) (Fin.insertNth (α := fun _ => ℝ) i s y k)) ^ 2) =
            fun y => (pairProj K i k hik s (y j)) ^ 2 := by
          ext y
          have h1 : Fin.insertNth (α := fun _ => ℝ) i s y i = s := Fin.insertNth_apply_same _ _ _
          have h2 : Fin.insertNth (α := fun _ => ℝ) i s y k = y j := by rw [← hj, Fin.insertNth_apply_succAbove]
          rw [h1, h2]
        rw [hrew, cubeProb_fubini_slice j _ hF2_int]
        congr 1; ext t; have := cubeProb_isProbabilityMeasure d; simp
      rw [hlhs, hrhs]
      let μ2 := Inputs.unifInterval.prod Inputs.unifInterval
      have : IsProbabilityMeasure μ2 := Measure.prod.instIsProbabilityMeasure _ _
      have hA : Integrable (fun q : ℝ × ℝ => (pairMissing K i k hik q.1 q.2 - a) * pairProj K i k hik q.1 q.2) μ2 :=
        Integrable.of_bound (((measurable_const.sub (measurable_pairRetained hKm hsub i j)).sub measurable_const).mul
          (pairProj_meas_pair hKm hsub i k hik)).aestronglyMeasurable 8 (Eventually.of_forall fun q => by
            rw [Real.norm_eq_abs, abs_mul]
            have h1 : |pairMissing K i k hik q.1 q.2 - a| ≤ 2 := by
              unfold pairMissing; rw [abs_le]; constructor <;>
                linarith [(pairRetained_bounds hsub i j q.1 q.2).1, (pairRetained_bounds hsub i j q.1 q.2).2, ha_bd.1, ha_bd.2]
            exact mul_le_mul h1 (pairProj_bd hsub i k hik q.1 q.2) (abs_nonneg _) (by norm_num) |>.trans (by norm_num))
      have hB : Integrable (fun q : ℝ × ℝ => (pairProj K i k hik q.1 q.2) ^ 2) μ2 :=
        Integrable.of_bound ((pairProj_meas_pair hKm hsub i k hik).pow_const 2).aestronglyMeasurable 16 (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (pairProj_bd hsub i k hik q.1 q.2) 2).trans (by norm_num))
      have hC : Integrable (fun q : ℝ × ℝ => ((1 - volFrac (sliceInCube K i q.1)) - 2 * a) * pairProj K i k hik q.1 q.2) μ2 :=
        Integrable.of_bound
          ((((measurable_const.sub (measurable_volFrac_slice hKm hsub i)).comp measurable_fst).sub measurable_const).mul
            (pairProj_meas_pair hKm hsub i k hik)).aestronglyMeasurable 12 (Eventually.of_forall fun q => by
            rw [Real.norm_eq_abs, abs_mul]
            have h1 : |(1 - volFrac (sliceInCube K i q.1)) - 2 * a| ≤ 3 := by
              rw [abs_le]; constructor <;> linarith [volFrac_nonneg (sliceInCube K i q.1),
                volFrac_le_one (sliceInCube_subset_cube hsub i q.1), ha_bd.1, ha_bd.2]
            exact mul_le_mul h1 (pairProj_bd hsub i k hik q.1 q.2) (abs_nonneg _) (by norm_num) |>.trans (by norm_num))
      have hD : Integrable (fun q : ℝ × ℝ => (1 - volFrac (sliceInCube K k q.2)) * pairProj K i k hik q.1 q.2) μ2 :=
        Integrable.of_bound
          (((measurable_const.sub (measurable_volFrac_slice hKm hsub k)).comp measurable_snd).mul
            (pairProj_meas_pair hKm hsub i k hik)).aestronglyMeasurable 4 (Eventually.of_forall fun q => by
            rw [Real.norm_eq_abs, abs_mul]
            have h1 : |1 - volFrac (sliceInCube K k q.2)| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith [volFrac_nonneg (sliceInCube K k q.2),
                volFrac_le_one (sliceInCube_subset_cube hsub k q.2)]
            exact mul_le_mul h1 (pairProj_bd hsub i k hik q.1 q.2) (abs_nonneg _) (by norm_num) |>.trans (by norm_num))
      have hdiff0 : (∫ q, ((pairMissing K i k hik q.1 q.2 - a) * pairProj K i k hik q.1 q.2 -
          (pairProj K i k hik q.1 q.2) ^ 2) ∂μ2) = 0 := by
        have hrew : (fun q : ℝ × ℝ => (pairMissing K i k hik q.1 q.2 - a) * pairProj K i k hik q.1 q.2 -
            (pairProj K i k hik q.1 q.2) ^ 2) =
            fun q => ((1 - volFrac (sliceInCube K i q.1)) - 2 * a) * pairProj K i k hik q.1 q.2 +
              (1 - volFrac (sliceInCube K k q.2)) * pairProj K i k hik q.1 q.2 := by
          ext q; unfold pairProj; dsimp only [a]; ring
        rw [hrew, integral_add hC hD, integral_prod _ hC, integral_prod_symm _ hD]
        have hC0 : ∀ s, (∫ t, ((1 - volFrac (sliceInCube K i s)) - 2 * a) * pairProj K i k hik s t ∂Inputs.unifInterval) = 0 := fun s => by
          rw [integral_const_mul, pairProj_integral_snd hKm hsub i k hik s, mul_zero]
        have hD0 : ∀ t, (∫ s, (1 - volFrac (sliceInCube K k t)) * pairProj K i k hik s t ∂Inputs.unifInterval) = 0 := fun t => by
          rw [integral_const_mul, pairProj_integral_fst hKm hsub i k hik t, mul_zero]
        simp [hC0, hD0]
      rw [integral_sub hA hB, integral_prod _ hA, integral_prod _ hB] at hdiff0
      linarith
  -- Double sum = 2 * ∑_{p ∈ pairs} E[G2 p ^ 2] ≤ 2 * a
  let F_ord : Fin (d + 2) → Fin (d + 2) → ℝ := fun i k =>
    if h : i ≠ k then ∫ x, (pairProj K i k h (x i) (x k)) ^ 2 ∂(cubeProb (d + 2)) else 0
  have hF_symm : ∀ i k, F_ord i k = F_ord k i := fun i k => by
    dsimp only [F_ord]; by_cases h : i = k
    · subst h; simp
    · rw [dif_pos h, dif_pos (Ne.symm h)]; congr 1; ext x; rw [pairProj_symm hKm i k h]
  have hlhs_eq : (∑ i : Fin (d + 2), ∑ j : Fin (d + 1),
      ∫ x, (pairProj K i (i.succAbove j) (i.succAbove_ne j).symm (x i) (x (i.succAbove j))) ^ 2 ∂(cubeProb (d + 2))) =
      ∑ i : Fin (d + 2), ∑ k : Fin (d + 2), F_ord i k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsp := Fin.sum_univ_succAbove (fun k : Fin (d + 2) => F_ord i k) i
    rw [show F_ord i i = 0 by simp [F_ord], zero_add] at hsp
    rw [hsp]; refine Finset.sum_congr rfl fun j _ => by simp [F_ord, (i.succAbove_ne j).symm]
  rw [hlhs_eq, ← Finset.sum_product']
  let pairs_gt : Finset (Fin (d + 2) × Fin (d + 2)) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p => p.2 < p.1
  have hpart : (∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (d + 2) × Fin (d + 2))), F_ord p.1 p.2) =
      (∑ p ∈ pairs, F_ord p.1 p.2) + (∑ p ∈ pairs_gt, F_ord p.1 p.2) := by
    have hdisj : Disjoint pairs pairs_gt := by rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_).symm
    intro p _ hp_not
    simp only [Finset.mem_union, pairs, pairs_gt, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, not_or, not_lt] at hp_not
    have heq : p.1 = p.2 := le_antisymm hp_not.2 hp_not.1
    simp [F_ord, heq]
  have hgt_eq : (∑ p ∈ pairs_gt, F_ord p.1 p.2) = ∑ p ∈ pairs, F_ord p.1 p.2 :=
    Finset.sum_bij (fun p _ => (p.2, p.1))
      (fun p hp => by simp only [pairs, pairs_gt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (fun p1 _ p2 _ h => by cases p1; cases p2; simp at h; exact Prod.ext h.2 h.1)
      (fun p hp => ⟨(p.2, p.1), by simp only [pairs, pairs_gt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
      (fun p _ => hF_symm p.1 p.2)
  have hpairs_eq : (∑ p ∈ pairs, F_ord p.1 p.2) = ∑ p ∈ pairs, ∫ x, (G2 p x) ^ 2 ∂(cubeProb (d + 2)) :=
    Finset.sum_congr rfl fun p hp => by simp [F_ord, G2, (Finset.mem_filter.mp hp).2.ne]
  rw [hpart, hgt_eq, hpairs_eq]; linarith

set_option maxHeartbeats 400000 in
lemma efron_stein_centroid_bound {d : ℕ} {K : Set (Space (d + 2))}
    (hKcl : IsClosed K) (hsub : K ⊆ cube (d + 2))
    (hge : ∀ i : Fin (d + 2), ∀ t ∈ Ioo (-1 : ℝ) 1, (1 / 2 : ℝ) ≤ volFrac (sliceInCube K i t))
    (hsq_m : sqNorm (retainedCentroid K) ≤ 2) :
    (∑ i : Fin (d + 2), ∫ t, volFrac (sliceInCube K i t) *
      sqNorm (fun j : Fin (d + 1) =>
        retainedCentroid (sliceInCube K i t) j - retainedCentroid K (i.succAbove j))
      ∂Inputs.unifInterval) ≤ 16 * missingFrac K := by
  have := unifInterval_isProbabilityMeasure
  have := cubeProb_isProbabilityMeasure (d + 2)
  have hKm : MeasurableSet K := hKcl.measurableSet
  let a := missingFrac K
  let r : Fin (d + 2) → ℝ → ℝ := fun i t => 1 - volFrac (sliceInCube K i t)
  have hr_meas : ∀ i, Measurable (r i) := fun i => measurable_const.sub (measurable_volFrac_slice hKm hsub i)
  have hr_bd : ∀ i t, |r i t| ≤ 1 := fun i t => by
    rw [abs_le]; constructor <;> linarith [volFrac_nonneg (sliceInCube K i t), volFrac_le_one (sliceInCube_subset_cube hsub i t)]
  have ha_bd : 0 ≤ a ∧ a ≤ 1 := ⟨by unfold a missingFrac; linarith [volFrac_le_one hsub],
    by unfold a missingFrac; linarith [volFrac_nonneg K]⟩
  have hsum_var_r := efron_stein_var_r hKm hsub
  have hsum_pair := efron_stein_pair_bessel hKm hsub
  have hterm : ∀ (i : Fin (d + 2)) (j : Fin (d + 1)),
      (∫ t, volFrac (sliceInCube K i t) *
        (retainedCentroid (sliceInCube K i t) j - retainedCentroid K (i.succAbove j)) ^ 2 ∂Inputs.unifInterval) ≤
        4 * (∫ x, (pairProj K i (i.succAbove j) (i.succAbove_ne j).symm (x i) (x (i.succAbove j))) ^ 2 ∂(cubeProb (d + 2))) +
        4 * (retainedCentroid K (i.succAbove j)) ^ 2 * (∫ t, (r i t - a) ^ 2 ∂Inputs.unifInterval) := by
    intro i j
    set k := i.succAbove j
    have hik : i ≠ k := (i.succAbove_ne j).symm
    have hidx : pairIdx i k hik = j := i.succAbove_right_injective (pairIdx_spec i k hik)
    have hident : ∀ t ∈ Ioo (-1 : ℝ) 1,
        volFrac (sliceInCube K i t) * (retainedCentroid (sliceInCube K i t) j - retainedCentroid K k) =
          -(∫ s, s * pairProj K i k hik t s ∂Inputs.unifInterval) + (r i t - a) * retainedCentroid K k := by
      intro t ht
      have hq_pos : 0 < volFrac (sliceInCube K i t) := lt_of_lt_of_le (by norm_num) (hge i t ht)
      have hp_pos : 0 < volFrac K := by
        rw [volFrac_eq_integral_slice hKm hsub 0]
        have hq0_int : Integrable (fun s => volFrac (sliceInCube K 0 s)) Inputs.unifInterval :=
          Integrable.of_bound (measurable_volFrac_slice hKm hsub 0).aestronglyMeasurable 1 (Eventually.of_forall fun s => by
            rw [Real.norm_eq_abs, abs_of_nonneg (volFrac_nonneg _)]; exact volFrac_le_one (sliceInCube_subset_cube hsub 0 s))
        calc (0 : ℝ) < 1 / 2 := by norm_num
          _ = ∫ _s, (1 / 2 : ℝ) ∂Inputs.unifInterval := by simp
          _ ≤ ∫ s, volFrac (sliceInCube K 0 s) ∂Inputs.unifInterval :=
              integral_mono_ae (integrable_const _) hq0_int (ae_unifInterval_mem.mono fun s hs => hge 0 s hs)
      have hid : Integrable (fun s : ℝ => s) Inputs.unifInterval :=
        (integrable_unifInterval_iff _).mpr (continuous_id.continuousOn.integrableOn_compact isCompact_Icc)
      have h1 : volFrac (sliceInCube K i t) * retainedCentroid (sliceInCube K i t) j =
          -(∫ s, s * pairMissing K i k hik t s ∂Inputs.unifInterval) := by
        unfold retainedCentroid; rw [ite_eq_right hq_pos.ne']; field_simp [hq_pos.ne']
        have := cubeProb_isProbabilityMeasure (d + 1)
        have hSm : MeasurableSet (sliceInCube K i t) := by
          rw [sliceInCube_eq_piFinSuccAbove]
          exact ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurable.comp
            (measurable_const.prodMk measurable_id)) hKm
        have hcm := slice_coord_moment_eq hSm (sliceInCube_subset_cube hsub i t) j (fun s => s) continuous_id
        change (∫ y, (sliceInCube K i t).indicator (fun z => z j) y ∂cubeProb (d + 1)) =
          ∫ s, s * pairRetained K i j t s ∂Inputs.unifInterval at hcm
        rw [hcm]
        have hsp : Integrable (fun s => s * pairRetained K i j t s) Inputs.unifInterval :=
          Integrable.of_bound
            (continuous_id.aestronglyMeasurable.mul
              ((measurable_pairRetained hKm hsub i j).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
            1 (ae_unifInterval_mem.mono fun s hs => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pairRetained_bounds hsub i j t s).1]
              have hs1 : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
              nlinarith [abs_nonneg s, (pairRetained_bounds hsub i j t s).1, (pairRetained_bounds hsub i j t s).2])
        have hrew : (fun s => s * pairMissing K i k hik t s) = fun s => s - s * pairRetained K i j t s := by
          ext s; unfold pairMissing; rw [hidx]; ring
        rw [hrew, integral_sub hid hsp, integral_unifInterval_id]; ring
      have h2 : volFrac K * retainedCentroid K k = -(∫ s, s * r k s ∂Inputs.unifInterval) := by
        unfold retainedCentroid; rw [ite_eq_right hp_pos.ne']; field_simp [hp_pos.ne']
        have hcm := slice_coord_moment_eq hKm hsub k (fun s => s) continuous_id
        change (∫ x, K.indicator (fun z => z k) x ∂cubeProb (d + 2)) =
          ∫ s, s * volFrac (sliceInCube K k s) ∂Inputs.unifInterval at hcm
        rw [hcm]
        have hsq : Integrable (fun s => s * volFrac (sliceInCube K k s)) Inputs.unifInterval :=
          Integrable.of_bound
            (continuous_id.aestronglyMeasurable.mul (measurable_volFrac_slice hKm hsub k).aestronglyMeasurable)
            1 (ae_unifInterval_mem.mono fun s hs => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (volFrac_nonneg _)]
              have hs1 : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
              nlinarith [abs_nonneg s, volFrac_nonneg (sliceInCube K k s), volFrac_le_one (sliceInCube_subset_cube hsub k s)])
        have hrew : (fun s => s * r k s) = fun s => s - s * volFrac (sliceInCube K k s) := by ext s; dsimp only [r]; ring
        rw [hrew, integral_sub hid hsq, integral_unifInterval_id]; ring
      have h3 : (∫ s, s * pairProj K i k hik t s ∂Inputs.unifInterval) =
          (∫ s, s * pairMissing K i k hik t s ∂Inputs.unifInterval) - (∫ s, s * r k s ∂Inputs.unifInterval) := by
        have hA : Integrable (fun s => s * pairMissing K i k hik t s) Inputs.unifInterval :=
          Integrable.of_bound
            (continuous_id.aestronglyMeasurable.mul
              ((measurable_const.sub ((measurable_pairRetained hKm hsub i (pairIdx i k hik)).comp
                (measurable_const.prodMk measurable_id))).aestronglyMeasurable)) 1
            (ae_unifInterval_mem.mono fun s hs => by
              rw [Real.norm_eq_abs, abs_mul]
              have hs1 : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
              have hr1 : |pairMissing K i k hik t s| ≤ 1 := by
                unfold pairMissing; rw [abs_le]; constructor <;>
                  linarith [(pairRetained_bounds hsub i (pairIdx i k hik) t s).1, (pairRetained_bounds hsub i (pairIdx i k hik) t s).2]
              exact (mul_le_mul hs1 hr1 (abs_nonneg _) (by norm_num)).trans (by norm_num))
        have hB : Integrable (fun s => s * r k s) Inputs.unifInterval :=
          Integrable.of_bound (continuous_id.aestronglyMeasurable.mul (hr_meas k).aestronglyMeasurable) 1
            (ae_unifInterval_mem.mono fun s hs => by
              rw [Real.norm_eq_abs, abs_mul]
              have hs1 : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
              exact (mul_le_mul hs1 (hr_bd k s) (abs_nonneg _) (by norm_num)).trans (by norm_num))
        have hAB : Integrable (fun s => s * pairMissing K i k hik t s - s * r k s) Inputs.unifInterval := hA.sub hB
        have hrew : (fun s => s * pairProj K i k hik t s) =
            fun s => (s * pairMissing K i k hik t s - s * r k s) + (a - r i t) * s := by
          ext s; unfold pairProj; dsimp only [r, a]; ring
        rw [hrew, integral_add hAB (hid.const_mul _), integral_sub hA hB,
          integral_const_mul, integral_unifInterval_id, mul_zero, add_zero]
      have hqp : volFrac (sliceInCube K i t) - volFrac K = -(r i t - a) := by
        dsimp only [r, a]; unfold missingFrac; ring
      calc volFrac (sliceInCube K i t) * (retainedCentroid (sliceInCube K i t) j - retainedCentroid K k)
          = volFrac (sliceInCube K i t) * retainedCentroid (sliceInCube K i t) j -
              volFrac K * retainedCentroid K k - (volFrac (sliceInCube K i t) - volFrac K) * retainedCentroid K k := by ring
        _ = -(∫ s, s * pairMissing K i k hik t s ∂Inputs.unifInterval) -
              (-(∫ s, s * r k s ∂Inputs.unifInterval)) - (-(r i t - a)) * retainedCentroid K k := by rw [h1, h2, hqp]
        _ = -(∫ s, s * pairProj K i k hik t s ∂Inputs.unifInterval) + (r i t - a) * retainedCentroid K k := by rw [h3]; ring
    have hpt_le : ∀ t ∈ Ioo (-1 : ℝ) 1,
        volFrac (sliceInCube K i t) * (retainedCentroid (sliceInCube K i t) j - retainedCentroid K k) ^ 2 ≤
          4 * (∫ s, (pairProj K i k hik t s) ^ 2 ∂Inputs.unifInterval) +
          4 * (retainedCentroid K k) ^ 2 * (r i t - a) ^ 2 := by
      intro t ht
      have hq_ge : (1 / 2 : ℝ) ≤ volFrac (sliceInCube K i t) := hge i t ht
      have hq_pos : 0 < volFrac (sliceInCube K i t) := by linarith
      have hsq_g : (volFrac (sliceInCube K i t) * (retainedCentroid (sliceInCube K i t) j - retainedCentroid K k)) ^ 2 ≤
          2 * (∫ s, s * pairProj K i k hik t s ∂Inputs.unifInterval) ^ 2 +
          2 * (retainedCentroid K k) ^ 2 * (r i t - a) ^ 2 := by
        rw [hident t ht]
        set X := -(∫ s, s * pairProj K i k hik t s ∂Inputs.unifInterval)
        set Y := (r i t - a) * retainedCentroid K k
        have hXY : (X + Y) ^ 2 ≤ 2 * X ^ 2 + 2 * Y ^ 2 := by linarith [sq_nonneg (X - Y)]
        have hX : X ^ 2 = (∫ s, s * pairProj K i k hik t s ∂Inputs.unifInterval) ^ 2 := by dsimp only [X]; ring
        have hY : Y ^ 2 = (retainedCentroid K k) ^ 2 * (r i t - a) ^ 2 := by dsimp only [Y]; ring
        linarith
      have hjensen : (∫ s, s * pairProj K i k hik t s ∂Inputs.unifInterval) ^ 2 ≤
          ∫ s, (pairProj K i k hik t s) ^ 2 ∂Inputs.unifInterval := by
        have hM2t_m : Measurable (fun s => pairProj K i k hik t s) :=
          pairProj_meas_snd hKm hsub i k hik t
        have hf_m : Measurable (fun s => s * pairProj K i k hik t s) := measurable_id.mul hM2t_m
        have hf2_m : Measurable (fun s => (s * pairProj K i k hik t s) ^ 2) := hf_m.pow_const 2
        have hM2_sq_m : Measurable (fun s => (pairProj K i k hik t s) ^ 2) := hM2t_m.pow_const 2
        have hf_int : Integrable (fun s => s * pairProj K i k hik t s) Inputs.unifInterval :=
          Integrable.of_bound hf_m.aestronglyMeasurable 4
            (ae_unifInterval_mem.mono fun s hs => by
              rw [Real.norm_eq_abs, abs_mul]
              have hs1 : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
              exact (mul_le_mul hs1 (pairProj_bd hsub i k hik t s) (abs_nonneg _) (by norm_num)).trans (by norm_num))
        have hf2_int : Integrable (fun s => (s * pairProj K i k hik t s) ^ 2) Inputs.unifInterval :=
          Integrable.of_bound hf2_m.aestronglyMeasurable 16
            (ae_unifInterval_mem.mono fun s hs => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_mul]
              have hs1 : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
              have h1 : |s| * |pairProj K i k hik t s| ≤ 4 :=
                (mul_le_mul hs1 (pairProj_bd hsub i k hik t s) (abs_nonneg _) (by norm_num)).trans (by norm_num)
              exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h1 2).trans (by norm_num))
        have hM2_sq_int : Integrable (fun s => (pairProj K i k hik t s) ^ 2) Inputs.unifInterval :=
          Integrable.of_bound hM2_sq_m.aestronglyMeasurable 16 (Eventually.of_forall fun s => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) (pairProj_bd hsub i k hik t s) 2).trans (by norm_num))
        set μf := ∫ s, s * pairProj K i k hik t s ∂Inputs.unifInterval
        have h0 : 0 ≤ ∫ s, (s * pairProj K i k hik t s - μf) ^ 2 ∂Inputs.unifInterval :=
          integral_nonneg fun _ => sq_nonneg _
        have hrew : (fun s => (s * pairProj K i k hik t s - μf) ^ 2) =
            fun s => ((s * pairProj K i k hik t s) ^ 2 - (2 * μf) * (s * pairProj K i k hik t s)) + μf ^ 2 := by ext s; ring
        have h12 : Integrable (fun s => (s * pairProj K i k hik t s) ^ 2 - (2 * μf) * (s * pairProj K i k hik t s)) Inputs.unifInterval :=
          hf2_int.sub (hf_int.const_mul _)
        rw [hrew, integral_add h12 (integrable_const _), integral_sub hf2_int (hf_int.const_mul _),
          integral_const_mul] at h0
        have huniv : Inputs.unifInterval.real Set.univ = 1 := by simp [Measure.real]
        simp only [integral_const, smul_eq_mul, huniv, one_mul] at h0
        have hle1 : μf ^ 2 ≤ ∫ s, (s * pairProj K i k hik t s) ^ 2 ∂Inputs.unifInterval := by linarith
        have hle2 : (∫ s, (s * pairProj K i k hik t s) ^ 2 ∂Inputs.unifInterval) ≤
            ∫ s, (pairProj K i k hik t s) ^ 2 ∂Inputs.unifInterval := by
          refine integral_mono_ae hf2_int hM2_sq_int (ae_unifInterval_mem.mono fun s hs => ?_)
          dsimp only; rw [mul_pow]
          have hs2 : s ^ 2 ≤ 1 := by
            rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hs.1.le, hs.2.le⟩) 2).trans (by norm_num)
          exact (mul_le_mul_of_nonneg_right hs2 (sq_nonneg _)).trans_eq (one_mul _)
        exact hle1.trans hle2
      have hdiv : volFrac (sliceInCube K i t) * (retainedCentroid (sliceInCube K i t) j - retainedCentroid K k) ^ 2 ≤
          2 * (volFrac (sliceInCube K i t) * (retainedCentroid (sliceInCube K i t) j - retainedCentroid K k)) ^ 2 := by
        have h1 : (volFrac (sliceInCube K i t) * (retainedCentroid (sliceInCube K i t) j - retainedCentroid K k)) ^ 2 =
            volFrac (sliceInCube K i t) * (volFrac (sliceInCube K i t) *
              (retainedCentroid (sliceInCube K i t) j - retainedCentroid K k) ^ 2) := by ring
        rw [h1]
        have hnn : 0 ≤ volFrac (sliceInCube K i t) * (retainedCentroid (sliceInCube K i t) j - retainedCentroid K k) ^ 2 :=
          mul_nonneg hq_pos.le (sq_nonneg _)
        have h2q : 1 ≤ 2 * volFrac (sliceInCube K i t) := by linarith
        calc volFrac (sliceInCube K i t) * (retainedCentroid (sliceInCube K i t) j - retainedCentroid K k) ^ 2
            = 1 * (volFrac (sliceInCube K i t) * (retainedCentroid (sliceInCube K i t) j - retainedCentroid K k) ^ 2) := (one_mul _).symm
          _ ≤ (2 * volFrac (sliceInCube K i t)) * (volFrac (sliceInCube K i t) * (retainedCentroid (sliceInCube K i t) j - retainedCentroid K k) ^ 2) :=
              mul_le_mul_of_nonneg_right h2q hnn
          _ = 2 * (volFrac (sliceInCube K i t) * (volFrac (sliceInCube K i t) * (retainedCentroid (sliceInCube K i t) j - retainedCentroid K k) ^ 2)) := by ring
      linarith
    have hint_lhs : Integrable (fun t => volFrac (sliceInCube K i t) *
        (retainedCentroid (sliceInCube K i t) j - retainedCentroid K k) ^ 2) Inputs.unifInterval :=
      Integrable.of_bound
        ((measurable_volFrac_slice hKm hsub i).mul
          (((measurable_retainedCentroid_slice hKm hsub i j).sub measurable_const).pow_const 2)).aestronglyMeasurable 4
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (volFrac_nonneg _), abs_of_nonneg (sq_nonneg _)]
          have hSm : MeasurableSet (sliceInCube K i t) := by
            rw [sliceInCube_eq_piFinSuccAbove]
            exact ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurable.comp
              (measurable_const.prodMk measurable_id)) hKm
          have h1 : |retainedCentroid (sliceInCube K i t) j - retainedCentroid K k| ≤ 2 :=
            (abs_sub _ _).trans (by linarith [retainedCentroid_coord_abs_le_one hSm (sliceInCube_subset_cube hsub i t) j,
              retainedCentroid_coord_abs_le_one hKm hsub k])
          have h2 : (retainedCentroid (sliceInCube K i t) j - retainedCentroid K k) ^ 2 ≤ 4 := by
            rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (by norm_num)
          exact (mul_le_mul (volFrac_le_one (sliceInCube_subset_cube hsub i t)) h2 (sq_nonneg _) (by norm_num)).trans (by norm_num))
    have hM2_cube : (∫ t, (∫ s, (pairProj K i k hik t s) ^ 2 ∂Inputs.unifInterval) ∂Inputs.unifInterval) =
        ∫ x, (pairProj K i k hik (x i) (x k)) ^ 2 ∂(cubeProb (d + 2)) := by
      have hint_sq : Integrable (fun x : Space (d + 2) => (pairProj K i k hik (x i) (x k)) ^ 2) (cubeProb (d + 2)) :=
        Integrable.of_bound
          ((pairProj_meas_coord hKm hsub i k hik).pow_const 2).aestronglyMeasurable 16
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) (pairProj_bd hsub i k hik (x i) (x k)) 2).trans (by norm_num))
      rw [cubeProb_fubini_slice i _ hint_sq]
      congr 1; ext t
      have := cubeProb_isProbabilityMeasure (d + 1)
      have hF2_int : Integrable (fun y : Space (d + 1) => (pairProj K i k hik t (y j)) ^ 2) (cubeProb (d + 1)) :=
        Integrable.of_bound
          (((pairProj_meas_snd hKm hsub i k hik t).comp (measurable_pi_apply j)).pow_const 2).aestronglyMeasurable
          16 (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) (pairProj_bd hsub i k hik t (y j)) 2).trans (by norm_num))
      have hrew : (fun y : Space (d + 1) => (pairProj K i k hik (Fin.insertNth (α := fun _ => ℝ) i t y i) (Fin.insertNth (α := fun _ => ℝ) i t y k)) ^ 2) =
          fun y => (pairProj K i k hik t (y j)) ^ 2 := by
        ext y; rw [Fin.insertNth_apply_same]; dsimp only [k]; rw [Fin.insertNth_apply_succAbove]
      rw [hrew, cubeProb_fubini_slice j _ hF2_int]
      congr 1; ext s; have := cubeProb_isProbabilityMeasure d; simp
    have hint_r1 : Integrable (fun t => (∫ s, (pairProj K i k hik t s) ^ 2 ∂Inputs.unifInterval)) Inputs.unifInterval := by
      let μ2 := Inputs.unifInterval.prod Inputs.unifInterval
      have : IsProbabilityMeasure μ2 := Measure.prod.instIsProbabilityMeasure _ _
      have hprod_int : Integrable (fun q : ℝ × ℝ => (pairProj K i k hik q.1 q.2) ^ 2) μ2 :=
        Integrable.of_bound ((pairProj_meas_pair hKm hsub i k hik).pow_const 2).aestronglyMeasurable 16
          (Eventually.of_forall fun q => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) (pairProj_bd hsub i k hik q.1 q.2) 2).trans (by norm_num))
      exact hprod_int.integral_prod_left
    have hint_r2 : Integrable (fun t => (r i t - a) ^ 2) Inputs.unifInterval :=
      Integrable.of_bound (((hr_meas i).sub measurable_const).pow_const 2).aestronglyMeasurable 4
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have : |r i t - a| ≤ 2 := by have := abs_le.mp (hr_bd i t); rw [abs_le]; constructor <;> linarith [ha_bd.1, ha_bd.2]
          exact (pow_le_pow_left₀ (abs_nonneg _) this 2).trans (by norm_num))
    calc (∫ t, volFrac (sliceInCube K i t) *
          (retainedCentroid (sliceInCube K i t) j - retainedCentroid K k) ^ 2 ∂Inputs.unifInterval)
        ≤ ∫ t, (4 * (∫ s, (pairProj K i k hik t s) ^ 2 ∂Inputs.unifInterval) +
            4 * (retainedCentroid K k) ^ 2 * (r i t - a) ^ 2) ∂Inputs.unifInterval :=
          integral_mono_ae hint_lhs ((hint_r1.const_mul 4).add (hint_r2.const_mul _))
            (ae_unifInterval_mem.mono hpt_le)
      _ = 4 * (∫ t, (∫ s, (pairProj K i k hik t s) ^ 2 ∂Inputs.unifInterval) ∂Inputs.unifInterval) +
          4 * (retainedCentroid K k) ^ 2 * (∫ t, (r i t - a) ^ 2 ∂Inputs.unifInterval) := by
          rw [integral_add (hint_r1.const_mul 4) (hint_r2.const_mul _), integral_const_mul, integral_const_mul]
      _ = _ := by rw [hM2_cube]
  have hsum_i : ∀ i : Fin (d + 2),
      (∫ t, volFrac (sliceInCube K i t) *
        sqNorm (fun j : Fin (d + 1) =>
          retainedCentroid (sliceInCube K i t) j - retainedCentroid K (i.succAbove j))
        ∂Inputs.unifInterval) ≤
      4 * (∑ j : Fin (d + 1), ∫ x, (pairProj K i (i.succAbove j) (i.succAbove_ne j).symm (x i) (x (i.succAbove j))) ^ 2 ∂(cubeProb (d + 2))) +
      4 * sqNorm (retainedCentroid K) * (∫ t, (r i t - a) ^ 2 ∂Inputs.unifInterval) := by
    intro i
    have hrew : (fun t => volFrac (sliceInCube K i t) *
        sqNorm (fun j : Fin (d + 1) =>
          retainedCentroid (sliceInCube K i t) j - retainedCentroid K (i.succAbove j))) =
        fun t => ∑ j : Fin (d + 1), volFrac (sliceInCube K i t) *
          (retainedCentroid (sliceInCube K i t) j - retainedCentroid K (i.succAbove j)) ^ 2 := by
      ext t; simp [sqNorm, Finset.mul_sum]
    have hint_j : ∀ j : Fin (d + 1), Integrable (fun t => volFrac (sliceInCube K i t) *
        (retainedCentroid (sliceInCube K i t) j - retainedCentroid K (i.succAbove j)) ^ 2) Inputs.unifInterval := by
      intro j
      refine Integrable.of_bound
        ((measurable_volFrac_slice hKm hsub i).mul
          (((measurable_retainedCentroid_slice hKm hsub i j).sub measurable_const).pow_const 2)).aestronglyMeasurable 4
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (volFrac_nonneg _), abs_of_nonneg (sq_nonneg _)]
          have hSm : MeasurableSet (sliceInCube K i t) := by
            rw [sliceInCube_eq_piFinSuccAbove]
            exact ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurable.comp
              (measurable_const.prodMk measurable_id)) hKm
          have h1 : |retainedCentroid (sliceInCube K i t) j - retainedCentroid K (i.succAbove j)| ≤ 2 :=
            (abs_sub _ _).trans (by linarith [retainedCentroid_coord_abs_le_one hSm (sliceInCube_subset_cube hsub i t) j,
              retainedCentroid_coord_abs_le_one hKm hsub (i.succAbove j)])
          have h2 : (retainedCentroid (sliceInCube K i t) j - retainedCentroid K (i.succAbove j)) ^ 2 ≤ 4 := by
            rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (by norm_num)
          exact (mul_le_mul (volFrac_le_one (sliceInCube_subset_cube hsub i t)) h2 (sq_nonneg _) (by norm_num)).trans (by norm_num))
    rw [hrew, integral_finset_sum_local Finset.univ _ fun j _ => hint_j j]
    calc ∑ j : Fin (d + 1), ∫ t, volFrac (sliceInCube K i t) *
            (retainedCentroid (sliceInCube K i t) j - retainedCentroid K (i.succAbove j)) ^ 2 ∂Inputs.unifInterval
        ≤ ∑ j : Fin (d + 1), (4 * (∫ x, (pairProj K i (i.succAbove j) (i.succAbove_ne j).symm (x i) (x (i.succAbove j))) ^ 2 ∂(cubeProb (d + 2))) +
            4 * (retainedCentroid K (i.succAbove j)) ^ 2 * (∫ t, (r i t - a) ^ 2 ∂Inputs.unifInterval)) :=
          Finset.sum_le_sum fun j _ => hterm i j
      _ = 4 * (∑ j : Fin (d + 1), ∫ x, (pairProj K i (i.succAbove j) (i.succAbove_ne j).symm (x i) (x (i.succAbove j))) ^ 2 ∂(cubeProb (d + 2))) +
          4 * (∑ j : Fin (d + 1), (retainedCentroid K (i.succAbove j)) ^ 2) * (∫ t, (r i t - a) ^ 2 ∂Inputs.unifInterval) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ _ := by
          have hle_m : (∑ j : Fin (d + 1), (retainedCentroid K (i.succAbove j)) ^ 2) ≤ sqNorm (retainedCentroid K) := by
            have hsp := Fin.sum_univ_succAbove (fun k : Fin (d + 2) => (retainedCentroid K k) ^ 2) i
            unfold sqNorm; linarith [sq_nonneg (retainedCentroid K i)]
          have hvr_nn : 0 ≤ ∫ t, (r i t - a) ^ 2 ∂Inputs.unifInterval := integral_nonneg fun _ => sq_nonneg _
          nlinarith
  have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hsum_i i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
  have hvar_nn : 0 ≤ ∑ i : Fin (d + 2), ∫ t, (r i t - a) ^ 2 ∂Inputs.unifInterval :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  nlinarith

/-! ### Module 5: Smooth odd test function `h`, transport & midpoint bounds, affine regressions -/

/-- Explicit `C^1` odd test function with Lipschitz derivative supported on `[-1/2, 1/2]`,
normalized so `∫ x * testH x ∂unifInterval = 1/3`. -/
def testH (x : ℝ) : ℝ :=
  if |x| ≤ 1 / 2 then 560 * x * (1 / 4 - x ^ 2) ^ 2 else 0

def testH' (x : ℝ) : ℝ :=
  if |x| ≤ 1 / 2 then 560 * (1 / 16 - (3 / 2) * x ^ 2 + 5 * x ^ 4) else 0

lemma testH_odd (x : ℝ) : testH (-x) = -testH x := by
  unfold testH; rw [abs_neg]; split_ifs <;> ring

lemma testH_zero_of_ge {x : ℝ} (hx : 1 / 2 ≤ |x|) : testH x = 0 := by
  unfold testH
  split_ifs with h
  · have heq : |x| = 1 / 2 := le_antisymm h hx
    have hsq : x ^ 2 = 1 / 4 := by rw [← sq_abs, heq]; norm_num
    rw [hsq]; ring
  · rfl

lemma testH_abs_le (x : ℝ) : |testH x| ≤ 20 := by
  unfold testH; split_ifs with h
  · have hx2 : x ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by norm_num)
    have h1 : 0 ≤ 1 / 4 - x ^ 2 := by linarith
    have h2 : (1 / 4 - x ^ 2) ^ 2 ≤ 1 / 16 := by nlinarith
    have hsq_abs : |(1 / 4 - x ^ 2) ^ 2| = (1 / 4 - x ^ 2) ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 560), hsq_abs]
    nlinarith [abs_nonneg x]
  · norm_num

lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' x : ℝ}
    (h1 : HasDerivWithinAt f f' (Iic x) x) (h2 : HasDerivWithinAt f f' (Ici x) x) :
    HasDerivAt f f' x := by
  have hu := h1.union h2
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu

lemma testH_hasDerivAt (x : ℝ) : HasDerivAt testH (testH' x) x := by
  let p : ℝ → ℝ := fun t => 560 * t * (1 / 4 - t ^ 2) ^ 2
  let p' : ℝ → ℝ := fun t => 560 * (1 / 16 - (3 / 2) * t ^ 2 + 5 * t ^ 4)
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (p' t) t := by
    intro t
    have hrew : p = fun s => 35 * s - 280 * s ^ 3 + 560 * s ^ 5 := by ext s; dsimp only [p]; ring
    rw [hrew]
    have h1 := ((hasDerivAt_id t).const_mul 35).sub ((hasDerivAt_pow 3 t).const_mul 280)
    have h2 := h1.add ((hasDerivAt_pow 5 t).const_mul 560)
    convert h2 using 1
    · ext s; simp
    · dsimp only [p']; simp; ring
  have hp'_half : p' (1 / 2) = 0 := by dsimp only [p']; norm_num
  have hp'_nhalf : p' (-(1 / 2)) = 0 := by dsimp only [p']; norm_num
  rcases lt_trichotomy |x| (1 / 2) with hlt | heq | hgt
  · have hev : testH =ᶠ[𝓝 x] p := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with t ht
      unfold testH
      split_ifs with h
      · rfl
      · exact absurd ht.le h
    have hd : testH' x = p' x := by
      unfold testH'
      split_ifs with h
      · rfl
      · exact absurd hlt.le h
    rw [hd]; exact (hp_deriv x).congr_of_eventuallyEq hev
  · have hcases : x = 1 / 2 ∨ x = -(1 / 2) := abs_eq (by norm_num) |>.mp heq
    rcases hcases with rfl | rfl
    · have hd0 : testH' (1 / 2) = 0 := by
        unfold testH'
        split_ifs with h
        · norm_num
        · rfl
      rw [hd0]
      have hleft : HasDerivWithinAt testH 0 (Iic (1 / 2)) (1 / 2) := by
        have hev : testH =ᶠ[𝓝[Iic (1 / 2)] (1 / 2)] p := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 1 / 2)),
            self_mem_nhdsWithin] with t ht1 ht2
          have habs : |t| ≤ 1 / 2 := abs_le.mpr ⟨ht1.le, ht2⟩
          unfold testH
          split_ifs with h
          · rfl
          · exact absurd habs h
        have h1 := (hp_deriv (1 / 2)).hasDerivWithinAt (s := Iic (1 / 2))
        rw [hp'_half] at h1
        have hp_at : testH (1 / 2) = p (1 / 2) := by
          unfold testH
          split_ifs with h
          · rfl
          · norm_num at h
        exact h1.congr_of_eventuallyEq hev hp_at
      have hright : HasDerivWithinAt testH 0 (Ici (1 / 2)) (1 / 2) := by
        have hev : testH =ᶠ[𝓝[Ici (1 / 2)] (1 / 2)] (fun _ => (0 : ℝ)) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact testH_zero_of_ge (ht.trans (le_abs_self t))
        exact (hasDerivWithinAt_const (1 / 2) (Ici (1 / 2)) (0 : ℝ)).congr_of_eventuallyEq hev
          (testH_zero_of_ge (by norm_num))
      exact hasDerivAt_of_Iic_Ici hleft hright
    · have hd0 : testH' (-(1 / 2)) = 0 := by
        unfold testH'
        split_ifs with h
        · norm_num
        · rfl
      rw [hd0]
      have hleft : HasDerivWithinAt testH 0 (Iic (-(1 / 2))) (-(1 / 2)) := by
        have hev : testH =ᶠ[𝓝[Iic (-(1 / 2))] (-(1 / 2))] (fun _ => (0 : ℝ)) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have h1 : t ≤ -(1 / 2) := ht
          exact testH_zero_of_ge (by linarith [neg_le_abs t])
        exact (hasDerivWithinAt_const (-(1 / 2)) (Iic (-(1 / 2))) (0 : ℝ)).congr_of_eventuallyEq hev
          (testH_zero_of_ge (by norm_num))
      have hright : HasDerivWithinAt testH 0 (Ici (-(1 / 2))) (-(1 / 2)) := by
        have hev : testH =ᶠ[𝓝[Ici (-(1 / 2))] (-(1 / 2))] p := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 1 / 2)),
            self_mem_nhdsWithin] with t ht1 ht2
          have habs : |t| ≤ 1 / 2 := abs_le.mpr ⟨ht2, ht1.le⟩
          unfold testH
          split_ifs with h
          · rfl
          · exact absurd habs h
        have h1 := (hp_deriv (-(1 / 2))).hasDerivWithinAt (s := Ici (-(1 / 2)))
        rw [hp'_nhalf] at h1
        have hp_at : testH (-(1 / 2)) = p (-(1 / 2)) := by
          unfold testH
          split_ifs with h
          · rfl
          · norm_num at h
        exact h1.congr_of_eventuallyEq hev hp_at
      exact hasDerivAt_of_Iic_Ici hleft hright
  · have hev : testH =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with t ht
      exact testH_zero_of_ge ht.le
    have hd0 : testH' x = 0 := by
      unfold testH'
      split_ifs with h
      · linarith
      · rfl
    rw [hd0]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

lemma testH_continuous : Continuous testH :=
  continuous_iff_continuousAt.mpr fun x => (testH_hasDerivAt x).continuousAt

lemma testH'_lipschitz (x y : ℝ) : |testH' x - testH' y| ≤ 2240 * |x - y| := by
  let p' : ℝ → ℝ := fun t => 560 * (1 / 16 - (3 / 2) * t ^ 2 + 5 * t ^ 4)
  let clamp : ℝ → ℝ := fun t => max (-(1 / 2 : ℝ)) (min t (1 / 2))
  have hclamp_mem : ∀ t, clamp t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := fun t =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hclamp_eq : ∀ t, testH' t = p' (clamp t) := by
    intro t; unfold testH'
    split_ifs with h
    · have ht := abs_le.mp h
      have hc : clamp t = t := by dsimp only [clamp]; rw [min_eq_left ht.2, max_eq_right ht.1]
      rw [hc]
    · rcases le_total (1 / 2) t with h1 | h1
      · have hc : clamp t = 1 / 2 := by
          dsimp only [clamp]; rw [min_eq_right h1, max_eq_right (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
        rw [hc]; dsimp only [p']; norm_num
      · have h2 : t ≤ -(1 / 2) := by
          have : 1 / 2 < |t| := lt_of_not_ge h
          rcases abs_cases t with ⟨ht0, _⟩ | ⟨ht0, _⟩ <;> linarith
        have hc : clamp t = -(1 / 2) := by
          dsimp only [clamp]; rw [min_eq_left (h2.trans (by norm_num)), max_eq_left h2]
        rw [hc]; dsimp only [p']; norm_num
  have hclamp_lip : |clamp x - clamp y| ≤ |x - y| := by
    have hstep : ∀ a b : ℝ, a ≤ b → clamp b - clamp a ≤ b - a := by
      intro a b hab
      dsimp only [clamp]
      have hmin : min b (1 / 2) - min a (1 / 2) ≤ b - a := by
        rcases le_total a (1 / 2) with ha | ha <;> rcases le_total b (1 / 2) with hb | hb
        · rw [min_eq_left ha, min_eq_left hb]
        · rw [min_eq_left ha, min_eq_right hb]; linarith
        · rw [min_eq_right ha, min_eq_left hb]; linarith
        · rw [min_eq_right ha, min_eq_right hb]; linarith
      set u := min a (1 / 2)
      set v := min b (1 / 2)
      have huv : u ≤ v := min_le_min_right (1 / 2) hab
      rcases le_total (-(1 / 2)) u with hu | hu <;> rcases le_total (-(1 / 2)) v with hv | hv
      · rw [max_eq_right hu, max_eq_right hv]; exact hmin
      · rw [max_eq_right hu, max_eq_left hv]; linarith
      · rw [max_eq_left hu, max_eq_right hv]; linarith
      · rw [max_eq_left hu, max_eq_left hv]; linarith
    rcases le_total x y with hxy | hyx
    · have hmono : clamp x ≤ clamp y := max_le_max_left _ (min_le_min_right _ hxy)
      rw [abs_of_nonpos (sub_nonpos.mpr hmono), abs_of_nonpos (sub_nonpos.mpr hxy)]
      linarith [hstep x y hxy]
    · have hmono : clamp y ≤ clamp x := max_le_max_left _ (min_le_min_right _ hyx)
      rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hstep y x hyx
  have hp'_lip : ∀ a ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ∀ b ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      |p' a - p' b| ≤ 2240 * |a - b| := by
    intro a ha b hb
    have hfac : p' a - p' b = 560 * (a - b) * (-(3 / 2) * (a + b) + 5 * (a + b) * (a ^ 2 + b ^ 2)) := by
      dsimp only [p']; ring
    rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 560)]
    have hab1 : |a + b| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have ha2 : a ^ 2 ≤ 1 / 4 := by nlinarith [ha.1, ha.2]
    have hb2 : b ^ 2 ≤ 1 / 4 := by nlinarith [hb.1, hb.2]
    have hmid : |-(3 / 2) * (a + b) + 5 * (a + b) * (a ^ 2 + b ^ 2)| ≤ 4 := by
      have h1 : |-(3 / 2) * (a + b)| ≤ 3 / 2 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith
      have h2 : |5 * (a + b) * (a ^ 2 + b ^ 2)| ≤ 5 / 2 := by
        have hsq_nn : 0 ≤ a ^ 2 + b ^ 2 := add_nonneg (sq_nonneg a) (sq_nonneg b)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_of_nonneg hsq_nn]
        have h1' : 5 * |a + b| ≤ 5 := by linarith
        have h2' : a ^ 2 + b ^ 2 ≤ 1 / 2 := by linarith
        exact (mul_le_mul h1' h2' hsq_nn (by norm_num)).trans (by norm_num)
      exact (abs_add_le _ _).trans (by linarith)
    have h560 : 560 * |a - b| * |-(3 / 2) * (a + b) + 5 * (a + b) * (a ^ 2 + b ^ 2)| ≤ 560 * |a - b| * 4 :=
      mul_le_mul_of_nonneg_left hmid (mul_nonneg (by norm_num) (abs_nonneg _))
    linarith
  rw [hclamp_eq x, hclamp_eq y]
  exact (hp'_lip (clamp x) (hclamp_mem x) (clamp y) (hclamp_mem y)).trans
    (mul_le_mul_of_nonneg_left hclamp_lip (by norm_num))

lemma testH'_continuous : Continuous testH' := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / 2240, by positivity, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |testH' y - testH' x| ≤ 2240 * |y - x| := testH'_lipschitz y x
    _ < 2240 * (ε / 2240) := mul_lt_mul_of_pos_left hy (by norm_num)
    _ = ε := by ring

lemma testH_midpoint_taylor (u w : ℝ) :
    |testH u + testH w - 2 * testH ((u + w) / 2)| ≤ 560 * (u - w) ^ 2 := by
  set m := (u + w) / 2
  set d := (u - w) / 2
  have hu : u = m + d := by dsimp only [m, d]; ring
  have hw : w = m - d := by dsimp only [m, d]; ring
  rw [hu, hw]
  have hc1 : Continuous (fun s : ℝ => testH' (m + s)) := testH'_continuous.comp (continuous_const.add continuous_id)
  have hc2 : Continuous (fun s : ℝ => -testH' (m - s)) := (testH'_continuous.comp (continuous_const.sub continuous_id)).neg
  have h1 : testH (m + d) - testH m = ∫ s in (0 : ℝ)..d, testH' (m + s) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := d)
      (f := fun s => testH (m + s)) (f' := fun s => testH' (m + s))
      (fun s _ => by
        have hd0 : HasDerivAt (fun r : ℝ => m + r) 1 s := by
          convert (hasDerivAt_const s m).add (hasDerivAt_id s) using 1
          · ext r; simp
          · simp
        have hd := (testH_hasDerivAt (m + s)).comp s hd0
        rw [mul_one] at hd; exact hd)
      (hc1.intervalIntegrable 0 d)
    simpa using hftc.symm
  have h2 : testH (m - d) - testH m = ∫ s in (0 : ℝ)..d, -testH' (m - s) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := d)
      (f := fun s => testH (m - s)) (f' := fun s => -testH' (m - s))
      (fun s _ => by
        have hd0 : HasDerivAt (fun r : ℝ => m - r) (-1) s := by
          convert (hasDerivAt_const s m).sub (hasDerivAt_id s) using 1
          · ext r; simp
          · simp
        have hd := (testH_hasDerivAt (m - s)).comp s hd0
        rw [mul_neg_one] at hd; exact hd)
      (hc2.intervalIntegrable 0 d)
    simpa using hftc.symm
  have hcomb : testH (m + d) + testH (m - d) - 2 * testH m =
      ∫ s in (0 : ℝ)..d, (testH' (m + s) - testH' (m - s)) := by
    have hadd : testH (m + d) + testH (m - d) - 2 * testH m =
        (testH (m + d) - testH m) + (testH (m - d) - testH m) := by ring
    rw [hadd, h1, h2, ← intervalIntegral.integral_add (hc1.intervalIntegrable 0 d) (hc2.intervalIntegrable 0 d)]
    refine intervalIntegral.integral_congr fun s _ => by ring
  rw [hcomb]
  have habs_le : |∫ s in (0 : ℝ)..d, (testH' (m + s) - testH' (m - s))| ≤
      ∫ s in (0 : ℝ)..|d|, 4480 * s := by
    have hbd : ∀ s : ℝ, |testH' (m + s) - testH' (m - s)| ≤ 4480 * |s| := fun s => by
      have h := testH'_lipschitz (m + s) (m - s)
      have heq : m + s - (m - s) = 2 * s := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h; linarith
    rcases le_total 0 d with hd0 | hd0
    · rw [abs_of_nonneg hd0]
      calc |∫ s in (0 : ℝ)..d, (testH' (m + s) - testH' (m - s))|
          ≤ ∫ s in (0 : ℝ)..d, |testH' (m + s) - testH' (m - s)| :=
            intervalIntegral.abs_integral_le_integral_abs hd0
        _ ≤ ∫ s in (0 : ℝ)..d, 4480 * s :=
            intervalIntegral.integral_mono_on hd0
              (((testH'_continuous.comp (continuous_const.add continuous_id)).sub
                (testH'_continuous.comp (continuous_const.sub continuous_id))).abs.intervalIntegrable _ _)
              ((continuous_const.mul continuous_id).intervalIntegrable _ _) fun s hs => by
                have := hbd s; rwa [abs_of_nonneg hs.1] at this
    · rw [abs_of_nonpos hd0, intervalIntegral.integral_symm, abs_neg]
      calc |∫ s in d..(0 : ℝ), (testH' (m + s) - testH' (m - s))|
          ≤ ∫ s in d..(0 : ℝ), |testH' (m + s) - testH' (m - s)| :=
            intervalIntegral.abs_integral_le_integral_abs hd0
        _ ≤ ∫ s in d..(0 : ℝ), 4480 * (-s) :=
            intervalIntegral.integral_mono_on hd0
              (((testH'_continuous.comp (continuous_const.add continuous_id)).sub
                (testH'_continuous.comp (continuous_const.sub continuous_id))).abs.intervalIntegrable _ _)
              ((continuous_const.mul continuous_neg).intervalIntegrable _ _) fun s hs => by
                have := hbd s; rwa [abs_of_nonpos hs.2] at this
        _ = ∫ s in (0 : ℝ)..(-d), 4480 * s := by
            have hc := intervalIntegral.integral_comp_neg (fun s : ℝ => 4480 * s) (a := (0 : ℝ)) (b := -d)
            simp only [neg_zero, neg_neg] at hc
            have hneg : (fun s : ℝ => 4480 * (-s)) = fun s => -(4480 * s) := by ext s; ring
            rw [hneg, intervalIntegral.integral_neg, ← hc]
            have hneg2 : (fun s : ℝ => 4480 * (-s)) = fun s => -(4480 * s) := by ext s; ring
            rw [hneg2, intervalIntegral.integral_neg, neg_neg]
  have hval : (∫ s in (0 : ℝ)..|d|, 4480 * s) = 2240 * d ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id, sq_abs]; ring
  rw [hval] at habs_le
  have hd_eq : 2240 * d ^ 2 = 560 * (u - w) ^ 2 := by dsimp only [d]; ring
  linarith

lemma testH_integral_zero : (∫ x, testH x ∂Inputs.unifInterval) = 0 := by
  rw [integral_unifInterval_eq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hneg := intervalIntegral.integral_comp_neg testH (a := (-1 : ℝ)) (b := 1)
  simp only [testH_odd, neg_neg, intervalIntegral.integral_neg] at hneg
  linarith

lemma testH_integral_mul_id : (∫ x, x * testH x ∂Inputs.unifInterval) = 1 / 3 := by
  rw [integral_unifInterval_eq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hsplit : (∫ x in (-1 : ℝ)..1, x * testH x) =
      ∫ x in (-(1 / 2 : ℝ))..(1 / 2), (35 * x ^ 2 - 280 * x ^ 4 + 560 * x ^ 6) := by
    have hi : IntervalIntegrable (fun x => x * testH x) volume (-1) 1 :=
      (continuous_id.mul testH_continuous).intervalIntegrable _ _
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num)))
      (hi.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num))) (a := -1) (b := -(1 / 2)) (c := 1)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num)))
      (hi.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num))) (a := -(1 / 2)) (b := 1 / 2) (c := 1)).symm
    have hz1 : (∫ x in (-1 : ℝ)..(-(1 / 2)), x * testH x) = 0 := by
      have hcongr : (∫ x in (-1 : ℝ)..(-(1 / 2)), x * testH x) = ∫ _x in (-1 : ℝ)..(-(1 / 2)), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le (by norm_num)] at hx
        rw [testH_zero_of_ge (by linarith [neg_le_abs x, hx.2]), mul_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    have hz2 : (∫ x in (1 / 2 : ℝ)..1, x * testH x) = 0 := by
      have hcongr : (∫ x in (1 / 2 : ℝ)..1, x * testH x) = ∫ _x in (1 / 2 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le (by norm_num)] at hx
        rw [testH_zero_of_ge (hx.1.trans (le_abs_self x)), mul_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [h1, h2, hz1, hz2, zero_add, add_zero]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    have habs : |x| ≤ 1 / 2 := abs_le.mpr hx
    unfold testH; split_ifs with h; · ring
    · exact absurd habs h
  rw [hsplit]
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun x : ℝ => 35 * x ^ 2 - 280 * x ^ 4).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x : ℝ => 560 * x ^ 6).intervalIntegrable _ _),
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ => 35 * x ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => 280 * x ^ 4).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num

/-! ### Monotone derivative bound and transport log bound -/

lemma monotoneOn_lintegral_max_deriv_le {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : MonotoneOn w (Icc a b)) :
    (∫⁻ s in Icc a b, ENNReal.ofReal (max 0 (deriv w s))) ≤ ENNReal.ofReal (w b - w a) := by
  let S : Set ℝ := {s ∈ Ioo a b | 0 < deriv w s}
  have hSm : MeasurableSet S :=
    measurableSet_Ioo.inter (measurableSet_lt measurable_const (measurable_deriv w))
  have hS_diff : ∀ s ∈ S, DifferentiableAt ℝ w s := fun s hs => by
    by_contra hnd; have h0 := deriv_zero_of_not_differentiableAt hnd; linarith [hs.2]
  have hjac := lintegral_deriv_eq_volume_image_of_monotoneOn hSm
    (fun s hs => (hS_diff s hs).hasDerivAt.hasDerivWithinAt)
    (hw.mono (fun s hs => Ioo_subset_Icc_self hs.1))
  have himg : w '' S ⊆ Icc (w a) (w b) := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨hw ⟨le_rfl, hab⟩ (Ioo_subset_Icc_self hs.1) hs.1.1.le,
      hw (Ioo_subset_Icc_self hs.1) ⟨hab, le_rfl⟩ hs.1.2.le⟩
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hfun : (Ioo a b).indicator (fun s => ENNReal.ofReal (max 0 (deriv w s))) =
      S.indicator (fun s => ENNReal.ofReal (deriv w s)) := by
    ext s
    by_cases hs : s ∈ Ioo a b
    · rw [indicator_of_mem hs]
      by_cases hpos : 0 < deriv w s
      · have hm : s ∈ S := ⟨hs, hpos⟩
        rw [indicator_of_mem hm, max_eq_right hpos.le]
      · have hm : s ∉ S := fun h => hpos h.2
        rw [indicator_of_notMem hm, max_eq_left (not_lt.mp hpos), ENNReal.ofReal_zero]
    · have hm : s ∉ S := fun h => hs h.1
      rw [indicator_of_notMem hs, indicator_of_notMem hm]
  rw [← lintegral_indicator measurableSet_Ioo, hfun, lintegral_indicator hSm, hjac]
  exact (measure_mono himg).trans (by rw [Real.volume_Icc])

lemma monotoneOn_integral_max_deriv_le {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : MonotoneOn w (Icc a b)) :
    (∫ s in Icc a b, max 0 (deriv w s)) ≤ w b - w a := by
  have hlint := monotoneOn_lintegral_max_deriv_le hab hw
  have hm : AEStronglyMeasurable (fun s => max 0 (deriv w s)) (volume.restrict (Icc a b)) :=
    (measurable_const.max (measurable_deriv w)).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun s => max 0 (deriv w s))
    (Eventually.of_forall fun _ => le_max_left _ _) hm]
  have hw_le : 0 ≤ w b - w a := sub_nonneg.mpr (hw ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  calc (∫⁻ s in Icc a b, ENNReal.ofReal (max 0 (deriv w s))).toReal
      ≤ (ENNReal.ofReal (w b - w a)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    _ = w b - w a := ENNReal.toReal_ofReal hw_le

set_option maxHeartbeats 600000 in
lemma transport_cost_log_bound {V : ℝ → ℝ} {τ a b : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 4)
    (hVcv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) V)
    (hVbd : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 ≤ V s ∧ V s ≤ 2 * τ)
    (hab : a < b)
    (ha_ext : a - (b - a) ∈ Ioo (-1 : ℝ) 1) (hb_ext : b + (b - a) ∈ Ioo (-1 : ℝ) 1) :
    let o : ℝ := (a + b) / 2
    let γ : ℝ := (V a + V b) / 2 - V o
    let g : ℝ → ℝ := fun s => deriv (fun t => derivWithin V (Ioi t) t) s
    0 ≤ γ ∧ γ ≤ 2 * τ ∧
    (∫ s in Icc a b, Real.sqrt (max 0 (g s))) ^ 2 ≤
      if γ = 0 then 0 else 12 * γ * Real.log (Real.exp 1 / γ) := by
  intro o γ g
  have hL : 0 < b - a := by linarith
  have ha_mem : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ha_ext.1], by linarith [hb_ext.2]⟩
  have hb_mem : b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ha_ext.1], by linarith [hb_ext.2]⟩
  have ho_mem : o ∈ Ioo (-1 : ℝ) 1 := ⟨by dsimp only [o]; linarith [ha_mem.1], by dsimp only [o]; linarith [hb_mem.2]⟩
  have hγ_nn : 0 ≤ γ := by
    have hcv := hVcv.2 ha_mem hb_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hcv
    have ho_eq : (1 / 2 : ℝ) * a + (1 / 2) * b = o := by dsimp only [o]; ring
    rw [ho_eq] at hcv; dsimp only [γ]; linarith
  have hγ_le : γ ≤ 2 * τ := by
    dsimp only [γ]; linarith [(hVbd a ha_mem).2, (hVbd b hb_mem).2, (hVbd o ho_mem).1]
  let w : ℝ → ℝ := fun t => derivWithin V (Ioi t) t
  have hw_mono : MonotoneOn w (Ioo (-1 : ℝ) 1) := by
    have hm := hVcv.monotoneOn_rightDeriv; rwa [isOpen_Ioo.interior_eq] at hm
  have hIab_sub : Icc a b ⊆ Ioo (-1 : ℝ) 1 := fun s hs => ⟨ha_mem.1.trans_le hs.1, hs.2.trans_lt hb_mem.2⟩
  have hwa_lb : -(2 * τ) / (b - a) ≤ w a := by
    have h1 := convexOn_sub_ge_rightDeriv_mul hVcv ha_mem ha_ext
    have h2 : 0 ≤ V a := (hVbd a ha_mem).1
    have h3 : V (a - (b - a)) ≤ 2 * τ := (hVbd _ ha_ext).2
    have hdiff : a - (b - a) - a = -(b - a) := by ring
    rw [hdiff] at h1
    have hneg : derivWithin V (Ioi a) a * -(b - a) = -(derivWithin V (Ioi a) a * (b - a)) := by ring
    rw [div_le_iff₀ hL]; dsimp only [w]; linarith
  have hwb_ub : w b ≤ (2 * τ) / (b - a) := by
    have h1 := convexOn_sub_ge_rightDeriv_mul hVcv hb_mem hb_ext
    have h2 : 0 ≤ V b := (hVbd b hb_mem).1
    have h3 : V (b + (b - a)) ≤ 2 * τ := (hVbd _ hb_ext).2
    have hdiff : b + (b - a) - b = b - a := by ring
    rw [hdiff] at h1
    rw [le_div_iff₀ hL]; dsimp only [w]; linarith
  have hmass_le : (∫ s in Icc a b, max 0 (g s)) ≤ (4 * τ) / (b - a) := by
    have h1 := monotoneOn_integral_max_deriv_le hab.le (hw_mono.mono hIab_sub)
    calc (∫ s in Icc a b, max 0 (g s)) ≤ w b - w a := h1
      _ ≤ (2 * τ) / (b - a) - (-(2 * τ) / (b - a)) := by linarith
      _ = (4 * τ) / (b - a) := by ring
  have hg_meas : Measurable (fun s => max 0 (g s)) := measurable_const.max (measurable_deriv w)
  have hg_int : IntegrableOn (fun s => max 0 (g s)) (Icc a b) volume := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (f := fun s => max 0 (g s)) (Eventually.of_forall fun _ => le_max_left _ _)]
    exact (monotoneOn_lintegral_max_deriv_le hab.le (hw_mono.mono hIab_sub)).trans_lt ENNReal.ofReal_lt_top
  have hmin_int : IntegrableOn (fun s => min (s - a) (b - s) * max 0 (g s)) (Icc a b) volume := by
    refine (hg_int.const_mul (b - a)).mono'
      (((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hg_meas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_min (by linarith [hs.1]) (by linarith [hs.2])),
      abs_of_nonneg (le_max_left _ _)]
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by linarith [hs.2])) (le_max_left _ _)
  have htri_le : (∫ s in Icc a b, min (s - a) (b - s) * max 0 (g s)) ≤ 2 * γ := by
    have hao : a ≤ o := by dsimp only [o]; linarith
    have hob : o ≤ b := by dsimp only [o]; linarith
    have hright : (∫ s in Icc o b, (b - s) * max 0 (g s)) ≤ (V b - V o) - (b - o) * w o := by
      let μ := volume.restrict (Icc o b)
      have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
      let F : ℝ × ℝ → ℝ := fun p => if p.2 ≤ p.1 then max 0 (g p.2) else 0
      have hF_int : Integrable F (μ.prod μ) := by
        have hdom : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * max 0 (g p.2)) (μ.prod μ) :=
          (integrable_const 1).mul_prod (hg_int.mono_set (Icc_subset_Icc hao le_rfl))
        have hFm : AEStronglyMeasurable F (μ.prod μ) :=
          (hg_meas.comp measurable_snd).aestronglyMeasurable.indicator (measurableSet_le measurable_snd measurable_fst)
        refine hdom.mono' hFm (Eventually.of_forall fun p => ?_)
        dsimp only [F]; split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), one_mul]
        · rw [norm_zero, one_mul]; exact le_max_left _ _
      have hlhs : (∫ s in Icc o b, (b - s) * max 0 (g s)) = ∫ p, F p ∂(μ.prod μ) := by
        rw [integral_prod_symm _ hF_int]
        refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        change (b - s) * max 0 (g s) = ∫ x in Icc o b, F (x, s)
        have hfun : (fun x : ℝ => F (x, s)) = (Ici s).indicator (fun _ => max 0 (g s)) := by
          ext x; simp [F, indicator, mem_Ici]
        rw [hfun, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
        have hinter : Ici s ∩ Icc o b = Icc s b := by
          ext x; simp only [mem_inter_iff, mem_Ici, mem_Icc]; constructor
          · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, hs.1.trans h1, h2⟩
        rw [hinter, setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hs.2)]
      rw [hlhs, integral_prod _ hF_int]
      have hinner : ∀ x ∈ Icc o b, (∫ s in Icc o b, F (x, s)) ≤ w x - w o := by
        intro x hx
        have hfun : (fun s : ℝ => F (x, s)) = (Iic x).indicator (fun s => max 0 (g s)) := by
          ext s; simp [F, indicator, mem_Iic]
        rw [hfun, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
        have hinter : Iic x ∩ Icc o b = Icc o x := by
          ext s; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor
          · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hx.2⟩
        rw [hinter]
        exact monotoneOn_integral_max_deriv_le hx.1 (hw_mono.mono ((Icc_subset_Icc hao (hx.2)).trans hIab_sub))
      have hw_ob : IntegrableOn w (Icc o b) volume := by
        have hwExt : Monotone (fun x => w (max o (min x b))) := fun x y hxy =>
          hw_mono (hIab_sub ⟨hao.trans (le_max_left _ _), max_le hob (min_le_right _ _)⟩)
            (hIab_sub ⟨hao.trans (le_max_left _ _), max_le hob (min_le_right _ _)⟩)
            (max_le_max_left o (min_le_min_right b hxy))
        have hwm : AEStronglyMeasurable w (volume.restrict (Icc o b)) :=
          hwExt.measurable.aestronglyMeasurable.congr (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
            simp [min_eq_left hx.2, max_eq_right hx.1])
        exact Integrable.of_bound hwm (max |w o| |w b|) (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          rw [Real.norm_eq_abs, abs_le]
          have h1 := hw_mono ho_mem (hIab_sub ⟨hao.trans hx.1, hx.2⟩) hx.1
          have h2 := hw_mono (hIab_sub ⟨hao.trans hx.1, hx.2⟩) hb_mem hx.2
          constructor
          · linarith [neg_abs_le (w o), le_max_left |w o| |w b|]
          · linarith [le_abs_self (w b), le_max_right |w o| |w b|])
      calc (∫ x in Icc o b, ∫ s in Icc o b, F (x, s))
          ≤ ∫ x in Icc o b, (w x - w o) :=
            setIntegral_mono_on hF_int.integral_prod_left (hw_ob.sub (integrableOn_const (hs := by simp)))
              measurableSet_Icc hinner
        _ = (∫ x in Icc o b, w x) - (b - o) * w o := by
            rw [integral_sub hw_ob (integrableOn_const (hs := by simp)),
              setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (by linarith)]
        _ = (V b - V o) - (b - o) * w o := by
            congr 1; rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hob]
            exact (convexOn_sub_eq_integral_rightDeriv hVcv ho_mem.1 hob hb_mem.2).symm
    have hleft : (∫ s in Icc a o, (s - a) * max 0 (g s)) ≤ (o - a) * w o - (V o - V a) := by
      let μ := volume.restrict (Icc a o)
      have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
      let F : ℝ × ℝ → ℝ := fun p => if p.1 ≤ p.2 then max 0 (g p.2) else 0
      have hF_int : Integrable F (μ.prod μ) := by
        have hdom : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * max 0 (g p.2)) (μ.prod μ) :=
          (integrable_const 1).mul_prod (hg_int.mono_set (Icc_subset_Icc le_rfl hob))
        have hFm : AEStronglyMeasurable F (μ.prod μ) :=
          (hg_meas.comp measurable_snd).aestronglyMeasurable.indicator (measurableSet_le measurable_fst measurable_snd)
        refine hdom.mono' hFm (Eventually.of_forall fun p => ?_)
        dsimp only [F]; split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), one_mul]
        · rw [norm_zero, one_mul]; exact le_max_left _ _
      have hlhs : (∫ s in Icc a o, (s - a) * max 0 (g s)) = ∫ p, F p ∂(μ.prod μ) := by
        rw [integral_prod_symm _ hF_int]
        refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        change (s - a) * max 0 (g s) = ∫ x in Icc a o, F (x, s)
        have hfun : (fun x : ℝ => F (x, s)) = (Iic s).indicator (fun _ => max 0 (g s)) := by
          ext x; simp [F, indicator, mem_Iic]
        rw [hfun, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
        have hinter : Iic s ∩ Icc a o = Icc a s := by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor
          · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hs.2⟩
        rw [hinter, setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hs.1)]
      rw [hlhs, integral_prod _ hF_int]
      have hinner : ∀ x ∈ Icc a o, (∫ s in Icc a o, F (x, s)) ≤ w o - w x := by
        intro x hx
        have hfun : (fun s : ℝ => F (x, s)) = (Ici x).indicator (fun s => max 0 (g s)) := by
          ext s; simp [F, indicator, mem_Ici]
        rw [hfun, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
        have hinter : Ici x ∩ Icc a o = Icc x o := by
          ext s; simp only [mem_inter_iff, mem_Ici, mem_Icc]; constructor
          · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, hx.1.trans h1, h2⟩
        rw [hinter]
        exact monotoneOn_integral_max_deriv_le hx.2 (hw_mono.mono ((Icc_subset_Icc hx.1 hob).trans hIab_sub))
      have hw_ao : IntegrableOn w (Icc a o) volume := by
        have hwExt : Monotone (fun x => w (max a (min x o))) := fun x y hxy =>
          hw_mono (hIab_sub ⟨le_max_left _ _, (max_le hao (min_le_right _ _)).trans hob⟩)
            (hIab_sub ⟨le_max_left _ _, (max_le hao (min_le_right _ _)).trans hob⟩)
            (max_le_max_left a (min_le_min_right o hxy))
        have hwm : AEStronglyMeasurable w (volume.restrict (Icc a o)) :=
          hwExt.measurable.aestronglyMeasurable.congr (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
            simp [min_eq_left hx.2, max_eq_right hx.1])
        exact Integrable.of_bound hwm (max |w a| |w o|) (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          rw [Real.norm_eq_abs, abs_le]
          have h1 := hw_mono ha_mem (hIab_sub ⟨hx.1, hx.2.trans hob⟩) hx.1
          have h2 := hw_mono (hIab_sub ⟨hx.1, hx.2.trans hob⟩) ho_mem hx.2
          constructor
          · linarith [neg_abs_le (w a), le_max_left |w a| |w o|]
          · linarith [le_abs_self (w o), le_max_right |w a| |w o|])
      calc (∫ x in Icc a o, ∫ s in Icc a o, F (x, s))
          ≤ ∫ x in Icc a o, (w o - w x) :=
            setIntegral_mono_on hF_int.integral_prod_left ((integrableOn_const (hs := by simp)).sub hw_ao)
              measurableSet_Icc hinner
        _ = (o - a) * w o - ∫ x in Icc a o, w x := by
            rw [integral_sub (integrableOn_const (hs := by simp)) hw_ao,
              setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (by linarith)]
        _ = (o - a) * w o - (V o - V a) := by
            congr 1; rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hao]
            exact (convexOn_sub_eq_integral_rightDeriv hVcv ha_mem.1 hao ho_mem.2).symm
    have hsplit : (∫ s in Icc a b, min (s - a) (b - s) * max 0 (g s)) =
        (∫ s in Icc a o, (s - a) * max 0 (g s)) + (∫ s in Icc o b, (b - s) * max 0 (g s)) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
        ← intervalIntegral.integral_add_adjacent_intervals
          (IntegrableOn.intervalIntegrable (by rw [uIcc_of_le hao]; exact hmin_int.mono_set (Icc_subset_Icc le_rfl hob)))
          (IntegrableOn.intervalIntegrable (by rw [uIcc_of_le hob]; exact hmin_int.mono_set (Icc_subset_Icc hao le_rfl)))]
      congr 1
      · rw [intervalIntegral.integral_of_le hao, ← integral_Icc_eq_integral_Ioc]
        exact setIntegral_congr_fun measurableSet_Icc fun s hs => by
          rw [min_eq_left (by dsimp only [o] at hs; linarith [hs.2])]
      · rw [intervalIntegral.integral_of_le hob, ← integral_Icc_eq_integral_Ioc]
        exact setIntegral_congr_fun measurableSet_Icc fun s hs => by
          rw [min_eq_right (by dsimp only [o] at hs; linarith [hs.1])]
    have ho_len : (o - a) * w o = (b - o) * w o := by
      have : o - a = b - o := by dsimp only [o]; ring
      rw [this]
    rw [hsplit]; dsimp only [γ]; linarith
  refine ⟨hγ_nn, hγ_le, ?_⟩
  split_ifs with hγ0
  · rw [hγ0, mul_zero] at htri_le
    have hae0 : ∀ᵐ s ∂(volume.restrict (Icc a b)), min (s - a) (b - s) * max 0 (g s) = 0 := by
      have hnn : 0 ≤ᵐ[volume.restrict (Icc a b)] fun s => min (s - a) (b - s) * max 0 (g s) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact mul_nonneg (le_min (by linarith [hs.1]) (by linarith [hs.2])) (le_max_left _ _)
      have heq0 : (∫ s in Icc a b, min (s - a) (b - s) * max 0 (g s)) = 0 :=
        le_antisymm htri_le (integral_nonneg_of_ae hnn)
      exact (integral_eq_zero_iff_of_nonneg_ae hnn hmin_int).mp heq0
    have hsq0 : (∫ s in Icc a b, Real.sqrt (max 0 (g s))) = 0 := by
      rw [← setIntegral_congr_set Ioo_ae_eq_Icc]
      have hae_oo : ∀ᵐ s ∂(volume.restrict (Ioo a b)), Real.sqrt (max 0 (g s)) = 0 := by
        have hae' : ∀ᵐ s ∂(volume.restrict (Ioo a b)), min (s - a) (b - s) * max 0 (g s) = 0 := by
          rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc]
        filter_upwards [hae', ae_restrict_mem measurableSet_Ioo] with s hs hsI
        have hpos : 0 < min (s - a) (b - s) := lt_min (by linarith [hsI.1]) (by linarith [hsI.2])
        have hg0 : max 0 (g s) = 0 := (mul_eq_zero.mp hs).resolve_left hpos.ne'
        rw [hg0, Real.sqrt_zero]
      calc (∫ s in Ioo a b, Real.sqrt (max 0 (g s))) = ∫ _s in Ioo a b, (0 : ℝ) := integral_congr_ae hae_oo
        _ = 0 := integral_zero _ _
    rw [hsq0]; norm_num
  · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ_nn (Ne.symm hγ0)
    let ψ : ℝ → ℝ := fun s => min (s - a) (b - s) + γ * (b - a)
    have hψ_pos : ∀ s ∈ Icc a b, γ * (b - a) ≤ ψ s := fun s hs => by
      dsimp only [ψ]; linarith [le_min (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)]
    have hψ_cont : Continuous ψ := ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id)).add continuous_const
    have hinv_cont : ContinuousOn (fun s => (ψ s)⁻¹) (Icc a b) :=
      hψ_cont.continuousOn.inv₀ fun s hs => (lt_of_lt_of_le (mul_pos hγ_pos hL) (hψ_pos s hs)).ne'
    have hinv_int : IntegrableOn (fun s => (ψ s)⁻¹) (Icc a b) volume :=
      hinv_cont.integrableOn_compact isCompact_Icc
    have hA_val : (∫ s in Icc a b, (ψ s)⁻¹) ≤ 2 * Real.log (Real.exp 1 / γ) := by
      have hao : a ≤ o := by dsimp only [o]; linarith
      have hob : o ≤ b := by dsimp only [o]; linarith
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
        ← intervalIntegral.integral_add_adjacent_intervals
          (IntegrableOn.intervalIntegrable (by rw [uIcc_of_le hao]; exact hinv_int.mono_set (Icc_subset_Icc le_rfl hob)))
          (IntegrableOn.intervalIntegrable (by rw [uIcc_of_le hob]; exact hinv_int.mono_set (Icc_subset_Icc hao le_rfl)))]
      have h1 : (∫ s in a..o, (ψ s)⁻¹) = Real.log ((1 / 2 + γ) / γ) := by
        have hcongr : (∫ s in a..o, (ψ s)⁻¹) = ∫ s in a..o, ((s - a) + γ * (b - a))⁻¹ := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le hao] at hs
          dsimp only [ψ]; rw [min_eq_left (by dsimp only [o] at hs; linarith [hs.2])]
        rw [hcongr]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => Real.log ((s - a) + γ * (b - a)))
          (f' := fun s => ((s - a) + γ * (b - a))⁻¹) (a := a) (b := o)
          (fun s hs => by
            rw [uIcc_of_le hao] at hs
            have hpos : 0 < (s - a) + γ * (b - a) := by nlinarith [hs.1, hγ_pos, hL]
            have hd1 : HasDerivAt (fun r : ℝ => (r - a) + γ * (b - a)) 1 s := by
              convert ((hasDerivAt_id s).sub (hasDerivAt_const s a)).add (hasDerivAt_const s (γ * (b - a))) using 1
              · ext r; simp
              · simp
            have hd2 := hd1.log hpos.ne'
            simpa [one_div] using hd2)
          ((hinv_cont.mono (by rw [uIcc_of_le hao]; exact Icc_subset_Icc le_rfl hob)).congr fun s hs => by
            rw [uIcc_of_le hao] at hs; dsimp only [ψ]
            rw [min_eq_left (by dsimp only [o] at hs; linarith [hs.2])]).intervalIntegrable
        rw [hftc, sub_self, zero_add, ← Real.log_div (by dsimp only [o]; nlinarith [hγ_pos, hL]) (mul_pos hγ_pos hL).ne']
        congr 1; dsimp only [o]; field_simp [hL.ne', hγ_pos.ne']; ring
      have h2 : (∫ s in o..b, (ψ s)⁻¹) = Real.log ((1 / 2 + γ) / γ) := by
        have hcongr : (∫ s in o..b, (ψ s)⁻¹) = ∫ s in o..b, ((b - s) + γ * (b - a))⁻¹ := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le hob] at hs
          dsimp only [ψ]; rw [min_eq_right (by dsimp only [o] at hs; linarith [hs.1])]
        rw [hcongr]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => -Real.log ((b - s) + γ * (b - a)))
          (f' := fun s => ((b - s) + γ * (b - a))⁻¹) (a := o) (b := b)
          (fun s hs => by
            rw [uIcc_of_le hob] at hs
            have hpos : 0 < (b - s) + γ * (b - a) := by nlinarith [hs.2, hγ_pos, hL]
            have hd1 : HasDerivAt (fun r : ℝ => (b - r) + γ * (b - a)) (-1) s := by
              convert ((hasDerivAt_const s b).sub (hasDerivAt_id s)).add (hasDerivAt_const s (γ * (b - a))) using 1
              · ext r; simp
              · simp
            have hd2 := (hd1.log hpos.ne').neg
            convert hd2 using 1
            simp [neg_div, one_div])
          ((hinv_cont.mono (by rw [uIcc_of_le hob]; exact Icc_subset_Icc hao le_rfl)).congr fun s hs => by
            rw [uIcc_of_le hob] at hs; dsimp only [ψ]
            rw [min_eq_right (by dsimp only [o] at hs; linarith [hs.1])]).intervalIntegrable
        rw [hftc, sub_self, zero_add, neg_sub_neg,
          ← Real.log_div (by dsimp only [o]; nlinarith [hγ_pos, hL]) (mul_pos hγ_pos hL).ne']
        congr 1; dsimp only [o]; field_simp [hL.ne', hγ_pos.ne']; ring
      rw [h1, h2]
      have he_ge : 1 / 2 + γ ≤ Real.exp 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        linarith
      have hlog_le : Real.log ((1 / 2 + γ) / γ) ≤ Real.log (Real.exp 1 / γ) :=
        Real.log_le_log (div_pos (by linarith) hγ_pos) (div_le_div_of_nonneg_right he_ge hγ_pos.le)
      linarith
    have hψg_int : IntegrableOn (fun s => ψ s * max 0 (g s)) (Icc a b) volume := by
      have hrew : (fun s => ψ s * max 0 (g s)) =
          fun s => min (s - a) (b - s) * max 0 (g s) + (γ * (b - a)) * max 0 (g s) := by
        ext s; dsimp only [ψ]; ring
      rw [hrew]; exact hmin_int.add (hg_int.const_mul _)
    have hB_val : (∫ s in Icc a b, ψ s * max 0 (g s)) ≤ 6 * γ := by
      have hrew : (fun s => ψ s * max 0 (g s)) =
          fun s => min (s - a) (b - s) * max 0 (g s) + (γ * (b - a)) * max 0 (g s) := by
        ext s; dsimp only [ψ]; ring
      rw [hrew, integral_add hmin_int (hg_int.const_mul _), integral_const_mul]
      have hmul : (γ * (b - a)) * (∫ s in Icc a b, max 0 (g s)) ≤ (γ * (b - a)) * ((4 * τ) / (b - a)) :=
        mul_le_mul_of_nonneg_left hmass_le (mul_pos hγ_pos hL).le
      have hsimp : (γ * (b - a)) * ((4 * τ) / (b - a)) = 4 * τ * γ := by field_simp [hL.ne']
      rw [hsimp] at hmul
      nlinarith
    set A := ∫ s in Icc a b, (ψ s)⁻¹
    set B := ∫ s in Icc a b, ψ s * max 0 (g s)
    have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Icc fun s hs =>
      inv_nonneg.mpr (le_trans (mul_pos hγ_pos hL).le (hψ_pos s hs))
    have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Icc fun s hs =>
      mul_nonneg (le_trans (mul_pos hγ_pos hL).le (hψ_pos s hs)) (le_max_left _ _)
    have hsqrt_int : IntegrableOn (fun s => Real.sqrt (max 0 (g s))) (Icc a b) volume := by
      refine (hinv_int.add hψg_int).mono' (Real.continuous_sqrt.measurable.comp hg_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hψp : 0 < ψ s := lt_of_lt_of_le (mul_pos hγ_pos hL) (hψ_pos s hs)
      have hsq : Real.sqrt (max 0 (g s)) = Real.sqrt ((ψ s)⁻¹) * Real.sqrt (ψ s * max 0 (g s)) := by
        rw [← Real.sqrt_mul (inv_nonneg.mpr hψp.le), ← mul_assoc, inv_mul_cancel₀ hψp.ne', one_mul]
      rw [hsq]
      have h1 : Real.sqrt ((ψ s)⁻¹) ^ 2 = (ψ s)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hψp.le)
      have h2 : Real.sqrt (ψ s * max 0 (g s)) ^ 2 = ψ s * max 0 (g s) := Real.sq_sqrt (mul_nonneg hψp.le (le_max_left _ _))
      have h3 : 0 ≤ (Real.sqrt ((ψ s)⁻¹) - Real.sqrt (ψ s * max 0 (g s))) ^ 2 := sq_nonneg _
      have h4 : 0 ≤ Real.sqrt ((ψ s)⁻¹) * Real.sqrt (ψ s * max 0 (g s)) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      change Real.sqrt ((ψ s)⁻¹) * Real.sqrt (ψ s * max 0 (g s)) ≤ (ψ s)⁻¹ + ψ s * max 0 (g s)
      linarith
    have hCS : (∫ s in Icc a b, Real.sqrt (max 0 (g s))) ^ 2 ≤ A * B := by
      have hforall : ∀ t : ℝ, 0 < t →
          2 * (∫ s in Icc a b, Real.sqrt (max 0 (g s))) ≤ t * A + t⁻¹ * B := by
        intro t ht
        have hle : (∫ s in Icc a b, 2 * Real.sqrt (max 0 (g s))) ≤
            ∫ s in Icc a b, (t * (ψ s)⁻¹ + t⁻¹ * (ψ s * max 0 (g s))) := by
          refine setIntegral_mono_on (hsqrt_int.const_mul 2) ((hinv_int.const_mul t).add (hψg_int.const_mul t⁻¹))
            measurableSet_Icc fun s hs => ?_
          have hψp : 0 < ψ s := lt_of_lt_of_le (mul_pos hγ_pos hL) (hψ_pos s hs)
          have hsq : Real.sqrt (max 0 (g s)) =
              Real.sqrt (t * (ψ s)⁻¹) * Real.sqrt (t⁻¹ * (ψ s * max 0 (g s))) := by
            rw [← Real.sqrt_mul (by positivity)]
            congr 1; field_simp [ht.ne', hψp.ne']
          rw [hsq]
          have h1 : Real.sqrt (t * (ψ s)⁻¹) ^ 2 = t * (ψ s)⁻¹ := Real.sq_sqrt (by positivity)
          have h2 : Real.sqrt (t⁻¹ * (ψ s * max 0 (g s))) ^ 2 = t⁻¹ * (ψ s * max 0 (g s)) :=
            Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ht.le) (mul_nonneg hψp.le (le_max_left _ _)))
          have h3 : 0 ≤ (Real.sqrt (t * (ψ s)⁻¹) - Real.sqrt (t⁻¹ * (ψ s * max 0 (g s)))) ^ 2 := sq_nonneg _
          linarith
        rw [integral_const_mul, integral_add (hinv_int.const_mul t) (hψg_int.const_mul t⁻¹),
          integral_const_mul, integral_const_mul] at hle
        exact hle
      by_cases hB0 : B = 0
      · have hI0 : (∫ s in Icc a b, Real.sqrt (max 0 (g s))) ≤ 0 := by
          by_contra hpos; push Not at hpos
          set I := ∫ s in Icc a b, Real.sqrt (max 0 (g s))
          have hA_pos : 0 < A + 1 := by linarith
          have h1 := hforall (I / (A + 1)) (div_pos hpos hA_pos)
          rw [hB0, mul_zero, add_zero] at h1
          have h2 : I / (A + 1) * A ≤ I := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hA_pos]; nlinarith
          linarith
        have hI_nn : 0 ≤ ∫ s in Icc a b, Real.sqrt (max 0 (g s)) :=
          setIntegral_nonneg measurableSet_Icc fun _ _ => Real.sqrt_nonneg _
        have : (∫ s in Icc a b, Real.sqrt (max 0 (g s))) = 0 := le_antisymm hI0 hI_nn
        rw [this, hB0]; norm_num
      · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        by_cases hA0 : A = 0
        · have hI0 : (∫ s in Icc a b, Real.sqrt (max 0 (g s))) ≤ 0 := by
            by_contra hpos; push Not at hpos
            set I := ∫ s in Icc a b, Real.sqrt (max 0 (g s))
            have h1 := hforall (B / I) (div_pos hB_pos hpos)
            rw [hA0, mul_zero, zero_add, inv_div, div_mul_cancel₀ _ hB_pos.ne'] at h1
            linarith
          have hI_nn : 0 ≤ ∫ s in Icc a b, Real.sqrt (max 0 (g s)) :=
            setIntegral_nonneg measurableSet_Icc fun _ _ => Real.sqrt_nonneg _
          have : (∫ s in Icc a b, Real.sqrt (max 0 (g s))) = 0 := le_antisymm hI0 hI_nn
          rw [this, hA0]; norm_num
        · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
          have h1 := hforall (Real.sqrt (B / A)) (Real.sqrt_pos.mpr (div_pos hB_pos hA_pos))
          have h2 : Real.sqrt (B / A) * A = Real.sqrt (A * B) := by
            rw [Real.sqrt_div hB_pos.le, div_mul_eq_mul_div, Real.sqrt_mul hA_pos.le,
              show Real.sqrt B * A = Real.sqrt B * (Real.sqrt A * Real.sqrt A) from by rw [Real.mul_self_sqrt hA_pos.le],
              ← mul_assoc, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hA_pos).ne', mul_comm]
          have h3 : (Real.sqrt (B / A))⁻¹ * B = Real.sqrt (A * B) := by
            rw [Real.sqrt_div hB_pos.le, inv_div, div_mul_eq_mul_div, Real.sqrt_mul hA_pos.le,
              show Real.sqrt A * B = Real.sqrt A * (Real.sqrt B * Real.sqrt B) from by rw [Real.mul_self_sqrt hB_pos.le],
              ← mul_assoc, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hB_pos).ne']
          rw [h2, h3] at h1
          have hI_nn : 0 ≤ ∫ s in Icc a b, Real.sqrt (max 0 (g s)) :=
            setIntegral_nonneg measurableSet_Icc fun _ _ => Real.sqrt_nonneg _
          have hle : (∫ s in Icc a b, Real.sqrt (max 0 (g s))) ≤ Real.sqrt (A * B) := by linarith
          calc (∫ s in Icc a b, Real.sqrt (max 0 (g s))) ^ 2
              ≤ (Real.sqrt (A * B)) ^ 2 := pow_le_pow_left₀ hI_nn hle 2
            _ = A * B := Real.sq_sqrt (mul_nonneg hA_nn hB_nn)
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 / γ) := by
      have : 1 ≤ Real.exp 1 / γ := by
        rw [one_le_div hγ_pos]; linarith [Real.add_one_le_exp (1 : ℝ)]
      exact Real.log_nonneg this
    calc (∫ s in Icc a b, Real.sqrt (max 0 (g s))) ^ 2 ≤ A * B := hCS
      _ ≤ (2 * Real.log (Real.exp 1 / γ)) * (6 * γ) :=
          mul_le_mul hA_val hB_val hB_nn (by positivity)
      _ = 12 * γ * Real.log (Real.exp 1 / γ) := by ring

/-! ### Radon-Nikodym bounded density, odd subgaussian bound, midpoint law comparison, and `covOpLe` -/

lemma radon_nikodym_bounded_density {n : ℕ} {ν ρ : Measure (Space n)}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {c : ℝ} (hc : 1 ≤ c)
    (hle : ν ≤ ENNReal.ofReal c • ρ) :
    ∃ φ : Space n → ℝ, Measurable φ ∧ (∀ y, 0 ≤ φ y ∧ φ y ≤ c) ∧
      (∫ y, φ y ∂ρ) = 1 ∧
      ∀ F : Space n → ℝ, Measurable F → (∃ M : ℝ, ∀ y, |F y| ≤ M) →
        (∫ y, F y ∂ν) = ∫ y, F y * φ y ∂ρ := by
  have hc0 : 0 < c := by linarith
  have hac : ν ≪ ρ := (Measure.absolutelyContinuous_of_le hle).trans (by
    intro s hs; rw [smul_apply, hs, smul_zero])
  have hwd : ρ.withDensity (ν.rnDeriv ρ) = ν := by
    have h0 : ν.singularPart ρ = 0 := (Measure.singularPart_eq_zero ν ρ).mpr hac
    have h1 := Measure.rnDeriv_add_singularPart ν ρ
    rwa [h0, add_zero] at h1
  -- Show ν.rnDeriv ρ ≤ᵐ[ρ] ENNReal.ofReal c
  have hrn_le : ν.rnDeriv ρ ≤ᵐ[ρ] fun _ => ENNReal.ofReal c := by
    have hAk : ∀ k : ℕ, ρ {y | ENNReal.ofReal (c + 1 / ((k : ℝ) + 1)) ≤ ν.rnDeriv ρ y} = 0 := by
      intro k
      let A := {y | ENNReal.ofReal (c + 1 / ((k : ℝ) + 1)) ≤ ν.rnDeriv ρ y}
      have hAm : MeasurableSet A := measurableSet_le measurable_const (Measure.measurable_rnDeriv ν ρ)
      have h1 : ENNReal.ofReal (c + 1 / ((k : ℝ) + 1)) * ρ A ≤ ν A := by
        rw [← hwd, withDensity_apply _ hAm]
        calc ENNReal.ofReal (c + 1 / ((k : ℝ) + 1)) * ρ A
            = ∫⁻ _y in A, ENNReal.ofReal (c + 1 / ((k : ℝ) + 1)) ∂ρ := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ y in A, ν.rnDeriv ρ y ∂ρ := setLIntegral_mono' hAm fun y hy => hy
      have h2 : ν A ≤ ENNReal.ofReal c * ρ A := by simpa [smul_apply, smul_eq_mul] using hle A
      have h3 : ENNReal.ofReal (c + 1 / ((k : ℝ) + 1)) * ρ A ≤ ENNReal.ofReal c * ρ A := h1.trans h2
      by_contra hne
      have hfin : ρ A ≠ ⊤ := measure_ne_top ρ A
      have hinv_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hlt : ENNReal.ofReal c < ENNReal.ofReal (c + 1 / ((k : ℝ) + 1)) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      have hlt2 : ENNReal.ofReal c * ρ A < ENNReal.ofReal (c + 1 / ((k : ℝ) + 1)) * ρ A := by
        rw [mul_comm, mul_comm (ENNReal.ofReal (c + 1 / ((k : ℝ) + 1)))]
        exact ENNReal.mul_lt_mul_right hne hfin hlt
      exact not_lt_of_ge h3 hlt2
    have hnull : ρ (⋃ k : ℕ, {y | ENNReal.ofReal (c + 1 / ((k : ℝ) + 1)) ≤ ν.rnDeriv ρ y}) = 0 :=
      measure_iUnion_null hAk
    change ∀ᵐ y ∂ρ, ν.rnDeriv ρ y ≤ ENNReal.ofReal c
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) hnull
    simp only [mem_ofPred_eq, not_le] at hy
    rw [mem_iUnion]
    by_cases htop : ν.rnDeriv ρ y = ⊤
    · exact ⟨0, by simp [htop]⟩
    · have hreal : c < (ν.rnDeriv ρ y).toReal := by
        have h1 : ENNReal.ofReal c < ENNReal.ofReal (ν.rnDeriv ρ y).toReal := by
          rwa [ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (pos_iff_ne_zero.mp (lt_of_le_of_lt zero_le hy)) htop)).mp h1
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hreal)
      refine ⟨k, ?_⟩
      have hle_r : c + 1 / ((k : ℝ) + 1) ≤ (ν.rnDeriv ρ y).toReal := by linarith
      calc ENNReal.ofReal (c + 1 / ((k : ℝ) + 1)) ≤ ENNReal.ofReal (ν.rnDeriv ρ y).toReal :=
            ENNReal.ofReal_le_ofReal hle_r
        _ = ν.rnDeriv ρ y := ENNReal.ofReal_toReal htop
  let φ : Space n → ℝ := fun y => min c (ν.rnDeriv ρ y).toReal
  have hφ_m : Measurable φ := measurable_const.min (Measure.measurable_rnDeriv ν ρ).ennreal_toReal
  have hφ_bd : ∀ y, 0 ≤ φ y ∧ φ y ≤ c := fun y => ⟨le_min hc0.le ENNReal.toReal_nonneg, min_le_left _ _⟩
  have hφ_ae : (fun y => (ν.rnDeriv ρ y).toReal) =ᵐ[ρ] φ := by
    filter_upwards [hrn_le] with y hy
    have hlt_top : ν.rnDeriv ρ y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy
    have hle_r : (ν.rnDeriv ρ y).toReal ≤ c := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
      rwa [ENNReal.toReal_ofReal hc0.le] at this
    exact (min_eq_right hle_r).symm
  have hφ_int : ∀ F : Space n → ℝ, Measurable F → (∃ M : ℝ, ∀ y, |F y| ≤ M) →
      (∫ y, F y ∂ν) = ∫ y, F y * φ y ∂ρ := by
    intro F hFm ⟨M, hM⟩
    rw [← hwd, integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ν ρ)
      (hrn_le.mono fun y hy => lt_of_le_of_lt hy ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (hφ_ae.mono fun y hy => ?_)
    simp only [smul_eq_mul, hy, mul_comm]
  have hφ_mass : (∫ y, φ y ∂ρ) = 1 := by
    have h := hφ_int (fun _ => (1 : ℝ)) measurable_const ⟨1, fun _ => by norm_num⟩
    simp only [one_mul, integral_const, smul_eq_mul] at h
    have huniv : ν.real Set.univ = 1 := by simp [Measure.real]
    rw [huniv, one_mul] at h
    exact h.symm
  exact ⟨φ, hφ_m, hφ_bd, hφ_mass, hφ_int⟩

lemma cosh_le_exp_half_sq_local (u : ℝ) : Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  -- Proof via power series comparison or monotone derivative, matching ScalarMarginals!
  wlog hu : 0 ≤ u generalizing u
  · have := this (-u) (by linarith); simpa [Real.cosh_neg] using this
  have hderiv_sinh : ∀ t : ℝ, HasDerivAt Real.sinh (Real.cosh t) t := fun t => by
    have h1 : Real.sinh = fun s => (Real.exp s - Real.exp (-s)) / 2 := funext Real.sinh_eq
    rw [h1, Real.cosh_eq]
    convert ((Real.hasDerivAt_exp t).sub ((hasDerivAt_id t).neg.exp)).div_const 2 using 1
    · ext s; simp
    · simp
  have hderiv_cosh : ∀ t : ℝ, HasDerivAt Real.cosh (Real.sinh t) t := fun t => by
    have h1 : Real.cosh = fun s => (Real.exp s + Real.exp (-s)) / 2 := funext Real.cosh_eq
    rw [h1, Real.sinh_eq]
    convert ((Real.hasDerivAt_exp t).add ((hasDerivAt_id t).neg.exp)).div_const 2 using 1
    · ext s; simp
    · simp; ring
  have hdiff_sinh : Differentiable ℝ Real.sinh := fun s => (hderiv_sinh s).differentiableAt
  have hdiff_cosh : Differentiable ℝ Real.cosh := fun s => (hderiv_cosh s).differentiableAt
  have h1_cosh : ∀ t : ℝ, 1 ≤ Real.cosh t := fun t => by
    rw [Real.cosh_eq]
    have h1 : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [sq_nonneg (Real.exp (t / 2) - Real.exp (-(t / 2)))]
  have hle_sinh : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht => by
    have hm : MonotoneOn (fun s => Real.sinh s - s) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (Real.continuous_sinh.sub continuous_id).continuousOn
        (hdiff_sinh.sub differentiable_id).differentiableOn fun s _ => by
          have hd : HasDerivAt (fun r => Real.sinh r - r) (Real.cosh s - 1) s :=
            (hderiv_sinh s).sub (hasDerivAt_id s)
          rw [hd.deriv]; linarith [h1_cosh s]
    have := hm (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    simp only [Real.sinh_zero, sub_zero] at this; linarith
  have hsinh_le : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.cosh t := fun t ht => by
    have hm : MonotoneOn (fun s => s * Real.cosh s - Real.sinh s) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
        ((differentiable_id.mul hdiff_cosh).sub hdiff_sinh).differentiableOn
        fun s hs => by
          have hd : HasDerivAt (fun r => r * Real.cosh r - Real.sinh r) (s * Real.sinh s) s := by
            convert ((hasDerivAt_id s).mul (hderiv_cosh s)).sub (hderiv_sinh s) using 1
            · ext r; simp
            · simp
          rw [hd.deriv]; rw [interior_Ici] at hs
          exact mul_nonneg hs.le (le_trans hs.le (hle_sinh s hs.le))
    have := hm (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    simp only [zero_mul, Real.sinh_zero, sub_self] at this; linarith
  have hanti : AntitoneOn (fun t : ℝ => Real.cosh t * Real.exp (-(t ^ 2 / 2))) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (by fun_prop : Continuous fun t : ℝ => Real.cosh t * Real.exp (-(t ^ 2 / 2))).continuousOn
      (hdiff_cosh.mul (((differentiable_id.pow 2).div_const 2).neg.exp)).differentiableOn
      fun t ht => ?_
    rw [interior_Ici] at ht
    have h1 : HasDerivAt (fun r : ℝ => -(r ^ 2 / 2)) (-t) t := by
      convert ((hasDerivAt_pow 2 t).div_const 2).neg using 1
      simp
    have hd : HasDerivAt (fun r : ℝ => Real.cosh r * Real.exp (-(r ^ 2 / 2)))
        ((Real.sinh t - t * Real.cosh t) * Real.exp (-(t ^ 2 / 2))) t := by
      convert (hderiv_cosh t).mul h1.exp using 1; ring
    rw [hd.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hsinh_le t ht.le]) (Real.exp_pos _).le
  have hg := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  simp only [Real.cosh_zero, zero_pow (by omega : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, mul_one] at hg
  have hmul := mul_le_mul_of_nonneg_right hg (Real.exp_pos (u ^ 2 / 2)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

lemma cube_bounded_first_moment_odd {n : ℕ} (hn : 1 ≤ n)
    {g : ℝ → ℝ} {M : ℝ} (hM : 0 < M) (hg_cont : Continuous g)
    (hg_odd : ∀ t, g (-t) = -g t) (hg_bd : ∀ t ∈ Icc (-1 : ℝ) 1, |g t| ≤ M)
    {h : Space n → ℝ} (hm : Measurable h) (hbd : ∀ x ∈ cube n, 0 ≤ h x ∧ h x ≤ 1)
    (hb0 : 0 < ∫ x, h x ∂(cubeProb n)) :
    let b : ℝ := ∫ x, h x ∂(cubeProb n)
    ∑ i : Fin n, (∫ x, g (x i) * h x ∂(cubeProb n)) ^ 2 ≤
      (2 * M * b * Real.sqrt (Real.log (Real.exp 1 / b))) ^ 2 := by
  intro b
  have := cubeProb_isProbabilityMeasure n
  have hb1 : b ≤ 1 := by
    have hint : Integrable h (cubeProb n) :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (ae_cubeProb_mem n |>.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbd x hx).1]; exact (hbd x hx).2)
    calc b = ∫ x, h x ∂(cubeProb n) := rfl
      _ ≤ ∫ _x, (1 : ℝ) ∂(cubeProb n) := integral_mono_ae hint (integrable_const 1) (ae_cubeProb_mem n |>.mono fun x hx => (hbd x hx).2)
      _ = 1 := by simp
  let w : Fin n → ℝ := fun i => ∫ x, g (x i) * h x ∂(cubeProb n)
  set r : ℝ := Real.sqrt (∑ i : Fin n, (w i) ^ 2)
  have hsum_nn : 0 ≤ ∑ i : Fin n, (w i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr_sq : r ^ 2 = ∑ i : Fin n, (w i) ^ 2 := Real.sq_sqrt hsum_nn
  by_cases hr0 : r = 0
  · have hsum0 : ∑ i : Fin n, (w i) ^ 2 = 0 := by rw [← hr_sq, hr0]; norm_num
    rw [hsum0]; exact sq_nonneg _
  have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
  let v : Fin n → ℝ := fun i => w i / r
  have hv_norm : ∑ i : Fin n, (v i) ^ 2 = 1 := by
    simp only [v, div_pow, ← Finset.sum_div, hr_sq]
    exact div_self (by rw [← hr_sq]; exact pow_ne_zero 2 hr_pos.ne')
  -- MGF bound: E[exp(lam * ∑ v_i g(x_i))] ≤ exp(M^2 * lam^2 / 2)!
  have hmgf : ∀ lam : ℝ, (∫ x, Real.exp (lam * ∑ i : Fin n, v i * g (x i)) ∂(cubeProb n)) ≤
      Real.exp (M ^ 2 * lam ^ 2 / 2) := by
    intro lam
    unfold cubeProb
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul,
      ← integral_indicator (Witnesses.cube_symmBody n).compact.isClosed.measurableSet]
    have hprod_fun : (cube n).indicator (fun x : Space n => Real.exp (lam * ∑ i : Fin n, v i * g (x i))) =
        fun x => ∏ i : Fin n, (Icc (-1 : ℝ) 1).indicator (fun t => Real.exp (lam * v i * g t)) (x i) := by
      ext x
      by_cases hx : x ∈ cube n
      · rw [indicator_of_mem hx, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [indicator_of_mem ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i))]; congr 1; ring
      · rw [indicator_of_notMem hx]
        have hex : ∃ i : Fin n, x i ∉ Icc (-1 : ℝ) 1 := by
          by_contra hall; push Not at hall
          exact hx (Witnesses.cube_eq_pi n ▸ fun i _ => hall i)
        obtain ⟨i, hi⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
    rw [hprod_fun, show (volume : Measure (Space n)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) from rfl,
      MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure ℝ))]
    have h1d_mgf : ∀ s : ℝ, (∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun u => Real.exp (s * g u)) t) ≤
        2 * Real.exp ((M * s) ^ 2 / 2) := by
      intro s
      rw [integral_indicator measurableSet_Icc]
      have hneg : (∫ t in Icc (-1 : ℝ) 1, Real.exp (-(s * g t))) = ∫ t in Icc (-1 : ℝ) 1, Real.exp (s * g t) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        have hc := intervalIntegral.integral_comp_neg (fun t => Real.exp (s * g t)) (a := (-1 : ℝ)) (b := 1)
        simpa [hg_odd, mul_neg] using hc
      have hcosh_eq : (∫ t in Icc (-1 : ℝ) 1, Real.exp (s * g t)) =
          ∫ t in Icc (-1 : ℝ) 1, Real.cosh (s * g t) := by
        have hadd : (∫ t in Icc (-1 : ℝ) 1, (Real.exp (s * g t) + Real.exp (-(s * g t)))) =
            2 * ∫ t in Icc (-1 : ℝ) 1, Real.exp (s * g t) := by
          have hi1 : IntegrableOn (fun t => Real.exp (s * g t)) (Icc (-1 : ℝ) 1) volume :=
            (Real.continuous_exp.comp (continuous_const.mul hg_cont)).continuousOn.integrableOn_compact isCompact_Icc
          have hi2 : IntegrableOn (fun t => Real.exp (-(s * g t))) (Icc (-1 : ℝ) 1) volume :=
            (Real.continuous_exp.comp (continuous_const.mul hg_cont).neg).continuousOn.integrableOn_compact isCompact_Icc
          rw [integral_add hi1 hi2, hneg]; ring
        have hfun : (fun t : ℝ => Real.cosh (s * g t)) =
            fun t => (1 / 2 : ℝ) * (Real.exp (s * g t) + Real.exp (-(s * g t))) := by
          ext t; rw [Real.cosh_eq]; ring
        rw [hfun, integral_const_mul, hadd]; ring
      rw [hcosh_eq]
      calc ∫ t in Icc (-1 : ℝ) 1, Real.cosh (s * g t)
          ≤ ∫ _t in Icc (-1 : ℝ) 1, Real.exp ((M * s) ^ 2 / 2) := by
            refine setIntegral_mono_on
              ((Real.continuous_cosh.comp (continuous_const.mul hg_cont)).continuousOn.integrableOn_compact isCompact_Icc)
              (integrableOn_const (hs := by simp)) measurableSet_Icc fun t ht => ?_
            calc Real.cosh (s * g t) ≤ Real.exp ((s * g t) ^ 2 / 2) := cosh_le_exp_half_sq_local (s * g t)
              _ ≤ Real.exp ((M * s) ^ 2 / 2) := Real.exp_le_exp.mpr (by
                have hgt2 : (g t) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd t ht) 2
                have h1 : (s * g t) ^ 2 = s ^ 2 * (g t) ^ 2 := by ring
                have h2 : (M * s) ^ 2 = s ^ 2 * M ^ 2 := by ring
                rw [h1, h2]; nlinarith [sq_nonneg s])
        _ = 2 * Real.exp ((M * s) ^ 2 / 2) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]; norm_num
    have hprod_le : (∏ i : Fin n, ∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun u => Real.exp (lam * v i * g u)) t) ≤
        ∏ i : Fin n, (2 * Real.exp ((M * (lam * v i)) ^ 2 / 2)) := by
      have hind : ∀ s : Finset (Fin n),
          (∏ i ∈ s, ∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun u => Real.exp (lam * v i * g u)) t) ≤
            ∏ i ∈ s, (2 * Real.exp ((M * (lam * v i)) ^ 2 / 2)) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          refine mul_le_mul (h1d_mgf (lam * v a)) ih ?_ (by positivity)
          exact Finset.prod_nonneg fun i _ => by
            rw [integral_indicator measurableSet_Icc]
            exact setIntegral_nonneg measurableSet_Icc fun _ _ => (Real.exp_pos _).le
      exact hind Finset.univ
    have hrhs_eq : (∏ i : Fin n, (2 * Real.exp ((M * (lam * v i)) ^ 2 / 2))) =
        (2 : ℝ) ^ n * Real.exp (M ^ 2 * lam ^ 2 / 2) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
      congr 2
      calc ∑ i : Fin n, (M * (lam * v i)) ^ 2 / 2
          = (M ^ 2 * lam ^ 2 / 2) * ∑ i : Fin n, (v i) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = M ^ 2 * lam ^ 2 / 2 := by rw [hv_norm, mul_one]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    calc ((2 : ℝ) ^ n)⁻¹ * (∏ i : Fin n, ∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun u => Real.exp (lam * v i * g u)) t)
        ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * Real.exp (M ^ 2 * lam ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (hprod_le.trans_eq hrhs_eq) (inv_nonneg.mpr h2pos.le)
      _ = Real.exp (M ^ 2 * lam ^ 2 / 2) := by rw [← mul_assoc, inv_mul_cancel₀ h2pos.ne', one_mul]
  -- Young-type inequality with lam = √(2 log(e / b)) / M
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 / b) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hb0.ne', Real.log_exp]; linarith [Real.log_nonpos hb0.le hb1]
  set lam : ℝ := Real.sqrt (2 * Real.log (Real.exp 1 / b)) / M
  have hlam_pos : 0 < lam := div_pos (Real.sqrt_pos.mpr (by linarith)) hM
  have hlam_sq : M ^ 2 * lam ^ 2 = 2 * Real.log (Real.exp 1 / b) := by
    dsimp only [lam]; rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hM.ne'), Real.sq_sqrt (by linarith)]
  let Z : Space n → ℝ := fun x => ∑ i : Fin n, v i * g (x i)
  have hZ_cont : Continuous Z := by
    unfold Z; fun_prop
  have hr_eq : r = ∫ x, Z x * h x ∂(cubeProb n) := by
    have h1 : (∫ x, Z x * h x ∂(cubeProb n)) = ∑ i : Fin n, v i * w i := by
      have hfun : (fun x : Space n => Z x * h x) = fun x => ∑ i : Fin n, v i * (g (x i) * h x) := by
        ext x; simp only [Z, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfun, integral_finset_sum_local Finset.univ (fun i x => v i * (g (x i) * h x))]
      · refine Finset.sum_congr rfl fun i _ => integral_const_mul (v i) _
      · intro i _
        have hgm : Measurable (fun x : Space n => v i * (g (x i) * h x)) :=
          measurable_const.mul ((hg_cont.measurable.comp (measurable_pi_apply i)).mul hm)
        refine Integrable.of_bound hgm.aestronglyMeasurable (|v i| * M) (ae_cubeProb_mem n |>.mono fun x hx => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hbd x hx).1]
        have hgi : |g (x i)| ≤ M := hg_bd (x i) ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i))
        have hgh : |g (x i)| * h x ≤ M := by nlinarith [abs_nonneg (g (x i)), (hbd x hx).1, (hbd x hx).2]
        exact mul_le_mul_of_nonneg_left hgh (abs_nonneg _)
    rw [h1]
    simp only [v, div_mul_eq_mul_div, ← sq, ← Finset.sum_div, ← hr_sq]
    field_simp [hr_pos.ne']
  have hpt_young : ∀ x ∈ cube n,
      h x * (lam * Z x - M ^ 2 * lam ^ 2 / 2 + Real.log b) ≤ b * Real.exp (lam * Z x - M ^ 2 * lam ^ 2 / 2) := by
    intro x hx
    set u := lam * Z x - M ^ 2 * lam ^ 2 / 2
    have heq : b * Real.exp u = Real.exp (u + Real.log b) := by rw [Real.exp_add, Real.exp_log hb0, mul_comm]
    rw [heq]
    rcases le_total (u + Real.log b) 0 with hneg | hpos
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (hbd x hx).1 hneg) (Real.exp_pos _).le
    · calc h x * (u + Real.log b) ≤ 1 * (u + Real.log b) := mul_le_mul_of_nonneg_right (hbd x hx).2 hpos
        _ ≤ Real.exp (u + Real.log b) := by linarith [Real.add_one_le_exp (u + Real.log b)]
  have hint_h : Integrable h (cubeProb n) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_cubeProb_mem n |>.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbd x hx).1]; exact (hbd x hx).2)
  have hint_Zh : Integrable (fun x => Z x * h x) (cubeProb n) := by
    obtain ⟨CZ, hCZ⟩ := (Witnesses.cube_symmBody n).compact.exists_bound_of_continuousOn hZ_cont.continuousOn
    refine Integrable.of_bound (hZ_cont.aestronglyMeasurable.mul hm.aestronglyMeasurable) (max CZ 0)
      (ae_cubeProb_mem n |>.mono fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hbd x hx).1]
    have h1 : |Z x| ≤ max CZ 0 := (by simpa [Real.norm_eq_abs] using hCZ x hx : |Z x| ≤ CZ).trans (le_max_left _ _)
    nlinarith [abs_nonneg (Z x), (hbd x hx).1, (hbd x hx).2]
  have hint_lhs : Integrable (fun x => h x * (lam * Z x - M ^ 2 * lam ^ 2 / 2 + Real.log b)) (cubeProb n) := by
    have hrew : (fun x => h x * (lam * Z x - M ^ 2 * lam ^ 2 / 2 + Real.log b)) =
        fun x => lam * (Z x * h x) + (-M ^ 2 * lam ^ 2 / 2 + Real.log b) * h x := by ext x; ring
    rw [hrew]; exact (hint_Zh.const_mul lam).add (hint_h.const_mul _)
  have hint_rhs : Integrable (fun x => b * Real.exp (lam * Z x - M ^ 2 * lam ^ 2 / 2)) (cubeProb n) := by
    unfold cubeProb
    exact ((continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul hZ_cont).sub continuous_const))).continuousOn.integrableOn_compact
      (Witnesses.cube_symmBody n).compact).smul_measure (by simp)
  have hint_ineq := integral_mono_ae hint_lhs hint_rhs ((ae_cubeProb_mem n).mono hpt_young)
  have hlhs_val : (∫ x, h x * (lam * Z x - M ^ 2 * lam ^ 2 / 2 + Real.log b) ∂(cubeProb n)) =
      lam * r + (-M ^ 2 * lam ^ 2 / 2 + Real.log b) * b := by
    have hrew : (fun x => h x * (lam * Z x - M ^ 2 * lam ^ 2 / 2 + Real.log b)) =
        fun x => lam * (Z x * h x) + (-M ^ 2 * lam ^ 2 / 2 + Real.log b) * h x := by ext x; ring
    rw [hrew, integral_add (hint_Zh.const_mul lam) (hint_h.const_mul _),
      integral_const_mul, integral_const_mul, ← hr_eq]
  have hrhs_le : (∫ x, b * Real.exp (lam * Z x - M ^ 2 * lam ^ 2 / 2) ∂(cubeProb n)) ≤ b := by
    have hrew : (fun x => b * Real.exp (lam * Z x - M ^ 2 * lam ^ 2 / 2)) =
        fun x => (b * Real.exp (-(M ^ 2 * lam ^ 2 / 2))) * Real.exp (lam * Z x) := by
      ext x; rw [sub_eq_add_neg, Real.exp_add]; ring
    rw [hrew, integral_const_mul]
    calc (b * Real.exp (-(M ^ 2 * lam ^ 2 / 2))) * (∫ x, Real.exp (lam * Z x) ∂(cubeProb n))
        ≤ (b * Real.exp (-(M ^ 2 * lam ^ 2 / 2))) * Real.exp (M ^ 2 * lam ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (hmgf lam) (mul_nonneg hb0.le (Real.exp_pos _).le)
      _ = b := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hlhs_val] at hint_ineq
  have hlog_eq : 1 - Real.log b = Real.log (Real.exp 1 / b) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hb0.ne', Real.log_exp]
  have hlam_r : lam * r ≤ b * (M ^ 2 * lam ^ 2) := by
    have : lam * r ≤ b * (1 - Real.log b + M ^ 2 * lam ^ 2 / 2) := by nlinarith
    rw [hlog_eq] at this; nlinarith [hlam_sq]
  have hr_le : r ≤ b * (M ^ 2 * lam) := by
    have : lam * r ≤ lam * (b * (M ^ 2 * lam)) := by nlinarith
    exact le_of_mul_le_mul_left this hlam_pos
  have hr_le2 : r ≤ 2 * M * b * Real.sqrt (Real.log (Real.exp 1 / b)) := by
    have h1 : b * (M ^ 2 * lam) = M * b * Real.sqrt (2 * Real.log (Real.exp 1 / b)) := by
      dsimp only [lam]; field_simp [hM.ne']
    rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hr_le
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [mul_nonneg (mul_nonneg hM.le hb0.le) (Real.sqrt_nonneg (Real.log (Real.exp 1 / b)))]
  rw [← hr_sq]
  exact pow_le_pow_left₀ hr_pos.le hr_le2 2

lemma law_unif_isProbabilityMeasure {n : ℕ} {S : Set (Space n)} (hSm : MeasurableSet S)
    (hSsub : S ⊆ cube n) (hpos : 0 < volFrac S) :
    IsProbabilityMeasure (law (unif S)) := by
  constructor
  have hvpos : 0 < vol S := by
    unfold volFrac at hpos; have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    exact (div_pos_iff_of_pos_right h2).mp hpos
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hfun : (fun x : Space n => ENNReal.ofReal (unif S x)) =
      S.indicator (fun _ => ENNReal.ofReal (vol S)⁻¹) := by
    ext x; by_cases hx : x ∈ S <;> simp [unif, hx]
  rw [hfun, lintegral_indicator hSm, setLIntegral_const]
  have hfin : volume S ≠ ⊤ :=
    ((measure_mono hSsub).trans_lt (Witnesses.cube_symmBody n).compact.measure_lt_top).ne
  have hvol_eq : volume S = ENNReal.ofReal (vol S) := (ENNReal.ofReal_toReal hfin).symm
  rw [hvol_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne', ENNReal.ofReal_one]

lemma integral_law_unif_eq_cubeProb {n : ℕ} {S : Set (Space n)} (hSm : MeasurableSet S)
    (hSsub : S ⊆ cube n) (hpos : 0 < volFrac S) (F : Space n → ℝ) :
    (∫ y, F y ∂(law (unif S))) = (volFrac S)⁻¹ * ∫ y, S.indicator F y ∂(cubeProb n) := by
  have hvpos : 0 < vol S := by
    unfold volFrac at hpos; have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    exact (div_pos_iff_of_pos_right this).mp hpos
  have hum : Measurable (fun x : Space n => ENNReal.ofReal (unif S x)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.indicator hSm)
  rw [law, integral_withDensity_eq_integral_toReal_smul hum (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hfun : (fun y : Space n => (ENNReal.ofReal (unif S y)).toReal • F y) =
      fun y => (vol S)⁻¹ * S.indicator F y := by
    ext y; by_cases hy : y ∈ S
    · simp [unif, hy, ENNReal.toReal_ofReal (inv_nonneg.mpr hvpos.le)]
    · simp [unif, hy]
  rw [hfun, integral_const_mul]
  unfold cubeProb volFrac
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    smul_eq_mul, ← integral_indicator (Witnesses.cube_symmBody n).compact.isClosed.measurableSet]
  have hind : (cube n).indicator (S.indicator F) = S.indicator F := by
    ext y; by_cases hy : y ∈ S
    · rw [indicator_of_mem (hSsub hy), indicator_of_mem hy]
    · by_cases hyQ : y ∈ cube n <;> simp [hy, hyQ]
  rw [hind]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hvpos.ne', h2ne]

lemma midpoint_law_test_diff {n : ℕ} (hn : 1 ≤ n) {K₀ : Set (Space n)}
    (hK₀m : MeasurableSet K₀) (hK₀sub : K₀ ⊆ cube n) (hK₀ge : (1 / 2 : ℝ) ≤ volFrac K₀)
    {ν : Measure (Space n)} [IsProbabilityMeasure ν]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2)
    (hle : ν ≤ ENNReal.ofReal (Real.exp γ) • law (unif K₀)) :
    (∀ (G : Space n → ℝ) (M : ℝ), 0 ≤ M → Measurable G → (∀ y, |G y| ≤ M) →
      |∫ y, G y ∂ν - ∫ y, G y ∂(law (unif K₀))| ≤ 6 * M * γ) ∧
    (∀ (g : ℝ → ℝ) (M : ℝ), 0 < M → Continuous g → (∀ t, g (-t) = -g t) →
      (∀ t ∈ Icc (-1 : ℝ) 1, |g t| ≤ M) →
      sqNorm (fun j : Fin n => ∫ y, g (y j) ∂ν - ∫ y, g (y j) ∂(law (unif K₀))) ≤
        if γ = 0 then 0 else 4000 * M ^ 2 * γ ^ 2 * Real.log (Real.exp 1 / γ)) := by
  have hpos : 0 < volFrac K₀ := by linarith
  have := law_unif_isProbabilityMeasure hK₀m hK₀sub hpos
  have hc1 : 1 ≤ Real.exp γ := Real.one_le_exp hγ0
  obtain ⟨φ, hφ_m, hφ_bd, hφ_mass, hφ_int⟩ := radon_nikodym_bounded_density hc1 hle
  have hexp_sub : Real.exp γ - 1 ≤ 2 * γ := by
    have h1 := exp_neg_sub_one_sub_le_sq (u := -γ) (by rw [abs_neg, abs_of_nonneg hγ0]; exact hγ1)
    rw [neg_neg, neg_sq] at h1
    have h2 := (abs_le.mp h1).2
    nlinarith
  have hφ_int_m : Integrable φ (law (unif K₀)) :=
    Integrable.of_bound hφ_m.aestronglyMeasurable (Real.exp γ) (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ_bd y).1]; exact (hφ_bd y).2)
  let ψp : Space n → ℝ := fun y => max (φ y - 1) 0
  let ψm : Space n → ℝ := fun y => max (1 - φ y) 0
  have hψp_m : Measurable ψp := (hφ_m.sub measurable_const).max measurable_const
  have hψm_m : Measurable ψm := (measurable_const.sub hφ_m).max measurable_const
  have hψp_bd : ∀ y, 0 ≤ ψp y ∧ ψp y ≤ 2 * γ := fun y =>
    ⟨le_max_right _ _, max_le (by linarith [(hφ_bd y).2]) (by linarith)⟩
  have hψm_bd : ∀ y, 0 ≤ ψm y ∧ ψm y ≤ 1 := fun y =>
    ⟨le_max_right _ _, max_le (by linarith [(hφ_bd y).1]) (by norm_num)⟩
  have hψp_int : Integrable ψp (law (unif K₀)) :=
    Integrable.of_bound hψp_m.aestronglyMeasurable (2 * γ) (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hψp_bd y).1]; exact (hψp_bd y).2)
  have hψm_int : Integrable ψm (law (unif K₀)) :=
    Integrable.of_bound hψm_m.aestronglyMeasurable 1 (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hψm_bd y).1]; exact (hψm_bd y).2)
  have hψ_split : ∀ y, φ y - 1 = ψp y - ψm y := fun y => by
    dsimp only [ψp, ψm]; rcases le_total 1 (φ y) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hψ_eq_mass : (∫ y, ψp y ∂(law (unif K₀))) = ∫ y, ψm y ∂(law (unif K₀)) := by
    have h0 : (∫ y, (φ y - 1) ∂(law (unif K₀))) = 0 := by
      rw [integral_sub hφ_int_m (integrable_const 1), hφ_mass]
      have huniv : (law (unif K₀)).real Set.univ = 1 := by simp [Measure.real]
      simp [huniv]
    have hrew : (fun y => φ y - 1) = fun y => ψp y - ψm y := funext hψ_split
    rw [hrew, integral_sub hψp_int hψm_int] at h0
    linarith
  have hψp_mass_le : (∫ y, ψp y ∂(law (unif K₀))) ≤ 2 * γ := by
    calc (∫ y, ψp y ∂(law (unif K₀))) ≤ ∫ _y, 2 * γ ∂(law (unif K₀)) :=
          integral_mono hψp_int (integrable_const _) fun y => (hψp_bd y).2
      _ = 2 * γ := by simp
  constructor
  · intro G M hM hGm hGbd
    rw [hφ_int G hGm ⟨M, hGbd⟩]
    have hG_int : Integrable G (law (unif K₀)) :=
      Integrable.of_bound hGm.aestronglyMeasurable M (Eventually.of_forall fun y => by
        simpa [Real.norm_eq_abs] using hGbd y)
    have hGφ_int : Integrable (fun y => G y * φ y) (law (unif K₀)) :=
      Integrable.of_bound (hGm.mul hφ_m).aestronglyMeasurable (M * Real.exp γ) (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_bd y).1]
        exact mul_le_mul (hGbd y) (hφ_bd y).2 (hφ_bd y).1 hM)
    rw [← integral_sub hGφ_int hG_int]
    have hrew : (fun y => G y * φ y - G y) = fun y => G y * (φ y - 1) := by ext y; ring
    rw [hrew]
    have habs_le : |∫ y, G y * (φ y - 1) ∂(law (unif K₀))| ≤
        ∫ y, |G y * (φ y - 1)| ∂(law (unif K₀)) := by
      have h := norm_integral_le_integral_norm (μ := law (unif K₀)) (fun y => G y * (φ y - 1))
      simp only [Real.norm_eq_abs] at h; exact h
    have hdom : (∫ y, |G y * (φ y - 1)| ∂(law (unif K₀))) ≤
        M * ∫ y, (ψp y + ψm y) ∂(law (unif K₀)) := by
      rw [← integral_const_mul]
      refine integral_mono ((hGφ_int.sub hG_int).congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring) |>.abs)
        ((hψp_int.add hψm_int).const_mul M) fun y => ?_
      rw [abs_mul]
      have habs_φ : |φ y - 1| = ψp y + ψm y := by
        dsimp only [ψp, ψm]; rcases le_total 1 (φ y) with h | h
        · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      rw [habs_φ]
      exact mul_le_mul_of_nonneg_right (hGbd y) (add_nonneg (hψp_bd y).1 (hψm_bd y).1)
    rw [integral_add hψp_int hψm_int, ← hψ_eq_mass] at hdom
    have h4 : M * (∫ y, ψp y ∂law (unif K₀) + ∫ y, ψp y ∂law (unif K₀)) ≤ 4 * M * γ := by nlinarith
    nlinarith
  · intro g M hM hg_cont hg_odd hg_bd
    have hg_bd_all : ∀ j : Fin n, ∃ Mg : ℝ, ∀ y : Space n, |K₀.indicator (fun z => g (z j)) y| ≤ Mg := fun j =>
      ⟨M, fun y => by
        by_cases hy : y ∈ K₀
        · rw [indicator_of_mem hy]; exact hg_bd (y j) ((Witnesses.cube_eq_pi n ▸ hK₀sub hy) j (mem_univ j))
        · simp [hy, hM.le]⟩
    -- Note ν and law (unif K₀) are both supported on K₀, so g(y j) = K₀.indicator (g ∘ · j) y a.e.!
    have hae_K₀_ρ : ∀ᵐ y ∂(law (unif K₀)), y ∈ K₀ := by
      rw [ae_iff]; change (law (unif K₀)) K₀ᶜ = 0
      rw [law, withDensity_apply _ hK₀m.compl]
      have h0 : ∀ y ∈ K₀ᶜ, ENNReal.ofReal (unif K₀ y) = 0 := fun y hy => by
        have hy' : y ∉ K₀ := hy; simp [unif, hy']
      exact (setLIntegral_congr_fun hK₀m.compl h0).trans (by simp)
    have hae_K₀_ν : ∀ᵐ y ∂ν, y ∈ K₀ := by
      have h0 : (law (unif K₀)) K₀ᶜ = 0 := ae_iff.mp hae_K₀_ρ
      rw [ae_iff]; change ν K₀ᶜ = 0
      exact le_antisymm ((hle K₀ᶜ).trans (by simp [smul_apply, h0])) zero_le
    have hcoord_eq : ∀ j : Fin n,
        (∫ y, g (y j) ∂ν - ∫ y, g (y j) ∂(law (unif K₀))) =
          (volFrac K₀)⁻¹ * ((∫ y, g (y j) * K₀.indicator ψp y ∂(cubeProb n)) -
            (∫ y, g (y j) * K₀.indicator ψm y ∂(cubeProb n))) := by
      intro j
      set F : Space n → ℝ := K₀.indicator (fun z => g (z j))
      have hFm : Measurable F := (hg_cont.measurable.comp (measurable_pi_apply j)).indicator hK₀m
      have hFbd : ∀ y, |F y| ≤ M := fun y => by
        dsimp only [F]; by_cases hy : y ∈ K₀
        · rw [indicator_of_mem hy]; exact hg_bd (y j) ((Witnesses.cube_eq_pi n ▸ hK₀sub hy) j (mem_univ j))
        · simp [hy, hM.le]
      have h1 : (∫ y, g (y j) ∂ν) = ∫ y, F y ∂ν :=
        integral_congr_ae (hae_K₀_ν.mono fun y hy => by simp [F, hy])
      have h2 : (∫ y, g (y j) ∂(law (unif K₀))) = ∫ y, F y ∂(law (unif K₀)) :=
        integral_congr_ae (hae_K₀_ρ.mono fun y hy => by simp [F, hy])
      rw [h1, h2, hφ_int F hFm ⟨M, hFbd⟩]
      have hG_int : Integrable F (law (unif K₀)) :=
        Integrable.of_bound hFm.aestronglyMeasurable M (Eventually.of_forall fun y => by
          simpa [Real.norm_eq_abs] using hFbd y)
      have hGφ_int : Integrable (fun y => F y * φ y) (law (unif K₀)) :=
        Integrable.of_bound (hFm.mul hφ_m).aestronglyMeasurable (M * Real.exp γ) (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_bd y).1]
          exact mul_le_mul (hFbd y) (hφ_bd y).2 (hφ_bd y).1 hM.le)
      rw [← integral_sub hGφ_int hG_int]
      have hrew : (fun y => F y * φ y - F y) = fun y => F y * ψp y - F y * ψm y := by
        ext y; have := hψ_split y; linear_combination F y * this
      have hGp_int : Integrable (fun y => F y * ψp y) (law (unif K₀)) :=
        Integrable.of_bound (hFm.mul hψp_m).aestronglyMeasurable (M * (2 * γ)) (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψp_bd y).1]
          exact mul_le_mul (hFbd y) (hψp_bd y).2 (hψp_bd y).1 hM.le)
      have hGm_int : Integrable (fun y => F y * ψm y) (law (unif K₀)) :=
        Integrable.of_bound (hFm.mul hψm_m).aestronglyMeasurable M (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψm_bd y).1]
          exact (mul_le_mul (hFbd y) (hψm_bd y).2 (hψm_bd y).1 hM.le).trans (by linarith))
      rw [hrew, integral_sub hGp_int hGm_int,
        integral_law_unif_eq_cubeProb hK₀m hK₀sub hpos, integral_law_unif_eq_cubeProb hK₀m hK₀sub hpos,
        ← mul_sub]
      congr 1; congr 1
      · congr 1; ext y; dsimp only [F]; by_cases hy : y ∈ K₀ <;> simp [hy]
      · congr 1; ext y; dsimp only [F]; by_cases hy : y ∈ K₀ <;> simp [hy]
    split_ifs with hγ_eq0
    · have hψp0 : ∀ y, ψp y = 0 := fun y => le_antisymm (by linarith [(hψp_bd y).2, hγ_eq0]) (hψp_bd y).1
      have hψm0_int : (∫ y, ψm y ∂(law (unif K₀))) = 0 := by
        rw [← hψ_eq_mass]; simp only [hψp0, integral_zero]
      have hψm0_cp : ∀ᵐ y ∂(cubeProb n), K₀.indicator ψm y = 0 := by
        have hint0 : (∫ y, K₀.indicator ψm y ∂(cubeProb n)) = 0 := by
          have h1 := integral_law_unif_eq_cubeProb hK₀m hK₀sub hpos ψm
          rw [hψm0_int] at h1
          exact (mul_eq_zero.mp h1.symm).resolve_left (inv_ne_zero hpos.ne')
        have hI : Integrable (K₀.indicator ψm) (cubeProb n) := by
          have := cubeProb_isProbabilityMeasure n
          exact Integrable.of_bound (hψm_m.indicator hK₀m).aestronglyMeasurable 1 (Eventually.of_forall fun y => by
            by_cases hy : y ∈ K₀
            · rw [Real.norm_eq_abs, indicator_of_mem hy, abs_of_nonneg (hψm_bd y).1]; exact (hψm_bd y).2
            · simp [hy])
        have hnn : 0 ≤ᵐ[cubeProb n] K₀.indicator ψm := Eventually.of_forall fun y => by
          by_cases hy : y ∈ K₀ <;> simp [hy, (hψm_bd y).1]
        exact (integral_eq_zero_iff_of_nonneg_ae hnn hI).mp hint0
      have hzero : ∀ j : Fin n, (∫ y, g (y j) ∂ν - ∫ y, g (y j) ∂(law (unif K₀))) = 0 := fun j => by
        rw [hcoord_eq j]
        have h1 : (∫ y, g (y j) * K₀.indicator ψp y ∂(cubeProb n)) = 0 := by
          have : (fun y => g (y j) * K₀.indicator ψp y) = fun _ => 0 := by
            ext y; by_cases hy : y ∈ K₀ <;> simp [hy, hψp0]
          rw [this, integral_zero]
        have h2 : (∫ y, g (y j) * K₀.indicator ψm y ∂(cubeProb n)) = 0 := by
          calc (∫ y, g (y j) * K₀.indicator ψm y ∂(cubeProb n))
              = ∫ _y, (0 : ℝ) ∂(cubeProb n) := integral_congr_ae (hψm0_cp.mono fun y hy => by simp [hy])
            _ = 0 := integral_zero _ _
        rw [h1, h2]; ring
      unfold sqNorm; simp [hzero]
    · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγ_eq0)
      -- Apply cube_bounded_first_moment_odd to h1 = K₀.indicator ψp and h2 = K₀.indicator ψm!
      -- Note 0 ≤ ψp ≤ 2 γ ≤ 1 and 0 ≤ ψm ≤ 1!
      have hbound_h : ∀ (ψ : Space n → ℝ), Measurable ψ → (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) →
          (∫ y, K₀.indicator ψ y ∂(cubeProb n)) ≤ 2 * γ →
          (∑ j : Fin n, (∫ y, g (y j) * K₀.indicator ψ y ∂(cubeProb n)) ^ 2) ≤
            100 * M ^ 2 * γ ^ 2 * Real.log (Real.exp 1 / γ) := by
        intro ψ hψm hψbd hmean
        set b := ∫ y, K₀.indicator ψ y ∂(cubeProb n)
        have hb_nn : 0 ≤ b := integral_nonneg fun y => by by_cases hy : y ∈ K₀ <;> simp [hy, (hψbd y).1]
        by_cases hb0 : b = 0
        · have hae0 : ∀ᵐ y ∂(cubeProb n), K₀.indicator ψ y = 0 := by
            have := cubeProb_isProbabilityMeasure n
            have hI : Integrable (K₀.indicator ψ) (cubeProb n) :=
              Integrable.of_bound (hψm.indicator hK₀m).aestronglyMeasurable 1 (Eventually.of_forall fun y => by
                by_cases hy : y ∈ K₀
                · rw [Real.norm_eq_abs, indicator_of_mem hy, abs_of_nonneg (hψbd y).1]; exact (hψbd y).2
                · simp [hy])
            have hnn : 0 ≤ᵐ[cubeProb n] K₀.indicator ψ := Eventually.of_forall fun y => by
              by_cases hy : y ∈ K₀ <;> simp [hy, (hψbd y).1]
            exact (integral_eq_zero_iff_of_nonneg_ae hnn hI).mp hb0
          have hz : ∀ j : Fin n, (∫ y, g (y j) * K₀.indicator ψ y ∂(cubeProb n)) = 0 := fun j =>
            (integral_congr_ae (hae0.mono fun y hy => by simp [hy])).trans (integral_zero _ _)
          simp only [hz, zero_pow (by omega : 2 ≠ 0), Finset.sum_const_zero]
          have hlog_nn : 0 ≤ Real.log (Real.exp 1 / γ) := Real.log_nonneg (by
            rw [one_le_div hγ_pos]; linarith [Real.add_one_le_exp (1 : ℝ)])
          positivity
        · have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
          have hodd := cube_bounded_first_moment_odd hn hM hg_cont hg_odd hg_bd
            (hψm.indicator hK₀m) (fun x _ => by by_cases hx : x ∈ K₀ <;> simp [hx, (hψbd x).1, (hψbd x).2]) hb_pos
          have hb_log_le : b * Real.sqrt (Real.log (Real.exp 1 / b)) ≤ 4 * γ * Real.sqrt (Real.log (Real.exp 1 / γ)) := by
            -- Since b ≤ 2 γ ≤ 1 and x ↦ x * log(e / x) is increasing on (0, 1],
            -- b^2 * log(e/b) = b * (b * log(e/b)) ≤ (2 γ) * (2 γ * log(e / (2 γ))) ≤ 4 γ^2 * log(e / γ)!
            have hmono_log : b * Real.log (Real.exp 1 / b) ≤ (2 * γ) * Real.log (Real.exp 1 / (2 * γ)) := by
              have hm : MonotoneOn (fun t : ℝ => t * (1 - Real.log t)) (Ioc 0 1) := by
                refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
                  (continuousOn_id.mul (continuousOn_const.sub (Real.continuousOn_log.mono fun t ht => ht.1.ne')))
                  (differentiableOn_id.mul ((differentiableOn_const _).sub fun t ht =>
                    (Real.differentiableAt_log (by rw [interior_Ioc] at ht; exact ht.1.ne')).differentiableWithinAt))
                  fun t ht => by
                    rw [interior_Ioc] at ht
                    have hd : HasDerivAt (fun s : ℝ => s * (1 - Real.log s)) (-Real.log t) t := by
                      convert (hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_log ht.1.ne')) using 1
                      · ext s; simp
                      · simp; field_simp [ht.1.ne']; ring
                    rw [hd.deriv]; linarith [Real.log_nonpos ht.1.le ht.2.le]
              have h1 := hm ⟨hb_pos, hmean.trans (by linarith)⟩ ⟨by linarith, by linarith⟩ hmean
              rw [Real.log_div (Real.exp_pos 1).ne' hb_pos.ne', Real.log_exp,
                Real.log_div (Real.exp_pos 1).ne' (by linarith : (2 * γ : ℝ) ≠ 0), Real.log_exp]
              exact h1
            have hlog_cmp : Real.log (Real.exp 1 / (2 * γ)) ≤ Real.log (Real.exp 1 / γ) :=
              Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (Real.exp_pos 1).le hγ_pos (by linarith))
            have hlog_nn1 : 0 ≤ Real.log (Real.exp 1 / b) := Real.log_nonneg (by
              rw [one_le_div hb_pos]; linarith [Real.add_one_le_exp (1 : ℝ)])
            have hlog_nn2 : 0 ≤ Real.log (Real.exp 1 / γ) := Real.log_nonneg (by
              rw [one_le_div hγ_pos]; linarith [Real.add_one_le_exp (1 : ℝ)])
            have hsq_le : (b * Real.sqrt (Real.log (Real.exp 1 / b))) ^ 2 ≤
                (4 * γ * Real.sqrt (Real.log (Real.exp 1 / γ))) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hlog_nn1, Real.sq_sqrt hlog_nn2]
              have h1 : b ^ 2 * Real.log (Real.exp 1 / b) = b * (b * Real.log (Real.exp 1 / b)) := by ring
              rw [h1]
              calc b * (b * Real.log (Real.exp 1 / b))
                  ≤ (2 * γ) * ((2 * γ) * Real.log (Real.exp 1 / (2 * γ))) :=
                    mul_le_mul hmean hmono_log (mul_nonneg hb_pos.le hlog_nn1) (by linarith)
                _ ≤ (2 * γ) * ((2 * γ) * Real.log (Real.exp 1 / γ)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_cmp (by linarith)) (by linarith)
                _ ≤ (4 * γ) ^ 2 * Real.log (Real.exp 1 / γ) := by nlinarith [sq_nonneg γ, hlog_nn2]
            exact le_of_sq_le_sq hsq_le (by positivity)
          calc ∑ j : Fin n, (∫ y, g (y j) * K₀.indicator ψ y ∂(cubeProb n)) ^ 2
              ≤ (2 * M * b * Real.sqrt (Real.log (Real.exp 1 / b))) ^ 2 := hodd
            _ = (2 * M) ^ 2 * (b * Real.sqrt (Real.log (Real.exp 1 / b))) ^ 2 := by ring
            _ ≤ (2 * M) ^ 2 * (4 * γ * Real.sqrt (Real.log (Real.exp 1 / γ))) ^ 2 := by
                refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb_log_le 2) (sq_nonneg _)
            _ = 64 * M ^ 2 * γ ^ 2 * Real.log (Real.exp 1 / γ) := by
                have hlog_nn2 : 0 ≤ Real.log (Real.exp 1 / γ) := Real.log_nonneg (by
                  rw [one_le_div hγ_pos]; linarith [Real.add_one_le_exp (1 : ℝ)])
                rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlog_nn2]; ring
            _ ≤ 100 * M ^ 2 * γ ^ 2 * Real.log (Real.exp 1 / γ) := by
                have hlog_nn2 : 0 ≤ Real.log (Real.exp 1 / γ) := Real.log_nonneg (by
                  rw [one_le_div hγ_pos]; linarith [Real.add_one_le_exp (1 : ℝ)])
                have hnn : 0 ≤ M ^ 2 * γ ^ 2 * Real.log (Real.exp 1 / γ) := by positivity
                linarith
      have hmean_p : (∫ y, K₀.indicator ψp y ∂(cubeProb n)) ≤ 2 * γ := by
        have h1 := integral_law_unif_eq_cubeProb hK₀m hK₀sub hpos ψp
        have h2 : (∫ y, K₀.indicator ψp y ∂(cubeProb n)) = volFrac K₀ * (∫ y, ψp y ∂(law (unif K₀))) := by
          rw [h1, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        rw [h2]
        exact (mul_le_mul_of_nonneg_right (volFrac_le_one hK₀sub)
          (integral_nonneg fun y => (hψp_bd y).1)).trans (by linarith [hψp_mass_le])
      have hmean_m : (∫ y, K₀.indicator ψm y ∂(cubeProb n)) ≤ 2 * γ := by
        have h1 := integral_law_unif_eq_cubeProb hK₀m hK₀sub hpos ψm
        have h2 : (∫ y, K₀.indicator ψm y ∂(cubeProb n)) = volFrac K₀ * (∫ y, ψm y ∂(law (unif K₀))) := by
          rw [h1, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        rw [h2, ← hψ_eq_mass]
        exact (mul_le_mul_of_nonneg_right (volFrac_le_one hK₀sub)
          (integral_nonneg fun y => (hψp_bd y).1)).trans (by linarith [hψp_mass_le])
      have hp_bound := hbound_h ψp hψp_m (fun y => ⟨(hψp_bd y).1, (hψp_bd y).2.trans (by linarith)⟩) hmean_p
      have hm_bound := hbound_h ψm hψm_m hψm_bd hmean_m
      have hinv2 : (volFrac K₀)⁻¹ ^ 2 ≤ 4 := by
        have h1 : (volFrac K₀)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hpos (by norm_num)]; linarith
        exact (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) h1 2).trans (by norm_num)
      unfold sqNorm
      simp_rw [hcoord_eq]
      simp_rw [mul_pow]
      rw [← Finset.mul_sum]
      have hsum_sub : (∑ j : Fin n, ((∫ y, g (y j) * K₀.indicator ψp y ∂(cubeProb n)) -
          (∫ y, g (y j) * K₀.indicator ψm y ∂(cubeProb n))) ^ 2) ≤
          2 * (∑ j : Fin n, (∫ y, g (y j) * K₀.indicator ψp y ∂(cubeProb n)) ^ 2) +
          2 * (∑ j : Fin n, (∫ y, g (y j) * K₀.indicator ψm y ∂(cubeProb n)) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        linarith [sq_nonneg ((∫ y, g (y j) * K₀.indicator ψp y ∂(cubeProb n)) +
          (∫ y, g (y j) * K₀.indicator ψm y ∂(cubeProb n)))]
      have hsum_nn : 0 ≤ ∑ j : Fin n, ((∫ y, g (y j) * K₀.indicator ψp y ∂(cubeProb n)) -
          (∫ y, g (y j) * K₀.indicator ψm y ∂(cubeProb n))) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc (volFrac K₀)⁻¹ ^ 2 * ∑ j : Fin n, ((∫ y, g (y j) * K₀.indicator ψp y ∂(cubeProb n)) -
            (∫ y, g (y j) * K₀.indicator ψm y ∂(cubeProb n))) ^ 2
          ≤ 4 * (2 * (100 * M ^ 2 * γ ^ 2 * Real.log (Real.exp 1 / γ)) +
              2 * (100 * M ^ 2 * γ ^ 2 * Real.log (Real.exp 1 / γ))) :=
            mul_le_mul hinv2 (hsum_sub.trans (by linarith)) hsum_nn (by norm_num)
        _ = 1600 * M ^ 2 * γ ^ 2 * Real.log (Real.exp 1 / γ) := by ring
        _ ≤ 4000 * M ^ 2 * γ ^ 2 * Real.log (Real.exp 1 / γ) := by
            have hlog_nn2 : 0 ≤ Real.log (Real.exp 1 / γ) := Real.log_nonneg (by
              rw [one_le_div hγ_pos]; linarith [Real.add_one_le_exp (1 : ℝ)])
            nlinarith [sq_nonneg M, sq_nonneg γ]

lemma slice_covOpLe {n : ℕ} {S : Set (Space n)} (hSm : MeasurableSet S)
    (hSsub : S ⊆ cube n) (hge : (1 / 2 : ℝ) ≤ volFrac S) :
    Inputs.covOpLe (generalCov (unif S)) 1 := by
  intro v
  have hpos : 0 < volFrac S := by linarith
  have hvpos : 0 < vol S := by
    unfold volFrac at hpos; have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    exact (div_pos_iff_of_pos_right this).mp hpos
  have := law_unif_isProbabilityMeasure hSm hSsub hpos
  have := cubeProb_isProbabilityMeasure n
  -- Rewrite v^T Cov(U_S) v = E_{U_S}[(∑ v_i (y_i - m_i))^2] ≤ E_{U_S}[(∑ v_i y_i)^2] ≤ 2 * E_{Q_n}[(∑ v_i x_i)^2] = (2/3) * sqNorm v ≤ sqNorm v!
  let mv : Space n := meanVec (unif S)
  have hint_unif : ∀ (F : Space n → ℝ), Continuous F →
      Integrable (fun x => F x * unif S x) volume := by
    intro F hF
    have hfun : (fun x : Space n => F x * unif S x) = S.indicator (fun x => F x * (vol S)⁻¹) := by
      ext x; by_cases hx : x ∈ S <;> simp [unif, hx]
    rw [hfun, integrable_indicator_iff hSm]
    exact ((hF.mul continuous_const).continuousOn.integrableOn_compact
      (Witnesses.cube_symmBody n).compact).mono_set hSsub
  have hquad : (∑ i : Fin n, ∑ j : Fin n, v i * generalCov (unif S) i j * v j) =
      ∫ x, (∑ i : Fin n, v i * (x i - mv i)) ^ 2 * unif S x := by
    have hrew : (fun x : Space n => (∑ i : Fin n, v i * (x i - mv i)) ^ 2 * unif S x) =
        fun x => ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * ((x i - mv i) * (x j - mv j) * unif S x) := by
      ext x; rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, integral_finset_sum_local Finset.univ _ fun i _ =>
      integrable_finset_sum_local Finset.univ _ fun j _ =>
        (hint_unif (fun x => (x i - mv i) * (x j - mv j)) (by fun_prop)).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum_local Finset.univ _ fun j _ =>
      (hint_unif (fun x => (x i - mv i) * (x j - mv j)) (by fun_prop)).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]; unfold generalCov; simp only [Matrix.of_apply]; ring
  rw [hquad]
  let Z : Space n → ℝ := fun x => ∑ i : Fin n, v i * x i
  set cZ : ℝ := ∑ i : Fin n, v i * mv i
  have hZ_cont : Continuous Z := by unfold Z; fun_prop
  have hZ_mean : (∫ x, Z x * unif S x) = cZ := by
    have hrew : (fun x : Space n => Z x * unif S x) = fun x => ∑ i : Fin n, v i * (x i * unif S x) := by
      ext x; simp only [Z, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, integral_finset_sum_local Finset.univ _ fun i _ => (hint_unif (fun x => x i) (continuous_apply i)).const_mul _]
    refine Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]; rfl
  have h1_mass : (∫ x, unif S x) = 1 := by
    have hfun : unif S = S.indicator (fun _ => (vol S)⁻¹) := rfl
    rw [hfun, integral_indicator hSm, setIntegral_const, smul_eq_mul]
    exact mul_inv_cancel₀ hvpos.ne'
  have hvar_le : (∫ x, (∑ i : Fin n, v i * (x i - mv i)) ^ 2 * unif S x) ≤
      ∫ x, (Z x) ^ 2 * unif S x := by
    have hrew : (fun x : Space n => (∑ i : Fin n, v i * (x i - mv i)) ^ 2 * unif S x) =
        fun x => ((Z x) ^ 2 * unif S x - (2 * cZ) * (Z x * unif S x)) + cZ ^ 2 * unif S x := by
      ext x
      have hdiff : (∑ i : Fin n, v i * (x i - mv i)) = Z x - cZ := by
        simp only [Z, cZ, mul_sub, Finset.sum_sub_distrib]
      rw [hdiff]; ring
    have h12 : Integrable (fun x : Space n => (Z x) ^ 2 * unif S x - (2 * cZ) * (Z x * unif S x)) volume :=
      (hint_unif (fun x => (Z x) ^ 2) (hZ_cont.pow 2)).sub ((hint_unif Z hZ_cont).const_mul _)
    have h1u : Integrable (unif S) volume := by
      simpa using hint_unif (fun _ => (1 : ℝ)) continuous_const
    rw [hrew, integral_add h12 (h1u.const_mul _),
      integral_sub (hint_unif (fun x => (Z x) ^ 2) (hZ_cont.pow 2)) ((hint_unif Z hZ_cont).const_mul _),
      integral_const_mul, integral_const_mul, hZ_mean, h1_mass]
    nlinarith [sq_nonneg cZ]
  have hZ2_cube : (∫ x, (Z x) ^ 2 * unif S x) ≤ (2 / 3 : ℝ) * sqNorm v := by
    have hdom : (∫ x, (Z x) ^ 2 * unif S x) ≤ 2 * ∫ x, (Z x) ^ 2 ∂(cubeProb n) := by
      have h1 : (∫ x, (Z x) ^ 2 * unif S x) = (volFrac S)⁻¹ * ∫ x, S.indicator (fun y => (Z y) ^ 2) x ∂(cubeProb n) := by
        have hum : Measurable (fun x : Space n => ENNReal.ofReal (unif S x)) :=
          ENNReal.measurable_ofReal.comp (measurable_const.indicator hSm)
        rw [← integral_law_unif_eq_cubeProb hSm hSsub hpos (fun y => (Z y) ^ 2), law,
          integral_withDensity_eq_integral_toReal_smul hum (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        congr 1; ext x; by_cases hx : x ∈ S
        · simp [unif, hx, ENNReal.toReal_ofReal (inv_nonneg.mpr hvpos.le), mul_comm]
        · simp [unif, hx]
      rw [h1]
      have hle_ind : (∫ x, S.indicator (fun y => (Z y) ^ 2) x ∂(cubeProb n)) ≤ ∫ x, (Z x) ^ 2 ∂(cubeProb n) := by
        have hZ2_cp : Integrable (fun x => (Z x) ^ 2) (cubeProb n) := by
          unfold cubeProb
          exact ((hZ_cont.pow 2).continuousOn.integrableOn_compact
            (Witnesses.cube_symmBody n).compact).smul_measure (by simp)
        refine integral_mono (hZ2_cp.indicator hSm) hZ2_cp fun x => ?_
        by_cases hx : x ∈ S <;> simp [hx, sq_nonneg]
      have hinv2 : (volFrac S)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hpos (by norm_num)]; linarith
      exact mul_le_mul hinv2 hle_ind (integral_nonneg fun x => by by_cases hx : x ∈ S <;> simp [hx, sq_nonneg]) (by norm_num)
    have hEZ2 : (∫ x, (Z x) ^ 2 ∂(cubeProb n)) = (1 / 3 : ℝ) * sqNorm v := by
      have hrew : (fun x : Space n => (Z x) ^ 2) =
          fun x => ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (x i * x j) := by
        ext x; simp only [Z, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hij_int : ∀ i j : Fin n, Integrable (fun x : Space n => (v i * v j) * (x i * x j)) (cubeProb n) := by
        intro i j; unfold cubeProb
        exact ((((continuous_apply i).mul (continuous_apply j)).continuousOn.integrableOn_compact
          (Witnesses.cube_symmBody n).compact).smul_measure (by simp)).const_mul _
      rw [hrew, integral_finset_sum_local Finset.univ _ fun i _ =>
        integrable_finset_sum_local Finset.univ _ fun j _ => hij_int i j]
      have hpair : ∀ i j : Fin n, (∫ x, x i * x j ∂(cubeProb n)) = if i = j then (1 / 3 : ℝ) else 0 := by
        intro i j; unfold cubeProb
        rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
          smul_eq_mul, ← integral_indicator (Witnesses.cube_symmBody n).compact.isClosed.measurableSet]
        let g : Fin n → ℝ → ℝ := fun k t =>
          (Icc (-1 : ℝ) 1).indicator (fun s => (if k = i then s else 1) * (if k = j then s else 1)) t
        have hfun : (cube n).indicator (fun x : Space n => x i * x j) = fun x => ∏ k : Fin n, g k (x k) := by
          ext x; by_cases hx : x ∈ cube n
          · rw [indicator_of_mem hx]
            have h1 : (∏ k : Fin n, g k (x k)) = ∏ k : Fin n, (if k = i then x k else 1) * (if k = j then x k else 1) :=
              Finset.prod_congr rfl fun k _ => by dsimp only [g]; rw [indicator_of_mem ((Witnesses.cube_eq_pi n ▸ hx) k (mem_univ k))]
            rw [h1, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']; simp
          · rw [indicator_of_notMem hx]
            have hex : ∃ k : Fin n, x k ∉ Icc (-1 : ℝ) 1 := by
              by_contra hall; push Not at hall; exact hx (Witnesses.cube_eq_pi n ▸ fun k _ => hall k)
            obtain ⟨k, hk⟩ := hex
            exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [g, hk])).symm
        rw [hfun, show (volume : Measure (Space n)) = Measure.pi (fun _ => volume) from rfl,
          MeasureTheory.integral_fintype_prod_eq_prod]
        have hI1 : (∫ t in Icc (-1 : ℝ) 1, (1 : ℝ)) = 2 := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]; norm_num
        have hIx : (∫ t in Icc (-1 : ℝ) 1, t) = 0 := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; simp
        have hIx2 : (∫ t in Icc (-1 : ℝ) 1, t * t) = 2 / 3 := by
          have : (fun t : ℝ => t * t) = fun t => t ^ 2 := by ext t; ring
          rw [this, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
            integral_pow]; norm_num
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
          have hterm : ∀ k : Fin n, (∫ t, g k t) = (if k = i then (1 / 3 : ℝ) else 1) * 2 := by
            intro k; dsimp only [g]; rw [integral_indicator measurableSet_Icc]
            by_cases hk : k = i
            · subst hk; simp [hIx2]; ring
            · simp [hk, hI1]
          simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
          have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
          simp only [Finset.mem_univ, ↓reduceIte]; field_simp [h2ne]
        · simp only [hij, ↓reduceIte]
          have hgi : (∫ t, g i t) = 0 := by
            dsimp only [g]; rw [integral_indicator measurableSet_Icc]; simpa [hij] using hIx
          rw [Finset.prod_eq_zero (Finset.mem_univ i) hgi, mul_zero]
      have hinner : ∀ i : Fin n, (∫ x, ∑ j : Fin n, (v i * v j) * (x i * x j) ∂(cubeProb n)) =
          (1 / 3 : ℝ) * (v i) ^ 2 := by
        intro i; rw [integral_finset_sum_local Finset.univ _ fun j _ => hij_int i j]
        simp_rw [integral_const_mul, hpair]; simp [sq, mul_comm]
      simp_rw [hinner, ← Finset.mul_sum]; rfl
    linarith
  have hsq_nn : 0 ≤ sqNorm v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith


end CubeTV.Proofs.CentroidMove
