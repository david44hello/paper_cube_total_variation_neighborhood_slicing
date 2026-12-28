-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.LinearInvariance

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeTV.Proofs.RowNormTV

/-!
# Section 9, Lemma 9.2 (`lem:rowfit`): Row-Norm Distance and Total Variation on the Cube
-/

private lemma abs_eq_one_sq {r : ℝ} (hr : |r| = 1) : r ^ 2 = 1 := by
  rw [← sq_abs, hr, one_pow]

private lemma abs_eq_one_mul_self {r : ℝ} (hr : |r| = 1) : r * r = 1 := by
  rw [← sq, abs_eq_one_sq hr]

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht : 0 ≤ ∑ i ∈ t, f i :=
      Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih : ∑ i ∈ t, (f i) ^ 2 ≤ (∑ i ∈ t, f i) ^ 2 :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma rowNormSum_nonneg {m : ℕ} (A : Mat m) : 0 ≤ rowNormSum A :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

private lemma mem_cube_iff {m : ℕ} {x : Space m} :
    x ∈ cube m ↔ ∀ i : Fin m, |x i| ≤ 1 := by
  simp only [cube, mem_Icc, Pi.le_def, abs_le]
  exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

private lemma measurableSet_cube (m : ℕ) : MeasurableSet (cube m) :=
  (Witnesses.cube_symmBody m).compact.isClosed.measurableSet

private lemma convexBody_image_frame {m : ℕ} (M : Frame m) : ConvexBody (M '' cube m) := by
  let h : Space m ≃ₜ Space m := M.toContinuousLinearEquiv.toHomeomorph
  have hcoe : (h : Space m → Space m) = M := by
    ext x
    rfl
  refine ⟨?_, (Witnesses.cube_symmBody m).convex.linear_image M.toLinearMap, ?_⟩
  · rw [← hcoe]
    exact (Witnesses.cube_symmBody m).compact.image h.continuous
  · rw [← hcoe, ← h.image_interior]
    exact (Witnesses.cube_symmBody m).interiorNonempty.image h

private lemma det_toMatrix'_frame {m : ℕ} (M : Frame m) :
    (LinearMap.toMatrix' M.toLinearMap).det = M.det.val := by
  rw [LinearMap.det_toMatrix']
  exact (LinearEquiv.coe_det M).symm

private lemma abs_det_frame_pos {m : ℕ} (M : Frame m) : 0 < |M.det.val| :=
  abs_pos.mpr M.det.ne_zero

private lemma measurableSet_preimage_cube {m : ℕ} (M : Frame m) :
    MeasurableSet {x : Space m | M x ∈ cube m} :=
  (measurableSet_cube m).preimage M.toContinuousLinearEquiv.continuous.measurable

private lemma measurableSet_escape_cube {m : ℕ} (M : Frame m) :
    MeasurableSet {x : Space m | M x ∉ cube m} :=
  (measurableSet_preimage_cube M).compl

private lemma vol_cube_inter_image {m : ℕ} (M : Frame m) :
    vol (cube m ∩ M '' cube m) =
      vol (M '' cube m) * (1 - (cubeProb m).real {x : Space m | M x ∉ cube m}) := by
  let G : Set (Space m) := {x : Space m | M x ∈ cube m}
  have hGm : MeasurableSet G := measurableSet_preimage_cube M
  have himg : M '' (G ∩ cube m) = cube m ∩ M '' cube m := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨hx1, ⟨x, hx2, rfl⟩⟩
    · rintro ⟨hy1, x, hx2, rfl⟩
      exact ⟨x, ⟨hy1, hx2⟩, rfl⟩
  have hvol_inter : vol (cube m ∩ M '' cube m) = |M.det.val| * vol (G ∩ cube m) := by
    rw [← himg, vol_image_frame]
  have hprob_G : (cubeProb m).real G = (vol (cube m))⁻¹ * vol (G ∩ cube m) := by
    rw [cubeProb, measureReal_ennreal_smul_apply,
      measureReal_restrict_apply' (measurableSet_cube m), Witnesses.vol_cube]
    have hto : (((2 : ℝ≥0∞) ^ m)⁻¹).toReal = ((2 : ℝ) ^ m)⁻¹ := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    rw [hto]
    rfl
  have hcompl : (cubeProb m).real G + (cubeProb m).real {x : Space m | M x ∉ cube m} = 1 := by
    have hc : {x : Space m | M x ∉ cube m} = Gᶜ := rfl
    rw [hc, measureReal_add_measureReal_compl hGm, probReal_univ]
  have hvol_pos : (vol (cube m) : ℝ) ≠ 0 := by
    rw [Witnesses.vol_cube]
    positivity
  rw [hvol_inter, vol_image_frame]
  have hG_eq :
      vol (G ∩ cube m) = vol (cube m) * (1 - (cubeProb m).real {x : Space m | M x ∉ cube m}) := by
    have h1 : (cubeProb m).real G = 1 - (cubeProb m).real {x : Space m | M x ∉ cube m} := by
      linarith
    rw [hprob_G] at h1
    calc vol (G ∩ cube m)
        = vol (cube m) * ((vol (cube m))⁻¹ * vol (G ∩ cube m)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hvol_pos, one_mul]
      _ = vol (cube m) * (1 - (cubeProb m).real {x : Space m | M x ∉ cube m}) := by rw [h1]
  rw [hG_eq]
  ring

private lemma tv_cube_eq_formula {m : ℕ} (M : Frame m) :
    tv (unif (cube m)) (unif (M '' cube m)) =
      1 - (|M.det.val| * (1 - (cubeProb m).real {x : Space m | M x ∉ cube m})) /
        max 1 |M.det.val| := by
  rw [tv_unif_overlap (Witnesses.cube_symmBody m).toConvexBody (convexBody_image_frame M),
    vol_cube_inter_image, vol_image_frame]
  have hvol_pos : 0 < vol (cube m) := (Witnesses.cube_symmBody m).vol_pos
  have hmax : max (vol (cube m)) (|M.det.val| * vol (cube m)) =
      max 1 |M.det.val| * vol (cube m) := by
    rcases le_total 1 |M.det.val| with hd | hd
    · rw [max_eq_right hd, max_eq_right (by nlinarith)]
    · rw [max_eq_left hd, max_eq_left (by nlinarith), one_mul]
  rw [hmax,
    show |M.det.val| * vol (cube m) * (1 - (cubeProb m).real {x : Space m | M x ∉ cube m}) =
      (|M.det.val| * (1 - (cubeProb m).real {x : Space m | M x ∉ cube m})) * vol (cube m) by ring,
    mul_div_mul_right _ _ hvol_pos.ne']

private lemma prob_escape_bounds {m : ℕ} (M : Frame m) :
    0 ≤ (cubeProb m).real {x : Space m | M x ∉ cube m} ∧
      (cubeProb m).real {x : Space m | M x ∉ cube m} ≤ 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans probReal_univ.le⟩

private lemma tv_cube_bounds {m : ℕ} (M : Frame m) :
    0 ≤ tv (unif (cube m)) (unif (M '' cube m)) ∧
      tv (unif (cube m)) (unif (M '' cube m)) ≤ 1 := by
  rw [tv_cube_eq_formula]
  set p : ℝ := (cubeProb m).real {x : Space m | M x ∉ cube m}
  set d : ℝ := |M.det.val|
  have hp : 0 ≤ p ∧ p ≤ 1 := prob_escape_bounds M
  have hd : 0 < d := abs_det_frame_pos M
  have hmax_pos : 0 < max (1 : ℝ) d := lt_of_lt_of_le zero_lt_one (le_max_left 1 d)
  have hge0 : 0 ≤ (d * (1 - p)) / max 1 d :=
    div_nonneg (mul_nonneg hd.le (by linarith)) hmax_pos.le
  have hle1 : (d * (1 - p)) / max 1 d ≤ 1 := by
    rw [div_le_one hmax_pos]
    have hd_max : d ≤ max 1 d := le_max_right 1 d
    nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma prob_escape_le_tv {m : ℕ} (M : Frame m) :
    (cubeProb m).real {x : Space m | M x ∉ cube m} ≤
      tv (unif (cube m)) (unif (M '' cube m)) := by
  rw [tv_cube_eq_formula]
  set p : ℝ := (cubeProb m).real {x : Space m | M x ∉ cube m}
  set d : ℝ := |M.det.val|
  have hp : 0 ≤ p ∧ p ≤ 1 := prob_escape_bounds M
  have hmax_pos : 0 < max (1 : ℝ) d := lt_of_lt_of_le zero_lt_one (le_max_left 1 d)
  have hdiv : (d * (1 - p)) / max 1 d ≤ 1 - p := by
    rw [div_le_iff₀ hmax_pos]
    have hd_max : d ≤ max 1 d := le_max_right 1 d
    nlinarith
  linarith

private lemma one_sub_tv_le_abs_det {m : ℕ} (M : Frame m) :
    1 - tv (unif (cube m)) (unif (M '' cube m)) ≤ |M.det.val| := by
  rw [tv_cube_eq_formula]
  set p : ℝ := (cubeProb m).real {x : Space m | M x ∉ cube m}
  set d : ℝ := |M.det.val|
  have hp : 0 ≤ p ∧ p ≤ 1 := prob_escape_bounds M
  have hd : 0 < d := abs_det_frame_pos M
  have hmax_pos : 0 < max (1 : ℝ) d := lt_of_lt_of_le zero_lt_one (le_max_left 1 d)
  have hdiv : (d * (1 - p)) / max 1 d ≤ d := by
    rw [div_le_iff₀ hmax_pos]
    have h1_max : (1 : ℝ) ≤ max 1 d := le_max_left 1 d
    nlinarith
  linarith

private lemma tv_cube_le_of_bounds {m : ℕ} (M : Frame m) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hp : (cubeProb m).real {x : Space m | M x ∉ cube m} ≤ δ₂)
    (hd : 1 - δ₁ ≤ |M.det.val|) :
    tv (unif (cube m)) (unif (M '' cube m)) ≤ δ₁ + δ₂ := by
  rcases lt_or_ge 1 δ₂ with hδ₂_gt | hδ₂_le
  · have htv1 : tv (unif (cube m)) (unif (M '' cube m)) ≤ 1 := (tv_cube_bounds M).2
    linarith
  · rw [tv_cube_eq_formula]
    set p : ℝ := (cubeProb m).real {x : Space m | M x ∉ cube m}
    set d : ℝ := |M.det.val|
    have hp_b : 0 ≤ p ∧ p ≤ 1 := prob_escape_bounds M
    have hd_pos : 0 < d := abs_det_frame_pos M
    rcases le_total 1 d with hd1 | hd1
    · rw [max_eq_right hd1, mul_div_cancel_left₀ _ hd_pos.ne']
      linarith
    · rw [max_eq_left hd1, div_one]
      have hprod : (1 - δ₁) * (1 - δ₂) ≤ d * (1 - p) := by
        have h1 : d * (1 - δ₂) ≤ d * (1 - p) := by nlinarith
        have h2 : (1 - δ₁) * (1 - δ₂) ≤ d * (1 - δ₂) := by nlinarith
        linarith
      have hδ₂0 : 0 ≤ δ₂ := le_trans hp_b.1 hp
      nlinarith

/-! ## Signed Permutations -/

private lemma signedPermutation_refl (m : ℕ) :
    signedPermutation (LinearEquiv.refl ℝ (Space m)) :=
  ⟨Equiv.refl (Fin m), fun _ => 1, fun _ => by norm_num, fun _ _ => by simp⟩

private def mkSignedPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) (ε : Space m)
    (hε : ∀ i, |ε i| = 1) : Frame m where
  toFun x i := ε i * x (σ i)
  invFun y j := ε (σ.symm j) * y (σ.symm j)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp; ring
  left_inv x := by
    ext j
    dsimp
    rw [σ.apply_symm_apply, ← mul_assoc, abs_eq_one_mul_self (hε _), one_mul]
  right_inv y := by
    ext i
    dsimp
    rw [σ.symm_apply_apply, ← mul_assoc, abs_eq_one_mul_self (hε _), one_mul]

private lemma signedPermutation_mkSignedPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) (ε : Space m)
    (hε : ∀ i, |ε i| = 1) : signedPermutation (mkSignedPerm σ ε hε) :=
  ⟨σ, ε, hε, fun _ _ => rfl⟩

private lemma signedPermutation_symm {m : ℕ} {S : Frame m} (hS : signedPermutation S) :
    signedPermutation S.symm := by
  rcases hS with ⟨σ, ε, hε, hS_eq⟩
  refine ⟨σ.symm, fun j => ε (σ.symm j), fun j => hε (σ.symm j), fun y j => ?_⟩
  have h1 : S (S.symm y) (σ.symm j) = y (σ.symm j) := by simp
  rw [hS_eq, σ.apply_symm_apply] at h1
  calc S.symm y j
      = 1 * S.symm y j := (one_mul _).symm
    _ = (ε (σ.symm j) * ε (σ.symm j)) * S.symm y j := by
          rw [abs_eq_one_mul_self (hε (σ.symm j))]
    _ = ε (σ.symm j) * (ε (σ.symm j) * S.symm y j) := mul_assoc _ _ _
    _ = ε (σ.symm j) * y (σ.symm j) := by rw [h1]

private lemma signedPermutation_mem_cube {m : ℕ} {S : Frame m} (hS : signedPermutation S)
    {x : Space m} (hx : x ∈ cube m) : S x ∈ cube m := by
  rcases hS with ⟨σ, ε, hε, hS_eq⟩
  rw [mem_cube_iff] at hx ⊢
  intro i
  rw [hS_eq, abs_mul, hε i, one_mul]
  exact hx (σ i)

private lemma signedPermutation_image_cube {m : ℕ} {S : Frame m} (hS : signedPermutation S) :
    S '' cube m = cube m := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact signedPermutation_mem_cube hS hx
  · intro hy
    exact ⟨S.symm y, signedPermutation_mem_cube (signedPermutation_symm hS) hy,
      S.apply_symm_apply y⟩

private lemma tv_comp_signedPerm_symm {m : ℕ} (M S : Frame m) (hS : signedPermutation S) :
    tv (unif (cube m)) (unif ((S.symm.trans M) '' cube m)) =
      tv (unif (cube m)) (unif (M '' cube m)) := by
  have himg : (S.symm.trans M) '' cube m = M '' (S.symm '' cube m) := by
    ext y
    simp only [Set.mem_image, LinearEquiv.trans_apply, exists_exists_and_eq_and]
  rw [himg, signedPermutation_image_cube (signedPermutation_symm hS)]

private lemma toMatrix'_comp_signedPerm_symm_entry {m : ℕ} (M S : Frame m)
    (σ : Equiv.Perm (Fin m)) (ε : Space m) (hε : ∀ i, |ε i| = 1)
    (hS_eq : ∀ (x : Space m) (i : Fin m), S x i = ε i * x (σ i)) (i l : Fin m) :
    LinearMap.toMatrix' ((S.symm.trans M).toLinearMap - LinearMap.id) i l =
      ε l * LinearMap.toMatrix' (M.toLinearMap - S.toLinearMap) i (σ l) := by
  have hS_single : S (ε l • Pi.single (σ l) (1 : ℝ)) = Pi.single l (1 : ℝ) := by
    ext k
    rw [hS_eq, Pi.smul_apply, smul_eq_mul]
    by_cases hkl : k = l
    · subst hkl
      rw [Pi.single_eq_same, Pi.single_eq_same, mul_one, abs_eq_one_mul_self (hε k)]
    · have hσ : σ k ≠ σ l := σ.injective.ne hkl
      rw [Pi.single_eq_of_ne hσ, Pi.single_eq_of_ne hkl, mul_zero, mul_zero]
  have hsymm : S.symm (Pi.single l (1 : ℝ)) = ε l • Pi.single (σ l) (1 : ℝ) := by
    rw [← hS_single, S.symm_apply_apply]
  have hid : (Pi.single l (1 : ℝ) : Space m) = ε l • S (Pi.single (σ l) (1 : ℝ)) := by
    rw [← hS_single, S.map_smul]
  simp only [LinearMap.toMatrix'_apply, LinearMap.sub_apply, Pi.sub_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearMap.id_apply]
  rw [hsymm, M.map_smul, hid, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private lemma rowNormSum_comp_signedPerm_symm {m : ℕ} (M S : Frame m)
    (hS : signedPermutation S) :
    rowNormSum (LinearMap.toMatrix' ((S.symm.trans M).toLinearMap - LinearMap.id)) =
      rowNormSum (LinearMap.toMatrix' (M.toLinearMap - S.toLinearMap)) := by
  rcases hS with ⟨σ, ε, hε, hS_eq⟩
  unfold rowNormSum
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have h1 : ∀ l : Fin m,
      (LinearMap.toMatrix' ((S.symm.trans M).toLinearMap - LinearMap.id) i l) ^ 2 =
        (LinearMap.toMatrix' (M.toLinearMap - S.toLinearMap) i (σ l)) ^ 2 := by
    intro l
    rw [toMatrix'_comp_signedPerm_symm_entry M S σ ε hε hS_eq i l, mul_pow,
      abs_eq_one_sq (hε l), one_mul]
  simp_rw [h1]
  exact Equiv.sum_comp σ fun j => (LinearMap.toMatrix' (M.toLinearMap - S.toLinearMap) i j) ^ 2

/-! ## Product Measure Structure of `cubeProb` and 1D Uniform Law `mu1` -/

private def mu1 : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)

private instance mu1_isProbabilityMeasure : IsProbabilityMeasure mu1 := by
  constructor
  rw [mu1, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
    show (1 : ℝ) - (-1) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

private lemma integral_mu1 (f : ℝ → ℝ) :
    (∫ t, f t ∂mu1) = (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, f t := by
  rw [mu1, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma integral_mu1_pow (k : ℕ) :
    (∫ t : ℝ, t ^ k ∂mu1) =
      ((1 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ (k + 1)) / (2 * ((k : ℝ) + 1)) := by
  rw [integral_mu1, integral_pow]
  have hne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private lemma mu1_real_apply (s : Set ℝ) :
    mu1.real s = (2 : ℝ)⁻¹ * volume.real (s ∩ Icc (-1 : ℝ) 1) := by
  rw [mu1, measureReal_ennreal_smul_apply, measureReal_restrict_apply' measurableSet_Icc,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private lemma mu1_one_sub_abs_lt {c : ℝ} (hc : 0 ≤ c) :
    mu1.real {t : ℝ | 1 - |t| < c} ≤ c := by
  rcases le_or_gt 1 c with hc1 | hc1
  · calc mu1.real {t : ℝ | 1 - |t| < c}
        ≤ mu1.real Set.univ := measureReal_mono (subset_univ _)
      _ = 1 := probReal_univ
      _ ≤ c := hc1
  · let U : Set ℝ := Ico (-1 : ℝ) (-(1 - c)) ∪ Ioc (1 - c) 1
    have hsub : {t : ℝ | 1 - |t| < c} ∩ Icc (-1 : ℝ) 1 ⊆ U := by
      rintro t ⟨ht_lt, ht1, ht2⟩
      simp only [mem_setOf_eq] at ht_lt
      rcases lt_or_ge t (-(1 - c)) with hleft | hleft
      · exact Or.inl ⟨ht1, hleft⟩
      · refine Or.inr ⟨?_, ht2⟩
        by_contra hright
        push_neg at hright
        have habs : |t| ≤ 1 - c := abs_le.mpr ⟨hleft, hright⟩
        linarith
    have hU_sub : U ⊆ Icc (-1 : ℝ) 1 := by
      rintro t (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    have hU_fin : volume U ≠ ⊤ :=
      measure_ne_top_of_subset hU_sub (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    rw [mu1_real_apply]
    have hvol : volume.real ({t : ℝ | 1 - |t| < c} ∩ Icc (-1 : ℝ) 1) ≤ 2 * c := by
      calc volume.real ({t : ℝ | 1 - |t| < c} ∩ Icc (-1 : ℝ) 1)
          ≤ volume.real U := measureReal_mono hsub hU_fin
        _ ≤ volume.real (Ico (-1 : ℝ) (-(1 - c))) + volume.real (Ioc (1 - c) 1) :=
            measureReal_union_le _ _
        _ = max (-(1 - c) - (-1)) 0 + max (1 - (1 - c)) 0 := by
            rw [Real.volume_real_Ico, Real.volume_real_Ioc]
        _ = 2 * c := by
            rw [max_eq_left (by linarith), max_eq_left (by linarith)]
            ring
    linarith

private lemma mu1_Ioc_eq {t₀ : ℝ} (ht1 : -1 ≤ t₀) (ht2 : t₀ ≤ 1) :
    mu1.real (Ioc t₀ 1) = (1 - t₀) / 2 := by
  have hsub : Ioc t₀ 1 ⊆ Icc (-1 : ℝ) 1 := fun t ht => ⟨le_trans ht1 ht.1.le, ht.2⟩
  rw [mu1_real_apply, inter_eq_self_of_subset_left hsub, Real.volume_real_Ioc,
    max_eq_left (by linarith)]
  ring

private lemma cubeProb_eq_pi (m : ℕ) :
    Measure.pi (fun _ : Fin m => mu1) = cubeProb m := by
  refine Measure.pi_eq fun s hs => ?_
  rw [cubeProb, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs),
    Witnesses.cube_eq_pi, ← Set.pi_inter_distrib, volume_pi_pi]
  have hpow : ((2 : ℝ≥0∞) ^ m)⁻¹ = ∏ _i : Fin m, (2 : ℝ≥0∞)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mu1, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hs i)]

private lemma measurePreserving_split {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
      (cubeProb (n + 1)) (mu1.prod (cubeProb n)) := by
  have h := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => ℝ) (fun _ => mu1) i
  simpa only [cubeProb_eq_pi] using h

private lemma measurable_insertNth {n : ℕ} (i : Fin (n + 1)) :
    Measurable (fun p : ℝ × Space n => (i.insertNth p.1 p.2 : Space (n + 1))) := by
  have h := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm.measurable
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
    using h

private lemma integral_split {n : ℕ} (i : Fin (n + 1)) (g : Space (n + 1) → ℝ) :
    (∫ x, g x ∂(cubeProb (n + 1))) =
      ∫ p : ℝ × Space n, g (i.insertNth p.1 p.2) ∂(mu1.prod (cubeProb n)) := by
  have h := (measurePreserving_split i).symm.integral_comp' g
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
    using h.symm

private lemma cubeProb_real_inter_cube {m : ℕ} (S : Set (Space m)) :
    (cubeProb m).real (S ∩ cube m) = (cubeProb m).real S := by
  rw [cubeProb, measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    measureReal_restrict_apply' (measurableSet_cube m),
    measureReal_restrict_apply' (measurableSet_cube m), Set.inter_assoc, Set.inter_self]

private lemma integrable_comp_indicator_one {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsFiniteMeasure μ] {s : Set β} (hs : MeasurableSet s)
    {φ : α → β} (hφ : Measurable φ) :
    Integrable (fun a => s.indicator (1 : β → ℝ) (φ a)) μ :=
  Integrable.of_bound ((measurable_const.indicator hs).comp hφ).aestronglyMeasurable 1
    (Eventually.of_forall fun a => by by_cases ha : φ a ∈ s <;> simp [ha])

private lemma integral_mul_unif_cube {m : ℕ} (f : Space m → ℝ) :
    (∫ x, f x * unif (cube m) x) = ∫ x, f x ∂(cubeProb m) := by
  have hfun : (fun x => f x * unif (cube m) x) =
      (cube m).indicator (fun x => ((2 : ℝ) ^ m)⁻¹ * f x) := by
    ext x
    by_cases hx : x ∈ cube m
    · simp [unif, hx, Witnesses.vol_cube, mul_comm]
    · simp [unif, hx]
  rw [hfun, MeasureTheory.integral_indicator (measurableSet_cube m), integral_const_mul,
    cubeProb, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]

private lemma unif_cube_neg {m : ℕ} (x : Space m) :
    unif (cube m) (-x) = unif (cube m) x := by
  have hmem : -x ∈ cube m ↔ x ∈ cube m := by
    simp only [mem_cube_iff, Pi.neg_apply, abs_neg]
  by_cases hx : x ∈ cube m
  · have hnx : -x ∈ cube m := hmem.mpr hx
    simp [unif, hx, hnx]
  · have hnx : -x ∉ cube m := fun h => hx (hmem.mp h)
    simp [unif, hx, hnx]

private lemma integral_neg_cubeProb {m : ℕ} (f : Space m → ℝ) :
    (∫ x, f (-x) ∂(cubeProb m)) = ∫ x, f x ∂(cubeProb m) := by
  rw [← integral_mul_unif_cube, ← integral_mul_unif_cube]
  have h1 : (fun x => f (-x) * unif (cube m) x) = (fun x => f (-x) * unif (cube m) (-x)) := by
    ext x
    rw [unif_cube_neg]
  rw [h1, integral_neg_eq_self (fun x => f x * unif (cube m) x) volume]

private lemma cubeProb_real_neg_preimage {m : ℕ} {S : Set (Space m)} (hS : MeasurableSet S) :
    (cubeProb m).real {x : Space m | -x ∈ S} = (cubeProb m).real S := by
  have hm : MeasurableSet {x : Space m | -x ∈ S} := hS.preimage continuous_neg.measurable
  rw [← integral_indicator_one hm, ← integral_indicator_one hS, ← integral_neg_cubeProb]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ S <;> simp [Set.indicator_apply, hx]

private lemma integrable_of_continuous_cubeProb {m : ℕ} {f : Space m → ℝ} (hf : Continuous f) :
    Integrable f (cubeProb m) :=
  (hf.continuousOn.integrableOn_compact (Witnesses.cube_symmBody m).compact).smul_measure
    (ENNReal.inv_ne_top.mpr (pow_ne_zero m (by simp)))

private lemma integrable_of_continuous_mu1 {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f mu1 :=
  hf.integrableOn_Icc.smul_measure (ENNReal.inv_ne_top.mpr (by simp))

private lemma integrable_mul_unif {m : ℕ} {K : Set (Space m)} (hK : ConvexBody K)
    {h : Space m → ℝ} (hh : Continuous h) :
    Integrable (fun y => h y * unif K y) := by
  have hfun : (fun y => h y * unif K y) = K.indicator (fun y => (vol K)⁻¹ * h y) := by
    ext y
    by_cases hy : y ∈ K <;> simp [unif, hy, mul_comm]
  rw [hfun, integrable_indicator_iff hK.compact.isClosed.measurableSet]
  exact (continuous_const.mul hh).continuousOn.integrableOn_compact hK.compact

private lemma abs_integral_comp_sub_le_two_mul_tv {m : ℕ} (M : Frame m)
    {h : Space m → ℝ} {B : ℝ} (hh : Continuous h) (hbdd : ∀ y, |h y| ≤ B) :
    |(∫ x, h (M x) ∂(cubeProb m)) - ∫ x, h x ∂(cubeProb m)| ≤
      2 * B * tv (unif (cube m)) (unif (M '' cube m)) := by
  have hK : ConvexBody (cube m) := (Witnesses.cube_symmBody m).toConvexBody
  have hMK : ConvexBody (M '' cube m) := convexBody_image_frame M
  have hcomp : (∫ x, h (M x) ∂(cubeProb m)) = ∫ y, h y * unif (M '' cube m) y := by
    rw [← integral_mul_unif_cube]
    have h1 : (∫ y, h y * unif (M '' cube m) y) =
        ∫ y, |M.det.val|⁻¹ * (h (M (M.symm y)) * unif (cube m) (M.symm y)) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [M.apply_symm_apply, unif_image_frame]
      ring
    rw [h1, integral_const_mul, integral_comp_symm M (fun x => h (M x) * unif (cube m) x),
      ← mul_assoc, inv_mul_cancel₀ (abs_det_frame_pos M).ne', one_mul]
  rw [hcomp, ← integral_mul_unif_cube]
  have hi1 : Integrable (fun y => h y * unif (M '' cube m) y) := integrable_mul_unif hMK hh
  have hi2 : Integrable (fun y => h y * unif (cube m) y) := integrable_mul_unif hK hh
  have hu1 : Integrable (unif (cube m)) := by
    simpa only [one_mul] using integrable_mul_unif hK (h := fun _ => 1) continuous_const
  have hu2 : Integrable (unif (M '' cube m)) := by
    simpa only [one_mul] using integrable_mul_unif hMK (h := fun _ => 1) continuous_const
  rw [← integral_sub hi1 hi2]
  calc |∫ y, (h y * unif (M '' cube m) y - h y * unif (cube m) y)|
      ≤ ∫ y, |h y * unif (M '' cube m) y - h y * unif (cube m) y| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun y => h y * unif (M '' cube m) y - h y * unif (cube m) y)
    _ = ∫ y, |h y| * |unif (cube m) y - unif (M '' cube m) y| := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only
          rw [← mul_sub, abs_mul, abs_sub_comm]
    _ ≤ ∫ y, B * |unif (cube m) y - unif (M '' cube m) y| := by
          refine integral_mono ?_ ((hu1.sub hu2).abs.const_mul B) fun y =>
            mul_le_mul_of_nonneg_right (hbdd y) (abs_nonneg _)
          have hrew : (fun y => |h y| * |unif (cube m) y - unif (M '' cube m) y|) =
              (fun y => |h y * unif (M '' cube m) y - h y * unif (cube m) y|) := by
            ext y
            rw [← mul_sub, abs_mul, abs_sub_comm]
          rw [hrew]
          exact (hi1.sub hi2).abs
    _ = B * ∫ y, |unif (cube m) y - unif (M '' cube m) y| := integral_const_mul _ _
    _ = 2 * B * tv (unif (cube m)) (unif (M '' cube m)) := by
          unfold tv
          ring

/-! ## Integral Cauchy–Schwarz, Linear Form Moments, and Paley–Zygmund -/

private lemma sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable (fun x => (f x) ^ 2) μ)
    (hg : Integrable (fun x => (g x) ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * ∫ x, (g x) ^ 2 ∂μ := by
  set A : ℝ := ∫ x, (f x) ^ 2 ∂μ
  set B : ℝ := ∫ x, f x * g x ∂μ
  set C : ℝ := ∫ x, (g x) ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have h1 : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have h2 : (fun x => (t * f x - g x) ^ 2) =
        (fun x => (t ^ 2 * (f x) ^ 2 - (2 * t) * (f x * g x)) + (g x) ^ 2) := by
      ext x
      ring
    rw [h2] at h1
    have hadd := integral_add ((hf.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg
    have hsub := integral_sub (hf.const_mul (t ^ 2)) (hfg.const_mul (2 * t))
    rw [integral_const_mul, integral_const_mul] at hsub
    simp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
    linarith
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · rcases eq_or_ne B 0 with hB0 | hB_ne
    · simp [hB0, ← hA_eq]
    · exfalso
      have hq := hquad ((C + 1) / (2 * B))
      rw [← hA_eq, mul_zero, zero_sub] at hq
      have hcancel : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
        field_simp [hB_ne]
      linarith
  · have hq := hquad (B / A)
    have hA_ne : A ≠ 0 := hA_pos.ne'
    have hmul : 0 ≤ A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) :=
      mul_nonneg hA_pos.le hq
    have hsimp : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
      field_simp [hA_ne]
      ring
    linarith

private lemma integrable_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero]
  | insert a t hat ih =>
    have hfun : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hat
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hfun : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hat
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a t))
        (integrable_finset_sum_local t fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert hat]

private def linForm {m : ℕ} (v x : Space m) : ℝ :=
  ∑ j : Fin m, v j * x j

private lemma continuous_linForm {m : ℕ} (v : Space m) : Continuous (linForm v) := by
  unfold linForm
  fun_prop

private lemma linForm_neg {m : ℕ} (v x : Space m) : linForm v (-x) = -linForm v x := by
  unfold linForm
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private lemma linForm_insertNth_zero {n : ℕ} (v : Space (n + 1)) (t : ℝ) (y : Space n) :
    linForm v ((0 : Fin (n + 1)).insertNth t y) =
      v 0 * t + linForm (fun j : Fin n => v j.succ) y := by
  unfold linForm
  rw [Fin.sum_univ_succ, Fin.insertNth_apply_same]
  rfl

private lemma sqNorm_succ {n : ℕ} (v : Space (n + 1)) :
    sqNorm v = (v 0) ^ 2 + sqNorm (fun j : Fin n => v j.succ) := by
  unfold sqNorm
  exact Fin.sum_univ_succ fun j => (v j) ^ 2

private lemma integral_linForm_pow_succ (n k : ℕ) (v : Space (n + 1)) :
    (∫ x, (linForm v x) ^ k ∂(cubeProb (n + 1))) =
      ∑ r ∈ Finset.range (k + 1),
        ((k.choose r : ℝ) * (v 0) ^ r * ∫ t : ℝ, t ^ r ∂mu1) *
          ∫ y : Space n, (linForm (fun j => v j.succ) y) ^ (k - r) ∂(cubeProb n) := by
  let v' : Space n := fun j => v j.succ
  rw [integral_split (0 : Fin (n + 1))]
  have hexp : (fun p : ℝ × Space n => (linForm v ((0 : Fin (n + 1)).insertNth p.1 p.2)) ^ k) =
      (fun p : ℝ × Space n =>
        ∑ r ∈ Finset.range (k + 1),
          ((k.choose r : ℝ) * (v 0) ^ r * p.1 ^ r) * (linForm v' p.2) ^ (k - r)) := by
    ext p
    rw [linForm_insertNth_zero, add_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_pow]
    ring
  have hint_r : ∀ r ∈ Finset.range (k + 1),
      Integrable (fun p : ℝ × Space n =>
        ((k.choose r : ℝ) * (v 0) ^ r * p.1 ^ r) * (linForm v' p.2) ^ (k - r))
        (mu1.prod (cubeProb n)) := fun r _ =>
    (integrable_of_continuous_mu1 (continuous_const.mul (continuous_id.pow r))).mul_prod
      (integrable_of_continuous_cubeProb ((continuous_linForm v').pow (k - r)))
  rw [hexp, integral_finset_sum_local (Finset.range (k + 1)) hint_r]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_prod_mul (fun t => (k.choose r : ℝ) * (v 0) ^ r * t ^ r)
      (fun y => (linForm v' y) ^ (k - r))]
  congr 1
  have h1 : (fun t : ℝ => (k.choose r : ℝ) * (v 0) ^ r * t ^ r) =
      (fun t : ℝ => ((k.choose r : ℝ) * (v 0) ^ r) * t ^ r) := by
    ext t
    ring
  rw [h1, integral_const_mul]

private lemma integral_mu1_pow_zero : (∫ t : ℝ, t ^ 0 ∂mu1) = 1 := by
  rw [integral_mu1_pow 0]; norm_num

private lemma integral_mu1_pow_one : (∫ t : ℝ, t ^ 1 ∂mu1) = 0 := by
  rw [integral_mu1_pow 1]; norm_num

private lemma integral_mu1_pow_two : (∫ t : ℝ, t ^ 2 ∂mu1) = 1 / 3 := by
  have h := integral_mu1_pow 2; norm_num at h; exact h

private lemma integral_mu1_pow_three : (∫ t : ℝ, t ^ 3 ∂mu1) = 0 := by
  have h := integral_mu1_pow 3; norm_num at h; exact h

private lemma integral_mu1_pow_four : (∫ t : ℝ, t ^ 4 ∂mu1) = 1 / 5 := by
  have h := integral_mu1_pow 4; norm_num at h; exact h

private lemma integral_mu1_pow_five : (∫ t : ℝ, t ^ 5 ∂mu1) = 0 := by
  have h := integral_mu1_pow 5; norm_num at h; exact h

private lemma integral_mu1_pow_six : (∫ t : ℝ, t ^ 6 ∂mu1) = 1 / 7 := by
  have h := integral_mu1_pow 6; norm_num at h; exact h

private lemma integral_linForm_sq : ∀ {m : ℕ} (v : Space m),
    (∫ x, (linForm v x) ^ 2 ∂(cubeProb m)) = sqNorm v / 3
  | 0, v => by
    have h0 : (fun x : Space 0 => (linForm v x) ^ 2) = fun _ => 0 := by
      ext x
      simp [linForm]
    rw [h0, integral_zero]
    simp [sqNorm]
  | n + 1, v => by
    rw [integral_linForm_pow_succ n 2 v, sqNorm_succ]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    rw [show 2 - 0 = 2 from rfl, show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl,
      show Nat.choose 2 0 = 1 from rfl, show Nat.choose 2 1 = 2 from rfl,
      show Nat.choose 2 2 = 1 from rfl,
      integral_mu1_pow_zero, integral_mu1_pow_one, integral_mu1_pow_two]
    simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul]
    rw [integral_linForm_sq (fun j => v j.succ)]
    push_cast
    ring

private lemma integral_linForm_four : ∀ {m : ℕ} (v : Space m),
    (∫ x, (linForm v x) ^ 4 ∂(cubeProb m)) =
      (sqNorm v) ^ 2 / 3 - (2 / 15 : ℝ) * ∑ j : Fin m, (v j) ^ 4
  | 0, v => by
    have h0 : (fun x : Space 0 => (linForm v x) ^ 4) = fun _ => 0 := by
      ext x
      simp [linForm]
    rw [h0, integral_zero]
    simp [sqNorm]
  | n + 1, v => by
    rw [integral_linForm_pow_succ n 4 v, sqNorm_succ,
      Fin.sum_univ_succ (fun j : Fin (n + 1) => (v j) ^ 4)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    rw [show 4 - 0 = 4 from rfl, show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl,
      show 4 - 3 = 1 from rfl, show 4 - 4 = 0 from rfl,
      show Nat.choose 4 0 = 1 from rfl, show Nat.choose 4 1 = 4 from rfl,
      show Nat.choose 4 2 = 6 from rfl, show Nat.choose 4 3 = 4 from rfl,
      show Nat.choose 4 4 = 1 from rfl,
      integral_mu1_pow_zero, integral_mu1_pow_one, integral_mu1_pow_two,
      integral_mu1_pow_three, integral_mu1_pow_four]
    simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul]
    rw [integral_linForm_sq (fun j => v j.succ), integral_linForm_four (fun j => v j.succ)]
    push_cast
    ring

private lemma integral_linForm_four_le {m : ℕ} (v : Space m) :
    (∫ x, (linForm v x) ^ 4 ∂(cubeProb m)) ≤ (sqNorm v) ^ 2 / 3 := by
  rw [integral_linForm_four]
  have hsum : 0 ≤ ∑ j : Fin m, (v j) ^ 4 :=
    Finset.sum_nonneg fun j _ => by positivity
  linarith

private lemma integral_linForm_six_le : ∀ {m : ℕ} (v : Space m),
    (∫ x, (linForm v x) ^ 6 ∂(cubeProb m)) ≤ (sqNorm v) ^ 3
  | 0, v => by
    have h0 : (fun x : Space 0 => (linForm v x) ^ 6) = fun _ => 0 := by
      ext x
      simp [linForm]
    rw [h0, integral_zero]
    simp [sqNorm]
  | n + 1, v => by
    let v' : Space n := fun j => v j.succ
    rw [integral_linForm_pow_succ n 6 v, sqNorm_succ]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    rw [show 6 - 0 = 6 from rfl, show 6 - 1 = 5 from rfl, show 6 - 2 = 4 from rfl,
      show 6 - 3 = 3 from rfl, show 6 - 4 = 2 from rfl, show 6 - 5 = 1 from rfl,
      show 6 - 6 = 0 from rfl,
      show Nat.choose 6 0 = 1 from rfl, show Nat.choose 6 1 = 6 from rfl,
      show Nat.choose 6 2 = 15 from rfl, show Nat.choose 6 3 = 20 from rfl,
      show Nat.choose 6 4 = 15 from rfl, show Nat.choose 6 5 = 6 from rfl,
      show Nat.choose 6 6 = 1 from rfl,
      integral_mu1_pow_zero, integral_mu1_pow_one, integral_mu1_pow_two,
      integral_mu1_pow_three, integral_mu1_pow_four, integral_mu1_pow_five,
      integral_mu1_pow_six]
    simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul]
    rw [integral_linForm_sq v']
    push_cast
    have h4 : (∫ y : Space n, (linForm v' y) ^ 4 ∂(cubeProb n)) ≤ (sqNorm v') ^ 2 / 3 :=
      integral_linForm_four_le v'
    have h6 : (∫ y : Space n, (linForm v' y) ^ 6 ∂(cubeProb n)) ≤ (sqNorm v') ^ 3 :=
      integral_linForm_six_le v'
    have hv0_sq : 0 ≤ (v 0) ^ 2 := sq_nonneg _
    have hsq_v' : 0 ≤ sqNorm v' := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmul4 : (v 0) ^ 2 * (∫ y : Space n, (linForm v' y) ^ 4 ∂(cubeProb n)) ≤
        (v 0) ^ 2 * ((sqNorm v') ^ 2 / 3) :=
      mul_le_mul_of_nonneg_left h4 hv0_sq
    have hdiff : 0 ≤ (6 / 7 : ℝ) * (v 0) ^ 6 + 2 * (v 0) ^ 4 * sqNorm v' +
        (4 / 3 : ℝ) * (v 0) ^ 2 * (sqNorm v') ^ 2 := by
      positivity
    linarith

private lemma paley_zygmund_linForm {m : ℕ} (v : Space m) (hv : 0 < sqNorm v) :
    (1 / 12 : ℝ) ≤
      (cubeProb m).real {x : Space m | (2 / 5 : ℝ) * Real.sqrt (sqNorm v) ≤ |linForm v x|} := by
  let S : Set (Space m) := {x : Space m | (2 / 5 : ℝ) * Real.sqrt (sqNorm v) ≤ |linForm v x|}
  have hSm : MeasurableSet S :=
    (isClosed_le continuous_const (continuous_abs.comp (continuous_linForm v))).measurableSet
  have hsplit : ∀ x : Space m,
      (linForm v x) ^ 2 =
        S.indicator (fun y => (linForm v y) ^ 2) x +
        Sᶜ.indicator (fun y => (linForm v y) ^ 2) x := by
    intro x
    by_cases hx : x ∈ S <;> simp [hx]
  have hL2 : Integrable (fun y => (linForm v y) ^ 2) (cubeProb m) :=
    integrable_of_continuous_cubeProb ((continuous_linForm v).pow 2)
  have hL4 : Integrable (fun y => (linForm v y) ^ 4) (cubeProb m) :=
    integrable_of_continuous_cubeProb ((continuous_linForm v).pow 4)
  have hiS : Integrable (S.indicator fun y => (linForm v y) ^ 2) (cubeProb m) :=
    (integrable_indicator_iff hSm).mpr hL2.integrableOn
  have hiSc : Integrable (Sᶜ.indicator fun y => (linForm v y) ^ 2) (cubeProb m) :=
    (integrable_indicator_iff hSm.compl).mpr hL2.integrableOn
  have hSc_le : (∫ x, Sᶜ.indicator (fun y => (linForm v y) ^ 2) x ∂(cubeProb m)) ≤
      (4 / 25 : ℝ) * sqNorm v := by
    calc (∫ x, Sᶜ.indicator (fun y => (linForm v y) ^ 2) x ∂(cubeProb m))
        ≤ ∫ _x, (4 / 25 : ℝ) * sqNorm v ∂(cubeProb m) := by
          refine integral_mono hiSc (integrable_const _) fun x => ?_
          by_cases hx : x ∈ Sᶜ
          · rw [Set.indicator_of_mem hx]
            have hlt : |linForm v x| < (2 / 5 : ℝ) * Real.sqrt (sqNorm v) := lt_of_not_ge hx
            have h0 : 0 ≤ |linForm v x| := abs_nonneg _
            have hsq : |linForm v x| ^ 2 ≤ ((2 / 5 : ℝ) * Real.sqrt (sqNorm v)) ^ 2 := by
              nlinarith
            rw [sq_abs, mul_pow, Real.sq_sqrt hv.le] at hsq
            linarith
          · rw [Set.indicator_of_notMem hx]
            positivity
      _ = (4 / 25 : ℝ) * sqNorm v := by
          rw [integral_const, probReal_univ, one_smul]
  have hS_ge : (13 / 75 : ℝ) * sqNorm v ≤
      ∫ x, S.indicator (fun y => (linForm v y) ^ 2) x ∂(cubeProb m) := by
    have hsum : (∫ x, (linForm v x) ^ 2 ∂(cubeProb m)) =
        (∫ x, S.indicator (fun y => (linForm v y) ^ 2) x ∂(cubeProb m)) +
        ∫ x, Sᶜ.indicator (fun y => (linForm v y) ^ 2) x ∂(cubeProb m) := by
      have hfun : (fun x => (linForm v x) ^ 2) =
          fun x => S.indicator (fun y => (linForm v y) ^ 2) x +
            Sᶜ.indicator (fun y => (linForm v y) ^ 2) x := funext hsplit
      conv_lhs => rw [hfun]
      exact integral_add hiS hiSc
    rw [integral_linForm_sq] at hsum
    linarith
  have hind1 : Integrable (S.indicator (1 : Space m → ℝ)) (cubeProb m) :=
    (integrable_indicator_iff hSm).mpr (integrable_const (1 : ℝ)).integrableOn
  have hcs := sq_integral_mul_le (μ := cubeProb m)
    (f := S.indicator (1 : Space m → ℝ)) (g := fun x => (linForm v x) ^ 2)
    (by
      have h1 : (fun x => (S.indicator (1 : Space m → ℝ) x) ^ 2) =
          S.indicator (1 : Space m → ℝ) := by
        ext x; by_cases hx : x ∈ S <;> simp [hx]
      rw [h1]; exact hind1)
    (by
      have h2 : (fun x => ((linForm v x) ^ 2) ^ 2) = fun x => (linForm v x) ^ 4 := by
        ext x; ring
      rw [h2]; exact hL4)
    (by
      have h3 : (fun x => S.indicator (1 : Space m → ℝ) x * (linForm v x) ^ 2) =
          S.indicator (fun y => (linForm v y) ^ 2) := by
        ext x; by_cases hx : x ∈ S <;> simp [hx]
      rw [h3]; exact hiS)
  have hrew1 : (∫ x, (S.indicator (1 : Space m → ℝ) x) ^ 2 ∂(cubeProb m)) =
      (cubeProb m).real S := by
    have h1 : (fun x => (S.indicator (1 : Space m → ℝ) x) ^ 2) =
        S.indicator (1 : Space m → ℝ) := by
      ext x; by_cases hx : x ∈ S <;> simp [hx]
    rw [h1, integral_indicator_one hSm]
  have hrew2 : (∫ x, S.indicator (1 : Space m → ℝ) x * (linForm v x) ^ 2 ∂(cubeProb m)) =
      ∫ x, S.indicator (fun y => (linForm v y) ^ 2) x ∂(cubeProb m) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ S <;> simp [hx]
  have hrew3 : (∫ x, ((linForm v x) ^ 2) ^ 2 ∂(cubeProb m)) ≤ (sqNorm v) ^ 2 / 3 := by
    have h2 : (fun x => ((linForm v x) ^ 2) ^ 2) = fun x => (linForm v x) ^ 4 := by
      ext x; ring
    rw [h2]
    exact integral_linForm_four_le v
  rw [hrew1, hrew2] at hcs
  have h4 : ((13 / 75 : ℝ) * sqNorm v) ^ 2 ≤
      (cubeProb m).real S * ((sqNorm v) ^ 2 / 3) := by
    have h0 : 0 ≤ (cubeProb m).real S := measureReal_nonneg
    nlinarith
  nlinarith [sq_pos_of_pos hv]

private lemma paley_zygmund_linForm_pos {m : ℕ} (v : Space m) (hv : 0 < sqNorm v) :
    (1 / 24 : ℝ) ≤
      (cubeProb m).real {x : Space m | (2 / 5 : ℝ) * Real.sqrt (sqNorm v) ≤ linForm v x} := by
  let S : Set (Space m) := {x : Space m | (2 / 5 : ℝ) * Real.sqrt (sqNorm v) ≤ |linForm v x|}
  let Spos : Set (Space m) := {x : Space m | (2 / 5 : ℝ) * Real.sqrt (sqNorm v) ≤ linForm v x}
  let Sneg : Set (Space m) := {x : Space m | -x ∈ Spos}
  have hSpos_m : MeasurableSet Spos :=
    (isClosed_le continuous_const (continuous_linForm v)).measurableSet
  have hsub : S ⊆ Spos ∪ Sneg := by
    intro x hx
    simp only [S, Spos, Sneg, mem_setOf_eq, mem_union, linForm_neg] at hx ⊢
    rcases le_total 0 (linForm v x) with h0 | h0
    · rw [abs_of_nonneg h0] at hx
      exact Or.inl hx
    · rw [abs_of_nonpos h0] at hx
      exact Or.inr hx
  have hle : (cubeProb m).real S ≤ (cubeProb m).real Spos + (cubeProb m).real Sneg :=
    (measureReal_mono hsub).trans (measureReal_union_le Spos Sneg)
  rw [cubeProb_real_neg_preimage hSpos_m] at hle
  have hpz := paley_zygmund_linForm v hv
  linarith

/-! ## Row Decomposition and Coordinate Slices -/

private def matOf {m : ℕ} (M : Frame m) : Mat m :=
  LinearMap.toMatrix' M.toLinearMap

private def errMat {m : ℕ} (M : Frame m) : Mat m :=
  LinearMap.toMatrix' (M.toLinearMap - LinearMap.id)

private lemma errMat_eq_sub_one {m : ℕ} (M : Frame m) :
    errMat M = matOf M - 1 := by
  rw [errMat, matOf, map_sub, LinearMap.toMatrix'_id]

private lemma frame_apply_eq_sum {m : ℕ} (M : Frame m) (x : Space m) (i : Fin m) :
    M x i = ∑ j : Fin m, matOf M i j * x j := by
  have h := LinearMap.toMatrix'_mulVec M.toLinearMap x
  exact (congr_fun h i).symm

private def diagErr {m : ℕ} (M : Frame m) (i : Fin m) : ℝ :=
  matOf M i i - 1

private def offDiagSq {m : ℕ} (M : Frame m) (i : Fin m) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (matOf M i j) ^ 2

private def offDiagNorm {m : ℕ} (M : Frame m) (i : Fin m) : ℝ :=
  Real.sqrt (offDiagSq M i)

private def rowProxy {m : ℕ} (M : Frame m) (i : Fin m) : ℝ :=
  |diagErr M i| + offDiagNorm M i

private lemma offDiagSq_nonneg {m : ℕ} (M : Frame m) (i : Fin m) : 0 ≤ offDiagSq M i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma offDiagNorm_nonneg {m : ℕ} (M : Frame m) (i : Fin m) : 0 ≤ offDiagNorm M i :=
  Real.sqrt_nonneg _

private lemma rowProxy_nonneg {m : ℕ} (M : Frame m) (i : Fin m) : 0 ≤ rowProxy M i :=
  add_nonneg (abs_nonneg _) (offDiagNorm_nonneg M i)

private lemma offDiagNorm_sq {m : ℕ} (M : Frame m) (i : Fin m) :
    (offDiagNorm M i) ^ 2 = offDiagSq M i :=
  Real.sq_sqrt (offDiagSq_nonneg M i)

private lemma errMat_row_sq {m : ℕ} (M : Frame m) (i : Fin m) :
    ∑ j : Fin m, (errMat M i j) ^ 2 = (diagErr M i) ^ 2 + offDiagSq M i := by
  rw [← Finset.add_sum_erase Finset.univ (fun j => (errMat M i j) ^ 2) (Finset.mem_univ i)]
  have hdiag : errMat M i i = diagErr M i := by
    simp [errMat_eq_sub_one, diagErr, Matrix.one_apply]
  rw [hdiag]
  congr 1
  unfold offDiagSq
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  simp [errMat_eq_sub_one, Matrix.one_apply, hne]

private lemma matOf_row_sq {m : ℕ} (M : Frame m) (i : Fin m) :
    ∑ j : Fin m, (matOf M i j) ^ 2 = (1 + diagErr M i) ^ 2 + offDiagSq M i := by
  rw [← Finset.add_sum_erase Finset.univ (fun j => (matOf M i j) ^ 2) (Finset.mem_univ i)]
  have hd : 1 + diagErr M i = matOf M i i := by unfold diagErr; ring
  rw [hd]
  rfl

private lemma rowNormSum_errMat_le_sum_rowProxy {m : ℕ} (M : Frame m) :
    rowNormSum (errMat M) ≤ ∑ i : Fin m, rowProxy M i := by
  unfold rowNormSum
  refine Finset.sum_le_sum fun i _ => ?_
  rw [errMat_row_sq, ← Real.sqrt_sq (rowProxy_nonneg M i)]
  refine Real.sqrt_le_sqrt ?_
  unfold rowProxy
  have h0 : 0 ≤ |diagErr M i| * offDiagNorm M i :=
    mul_nonneg (abs_nonneg _) (offDiagNorm_nonneg M i)
  nlinarith [sq_abs (diagErr M i), offDiagNorm_sq M i]

private lemma sum_rowProxy_le_two_mul_rowNormSum {m : ℕ} (M : Frame m) :
    ∑ i : Fin m, rowProxy M i ≤ 2 * rowNormSum (errMat M) := by
  unfold rowNormSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hrhs_nonneg : 0 ≤ 2 * Real.sqrt (∑ j : Fin m, (errMat M i j) ^ 2) := by positivity
  rw [← Real.sqrt_sq (rowProxy_nonneg M i), ← Real.sqrt_sq hrhs_nonneg]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), errMat_row_sq]
  unfold rowProxy
  nlinarith [sq_abs (diagErr M i), offDiagNorm_sq M i,
    sq_nonneg (|diagErr M i| - offDiagNorm M i)]

private def sliceVec {n : ℕ} (M : Frame (n + 1)) (i : Fin (n + 1)) : Space n :=
  fun j => matOf M i (i.succAbove j)

private lemma sqNorm_sliceVec {n : ℕ} (M : Frame (n + 1)) (i : Fin (n + 1)) :
    sqNorm (sliceVec M i) = offDiagSq M i := by
  have h1 : ∑ k : Fin (n + 1), (matOf M i k) ^ 2 =
      (matOf M i i) ^ 2 + sqNorm (sliceVec M i) :=
    Fin.sum_univ_succAbove (fun k => (matOf M i k) ^ 2) i
  have h2 : (matOf M i i) ^ 2 + offDiagSq M i = ∑ k : Fin (n + 1), (matOf M i k) ^ 2 :=
    Finset.add_sum_erase Finset.univ (fun k => (matOf M i k) ^ 2) (Finset.mem_univ i)
  linarith

private lemma frame_insertNth_same {n : ℕ} (M : Frame (n + 1)) (i : Fin (n + 1))
    (t : ℝ) (y : Space n) :
    M (i.insertNth t y) i = (1 + diagErr M i) * t + linForm (sliceVec M i) y := by
  rw [frame_apply_eq_sum, Fin.sum_univ_succAbove _ i, i.insertNth_apply_same]
  have hd : 1 + diagErr M i = matOf M i i := by unfold diagErr; ring
  rw [hd]
  congr 1
  unfold linForm sliceVec
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [i.insertNth_apply_succAbove]

private def sliceVec2 {k : ℕ} (M : Frame (k + 2)) (q i : Fin (k + 2)) (j' : Fin (k + 1)) :
    Space k :=
  fun l => matOf M q (i.succAbove (j'.succAbove l))

private lemma frame_insertNth_two {k : ℕ} (M : Frame (k + 2)) (q i : Fin (k + 2))
    (j' : Fin (k + 1)) (t s : ℝ) (z : Space k) :
    M (i.insertNth t (j'.insertNth s z)) q =
      matOf M q i * t + matOf M q (i.succAbove j') * s + linForm (sliceVec2 M q i j') z := by
  let y : Space (k + 1) := j'.insertNth s z
  let x : Space (k + 2) := i.insertNth t y
  change M x q = _
  rw [frame_apply_eq_sum, Fin.sum_univ_succAbove _ i]
  have hx0 : x i = t := Fin.insertNth_apply_same (α := fun _ => ℝ) i t y
  rw [hx0]
  have hrest : (∑ r : Fin (k + 1), matOf M q (i.succAbove r) * x (i.succAbove r)) =
      matOf M q (i.succAbove j') * s + linForm (sliceVec2 M q i j') z := by
    have hstep : (∑ r : Fin (k + 1), matOf M q (i.succAbove r) * x (i.succAbove r)) =
        ∑ r : Fin (k + 1), matOf M q (i.succAbove r) * y r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i t y r
    rw [hstep, Fin.sum_univ_succAbove _ j']
    have hy0 : y j' = s := Fin.insertNth_apply_same (α := fun _ => ℝ) j' s z
    rw [hy0]
    congr 1
    unfold linForm sliceVec2
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j' s z l
  rw [hrest, ← add_assoc]

private lemma sqNorm_sliceVec2_eq {k : ℕ} (M : Frame (k + 2)) (q i : Fin (k + 2))
    (j' : Fin (k + 1)) :
    (matOf M q i) ^ 2 + (matOf M q (i.succAbove j')) ^ 2 + sqNorm (sliceVec2 M q i j') =
      ∑ p : Fin (k + 2), (matOf M q p) ^ 2 := by
  rw [Fin.sum_univ_succAbove (fun p => (matOf M q p) ^ 2) i,
    Fin.sum_univ_succAbove (fun r => (matOf M q (i.succAbove r)) ^ 2) j', ← add_assoc]
  rfl

/-! ## Escape Probability Upper Bound and Direction 1 -/

private lemma measurableSet_coord_escape {m : ℕ} (M : Frame m) (i : Fin m) :
    MeasurableSet {x : Space m | 1 < |M x i|} :=
  (isOpen_lt continuous_const
    (continuous_abs.comp ((continuous_apply i).comp M.toContinuousLinearEquiv.continuous))).measurableSet

private lemma prob_escape_coord_le {m : ℕ} (hm : 1 ≤ m) (M : Frame m) (i : Fin m) :
    (cubeProb m).real {x : Space m | 1 < |M x i|} ≤ rowProxy M i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let E : Set (Space (n + 1)) := {x : Space (n + 1) | 1 < |M x i|} ∩ cube (n + 1)
  have hEm : MeasurableSet E := (measurableSet_coord_escape M i).inter (measurableSet_cube _)
  rw [← cubeProb_real_inter_cube {x : Space (n + 1) | 1 < |M x i|},
    ← integral_indicator_one hEm, integral_split i]
  let F : ℝ × Space n → ℝ := fun p => E.indicator (1 : Space (n + 1) → ℝ) (i.insertNth p.1 p.2)
  have hFi : Integrable F (mu1.prod (cubeProb n)) :=
    integrable_comp_indicator_one hEm (measurable_insertNth i)
  rw [show (∫ p : ℝ × Space n, E.indicator (1 : Space (n + 1) → ℝ) (i.insertNth p.1 p.2)
      ∂(mu1.prod (cubeProb n))) = ∫ p, F p ∂(mu1.prod (cubeProb n)) from rfl,
    integral_prod_symm F hFi]
  let w : Space n := sliceVec M i
  let c : Space n → ℝ := fun y => |diagErr M i| + |linForm w y|
  have hinner : ∀ y : Space n, (∫ t : ℝ, F (t, y) ∂mu1) ≤ c y := by
    intro y
    let Ut : Set ℝ := {t : ℝ | 1 - |t| < c y}
    have hUtm : MeasurableSet Ut :=
      (isOpen_lt (continuous_const.sub continuous_abs) continuous_const).measurableSet
    have hFt : Integrable (fun t : ℝ => F (t, y)) mu1 :=
      integrable_comp_indicator_one hEm
        ((measurable_insertNth i).comp (measurable_id.prodMk measurable_const))
    have hUt_int : Integrable (Ut.indicator (1 : ℝ → ℝ)) mu1 :=
      (integrable_indicator_iff hUtm).mpr (integrable_const (1 : ℝ)).integrableOn
    calc (∫ t : ℝ, F (t, y) ∂mu1)
        ≤ ∫ t : ℝ, Ut.indicator (1 : ℝ → ℝ) t ∂mu1 := by
          refine integral_mono hFt hUt_int fun t => ?_
          by_cases hp : i.insertNth t y ∈ E
          · have hmem : t ∈ Ut := by
              rcases hp with ⟨hgt, hcube⟩
              have htabs : |t| ≤ 1 := by
                simpa only [i.insertNth_apply_same] using mem_cube_iff.mp hcube i
              change 1 < |M (i.insertNth t y) i| at hgt
              rw [frame_insertNth_same] at hgt
              have htri1 := abs_add_le t (diagErr M i * t + linForm w y)
              have htri2 := abs_add_le (diagErr M i * t) (linForm w y)
              have hrew : (1 + diagErr M i) * t + linForm w y =
                  t + (diagErr M i * t + linForm w y) := by ring
              rw [hrew] at hgt
              rw [abs_mul] at htri2
              have hmul : |diagErr M i| * |t| ≤ |diagErr M i| :=
                mul_le_of_le_one_right (abs_nonneg _) htabs
              simp only [Ut, c, mem_setOf_eq]
              linarith
            simp [F, hp, hmem]
          · by_cases hm : t ∈ Ut <;> simp [F, hp, hm]
      _ = mu1.real Ut := integral_indicator_one hUtm
      _ ≤ c y := mu1_one_sub_abs_lt (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hc_int : Integrable c (cubeProb n) :=
    integrable_of_continuous_cubeProb (continuous_const.add (continuous_abs.comp (continuous_linForm w)))
  have h1 : (∫ y : Space n, (∫ t : ℝ, F (t, y) ∂mu1) ∂(cubeProb n)) ≤
      ∫ y : Space n, c y ∂(cubeProb n) :=
    integral_mono hFi.integral_prod_right hc_int hinner
  have hw_abs_int : Integrable (fun y : Space n => |linForm w y|) (cubeProb n) :=
    integrable_of_continuous_cubeProb (continuous_abs.comp (continuous_linForm w))
  have hc_eval : (∫ y : Space n, c y ∂(cubeProb n)) =
      |diagErr M i| + ∫ y : Space n, |linForm w y| ∂(cubeProb n) := by
    dsimp only [c]
    rw [integral_add (integrable_const _) hw_abs_int]
    simp
  have hcs := sq_integral_mul_le (μ := cubeProb n)
    (f := fun _ : Space n => (1 : ℝ)) (g := fun y : Space n => |linForm w y|)
    (integrable_const _)
    (by
      have hsq : (fun y : Space n => |linForm w y| ^ 2) = fun y => (linForm w y) ^ 2 := by
        ext y; exact sq_abs _
      rw [hsq]
      exact integrable_of_continuous_cubeProb ((continuous_linForm w).pow 2))
    (by simpa only [one_mul] using hw_abs_int)
  have hrew_sq : (∫ y : Space n, |linForm w y| ^ 2 ∂(cubeProb n)) = offDiagSq M i / 3 := by
    have hsq : (fun y : Space n => |linForm w y| ^ 2) = fun y => (linForm w y) ^ 2 := by
      ext y; exact sq_abs _
    rw [hsq, integral_linForm_sq, sqNorm_sliceVec]
  simp only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul, hrew_sq] at hcs
  have hw_le : (∫ y : Space n, |linForm w y| ∂(cubeProb n)) ≤ offDiagNorm M i := by
    have h0 : 0 ≤ offDiagSq M i := offDiagSq_nonneg M i
    have hbn : 0 ≤ offDiagNorm M i := offDiagNorm_nonneg M i
    have hsq_le : (∫ y : Space n, |linForm w y| ∂(cubeProb n)) ^ 2 ≤ (offDiagNorm M i) ^ 2 := by
      rw [offDiagNorm_sq]
      linarith
    nlinarith
  unfold rowProxy
  linarith

private lemma prob_escape_cube_le {m : ℕ} (hm : 1 ≤ m) (M : Frame m) :
    (cubeProb m).real {x : Space m | M x ∉ cube m} ≤ 2 * rowNormSum (errMat M) := by
  rw [← cubeProb_real_inter_cube {x : Space m | M x ∉ cube m}]
  have hsub : {x : Space m | M x ∉ cube m} ∩ cube m ⊆
      ⋃ i : Fin m, {x : Space m | 1 < |M x i|} := by
    rintro x ⟨hnot, _⟩
    simp only [mem_setOf_eq, mem_cube_iff, not_forall, not_le] at hnot
    rcases hnot with ⟨i, hi⟩
    exact mem_iUnion.mpr ⟨i, hi⟩
  calc (cubeProb m).real ({x : Space m | M x ∉ cube m} ∩ cube m)
      ≤ (cubeProb m).real (⋃ i : Fin m, {x : Space m | 1 < |M x i|}) :=
        measureReal_mono hsub
    _ ≤ ∑ i : Fin m, (cubeProb m).real {x : Space m | 1 < |M x i|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ i : Fin m, rowProxy M i :=
        Finset.sum_le_sum fun i _ => prob_escape_coord_le hm M i
    _ ≤ 2 * rowNormSum (errMat M) := sum_rowProxy_le_two_mul_rowNormSum M

private lemma sqNorm_single {m : ℕ} (j : Fin m) : sqNorm (Pi.single j (1 : ℝ)) = 1 := by
  unfold sqNorm
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    rw [Pi.single_eq_of_ne hkj]
    norm_num
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma posDef_transpose_mul_of_det_ne_zero {m : ℕ} (B : Mat m) (hdet : B.det ≠ 0) :
    (B.transpose * B).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.conjTranspose, Matrix.mul_apply, Matrix.transpose_apply]
  · intro x hx
    have hBx_ne : B.mulVec x ≠ 0 := by
      intro h0
      apply hx
      have h1 : B⁻¹.mulVec (B.mulVec x) = 0 := by rw [h0, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec] at h1
      exact h1
    have hdot : star x ⬝ᵥ (B.transpose * B).mulVec x = ∑ i : Fin m, (B.mulVec x i) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    rw [hdot]
    have hex : ∃ i : Fin m, B.mulVec x i ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hBx_ne (funext hall)
    rcases hex with ⟨i, hi⟩
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun j _ => sq_nonneg (B.mulVec x j)) (Finset.mem_univ i))

private lemma one_sub_five_halves_le_abs_det {m : ℕ} (M : Frame m)
    (hs : rowNormSum (errMat M) ≤ 1 / 4) :
    1 - (5 / 2 : ℝ) * rowNormSum (errMat M) ≤ |M.det.val| := by
  let A : Mat m := matOf M
  let B : Mat m := matOf M.symm
  let E : Mat m := errMat M
  let D : Mat m := B - 1
  let s : ℝ := rowNormSum E
  have hs0 : 0 ≤ s := rowNormSum_nonneg E
  have hAB : A * B = 1 := by
    have hcomp : M.toLinearMap.comp M.symm.toLinearMap = LinearMap.id := by ext x; simp
    rw [show A * B = LinearMap.toMatrix' (M.toLinearMap.comp M.symm.toLinearMap) from
      (LinearMap.toMatrix'_comp _ _).symm, hcomp, LinearMap.toMatrix'_id]
  have hBA : B * A = 1 := by
    have hcomp : M.symm.toLinearMap.comp M.toLinearMap = LinearMap.id := by ext x; simp
    rw [show B * A = LinearMap.toMatrix' (M.symm.toLinearMap.comp M.toLinearMap) from
      (LinearMap.toMatrix'_comp _ _).symm, hcomp, LinearMap.toMatrix'_id]
  have hA_eq : A = 1 + E := by
    have h := errMat_eq_sub_one M
    ext i j
    have h1 := congr_fun (congr_fun h i) j
    simp only [A, E, Matrix.add_apply, Matrix.sub_apply] at h1 ⊢
    linarith
  have hD1 : D = -(E * B) := by
    have h1 : (1 + E) * B = 1 := by rwa [← hA_eq]
    rw [add_mul, one_mul] at h1
    ext i j
    have h2 := congr_fun (congr_fun h1 i) j
    simp only [D, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply] at h2 ⊢
    linarith
  have hD2 : D = -(B * E) := by
    have h1 : B * (1 + E) = 1 := by rwa [← hA_eq]
    rw [mul_add, mul_one] at h1
    ext i j
    have h2 := congr_fun (congr_fun h1 i) j
    simp only [D, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply] at h2 ⊢
    linarith
  have hfrobE : ∑ i : Fin m, ∑ j : Fin m, (E i j) ^ 2 ≤ s ^ 2 := by
    have hrew : (∑ i : Fin m, ∑ j : Fin m, (E i j) ^ 2) =
        ∑ i : Fin m, (Real.sqrt (∑ j : Fin m, (E i j) ^ 2)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    rw [hrew]
    exact sum_sq_le_sq_sum Finset.univ _ fun _ _ => Real.sqrt_nonneg _
  have hE_mv : ∀ y : Space m, sqNorm (E.mulVec y) ≤ s ^ 2 * sqNorm y := by
    intro y
    have hrow : ∀ i : Fin m, ((E.mulVec y) i) ^ 2 ≤ (∑ j : Fin m, (E i j) ^ 2) * sqNorm y := by
      intro i
      rw [Matrix.mulVec_apply_eq_sum]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => E i j) y
    calc sqNorm (E.mulVec y)
        ≤ ∑ i : Fin m, (∑ j : Fin m, (E i j) ^ 2) * sqNorm y :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = (∑ i : Fin m, ∑ j : Fin m, (E i j) ^ 2) * sqNorm y := (Finset.sum_mul _ _ _).symm
      _ ≤ s ^ 2 * sqNorm y :=
          mul_le_mul_of_nonneg_right hfrobE (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB_mv : ∀ x : Space m, sqNorm (B.mulVec x) ≤ 4 * sqNorm x := by
    intro x
    let y : Space m := B.mulVec x
    have hy_eq : y = M.symm x := LinearMap.toMatrix'_mulVec M.symm.toLinearMap x
    have hEy : E.mulVec y = x - y := by
      dsimp only [E, errMat]
      rw [LinearMap.toMatrix'_mulVec (M.toLinearMap - LinearMap.id) y]
      ext i
      simp [hy_eq]
    have hcoord : ∀ i : Fin m, (y i) ^ 2 ≤ 2 * (x i) ^ 2 + 2 * ((E.mulVec y) i) ^ 2 := by
      intro i
      have h1 : (E.mulVec y) i = x i - y i := congr_fun hEy i
      have hsq_y : (y i) ^ 2 = (x i - (E.mulVec y) i) ^ 2 := by rw [h1]; ring
      nlinarith [sq_nonneg (x i + (E.mulVec y) i)]
    have hsum : sqNorm y ≤ 2 * sqNorm x + 2 * sqNorm (E.mulVec y) := by
      calc sqNorm y
          ≤ ∑ i : Fin m, (2 * (x i) ^ 2 + 2 * ((E.mulVec y) i) ^ 2) :=
            Finset.sum_le_sum fun i _ => hcoord i
        _ = 2 * sqNorm x + 2 * sqNorm (E.mulVec y) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            rfl
    have hs_sq : s ^ 2 ≤ 1 / 16 := by nlinarith
    have hEy_le : sqNorm (E.mulVec y) ≤ (1 / 16 : ℝ) * sqNorm y :=
      (hE_mv y).trans
        (mul_le_mul_of_nonneg_right hs_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hx0 : 0 ≤ sqNorm x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hB_col : ∀ j : Fin m, ∑ k : Fin m, (B k j) ^ 2 ≤ 4 := by
    intro j
    have h1 := hB_mv (Pi.single j (1 : ℝ))
    rw [sqNorm_single, mul_one] at h1
    have h2 : B.mulVec (Pi.single j (1 : ℝ)) = fun k => B k j := by
      ext k
      dsimp only [B, matOf]
      rw [LinearMap.toMatrix'_mulVec]
      rfl
    rwa [h2] at h1
  have hD_trace : D.trace ≤ 2 * s := by
    have hdiag : ∀ i : Fin m, D i i ≤ 2 * Real.sqrt (∑ k : Fin m, (E i k) ^ 2) := by
      intro i
      have h1 : D i i = ∑ k : Fin m, (-E i k) * B k i := by
        rw [hD1, Matrix.neg_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [h1]
      calc (∑ k : Fin m, (-E i k) * B k i)
          ≤ Real.sqrt (∑ k : Fin m, (-E i k) ^ 2) * Real.sqrt (∑ k : Fin m, (B k i) ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => -E i k) (fun k => B k i)
        _ ≤ Real.sqrt (∑ k : Fin m, (E i k) ^ 2) * 2 := by
            have hneg_sq : (∑ k : Fin m, (-E i k) ^ 2) = ∑ k : Fin m, (E i k) ^ 2 :=
              Finset.sum_congr rfl fun k _ => neg_sq _
            rw [hneg_sq]
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            calc Real.sqrt (∑ k : Fin m, (B k i) ^ 2)
                ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (hB_col i)
              _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ = 2 * Real.sqrt (∑ k : Fin m, (E i k) ^ 2) := mul_comm _ _
    calc D.trace
        = ∑ i : Fin m, D i i := rfl
      _ ≤ ∑ i : Fin m, 2 * Real.sqrt (∑ k : Fin m, (E i k) ^ 2) :=
          Finset.sum_le_sum fun i _ => hdiag i
      _ = 2 * s := (Finset.mul_sum _ _ _).symm
  have hD_frob : ∑ i : Fin m, ∑ j : Fin m, (D j i) ^ 2 ≤ 4 * s ^ 2 := by
    have hcol : ∀ i : Fin m, ∑ j : Fin m, (D j i) ^ 2 ≤ 4 * ∑ k : Fin m, (E k i) ^ 2 := by
      intro i
      let colE : Space m := fun k => E k i
      have hentry : ∀ j : Fin m, (D j i) ^ 2 = ((B.mulVec colE) j) ^ 2 := by
        intro j
        rw [hD2, Matrix.neg_apply, Matrix.mul_apply, neg_sq, Matrix.mulVec_apply_eq_sum]
      simp_rw [hentry]
      exact hB_mv colE
    calc (∑ i : Fin m, ∑ j : Fin m, (D j i) ^ 2)
        ≤ ∑ i : Fin m, 4 * ∑ k : Fin m, (E k i) ^ 2 :=
          Finset.sum_le_sum fun i _ => hcol i
      _ = 4 * ∑ k : Fin m, ∑ i : Fin m, (E k i) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 4 * s ^ 2 := mul_le_mul_of_nonneg_left hfrobE (by norm_num)
  have hBtB_trace : (B.transpose * B).trace - (m : ℝ) ≤ 5 * s := by
    have hdiag : ∀ i : Fin m, (B.transpose * B) i i = 1 + 2 * D i i + ∑ j : Fin m, (D j i) ^ 2 := by
      intro i
      rw [Matrix.mul_apply]
      have hB_entry : ∀ j : Fin m, (B.transpose) i j * B j i =
          ((1 : Mat m) j i) ^ 2 + 2 * (1 : Mat m) j i * D j i + (D j i) ^ 2 := by
        intro j
        rw [Matrix.transpose_apply]
        have hBj : B j i = (1 : Mat m) j i + D j i := by simp [D]
        rw [hBj]
        ring
      simp_rw [hB_entry, Finset.sum_add_distrib]
      have hs1 : ∑ j : Fin m, ((1 : Mat m) j i) ^ 2 = 1 := by
        rw [Finset.sum_eq_single i]
        · simp [Matrix.one_apply]
        · intro j _ hji; simp [Matrix.one_apply, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hs2 : ∑ j : Fin m, 2 * (1 : Mat m) j i * D j i = 2 * D i i := by
        rw [Finset.sum_eq_single i]
        · simp [Matrix.one_apply]
        · intro j _ hji; simp [Matrix.one_apply, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hs1, hs2]
    have htr : (B.transpose * B).trace =
        (m : ℝ) + 2 * D.trace + ∑ i : Fin m, ∑ j : Fin m, (D j i) ^ 2 := by
      change (∑ i : Fin m, (B.transpose * B) i i) = _
      simp_rw [hdiag, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Matrix.trace]
    rw [htr]
    nlinarith
  have hAdet : A.det = M.det.val := det_toMatrix'_frame M
  have hAB_det : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hBdet : B.det = (M.det.val)⁻¹ := by
    rw [hAdet] at hAB_det
    exact eq_inv_of_mul_eq_one_right hAB_det
  have hBtB_det : (B.transpose * B).det = (|M.det.val| ^ 2)⁻¹ := by
    rw [Matrix.det_mul, Matrix.det_transpose, hBdet, ← sq, ← inv_pow, ← sq_abs, abs_inv]
  have hBtB_pos : 0 < (B.transpose * B).det := by
    rw [hBtB_det]
    exact inv_pos.mpr (sq_pos_of_pos (abs_det_frame_pos M))
  have hBtB_pd : (B.transpose * B).PosDef :=
    posDef_transpose_mul_of_det_ne_zero B (by rw [hBdet]; exact inv_ne_zero M.det.ne_zero)
  have hlog : Real.log (B.transpose * B).det ≤ 5 * s :=
    (log_det_le_trace_sub_n hBtB_pd).trans hBtB_trace
  rw [hBtB_det, Real.log_inv, Real.log_pow, Nat.cast_ofNat] at hlog
  have hlog_ge : -(5 / 2 : ℝ) * s ≤ Real.log |M.det.val| := by linarith
  have hexp_le : Real.exp (-(5 / 2 : ℝ) * s) ≤ |M.det.val| :=
    (Real.le_log_iff_exp_le (abs_det_frame_pos M)).mp hlog_ge
  linarith [Real.add_one_le_exp (-(5 / 2 : ℝ) * s)]

private lemma tv_le_five_mul_min_dRow {m : ℕ} (hm : 1 ≤ m) (M : Frame m) :
    tv (unif (cube m)) (unif (M '' cube m)) ≤
      5 * min 1 (⨅ S : {S : Frame m // signedPermutation S},
        rowNormSum (LinearMap.toMatrix' (M.toLinearMap - S.val.toLinearMap))) := by
  haveI : Nonempty {S : Frame m // signedPermutation S} :=
    ⟨⟨LinearEquiv.refl ℝ (Space m), signedPermutation_refl m⟩⟩
  set e : ℝ := tv (unif (cube m)) (unif (M '' cube m))
  have he1 : e ≤ 1 := (tv_cube_bounds M).2
  have hS_bound : ∀ S : {S : Frame m // signedPermutation S},
      e / 5 ≤ rowNormSum (LinearMap.toMatrix' (M.toLinearMap - S.val.toLinearMap)) := by
    intro S
    let M₁ : Frame m := S.val.symm.trans M
    have he_eq : e = tv (unif (cube m)) (unif (M₁ '' cube m)) :=
      (tv_comp_signedPerm_symm M S.val S.property).symm
    have hs_eq : rowNormSum (errMat M₁) =
        rowNormSum (LinearMap.toMatrix' (M.toLinearMap - S.val.toLinearMap)) :=
      rowNormSum_comp_signedPerm_symm M S.val S.property
    rw [← hs_eq]
    rcases le_or_gt (rowNormSum (errMat M₁)) (1 / 4) with hs_le | hs_gt
    · have hp : (cubeProb m).real {x : Space m | M₁ x ∉ cube m} ≤ 2 * rowNormSum (errMat M₁) :=
        prob_escape_cube_le hm M₁
      have hd : 1 - (5 / 2 : ℝ) * rowNormSum (errMat M₁) ≤ |M₁.det.val| :=
        one_sub_five_halves_le_abs_det M₁ hs_le
      have hs0 : 0 ≤ rowNormSum (errMat M₁) := rowNormSum_nonneg _
      have he_le : e ≤ (9 / 2 : ℝ) * rowNormSum (errMat M₁) := by
        rw [he_eq]
        calc tv (unif (cube m)) (unif (M₁ '' cube m))
            ≤ (5 / 2 : ℝ) * rowNormSum (errMat M₁) + 2 * rowNormSum (errMat M₁) :=
              tv_cube_le_of_bounds M₁ (by positivity) hp hd
          _ = (9 / 2 : ℝ) * rowNormSum (errMat M₁) := by ring
      linarith
    · linarith
  have hdRow : e / 5 ≤ ⨅ S : {S : Frame m // signedPermutation S},
      rowNormSum (LinearMap.toMatrix' (M.toLinearMap - S.val.toLinearMap)) :=
    le_ciInf hS_bound
  have hmin : e / 5 ≤ min 1 (⨅ S : {S : Frame m // signedPermutation S},
      rowNormSum (LinearMap.toMatrix' (M.toLinearMap - S.val.toLinearMap))) :=
    le_min (by linarith) hdRow
  linarith

/-! ## Direction 2, Step 2a: Moment Comparison and Finding the Signed Permutation -/

private def e0 : ℝ := 1 / (10 : ℝ) ^ 28

private def rowA {m : ℕ} (M : Frame m) (i : Fin m) : Space m :=
  fun j => matOf M i j

private lemma row_sqNorm_le {m : ℕ} (M : Frame m)
    (he : tv (unif (cube m)) (unif (M '' cube m)) ≤ 1 / 24) (i : Fin m) :
    sqNorm (rowA M i) ≤ 25 / 4 := by
  by_contra hlt
  push_neg at hlt
  have hv : 0 < sqNorm (rowA M i) := by linarith
  have hgt1 : 1 < (2 / 5 : ℝ) * Real.sqrt (sqNorm (rowA M i)) := by
    have hsqrt : (5 / 2 : ℝ) < Real.sqrt (sqNorm (rowA M i)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    linarith
  let S : Set (Space m) :=
    {x : Space m | (2 / 5 : ℝ) * Real.sqrt (sqNorm (rowA M i)) ≤ |linForm (rowA M i) x|}
  have hpz : (1 / 12 : ℝ) ≤ (cubeProb m).real S := paley_zygmund_linForm (rowA M i) hv
  rw [← cubeProb_real_inter_cube S] at hpz
  have hsub : S ∩ cube m ⊆ {x : Space m | M x ∉ cube m} := by
    rintro x ⟨hxS, _⟩ hmc
    have hle1 : |M x i| ≤ 1 := mem_cube_iff.mp hmc i
    have heq : M x i = linForm (rowA M i) x := frame_apply_eq_sum M x i
    rw [heq] at hle1
    simp only [S, mem_setOf_eq] at hxS
    linarith
  have hle_tv : (cubeProb m).real (S ∩ cube m) ≤ tv (unif (cube m)) (unif (M '' cube m)) :=
    (measureReal_mono hsub).trans (prob_escape_le_tv M)
  linarith

private lemma linForm_frame_eq {m : ℕ} (M : Frame m) (u x : Space m) :
    linForm u (M x) = linForm ((matOf M).transpose.mulVec u) x := by
  unfold linForm
  simp_rw [frame_apply_eq_sum, Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma sq_sub_min_le {R : ℝ} (hR : 0 < R) (z : ℝ) :
    0 ≤ z ^ 2 - min (R ^ 2) (z ^ 2) ∧ z ^ 2 - min (R ^ 2) (z ^ 2) ≤ z ^ 4 / R ^ 2 := by
  refine ⟨sub_nonneg.mpr (min_le_right _ _), ?_⟩
  rcases le_or_gt (z ^ 2) (R ^ 2) with hle | hgt
  · rw [min_eq_right hle, sub_self]
    positivity
  · rw [min_eq_left hgt.le, le_div_iff₀ (sq_pos_of_pos hR)]
    have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
    have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
    nlinarith

private lemma pow_four_sub_min_le {R : ℝ} (hR : 0 < R) (z : ℝ) :
    0 ≤ z ^ 4 - min (R ^ 4) (z ^ 4) ∧ z ^ 4 - min (R ^ 4) (z ^ 4) ≤ z ^ 6 / R ^ 2 := by
  refine ⟨sub_nonneg.mpr (min_le_right _ _), ?_⟩
  rcases le_or_gt (z ^ 4) (R ^ 4) with hle | hgt
  · rw [min_eq_right hle, sub_self]
    positivity
  · rw [min_eq_left hgt.le, le_div_iff₀ (sq_pos_of_pos hR)]
    have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
    have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
    have hlt2 : R ^ 2 < z ^ 2 := by nlinarith
    have hz4 : 0 ≤ z ^ 4 := by positivity
    nlinarith [mul_nonneg hz4 (sub_nonneg.mpr hlt2.le), pow_nonneg hR.le 6]

private lemma sqNorm_transpose_mulVec_sub_le {m : ℕ} (M : Frame m)
    (he : tv (unif (cube m)) (unif (M '' cube m)) ≤ e0) {u : Space m}
    (hu : sqNorm u ≤ 2) (hv : sqNorm ((matOf M).transpose.mulVec u) ≤ 25) :
    |sqNorm ((matOf M).transpose.mulVec u) - sqNorm u| ≤ 1 / 10000000 := by
  let v : Space m := (matOf M).transpose.mulVec u
  let R : ℝ := 100000
  have hR : 0 < R := by norm_num [R]
  let h : Space m → ℝ := fun y => min (R ^ 2) ((linForm u y) ^ 2)
  have hh_cont : Continuous h := continuous_const.min ((continuous_linForm u).pow 2)
  have hh_bdd : ∀ y : Space m, |h y| ≤ R ^ 2 := by
    intro y
    have h0 : 0 ≤ h y := le_min (by positivity) (sq_nonneg _)
    rw [abs_of_nonneg h0]
    exact min_le_left _ _
  have htv := abs_integral_comp_sub_le_two_mul_tv M hh_cont hh_bdd
  have hY_int : Integrable (fun x : Space m => (linForm v x) ^ 2) (cubeProb m) :=
    integrable_of_continuous_cubeProb ((continuous_linForm v).pow 2)
  have hY4_int : Integrable (fun x : Space m => (linForm v x) ^ 4) (cubeProb m) :=
    integrable_of_continuous_cubeProb ((continuous_linForm v).pow 4)
  have hhM_int : Integrable (fun x : Space m => h (M x)) (cubeProb m) :=
    integrable_of_continuous_cubeProb (hh_cont.comp M.toContinuousLinearEquiv.continuous)
  have hY_rew : ∀ x : Space m, h (M x) = min (R ^ 2) ((linForm v x) ^ 2) := by
    intro x; simp only [h, linForm_frame_eq, v]
  have htailY_ge : 0 ≤ sqNorm v / 3 - ∫ x, h (M x) ∂(cubeProb m) := by
    rw [← integral_linForm_sq v, ← integral_sub hY_int hhM_int]
    refine integral_nonneg fun x => ?_
    change 0 ≤ (linForm v x) ^ 2 - h (M x)
    rw [hY_rew]
    exact (sq_sub_min_le hR (linForm v x)).1
  have htailY_le : sqNorm v / 3 - ∫ x, h (M x) ∂(cubeProb m) ≤ (625 / 3 : ℝ) / R ^ 2 := by
    rw [← integral_linForm_sq v, ← integral_sub hY_int hhM_int]
    calc (∫ x, ((linForm v x) ^ 2 - h (M x)) ∂(cubeProb m))
        ≤ ∫ x, (linForm v x) ^ 4 / R ^ 2 ∂(cubeProb m) := by
          refine integral_mono (hY_int.sub hhM_int) (hY4_int.div_const _) fun x => ?_
          simpa only [hY_rew] using (sq_sub_min_le hR (linForm v x)).2
      _ = (∫ x, (linForm v x) ^ 4 ∂(cubeProb m)) / R ^ 2 := integral_div _ _
      _ ≤ ((sqNorm v) ^ 2 / 3) / R ^ 2 :=
          div_le_div_of_nonneg_right (integral_linForm_four_le v) (sq_nonneg R)
      _ ≤ (625 / 3 : ℝ) / R ^ 2 := by
          have hv0 : 0 ≤ sqNorm v := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hv_sq : (sqNorm v) ^ 2 / 3 ≤ 625 / 3 := by nlinarith
          exact div_le_div_of_nonneg_right hv_sq (sq_nonneg R)
  have hZ_int : Integrable (fun x : Space m => (linForm u x) ^ 2) (cubeProb m) :=
    integrable_of_continuous_cubeProb ((continuous_linForm u).pow 2)
  have hZ4_int : Integrable (fun x : Space m => (linForm u x) ^ 4) (cubeProb m) :=
    integrable_of_continuous_cubeProb ((continuous_linForm u).pow 4)
  have hh_int : Integrable h (cubeProb m) := integrable_of_continuous_cubeProb hh_cont
  have htailZ_ge : 0 ≤ sqNorm u / 3 - ∫ x, h x ∂(cubeProb m) := by
    rw [← integral_linForm_sq u, ← integral_sub hZ_int hh_int]
    exact integral_nonneg fun x => (sq_sub_min_le hR (linForm u x)).1
  have htailZ_le : sqNorm u / 3 - ∫ x, h x ∂(cubeProb m) ≤ (4 / 3 : ℝ) / R ^ 2 := by
    rw [← integral_linForm_sq u, ← integral_sub hZ_int hh_int]
    calc (∫ x, ((linForm u x) ^ 2 - h x) ∂(cubeProb m))
        ≤ ∫ x, (linForm u x) ^ 4 / R ^ 2 ∂(cubeProb m) :=
          integral_mono (hZ_int.sub hh_int) (hZ4_int.div_const _) fun x =>
            (sq_sub_min_le hR (linForm u x)).2
      _ = (∫ x, (linForm u x) ^ 4 ∂(cubeProb m)) / R ^ 2 := integral_div _ _
      _ ≤ ((sqNorm u) ^ 2 / 3) / R ^ 2 :=
          div_le_div_of_nonneg_right (integral_linForm_four_le u) (sq_nonneg R)
      _ ≤ (4 / 3 : ℝ) / R ^ 2 := by
          have hu0 : 0 ≤ sqNorm u := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hu_sq : (sqNorm u) ^ 2 / 3 ≤ 4 / 3 := by nlinarith
          exact div_le_div_of_nonneg_right hu_sq (sq_nonneg R)
  have htv_b := abs_le.mp htv
  dsimp only [R, e0] at htv_b htailY_le htailZ_le he
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma transpose_mulVec_single {m : ℕ} (M : Frame m) (i : Fin m) :
    (matOf M).transpose.mulVec (Pi.single i (1 : ℝ)) = rowA M i := by
  ext j
  rw [Matrix.mulVec_apply_eq_sum, Finset.sum_eq_single i]
  · simp [Matrix.transpose_apply, rowA]
  · intro k _ hki
    rw [Pi.single_eq_of_ne hki, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma linForm_single {m : ℕ} (i : Fin m) (x : Space m) :
    linForm (Pi.single i (1 : ℝ)) x = x i := by
  unfold linForm
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma sum_fourth_single {m : ℕ} (i : Fin m) :
    ∑ j : Fin m, ((Pi.single i (1 : ℝ) : Space m) j) ^ 4 = 1 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji]
    norm_num
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma sum_fourth_row_sub_one_le {m : ℕ} (M : Frame m)
    (he : tv (unif (cube m)) (unif (M '' cube m)) ≤ e0) (i : Fin m) :
    |(∑ j : Fin m, (matOf M i j) ^ 4) - 1| ≤ 1 / 100000 := by
  let v : Space m := rowA M i
  have he24 : tv (unif (cube m)) (unif (M '' cube m)) ≤ 1 / 24 :=
    he.trans (by norm_num [e0])
  have hv_le : sqNorm v ≤ 25 / 4 := row_sqNorm_le M he24 i
  have hv_sub : |sqNorm v - 1| ≤ 1 / 10000000 := by
    have h := sqNorm_transpose_mulVec_sub_le M he (u := Pi.single i (1 : ℝ))
      (by rw [sqNorm_single]; norm_num)
      (by rw [transpose_mulVec_single]; linarith)
    simpa only [transpose_mulVec_single, sqNorm_single] using h
  let R : ℝ := 100000
  have hR : 0 < R := by norm_num [R]
  let h : Space m → ℝ := fun y => min (R ^ 4) ((y i) ^ 4)
  have hh_cont : Continuous h := continuous_const.min ((continuous_apply i).pow 4)
  have hh_bdd : ∀ y : Space m, |h y| ≤ R ^ 4 := by
    intro y
    have h0 : 0 ≤ h y := le_min (by positivity) (by positivity)
    rw [abs_of_nonneg h0]
    exact min_le_left _ _
  have htv := abs_integral_comp_sub_le_two_mul_tv M hh_cont hh_bdd
  have hY4_int : Integrable (fun x : Space m => (linForm v x) ^ 4) (cubeProb m) :=
    integrable_of_continuous_cubeProb ((continuous_linForm v).pow 4)
  have hY6_int : Integrable (fun x : Space m => (linForm v x) ^ 6) (cubeProb m) :=
    integrable_of_continuous_cubeProb ((continuous_linForm v).pow 6)
  have hhM_int : Integrable (fun x : Space m => h (M x)) (cubeProb m) :=
    integrable_of_continuous_cubeProb (hh_cont.comp M.toContinuousLinearEquiv.continuous)
  have hY_rew : ∀ x : Space m, h (M x) = min (R ^ 4) ((linForm v x) ^ 4) := by
    intro x; simp only [h, frame_apply_eq_sum, linForm, v, rowA]
  have htailY_ge : 0 ≤ (∫ x, (linForm v x) ^ 4 ∂(cubeProb m)) - ∫ x, h (M x) ∂(cubeProb m) := by
    rw [← integral_sub hY4_int hhM_int]
    refine integral_nonneg fun x => ?_
    change 0 ≤ (linForm v x) ^ 4 - h (M x)
    rw [hY_rew]
    exact (pow_four_sub_min_le hR (linForm v x)).1
  have htailY_le : (∫ x, (linForm v x) ^ 4 ∂(cubeProb m)) - ∫ x, h (M x) ∂(cubeProb m) ≤
      343 / R ^ 2 := by
    rw [← integral_sub hY4_int hhM_int]
    calc (∫ x, ((linForm v x) ^ 4 - h (M x)) ∂(cubeProb m))
        ≤ ∫ x, (linForm v x) ^ 6 / R ^ 2 ∂(cubeProb m) := by
          refine integral_mono (hY4_int.sub hhM_int) (hY6_int.div_const _) fun x => ?_
          simpa only [hY_rew] using (pow_four_sub_min_le hR (linForm v x)).2
      _ = (∫ x, (linForm v x) ^ 6 ∂(cubeProb m)) / R ^ 2 := integral_div _ _
      _ ≤ (sqNorm v) ^ 3 / R ^ 2 :=
          div_le_div_of_nonneg_right (integral_linForm_six_le v) (sq_nonneg R)
      _ ≤ 343 / R ^ 2 := by
          have hv0 : 0 ≤ sqNorm v := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hv7 : sqNorm v ≤ 7 := by linarith
          have hv_cu : (sqNorm v) ^ 3 ≤ 343 := by nlinarith [sq_nonneg (sqNorm v)]
          exact div_le_div_of_nonneg_right hv_cu (sq_nonneg R)
  let u : Space m := Pi.single i (1 : ℝ)
  have hZ4_int : Integrable (fun x : Space m => (linForm u x) ^ 4) (cubeProb m) :=
    integrable_of_continuous_cubeProb ((continuous_linForm u).pow 4)
  have hZ6_int : Integrable (fun x : Space m => (linForm u x) ^ 6) (cubeProb m) :=
    integrable_of_continuous_cubeProb ((continuous_linForm u).pow 6)
  have hh_int : Integrable h (cubeProb m) := integrable_of_continuous_cubeProb hh_cont
  have hZ_rew : ∀ x : Space m, h x = min (R ^ 4) ((linForm u x) ^ 4) := by
    intro x; simp only [h, linForm_single, u]
  have hZ4_val : (∫ x, (linForm u x) ^ 4 ∂(cubeProb m)) = 1 / 5 := by
    rw [integral_linForm_four, sqNorm_single, sum_fourth_single]
    norm_num
  have htailZ_ge : 0 ≤ (1 / 5 : ℝ) - ∫ x, h x ∂(cubeProb m) := by
    rw [← hZ4_val, ← integral_sub hZ4_int hh_int]
    refine integral_nonneg fun x => ?_
    change 0 ≤ (linForm u x) ^ 4 - h x
    rw [hZ_rew]
    exact (pow_four_sub_min_le hR (linForm u x)).1
  have htailZ_le : (1 / 5 : ℝ) - ∫ x, h x ∂(cubeProb m) ≤ 1 / R ^ 2 := by
    rw [← hZ4_val, ← integral_sub hZ4_int hh_int]
    calc (∫ x, ((linForm u x) ^ 4 - h x) ∂(cubeProb m))
        ≤ ∫ x, (linForm u x) ^ 6 / R ^ 2 ∂(cubeProb m) := by
          refine integral_mono (hZ4_int.sub hh_int) (hZ6_int.div_const _) fun x => ?_
          simpa only [hZ_rew] using (pow_four_sub_min_le hR (linForm u x)).2
      _ = (∫ x, (linForm u x) ^ 6 ∂(cubeProb m)) / R ^ 2 := integral_div _ _
      _ ≤ (sqNorm u) ^ 3 / R ^ 2 :=
          div_le_div_of_nonneg_right (integral_linForm_six_le u) (sq_nonneg R)
      _ = 1 / R ^ 2 := by rw [sqNorm_single, one_pow]
  have hY4_val := integral_linForm_four v
  have htv_b := abs_le.mp htv
  have hv_b := abs_le.mp hv_sub
  have hv_sq_b : -1 / 10000000 ≤ (sqNorm v) ^ 2 / 3 - 1 / 3 ∧
      (sqNorm v) ^ 2 / 3 - 1 / 3 ≤ 1 / 10000000 := ⟨by nlinarith, by nlinarith⟩
  dsimp only [R, e0, v, rowA] at htv_b htailY_ge htailY_le htailZ_ge htailZ_le he hY4_val hv_sq_b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sqNorm_single_add_single {m : ℕ} {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) :
    sqNorm (Pi.single i₁ (1 : ℝ) + Pi.single i₂ (1 : ℝ)) = 2 := by
  let e₁ : Space m := Pi.single i₁ (1 : ℝ)
  let e₂ : Space m := Pi.single i₂ (1 : ℝ)
  have h1 : sqNorm (e₁ + e₂) =
      sqNorm e₁ + sqNorm e₂ + 2 * ∑ k : Fin m, e₁ k * e₂ k := by
    unfold sqNorm
    simp only [Pi.add_apply]
    have hexp : ∀ k : Fin m,
        (e₁ k + e₂ k) ^ 2 = ((e₁ k) ^ 2 + (e₂ k) ^ 2) + 2 * (e₁ k * e₂ k) := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 : ∑ k : Fin m, e₁ k * e₂ k = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i₁
    · subst hk
      dsimp only [e₂]
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · dsimp only [e₁]
      rw [Pi.single_eq_of_ne hk, zero_mul]
  change sqNorm (e₁ + e₂) = 2
  rw [h1, h0]
  dsimp only [e₁, e₂]
  rw [sqNorm_single, sqNorm_single]
  norm_num

private lemma transpose_mulVec_single_add_single {m : ℕ} (M : Frame m) (i₁ i₂ : Fin m) :
    (matOf M).transpose.mulVec (Pi.single i₁ (1 : ℝ) + Pi.single i₂ (1 : ℝ)) =
      rowA M i₁ + rowA M i₂ := by
  ext j
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]
  have h1 := congr_fun (transpose_mulVec_single M i₁) j
  have h2 := congr_fun (transpose_mulVec_single M i₂) j
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply] at h1 h2
  rw [h1, h2]

private lemma exists_signedPerm_small_rows {m : ℕ} (hm : 1 ≤ m) (M : Frame m)
    (he : tv (unif (cube m)) (unif (M '' cube m)) ≤ e0) :
    ∃ S : {S : Frame m // signedPermutation S},
      ∀ i : Fin m, rowProxy (S.val.symm.trans M) i ≤ 1 / 100 := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have he24 : tv (unif (cube m)) (unif (M '' cube m)) ≤ 1 / 24 :=
    he.trans (by norm_num [e0])
  let σ : Fin m → Fin m := fun i =>
    (Finite.exists_max fun j : Fin m => (matOf M i j) ^ 2).choose
  have hσ_max : ∀ i j : Fin m, (matOf M i j) ^ 2 ≤ (matOf M i (σ i)) ^ 2 := fun i =>
    (Finite.exists_max fun j : Fin m => (matOf M i j) ^ 2).choose_spec
  let η : ℝ := 1 / 100000
  have hrow2 : ∀ i : Fin m, |sqNorm (rowA M i) - 1| ≤ η := by
    intro i
    have h := sqNorm_transpose_mulVec_sub_le M he (u := Pi.single i (1 : ℝ))
      (by rw [sqNorm_single]; norm_num)
      (by rw [transpose_mulVec_single]; exact (row_sqNorm_le M he24 i).trans (by norm_num))
    rw [transpose_mulVec_single, sqNorm_single] at h
    exact h.trans (by norm_num [η])
  have hrow4 : ∀ i : Fin m, |(∑ j : Fin m, (matOf M i j) ^ 4) - 1| ≤ η :=
    fun i => sum_fourth_row_sub_one_le M he i
  have hdom_sq : ∀ i : Fin m,
      1 - 2 * η ≤ (matOf M i (σ i)) ^ 2 ∧ (matOf M i (σ i)) ^ 2 ≤ 1 + η := by
    intro i
    have h2 := abs_le.mp (hrow2 i)
    have h4 := abs_le.mp (hrow4 i)
    have h4_le : ∑ j : Fin m, (matOf M i j) ^ 4 ≤ (matOf M i (σ i)) ^ 2 * sqNorm (rowA M i) := by
      rw [sqNorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hj := hσ_max i j
      have hpow : (matOf M i j) ^ 4 = (matOf M i j) ^ 2 * (matOf M i j) ^ 2 := by ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_right hj (sq_nonneg _)
    have hle_sum : (matOf M i (σ i)) ^ 2 ≤ sqNorm (rowA M i) :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ (σ i))
    have h0_dom : 0 ≤ (matOf M i (σ i)) ^ 2 := sq_nonneg _
    dsimp only [η] at h2 h4 ⊢
    exact ⟨by nlinarith, by linarith⟩
  have hoff_le : ∀ i : Fin m,
      ∑ j ∈ Finset.univ.erase (σ i), (matOf M i j) ^ 2 ≤ (1 / 150 : ℝ) ^ 2 := by
    intro i
    have hsum : (matOf M i (σ i)) ^ 2 + ∑ j ∈ Finset.univ.erase (σ i), (matOf M i j) ^ 2 =
        sqNorm (rowA M i) :=
      Finset.add_sum_erase Finset.univ (fun j => (matOf M i j) ^ 2) (Finset.mem_univ (σ i))
    have h2 := (abs_le.mp (hrow2 i)).2
    have hd := (hdom_sq i).1
    dsimp only [η] at h2 hd
    linarith
  have hdom_abs : ∀ i : Fin m, |(|matOf M i (σ i)| - 1)| ≤ 1 / 300 ∧
      99 / 100 ≤ |matOf M i (σ i)| := by
    intro i
    have hd := hdom_sq i
    have habs_sq : |matOf M i (σ i)| ^ 2 = (matOf M i (σ i)) ^ 2 := sq_abs _
    have h0 : 0 ≤ |matOf M i (σ i)| := abs_nonneg _
    dsimp only [η] at hd
    exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, by nlinarith⟩
  have hσ_inj : Function.Injective σ := by
    intro i₁ i₂ hσ_eq
    by_contra hne
    let u : Space m := Pi.single i₁ (1 : ℝ) + Pi.single i₂ (1 : ℝ)
    have hsum_sq_le : sqNorm (rowA M i₁ + rowA M i₂) ≤ 25 := by
      have hc : ∀ j : Fin m,
          ((rowA M i₁ + rowA M i₂) j) ^ 2 ≤ 2 * (rowA M i₁ j) ^ 2 + 2 * (rowA M i₂ j) ^ 2 := by
        intro j
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (rowA M i₁ j - rowA M i₂ j)]
      calc sqNorm (rowA M i₁ + rowA M i₂)
          ≤ ∑ j : Fin m, (2 * (rowA M i₁ j) ^ 2 + 2 * (rowA M i₂ j) ^ 2) :=
            Finset.sum_le_sum fun j _ => hc j
        _ = 2 * sqNorm (rowA M i₁) + 2 * sqNorm (rowA M i₂) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            rfl
        _ ≤ 25 := by linarith [row_sqNorm_le M he24 i₁, row_sqNorm_le M he24 i₂]
    have hpair := sqNorm_transpose_mulVec_sub_le M he (u := u)
      (by rw [sqNorm_single_add_single hne])
      (by rw [transpose_mulVec_single_add_single]; exact hsum_sq_le)
    rw [transpose_mulVec_single_add_single, sqNorm_single_add_single hne] at hpair
    have hexp_pair : sqNorm (rowA M i₁ + rowA M i₂) =
        sqNorm (rowA M i₁) + sqNorm (rowA M i₂) +
          2 * ∑ j : Fin m, matOf M i₁ j * matOf M i₂ j := by
      unfold sqNorm
      simp only [Pi.add_apply, rowA]
      have h1 : ∀ j : Fin m, (matOf M i₁ j + matOf M i₂ j) ^ 2 =
          ((matOf M i₁ j) ^ 2 + (matOf M i₂ j) ^ 2) + 2 * (matOf M i₁ j * matOf M i₂ j) :=
        fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdot_up : |∑ j : Fin m, matOf M i₁ j * matOf M i₂ j| ≤ 1 / 8 := by
      have hp := abs_le.mp hpair
      have hr1 := abs_le.mp (hrow2 i₁)
      have hr2 := abs_le.mp (hrow2 i₂)
      dsimp only [η] at hr1 hr2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    let j₀ : Fin m := σ i₁
    have hsplit : ∑ j : Fin m, matOf M i₁ j * matOf M i₂ j =
        matOf M i₁ j₀ * matOf M i₂ j₀ +
          ∑ j ∈ Finset.univ.erase j₀, matOf M i₁ j * matOf M i₂ j :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)).symm
    have hrest_le : |∑ j ∈ Finset.univ.erase j₀, matOf M i₁ j * matOf M i₂ j| ≤
        (1 / 150 : ℝ) * (1 / 150) := by
      calc |∑ j ∈ Finset.univ.erase j₀, matOf M i₁ j * matOf M i₂ j|
          ≤ ∑ j ∈ Finset.univ.erase j₀, |matOf M i₁ j| * |matOf M i₂ j| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ Real.sqrt (∑ j ∈ Finset.univ.erase j₀, |matOf M i₁ j| ^ 2) *
              Real.sqrt (∑ j ∈ Finset.univ.erase j₀, |matOf M i₂ j| ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ ≤ (1 / 150 : ℝ) * (1 / 150) := by
            simp_rw [sq_abs]
            have hb1 : Real.sqrt (∑ j ∈ Finset.univ.erase j₀, (matOf M i₁ j) ^ 2) ≤ 1 / 150 := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 150)]
              exact Real.sqrt_le_sqrt (hoff_le i₁)
            have hb2 : Real.sqrt (∑ j ∈ Finset.univ.erase j₀, (matOf M i₂ j) ^ 2) ≤ 1 / 150 := by
              have hj2 : j₀ = σ i₂ := hσ_eq
              rw [hj2, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 150)]
              exact Real.sqrt_le_sqrt (hoff_le i₂)
            exact mul_le_mul hb1 hb2 (Real.sqrt_nonneg _) (by norm_num)
    have hmain_ge : (99 / 100 : ℝ) * (99 / 100) ≤ |matOf M i₁ j₀ * matOf M i₂ j₀| := by
      rw [abs_mul]
      have ha1 : (99 / 100 : ℝ) ≤ |matOf M i₁ j₀| := (hdom_abs i₁).2
      have ha2 : (99 / 100 : ℝ) ≤ |matOf M i₂ j₀| := by
        have hj2 : j₀ = σ i₂ := hσ_eq
        rw [hj2]
        exact (hdom_abs i₂).2
      exact mul_le_mul ha1 ha2 (by norm_num) (abs_nonneg _)
    have htri := abs_add_le
      (∑ j : Fin m, matOf M i₁ j * matOf M i₂ j)
      (-(∑ j ∈ Finset.univ.erase j₀, matOf M i₁ j * matOf M i₂ j))
    have hsub_eq : (∑ j : Fin m, matOf M i₁ j * matOf M i₂ j) +
        (-(∑ j ∈ Finset.univ.erase j₀, matOf M i₁ j * matOf M i₂ j)) =
        matOf M i₁ j₀ * matOf M i₂ j₀ := by linarith [hsplit]
    rw [hsub_eq, abs_neg] at htri
    linarith
  let σp : Equiv.Perm (Fin m) := Equiv.ofBijective σ hσ_inj.bijective_of_finite
  have hσp_apply : ∀ i : Fin m, σp i = σ i := fun _ => rfl
  let ε : Space m := fun i => if 0 ≤ matOf M i (σp i) then 1 else -1
  have hε : ∀ i : Fin m, |ε i| = 1 := by
    intro i; dsimp [ε]; split_ifs <;> norm_num
  have hε_mul : ∀ i : Fin m, ε i * matOf M i (σp i) = |matOf M i (σp i)| := by
    intro i
    dsimp [ε]
    split_ifs with h0
    · rw [one_mul, abs_of_nonneg h0]
    · rw [abs_of_neg (lt_of_not_ge h0)]; ring
  let S : Frame m := mkSignedPerm σp ε hε
  refine ⟨⟨S, signedPermutation_mkSignedPerm σp ε hε⟩, fun i => ?_⟩
  let M₁ : Frame m := S.symm.trans M
  have hentry := toMatrix'_comp_signedPerm_symm_entry M S σp ε hε (fun _ _ => rfl) i
  have hdiag_eq : diagErr M₁ i = |matOf M i (σ i)| - 1 := by
    have h1 : diagErr M₁ i = errMat M₁ i i := by
      simp [errMat_eq_sub_one, diagErr, Matrix.one_apply]
    rw [h1]
    have he := hentry i
    change errMat M₁ i i = _ at he
    rw [he]
    simp only [LinearMap.toMatrix'_apply, LinearMap.sub_apply, Pi.sub_apply,
      LinearEquiv.coe_toLinearMap]
    change ε i * (matOf M i (σp i) - S (Pi.single (σp i) (1 : ℝ)) i) = _
    have hS_ii : S (Pi.single (σp i) (1 : ℝ)) i = ε i := by
      change ε i * (Pi.single (σp i) (1 : ℝ) : Space m) (σp i) = ε i
      rw [Pi.single_eq_same, mul_one]
    rw [hS_ii]
    calc ε i * (matOf M i (σp i) - ε i)
        = ε i * matOf M i (σp i) - ε i * ε i := by ring
      _ = |matOf M i (σ i)| - 1 := by
          rw [hε_mul i, abs_eq_one_mul_self (hε i), hσp_apply]
  have hoff_eq : offDiagSq M₁ i = ∑ j ∈ Finset.univ.erase (σ i), (matOf M i j) ^ 2 := by
    have hl_eq : ∀ l ∈ Finset.univ.erase i, (matOf M₁ i l) ^ 2 = (matOf M i (σp l)) ^ 2 := by
      intro l hl
      have hli : l ≠ i := Finset.ne_of_mem_erase hl
      have hm_err : matOf M₁ i l = errMat M₁ i l := by
        simp [errMat_eq_sub_one, Matrix.one_apply, hli.symm]
      rw [hm_err]
      have he := hentry l
      change errMat M₁ i l = _ at he
      rw [he]
      simp only [LinearMap.toMatrix'_apply, LinearMap.sub_apply, Pi.sub_apply,
        LinearEquiv.coe_toLinearMap]
      change (ε l * (matOf M i (σp l) - S (Pi.single (σp l) (1 : ℝ)) i)) ^ 2 = _
      have hS_il : S (Pi.single (σp l) (1 : ℝ)) i = 0 := by
        change ε i * (Pi.single (σp l) (1 : ℝ) : Space m) (σp i) = 0
        rw [Pi.single_eq_of_ne (σp.injective.ne hli.symm), mul_zero]
      rw [hS_il, sub_zero, mul_pow, abs_eq_one_sq (hε l), one_mul]
    have hsum1 : offDiagSq M₁ i = ∑ l ∈ Finset.univ.erase i, (matOf M i (σp l)) ^ 2 :=
      Finset.sum_congr rfl hl_eq
    have hfull1 : (matOf M i (σp i)) ^ 2 + ∑ l ∈ Finset.univ.erase i, (matOf M i (σp l)) ^ 2 =
        ∑ j : Fin m, (matOf M i j) ^ 2 := by
      rw [Finset.add_sum_erase Finset.univ (fun l => (matOf M i (σp l)) ^ 2) (Finset.mem_univ i)]
      exact Equiv.sum_comp σp fun j => (matOf M i j) ^ 2
    have hfull2 : (matOf M i (σ i)) ^ 2 + ∑ j ∈ Finset.univ.erase (σ i), (matOf M i j) ^ 2 =
        ∑ j : Fin m, (matOf M i j) ^ 2 :=
      Finset.add_sum_erase Finset.univ (fun j => (matOf M i j) ^ 2) (Finset.mem_univ (σ i))
    rw [hσp_apply] at hfull1
    linarith
  have hbn_le : offDiagNorm M₁ i ≤ 1 / 150 := by
    unfold offDiagNorm
    rw [hoff_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 150)]
    exact Real.sqrt_le_sqrt (hoff_le i)
  have had_le : |diagErr M₁ i| ≤ 1 / 300 := by
    rw [hdiag_eq]
    exact (hdom_abs i).1
  unfold rowProxy
  linarith

/-! ## Direction 2, Step 2b: Simultaneous Crossings and Hadamard Determinant Bound -/

private lemma prob_escape_coord_ge {m : ℕ} (hm : 1 ≤ m) (M : Frame m) (i : Fin m)
    (hr : rowProxy M i ≤ 1 / 100) (hJ : -offDiagNorm M i / 8 ≤ diagErr M i) :
    (1 / 480 : ℝ) * rowProxy M i ≤ (cubeProb m).real {x : Space m | 1 < |M x i|} := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let E : Set (Space (n + 1)) := {x : Space (n + 1) | 1 < |M x i|}
  have hEm : MeasurableSet E := measurableSet_coord_escape M i
  rw [← integral_indicator_one hEm, integral_split i]
  let F : ℝ × Space n → ℝ := fun p => E.indicator (1 : Space (n + 1) → ℝ) (i.insertNth p.1 p.2)
  have hFi : Integrable F (mu1.prod (cubeProb n)) :=
    integrable_comp_indicator_one hEm (measurable_insertNth i)
  rw [show (∫ p : ℝ × Space n, E.indicator (1 : Space (n + 1) → ℝ) (i.insertNth p.1 p.2)
      ∂(mu1.prod (cubeProb n))) = ∫ p, F p ∂(mu1.prod (cubeProb n)) from rfl,
    integral_prod_symm F hFi]
  have hF_nonneg : ∀ t y, 0 ≤ F (t, y) := by
    intro t y
    by_cases hp : i.insertNth t y ∈ E <;> simp [F, hp]
  have hFt_int : ∀ y : Space n, Integrable (fun t : ℝ => F (t, y)) mu1 := fun y =>
    integrable_comp_indicator_one hEm
      ((measurable_insertNth i).comp (measurable_id.prodMk measurable_const))
  let a : ℝ := diagErr M i
  let b : ℝ := offDiagNorm M i
  let w : Space n := sliceVec M i
  have hb0 : 0 ≤ b := offDiagNorm_nonneg M i
  have ha_abs : |a| ≤ 1 / 100 := by
    have h1 : |a| + b ≤ 1 / 100 := hr
    linarith
  have ha_b := abs_le.mp ha_abs
  have h1a_pos : 0 < 1 + a := by linarith
  have h1a_le2 : 1 + a ≤ 2 := by linarith
  rcases eq_or_lt_of_le (offDiagSq_nonneg M i) with hb_eq | hb_pos
  · have hb_zero : b = 0 := by simp [b, offDiagNorm, ← hb_eq]
    have ha0 : 0 ≤ a := by linarith
    have hr_eq : rowProxy M i = a := by
      unfold rowProxy
      change |a| + b = a
      rw [hb_zero, add_zero, abs_of_nonneg ha0]
    have hw_zero : ∀ y : Space n, linForm w y = 0 := by
      have hsq0 : ∑ j : Fin n, (w j) ^ 2 = 0 := by
        have hs := sqNorm_sliceVec M i
        unfold sqNorm at hs
        change ∑ j : Fin n, (w j) ^ 2 = offDiagSq M i at hs
        linarith
      have hj0 : ∀ j : Fin n, w j = 0 := by
        intro j
        have h1 : (w j) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsq0 j (Finset.mem_univ j)
        nlinarith
      intro y
      exact Finset.sum_eq_zero fun j _ => by rw [hj0 j, zero_mul]
    let t₀ : ℝ := 1 / (1 + a)
    have ht1 : -1 ≤ t₀ := by
      have ht0 : 0 ≤ t₀ := by positivity
      linarith
    have ht2 : t₀ ≤ 1 := (div_le_one h1a_pos).mpr (by linarith)
    have hy_ge : ∀ y : Space n, (1 / 480 : ℝ) * rowProxy M i ≤ ∫ t : ℝ, F (t, y) ∂mu1 := by
      intro y
      have hind_int : Integrable ((Ioc t₀ 1).indicator (1 : ℝ → ℝ)) mu1 :=
        (integrable_indicator_iff measurableSet_Ioc).mpr (integrable_const (1 : ℝ)).integrableOn
      have hpt : ∀ t : ℝ, (Ioc t₀ 1).indicator (1 : ℝ → ℝ) t ≤ F (t, y) := by
        intro t
        by_cases ht : t ∈ Ioc t₀ 1
        · have hmem : i.insertNth t y ∈ E := by
            simp only [E, mem_setOf_eq, frame_insertNth_same]
            change 1 < |(1 + a) * t + linForm w y|
            rw [hw_zero y, add_zero]
            have hlt : 1 < t * (1 + a) := (div_lt_iff₀ h1a_pos).mp ht.1
            exact lt_of_lt_of_le (by linarith) (le_abs_self _)
          simp [F, ht, hmem]
        · rw [Set.indicator_of_notMem ht]
          exact hF_nonneg t y
      have hmu_ge : (1 - t₀) / 2 ≤ ∫ t : ℝ, F (t, y) ∂mu1 := by
        rw [← mu1_Ioc_eq ht1 ht2, ← integral_indicator_one measurableSet_Ioc]
        exact integral_mono hind_int (hFt_int y) hpt
      have halg : (1 / 480 : ℝ) * rowProxy M i ≤ (1 - t₀) / 2 := by
        rw [hr_eq]
        dsimp only [t₀]
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have hmul : 1 - 1 / (1 + a) = a / (1 + a) := by
          field_simp [h1a_pos.ne']
          ring
        rw [hmul, le_div_iff₀ h1a_pos]
        nlinarith
      linarith
    calc (1 / 480 : ℝ) * rowProxy M i
        = ∫ _y : Space n, (1 / 480 : ℝ) * rowProxy M i ∂(cubeProb n) := by simp
      _ ≤ ∫ y : Space n, (∫ t : ℝ, F (t, y) ∂mu1) ∂(cubeProb n) :=
          integral_mono (integrable_const _) hFi.integral_prod_right hy_ge
  · let Gy : Set (Space n) := {y : Space n | (2 / 5 : ℝ) * b ≤ linForm w y}
    have hGym : MeasurableSet Gy :=
      (isClosed_le continuous_const (continuous_linForm w)).measurableSet
    have hw_pos : 0 < sqNorm w := by rwa [sqNorm_sliceVec]
    have hpz : (1 / 24 : ℝ) ≤ (cubeProb n).real Gy := by
      have h := paley_zygmund_linForm_pos w hw_pos
      rwa [sqNorm_sliceVec] at h
    have hy_ge : ∀ y : Space n,
        Gy.indicator (fun _ => (1 / 20 : ℝ) * rowProxy M i) y ≤ ∫ t : ℝ, F (t, y) ∂mu1 := by
      intro y
      by_cases hy : y ∈ Gy
      · rw [Set.indicator_of_mem hy]
        have hwy : (2 / 5 : ℝ) * b ≤ linForm w y := hy
        let t₀ : ℝ := max (-1 : ℝ) ((1 - linForm w y) / (1 + a))
        have ht1 : -1 ≤ t₀ := le_max_left _ _
        have hlin : (1 / 5 : ℝ) * rowProxy M i ≤ a + (2 / 5 : ℝ) * b := by
          unfold rowProxy
          change (1 / 5 : ℝ) * (|a| + b) ≤ a + (2 / 5 : ℝ) * b
          rcases le_total 0 a with ha0 | ha0
          · rw [abs_of_nonneg ha0]; linarith
          · rw [abs_of_nonpos ha0]; linarith
        have hgap : (1 / 10 : ℝ) * rowProxy M i ≤ 1 - t₀ := by
          rcases max_choice (-1 : ℝ) ((1 - linForm w y) / (1 + a)) with hmax | hmax
          · rw [show t₀ = -1 from hmax]
            linarith [hr]
          · rw [show t₀ = (1 - linForm w y) / (1 + a) from hmax]
            have hnum : (1 - (1 - linForm w y) / (1 + a)) * (1 + a) = a + linForm w y := by
              field_simp [h1a_pos.ne']
              ring
            have hr0 : 0 ≤ rowProxy M i := rowProxy_nonneg M i
            nlinarith
        have ht2 : t₀ ≤ 1 := by linarith [rowProxy_nonneg M i]
        have hind_int : Integrable ((Ioc t₀ 1).indicator (1 : ℝ → ℝ)) mu1 :=
          (integrable_indicator_iff measurableSet_Ioc).mpr (integrable_const (1 : ℝ)).integrableOn
        have hpt : ∀ t : ℝ, (Ioc t₀ 1).indicator (1 : ℝ → ℝ) t ≤ F (t, y) := by
          intro t
          by_cases ht : t ∈ Ioc t₀ 1
          · have hmem : i.insertNth t y ∈ E := by
              simp only [E, mem_setOf_eq, frame_insertNth_same]
              change 1 < |(1 + a) * t + linForm w y|
              have hlt0 : (1 - linForm w y) / (1 + a) < t :=
                lt_of_le_of_lt (le_max_right _ _) ht.1
              have hlt1 : 1 - linForm w y < t * (1 + a) := (div_lt_iff₀ h1a_pos).mp hlt0
              exact lt_of_lt_of_le (by linarith) (le_abs_self _)
            simp [F, ht, hmem]
          · rw [Set.indicator_of_notMem ht]
            exact hF_nonneg t y
        have hmu_ge : (1 - t₀) / 2 ≤ ∫ t : ℝ, F (t, y) ∂mu1 := by
          rw [← mu1_Ioc_eq ht1 ht2, ← integral_indicator_one measurableSet_Ioc]
          exact integral_mono hind_int (hFt_int y) hpt
        linarith
      · rw [Set.indicator_of_notMem hy]
        exact integral_nonneg fun t => hF_nonneg t y
    have hGy_int : Integrable (Gy.indicator fun _ => (1 / 20 : ℝ) * rowProxy M i) (cubeProb n) :=
      (integrable_indicator_iff hGym).mpr (integrable_const _).integrableOn
    have hint_ge : (cubeProb n).real Gy * ((1 / 20 : ℝ) * rowProxy M i) ≤
        ∫ y : Space n, (∫ t : ℝ, F (t, y) ∂mu1) ∂(cubeProb n) := by
      have h1 := integral_mono hGy_int hFi.integral_prod_right hy_ge
      rwa [integral_indicator_const _ hGym, smul_eq_mul] at h1
    have hr0 : 0 ≤ rowProxy M i := rowProxy_nonneg M i
    nlinarith

private lemma prob_escape_pair_le {m : ℕ} (hm : 1 ≤ m) (M : Frame m) {i j : Fin m}
    (hij : i ≠ j) :
    (cubeProb m).real ({x : Space m | 1 < |M x i|} ∩ {x : Space m | 1 < |M x j|}) ≤
      4 * rowProxy M i * rowProxy M j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (show n ≠ 0 from fun hn => by subst hn; exact Fin.elim0 j')
  let S : Set (Space (k + 2)) :=
    ({x : Space (k + 2) | 1 < |M x i|} ∩ {x : Space (k + 2) | 1 < |M x j|}) ∩ cube (k + 2)
  have hSm : MeasurableSet S :=
    ((measurableSet_coord_escape M i).inter (measurableSet_coord_escape M j)).inter
      (measurableSet_cube _)
  rw [← cubeProb_real_inter_cube ({x : Space (k + 2) | 1 < |M x i|} ∩ {x | 1 < |M x j|}),
    ← integral_indicator_one hSm, integral_split i]
  have hF1_int : Integrable
      (fun p : ℝ × Space (k + 1) => S.indicator (1 : Space (k + 2) → ℝ) (i.insertNth p.1 p.2))
      (mu1.prod (cubeProb (k + 1))) :=
    integrable_comp_indicator_one hSm (measurable_insertNth i)
  rw [integral_prod_symm _ hF1_int, integral_split j']
  let ψ : ℝ × (ℝ × Space k) → Space (k + 2) :=
    fun r => i.insertNth r.1 (j'.insertNth r.2.1 r.2.2)
  have hψm : Measurable ψ :=
    (measurable_insertNth i).comp
      (measurable_fst.prodMk ((measurable_insertNth j').comp measurable_snd))
  let F : ℝ × (ℝ × Space k) → ℝ := fun r => S.indicator (1 : Space (k + 2) → ℝ) (ψ r)
  have hFi : Integrable F (mu1.prod (mu1.prod (cubeProb k))) :=
    integrable_comp_indicator_one hSm hψm
  rw [show (∫ q : ℝ × Space k,
      (∫ t : ℝ, S.indicator (1 : Space (k + 2) → ℝ) (i.insertNth t (j'.insertNth q.1 q.2)) ∂mu1)
      ∂(mu1.prod (cubeProb k))) =
      ∫ q : ℝ × Space k, (∫ t : ℝ, F (t, q) ∂mu1) ∂(mu1.prod (cubeProb k)) from rfl,
    integral_prod_symm _ hFi.integral_prod_right]
  let ui : Space k := sliceVec2 M i i j'
  let uj : Space k := sliceVec2 M j i j'
  let Φi : Space k → ℝ := fun z => rowProxy M i + |linForm ui z|
  let Φj : Space k → ℝ := fun z => rowProxy M j + |linForm uj z|
  have hui_sq : (matOf M i j) ^ 2 + sqNorm ui = offDiagSq M i := by
    have h1 := sqNorm_sliceVec2_eq M i i j'
    rw [hj'] at h1
    have h2 := Finset.add_sum_erase Finset.univ (fun p => (matOf M i p) ^ 2) (Finset.mem_univ i)
    dsimp only [ui]
    unfold offDiagSq
    linarith
  have huj_sq : (matOf M j i) ^ 2 + sqNorm uj = offDiagSq M j := by
    have h1 := sqNorm_sliceVec2_eq M j i j'
    rw [hj'] at h1
    have h2 := Finset.add_sum_erase Finset.univ (fun p => (matOf M j p) ^ 2) (Finset.mem_univ j)
    dsimp only [uj]
    unfold offDiagSq
    linarith
  have hAij_le : |matOf M i j| ≤ offDiagNorm M i := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have h0 : 0 ≤ sqNorm ui := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hAji_le : |matOf M j i| ≤ offDiagNorm M j := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have h0 : 0 ≤ sqNorm uj := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hpt : ∀ (z : Space k) (s t : ℝ),
      F (t, (s, z)) ≤
        ({s' : ℝ | 1 - |s'| < Φj z}.indicator (1 : ℝ → ℝ) s) *
          ({t' : ℝ | 1 - |t'| < Φi z}.indicator (1 : ℝ → ℝ) t) := by
    intro z s t
    by_cases hp : ψ (t, (s, z)) ∈ S
    · have hgi := hp.1.1
      have hgj := hp.1.2
      have hcube := hp.2
      have htabs : |t| ≤ 1 := by
        simpa only [ψ, i.insertNth_apply_same] using mem_cube_iff.mp hcube i
      have hsabs : |s| ≤ 1 := by
        have hjc := mem_cube_iff.mp hcube j
        rw [← hj'] at hjc
        simpa only [ψ, i.insertNth_apply_succAbove, j'.insertNth_apply_same] using hjc
      have hmem_t : t ∈ {t' : ℝ | 1 - |t'| < Φi z} := by
        change 1 < |M (i.insertNth t (j'.insertNth s z)) i| at hgi
        rw [frame_insertNth_two M i i j' t s z, hj'] at hgi
        have hd : matOf M i i = 1 + diagErr M i := by unfold diagErr; ring
        have hrew : matOf M i i * t + matOf M i j * s + linForm ui z =
            t + (diagErr M i * t + matOf M i j * s + linForm ui z) := by rw [hd]; ring
        change 1 < |matOf M i i * t + matOf M i j * s + linForm ui z| at hgi
        rw [hrew] at hgi
        have ht1 := abs_add_le t (diagErr M i * t + matOf M i j * s + linForm ui z)
        have ht2 := abs_add_le (diagErr M i * t + matOf M i j * s) (linForm ui z)
        have ht3 := abs_add_le (diagErr M i * t) (matOf M i j * s)
        rw [abs_mul, abs_mul] at ht3
        have hm1 : |diagErr M i| * |t| ≤ |diagErr M i| :=
          mul_le_of_le_one_right (abs_nonneg _) htabs
        have hm2 : |matOf M i j| * |s| ≤ |matOf M i j| :=
          mul_le_of_le_one_right (abs_nonneg _) hsabs
        simp only [Φi, rowProxy, mem_setOf_eq]
        linarith
      have hmem_s : s ∈ {s' : ℝ | 1 - |s'| < Φj z} := by
        change 1 < |M (i.insertNth t (j'.insertNth s z)) j| at hgj
        rw [frame_insertNth_two M j i j' t s z, hj'] at hgj
        have hd : matOf M j j = 1 + diagErr M j := by unfold diagErr; ring
        have hrew : matOf M j i * t + matOf M j j * s + linForm uj z =
            s + (matOf M j i * t + diagErr M j * s + linForm uj z) := by rw [hd]; ring
        change 1 < |matOf M j i * t + matOf M j j * s + linForm uj z| at hgj
        rw [hrew] at hgj
        have hs1 := abs_add_le s (matOf M j i * t + diagErr M j * s + linForm uj z)
        have hs2 := abs_add_le (matOf M j i * t + diagErr M j * s) (linForm uj z)
        have hs3 := abs_add_le (matOf M j i * t) (diagErr M j * s)
        rw [abs_mul, abs_mul] at hs3
        have hm1 : |matOf M j i| * |t| ≤ |matOf M j i| :=
          mul_le_of_le_one_right (abs_nonneg _) htabs
        have hm2 : |diagErr M j| * |s| ≤ |diagErr M j| :=
          mul_le_of_le_one_right (abs_nonneg _) hsabs
        simp only [Φj, rowProxy, mem_setOf_eq]
        linarith
      simp [F, hp, hmem_s, hmem_t]
    · have h0 : 0 ≤ ({s' : ℝ | 1 - |s'| < Φj z}.indicator (1 : ℝ → ℝ) s) *
          ({t' : ℝ | 1 - |t'| < Φi z}.indicator (1 : ℝ → ℝ) t) := by
        refine mul_nonneg ?_ ?_
        · by_cases hs : s ∈ {s' : ℝ | 1 - |s'| < Φj z} <;> simp [hs]
        · by_cases ht : t ∈ {t' : ℝ | 1 - |t'| < Φi z} <;> simp [ht]
      simpa only [F, Set.indicator_of_notMem hp] using h0
  have hz_le : ∀ z : Space k,
      (∫ s : ℝ, (∫ t : ℝ, F (t, (s, z)) ∂mu1) ∂mu1) ≤ Φj z * Φi z := by
    intro z
    have hUt_m : MeasurableSet {t' : ℝ | 1 - |t'| < Φi z} :=
      (isOpen_lt (continuous_const.sub continuous_abs) continuous_const).measurableSet
    have hUs_m : MeasurableSet {s' : ℝ | 1 - |s'| < Φj z} :=
      (isOpen_lt (continuous_const.sub continuous_abs) continuous_const).measurableSet
    have hΦi0 : 0 ≤ Φi z := add_nonneg (rowProxy_nonneg M i) (abs_nonneg _)
    have hΦj0 : 0 ≤ Φj z := add_nonneg (rowProxy_nonneg M j) (abs_nonneg _)
    have hs_le : ∀ s : ℝ,
        (∫ t : ℝ, F (t, (s, z)) ∂mu1) ≤
          ({s' : ℝ | 1 - |s'| < Φj z}.indicator (1 : ℝ → ℝ) s) * Φi z := by
      intro s
      have hFt_int : Integrable (fun t : ℝ => F (t, (s, z))) mu1 :=
        integrable_comp_indicator_one hSm (hψm.comp (measurable_id.prodMk measurable_const))
      have hUt_int : Integrable ({t' : ℝ | 1 - |t'| < Φi z}.indicator (1 : ℝ → ℝ)) mu1 :=
        (integrable_indicator_iff hUt_m).mpr (integrable_const (1 : ℝ)).integrableOn
      calc (∫ t : ℝ, F (t, (s, z)) ∂mu1)
          ≤ ∫ t : ℝ, ({s' : ℝ | 1 - |s'| < Φj z}.indicator (1 : ℝ → ℝ) s) *
              ({t' : ℝ | 1 - |t'| < Φi z}.indicator (1 : ℝ → ℝ) t) ∂mu1 :=
            integral_mono hFt_int (hUt_int.const_mul _) (hpt z s)
        _ = ({s' : ℝ | 1 - |s'| < Φj z}.indicator (1 : ℝ → ℝ) s) *
              mu1.real {t' : ℝ | 1 - |t'| < Φi z} := by
            rw [integral_const_mul, integral_indicator_one hUt_m]
        _ ≤ ({s' : ℝ | 1 - |s'| < Φj z}.indicator (1 : ℝ → ℝ) s) * Φi z := by
            refine mul_le_mul_of_nonneg_left (mu1_one_sub_abs_lt hΦi0) ?_
            by_cases hs : s ∈ {s' : ℝ | 1 - |s'| < Φj z} <;> simp [hs]
    have hFz_int : Integrable (fun p : ℝ × ℝ => F (p.1, (p.2, z))) (mu1.prod mu1) :=
      integrable_comp_indicator_one hSm
        (hψm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
    have hUs_int : Integrable ({s' : ℝ | 1 - |s'| < Φj z}.indicator (1 : ℝ → ℝ)) mu1 :=
      (integrable_indicator_iff hUs_m).mpr (integrable_const (1 : ℝ)).integrableOn
    calc (∫ s : ℝ, (∫ t : ℝ, F (t, (s, z)) ∂mu1) ∂mu1)
        ≤ ∫ s : ℝ, ({s' : ℝ | 1 - |s'| < Φj z}.indicator (1 : ℝ → ℝ) s) * Φi z ∂mu1 :=
          integral_mono hFz_int.integral_prod_right (hUs_int.mul_const _) hs_le
      _ = mu1.real {s' : ℝ | 1 - |s'| < Φj z} * Φi z := by
          rw [integral_mul_const, integral_indicator_one hUs_m]
      _ ≤ Φj z * Φi z := mul_le_mul_of_nonneg_right (mu1_one_sub_abs_lt hΦj0) hΦi0
  have hΦi_cont : Continuous Φi :=
    continuous_const.add (continuous_abs.comp (continuous_linForm ui))
  have hΦj_cont : Continuous Φj :=
    continuous_const.add (continuous_abs.comp (continuous_linForm uj))
  have h1 : (∫ z : Space k, (∫ s : ℝ, (∫ t : ℝ, F (t, (s, z)) ∂mu1) ∂mu1) ∂(cubeProb k)) ≤
      ∫ z : Space k, Φj z * Φi z ∂(cubeProb k) :=
    integral_mono (hFi.integral_prod_right).integral_prod_right
      (integrable_of_continuous_cubeProb (hΦj_cont.mul hΦi_cont)) hz_le
  have hΦi_sq : (∫ z : Space k, (Φi z) ^ 2 ∂(cubeProb k)) ≤ 4 * (rowProxy M i) ^ 2 := by
    have hU2 : Integrable (fun z : Space k => (linForm ui z) ^ 2) (cubeProb k) :=
      integrable_of_continuous_cubeProb ((continuous_linForm ui).pow 2)
    calc (∫ z : Space k, (Φi z) ^ 2 ∂(cubeProb k))
        ≤ ∫ z : Space k, (2 * (rowProxy M i) ^ 2 + 2 * (linForm ui z) ^ 2) ∂(cubeProb k) := by
          refine integral_mono (integrable_of_continuous_cubeProb (hΦi_cont.pow 2))
            ((integrable_const _).add (hU2.const_mul 2)) fun z => ?_
          dsimp only [Φi]
          nlinarith [sq_abs (linForm ui z), sq_nonneg (rowProxy M i - |linForm ui z|)]
      _ = 2 * (rowProxy M i) ^ 2 + 2 * (sqNorm ui / 3) := by
          rw [integral_add (integrable_const _) (hU2.const_mul 2), integral_const,
            probReal_univ, one_smul, integral_const_mul, integral_linForm_sq]
      _ ≤ 4 * (rowProxy M i) ^ 2 := by
          have hui_le : sqNorm ui ≤ (rowProxy M i) ^ 2 := by
            have h0 : 0 ≤ (matOf M i j) ^ 2 := sq_nonneg _
            have hbn : offDiagSq M i ≤ (rowProxy M i) ^ 2 := by
              rw [← offDiagNorm_sq]
              unfold rowProxy
              have hprod : 0 ≤ |diagErr M i| * offDiagNorm M i :=
                mul_nonneg (abs_nonneg _) (offDiagNorm_nonneg M i)
              nlinarith [sq_nonneg |diagErr M i|]
            linarith
          nlinarith [sq_nonneg (rowProxy M i)]
  have hΦj_sq : (∫ z : Space k, (Φj z) ^ 2 ∂(cubeProb k)) ≤ 4 * (rowProxy M j) ^ 2 := by
    have hU2 : Integrable (fun z : Space k => (linForm uj z) ^ 2) (cubeProb k) :=
      integrable_of_continuous_cubeProb ((continuous_linForm uj).pow 2)
    calc (∫ z : Space k, (Φj z) ^ 2 ∂(cubeProb k))
        ≤ ∫ z : Space k, (2 * (rowProxy M j) ^ 2 + 2 * (linForm uj z) ^ 2) ∂(cubeProb k) := by
          refine integral_mono (integrable_of_continuous_cubeProb (hΦj_cont.pow 2))
            ((integrable_const _).add (hU2.const_mul 2)) fun z => ?_
          dsimp only [Φj]
          nlinarith [sq_abs (linForm uj z), sq_nonneg (rowProxy M j - |linForm uj z|)]
      _ = 2 * (rowProxy M j) ^ 2 + 2 * (sqNorm uj / 3) := by
          rw [integral_add (integrable_const _) (hU2.const_mul 2), integral_const,
            probReal_univ, one_smul, integral_const_mul, integral_linForm_sq]
      _ ≤ 4 * (rowProxy M j) ^ 2 := by
          have huj_le : sqNorm uj ≤ (rowProxy M j) ^ 2 := by
            have h0 : 0 ≤ (matOf M j i) ^ 2 := sq_nonneg _
            have hbn : offDiagSq M j ≤ (rowProxy M j) ^ 2 := by
              rw [← offDiagNorm_sq]
              unfold rowProxy
              have hprod : 0 ≤ |diagErr M j| * offDiagNorm M j :=
                mul_nonneg (abs_nonneg _) (offDiagNorm_nonneg M j)
              nlinarith [sq_nonneg |diagErr M j|]
            linarith
          nlinarith [sq_nonneg (rowProxy M j)]
  have hcs := sq_integral_mul_le (μ := cubeProb k)
    (integrable_of_continuous_cubeProb (hΦj_cont.pow 2))
    (integrable_of_continuous_cubeProb (hΦi_cont.pow 2))
    (integrable_of_continuous_cubeProb (hΦj_cont.mul hΦi_cont))
  have hsq_prod : (∫ z : Space k, Φj z * Φi z ∂(cubeProb k)) ^ 2 ≤
      (4 * rowProxy M i * rowProxy M j) ^ 2 := by
    have h0j : 0 ≤ ∫ z : Space k, (Φj z) ^ 2 ∂(cubeProb k) :=
      integral_nonneg fun _ => sq_nonneg _
    have h0i : 0 ≤ ∫ z : Space k, (Φi z) ^ 2 ∂(cubeProb k) :=
      integral_nonneg fun _ => sq_nonneg _
    have hmul : (∫ z : Space k, (Φj z) ^ 2 ∂(cubeProb k)) *
        (∫ z : Space k, (Φi z) ^ 2 ∂(cubeProb k)) ≤
        (4 * (rowProxy M j) ^ 2) * (4 * (rowProxy M i) ^ 2) :=
      mul_le_mul hΦj_sq hΦi_sq h0i (by positivity)
    calc (∫ z : Space k, Φj z * Φi z ∂(cubeProb k)) ^ 2
        ≤ (4 * (rowProxy M j) ^ 2) * (4 * (rowProxy M i) ^ 2) := hcs.trans hmul
      _ = (4 * rowProxy M i * rowProxy M j) ^ 2 := by ring
  have hrhs0 : 0 ≤ 4 * rowProxy M i * rowProxy M j :=
    mul_nonneg (mul_nonneg (by norm_num) (rowProxy_nonneg M i)) (rowProxy_nonneg M j)
  have hprod_le : (∫ z : Space k, Φj z * Φi z ∂(cubeProb k)) ≤
      4 * rowProxy M i * rowProxy M j := by nlinarith
  exact h1.trans hprod_le

private lemma sum_J_le {m : ℕ} (hm : 1 ≤ m) (M : Frame m)
    (hr : ∀ i : Fin m, rowProxy M i ≤ 1 / 100)
    (he : tv (unif (cube m)) (unif (M '' cube m)) ≤ e0) :
    (∑ i : Fin m with -offDiagNorm M i / 8 ≤ diagErr M i, rowProxy M i) ≤
      460800 * tv (unif (cube m)) (unif (M '' cube m)) := by
  classical
  let J : Finset (Fin m) := Finset.univ.filter fun i => -offDiagNorm M i / 8 ≤ diagErr M i
  let R : ℝ := ∑ i ∈ J, rowProxy M i
  set e : ℝ := tv (unif (cube m)) (unif (M '' cube m))
  have he0_ge : 0 ≤ e := (tv_cube_bounds M).1
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => rowProxy_nonneg M i
  let Ei : Fin m → Set (Space m) := fun i => {x : Space m | 1 < |M x i|} ∩ cube m
  have hEi_m : ∀ i : Fin m, MeasurableSet (Ei i) := fun i =>
    (measurableSet_coord_escape M i).inter (measurableSet_cube m)
  let N : Space m → ℝ := fun x => ∑ i ∈ J, (Ei i).indicator (1 : Space m → ℝ) x
  have hEi_int : ∀ i : Fin m, Integrable ((Ei i).indicator (1 : Space m → ℝ)) (cubeProb m) :=
    fun i => (integrable_indicator_iff (hEi_m i)).mpr (integrable_const (1 : ℝ)).integrableOn
  have hN_int : Integrable N (cubeProb m) := integrable_finset_sum_local J fun i _ => hEi_int i
  have hEN_eq : (∫ x, N x ∂(cubeProb m)) = ∑ i ∈ J, (cubeProb m).real (Ei i) := by
    rw [integral_finset_sum_local J fun i _ => hEi_int i]
    refine Finset.sum_congr rfl fun i _ => integral_indicator_one (hEi_m i)
  have hEN_ge : (1 / 480 : ℝ) * R ≤ ∫ x, N x ∂(cubeProb m) := by
    rw [hEN_eq]
    dsimp only [R]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [cubeProb_real_inter_cube]
    exact prob_escape_coord_ge hm M i (hr i) (Finset.mem_filter.mp hi).2
  have hEN_le : (∫ x, N x ∂(cubeProb m)) ≤ R := by
    rw [hEN_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [cubeProb_real_inter_cube]
    exact prob_escape_coord_le hm M i
  have hN2_pt : ∀ x : Space m,
      (N x) ^ 2 = ∑ i ∈ J, ∑ j ∈ J, (Ei i ∩ Ei j).indicator (1 : Space m → ℝ) x := by
    intro x
    dsimp only [N]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hxi : x ∈ Ei i <;> by_cases hxj : x ∈ Ei j <;> simp [hxi, hxj]
  have hEij_int : ∀ i j : Fin m,
      Integrable ((Ei i ∩ Ei j).indicator (1 : Space m → ℝ)) (cubeProb m) := fun i j =>
    (integrable_indicator_iff ((hEi_m i).inter (hEi_m j))).mpr
      (integrable_const (1 : ℝ)).integrableOn
  have hN2_int : Integrable (fun x => (N x) ^ 2) (cubeProb m) := by
    simp_rw [hN2_pt]
    exact integrable_finset_sum_local J fun i _ =>
      integrable_finset_sum_local J fun j _ => hEij_int i j
  have hEN2_eq : (∫ x, (N x) ^ 2 ∂(cubeProb m)) =
      ∑ i ∈ J, ∑ j ∈ J, (cubeProb m).real (Ei i ∩ Ei j) := by
    simp_rw [hN2_pt]
    rw [integral_finset_sum_local J fun i _ =>
      integrable_finset_sum_local J fun j _ => hEij_int i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum_local J fun j _ => hEij_int i j]
    refine Finset.sum_congr rfl fun j _ => integral_indicator_one ((hEi_m i).inter (hEi_m j))
  have hEN2_le : (∫ x, (N x) ^ 2 ∂(cubeProb m)) ≤ R + 4 * R ^ 2 := by
    rw [hEN2_eq]
    have hrow : ∀ i ∈ J, (∑ j ∈ J, (cubeProb m).real (Ei i ∩ Ei j)) ≤
        (cubeProb m).real (Ei i) + ∑ j ∈ J, 4 * rowProxy M i * rowProxy M j := by
      intro i hi
      rw [← Finset.add_sum_erase J _ hi, Set.inter_self]
      have herase : (∑ j ∈ J.erase i, (cubeProb m).real (Ei i ∩ Ei j)) ≤
          ∑ j ∈ J.erase i, 4 * rowProxy M i * rowProxy M j := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        have hinter : Ei i ∩ Ei j =
            ({x : Space m | 1 < |M x i|} ∩ {x : Space m | 1 < |M x j|}) ∩ cube m := by
          ext x
          simp only [Ei, mem_inter_iff]
          tauto
        rw [hinter, cubeProb_real_inter_cube]
        exact prob_escape_pair_le hm M hij
      have hsub : (∑ j ∈ J.erase i, 4 * rowProxy M i * rowProxy M j) ≤
          ∑ j ∈ J, 4 * rowProxy M i * rowProxy M j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i J) fun j _ _ =>
          mul_nonneg (mul_nonneg (by norm_num) (rowProxy_nonneg M i)) (rowProxy_nonneg M j)
      linarith
    calc (∑ i ∈ J, ∑ j ∈ J, (cubeProb m).real (Ei i ∩ Ei j))
        ≤ ∑ i ∈ J, ((cubeProb m).real (Ei i) + ∑ j ∈ J, 4 * rowProxy M i * rowProxy M j) :=
          Finset.sum_le_sum hrow
      _ = (∑ i ∈ J, (cubeProb m).real (Ei i)) +
            ∑ i ∈ J, ∑ j ∈ J, (4 * rowProxy M i) * rowProxy M j := by
          rw [Finset.sum_add_distrib]
      _ ≤ R + 4 * R ^ 2 := by
          have h1 : (∑ i ∈ J, (cubeProb m).real (Ei i)) ≤ R := by rwa [← hEN_eq]
          have h2 : (∑ i ∈ J, ∑ j ∈ J, (4 * rowProxy M i) * rowProxy M j) = 4 * R ^ 2 := by
            calc (∑ i ∈ J, ∑ j ∈ J, (4 * rowProxy M i) * rowProxy M j)
                = ∑ i ∈ J, (4 * rowProxy M i) * R := by
                  refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
              _ = (∑ i ∈ J, 4 * rowProxy M i) * R := (Finset.sum_mul _ _ _).symm
              _ = (4 * R) * R := by rw [← Finset.mul_sum]
              _ = 4 * R ^ 2 := by ring
          linarith
  let Eout : Set (Space m) := {x : Space m | M x ∉ cube m}
  have hEout_m : MeasurableSet Eout := measurableSet_escape_cube M
  have hEout_int : Integrable (Eout.indicator (1 : Space m → ℝ)) (cubeProb m) :=
    (integrable_indicator_iff hEout_m).mpr (integrable_const (1 : ℝ)).integrableOn
  have hprod_eq : ∀ x : Space m, Eout.indicator (1 : Space m → ℝ) x * N x = N x := by
    intro x
    by_cases hx : x ∈ Eout
    · simp [hx]
    · have hmc : M x ∈ cube m := by
        simp only [Eout, mem_setOf_eq, not_not] at hx
        exact hx
      have hN0 : N x = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hnot : x ∉ Ei i := by
          rintro ⟨hgt, _⟩
          change 1 < |M x i| at hgt
          have hle1 : |M x i| ≤ 1 := mem_cube_iff.mp hmc i
          linarith
        simp [hnot]
      simp [hx, hN0]
  have hcs := sq_integral_mul_le (μ := cubeProb m)
    (f := Eout.indicator (1 : Space m → ℝ)) (g := N)
    (by
      have h1 : (fun x => (Eout.indicator (1 : Space m → ℝ) x) ^ 2) =
          Eout.indicator (1 : Space m → ℝ) := by
        ext x; by_cases hx : x ∈ Eout <;> simp [hx]
      rw [h1]; exact hEout_int)
    hN2_int
    (by
      have h2 : (fun x => Eout.indicator (1 : Space m → ℝ) x * N x) = N := funext hprod_eq
      rw [h2]; exact hN_int)
  have hrew1 : (∫ x, (Eout.indicator (1 : Space m → ℝ) x) ^ 2 ∂(cubeProb m)) =
      (cubeProb m).real Eout := by
    have h1 : (fun x => (Eout.indicator (1 : Space m → ℝ) x) ^ 2) =
        Eout.indicator (1 : Space m → ℝ) := by
      ext x; by_cases hx : x ∈ Eout <;> simp [hx]
    rw [h1, integral_indicator_one hEout_m]
  have hrew2 : (∫ x, Eout.indicator (1 : Space m → ℝ) x * N x ∂(cubeProb m)) =
      ∫ x, N x ∂(cubeProb m) := by
    simp_rw [hprod_eq]
  rw [hrew1, hrew2] at hcs
  have he_p : (cubeProb m).real Eout ≤ e := prob_escape_le_tv M
  have hR_ineq : ((1 / 480 : ℝ) * R) ^ 2 ≤ e * (R + 4 * R ^ 2) := by
    have h0_N2 : 0 ≤ ∫ x, (N x) ^ 2 ∂(cubeProb m) := integral_nonneg fun _ => sq_nonneg _
    have hm1 : (cubeProb m).real Eout * (∫ x, (N x) ^ 2 ∂(cubeProb m)) ≤ e * (R + 4 * R ^ 2) :=
      mul_le_mul he_p hEN2_le h0_N2 he0_ge
    nlinarith
  rcases eq_or_lt_of_le hR0 with hR_eq | hR_pos
  · change R ≤ 460800 * e
    rw [← hR_eq]
    positivity
  · have hfac : R * ((1 / 230400 : ℝ) * R) ≤ R * (e + 4 * e * R) := by linarith
    have hdiv : (1 / 230400 : ℝ) * R ≤ e + 4 * e * R :=
      le_of_mul_le_mul_left hfac hR_pos
    have he_small : e ≤ 1 / 1843200 := he.trans (by norm_num [e0])
    have h4eR : 4 * e * R ≤ (4 / 1843200 : ℝ) * R := by nlinarith
    change R ≤ 460800 * e
    linarith

private lemma two_mul_log_abs_det_le_sum_log_rowSq {m : ℕ} (M : Frame m) :
    2 * Real.log |M.det.val| ≤
      ∑ i : Fin m, Real.log (∑ j : Fin m, (matOf M i j) ^ 2) := by
  let A : Mat m := matOf M
  have hrow_pos : ∀ i : Fin m, 0 < ∑ j : Fin m, (A i j) ^ 2 := by
    intro i
    by_contra hle
    push_neg at hle
    have hzero : ∑ j : Fin m, (A i j) ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hall : ∀ j : Fin m, A i j = 0 := by
      intro j
      have hj0 : (A i j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hzero j (Finset.mem_univ j)
      nlinarith
    have h1 : M (M.symm (Pi.single i (1 : ℝ))) i = 1 := by
      rw [M.apply_symm_apply, Pi.single_eq_same]
    rw [frame_apply_eq_sum] at h1
    have h0 : ∑ j : Fin m, A i j * (M.symm (Pi.single i (1 : ℝ))) j = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hall j, zero_mul]
    linarith
  let ρ : Fin m → ℝ := fun i => Real.sqrt (∑ j : Fin m, (A i j) ^ 2)
  have hρ_pos : ∀ i : Fin m, 0 < ρ i := fun i => Real.sqrt_pos.mpr (hrow_pos i)
  have hρ_sq : ∀ i : Fin m, (ρ i) ^ 2 = ∑ j : Fin m, (A i j) ^ 2 :=
    fun i => Real.sq_sqrt (hrow_pos i).le
  let D : Mat m := Matrix.diagonal fun i => (ρ i)⁻¹
  let Atil : Mat m := D * A
  let G : Mat m := Atil * Atil.transpose
  have hG_diag : ∀ i : Fin m, G i i = 1 := by
    intro i
    simp only [G, Atil, D, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hrew : (∑ j : Fin m, ((ρ i)⁻¹ * A i j) * ((ρ i)⁻¹ * A i j)) =
        ((ρ i) ^ 2)⁻¹ * ∑ j : Fin m, (A i j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, ← hρ_sq i, inv_mul_cancel₀ (sq_pos_of_pos (hρ_pos i)).ne']
  have hG_trace : G.trace = (m : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply, hG_diag, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hG_det_eq : G.det = ((∏ i : Fin m, (ρ i)⁻¹) * M.det.val) ^ 2 := by
    simp only [G, Atil, D, A, matOf, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      det_toMatrix'_frame M, sq]
  have hprod_inv_pos : 0 < ∏ i : Fin m, (ρ i)⁻¹ :=
    Finset.prod_pos fun i _ => inv_pos.mpr (hρ_pos i)
  have hG_det_pos : 0 < G.det := by
    rw [hG_det_eq]
    exact sq_pos_of_ne_zero (mul_ne_zero hprod_inv_pos.ne' M.det.ne_zero)
  have hG_pd : G.PosDef := by
    have hAtil_det : Atil.det ≠ 0 := by
      simp only [Atil, D, A, matOf, Matrix.det_mul, Matrix.det_diagonal, det_toMatrix'_frame M]
      exact mul_ne_zero hprod_inv_pos.ne' M.det.ne_zero
    have hG_eq : G = Atil.transpose.transpose * Atil.transpose := by
      simp [G]
    rw [hG_eq]
    exact posDef_transpose_mul_of_det_ne_zero Atil.transpose
      (by rwa [Matrix.det_transpose])
  have hlogG : Real.log G.det ≤ 0 := by
    have h := log_det_le_trace_sub_n hG_pd
    linarith [hG_trace]
  have hG_le_one : G.det ≤ 1 := by
    have h := Real.le_exp_of_log_le hlogG
    rwa [Real.exp_zero] at h
  have hdet_sq_le : |M.det.val| ^ 2 ≤ ∏ i : Fin m, ∑ j : Fin m, (A i j) ^ 2 := by
    have hprod_inv : (∏ i : Fin m, (ρ i)⁻¹) * (∏ i : Fin m, ρ i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (hρ_pos i).ne'
    have h1 : G.det * (∏ i : Fin m, ρ i) ^ 2 = |M.det.val| ^ 2 := by
      rw [hG_det_eq, sq_abs]
      calc ((∏ i : Fin m, (ρ i)⁻¹) * M.det.val) ^ 2 * (∏ i : Fin m, ρ i) ^ 2
          = (((∏ i : Fin m, (ρ i)⁻¹) * (∏ i : Fin m, ρ i)) * M.det.val) ^ 2 := by ring
        _ = (M.det.val) ^ 2 := by rw [hprod_inv, one_mul]
    have h2 : |M.det.val| ^ 2 ≤ 1 * (∏ i : Fin m, ρ i) ^ 2 := by
      rw [← h1]
      exact mul_le_mul_of_nonneg_right hG_le_one (sq_nonneg _)
    rw [one_mul, ← Finset.prod_pow] at h2
    simpa only [hρ_sq] using h2
  have hlog_le := Real.log_le_log (sq_pos_of_pos (abs_det_frame_pos M)) hdet_sq_le
  rw [Real.log_pow, Nat.cast_ofNat,
    Real.log_prod fun i _ => (hrow_pos i).ne'] at hlog_le
  exact hlog_le

private lemma rowNormSum_le_of_small_rows {m : ℕ} (hm : 1 ≤ m) (M : Frame m)
    (hr : ∀ i : Fin m, rowProxy M i ≤ 1 / 100)
    (he : tv (unif (cube m)) (unif (M '' cube m)) ≤ e0) :
    rowNormSum (errMat M) ≤ 13000000 * tv (unif (cube m)) (unif (M '' cube m)) := by
  classical
  set e : ℝ := tv (unif (cube m)) (unif (M '' cube m))
  have he0_ge : 0 ≤ e := (tv_cube_bounds M).1
  have he_half : e ≤ 1 / 2 := he.trans (by norm_num [e0])
  have hdet_ge : 1 - e ≤ |M.det.val| := one_sub_tv_le_abs_det M
  have hexp_le : Real.exp (-2 * e) ≤ |M.det.val| := by
    have h1 : 1 + 2 * e ≤ Real.exp (2 * e) := by
      linarith [Real.add_one_le_exp (2 * e)]
    have h2 : 1 ≤ (1 - e) * Real.exp (2 * e) := by
      have h3 : 1 ≤ (1 - e) * (1 + 2 * e) := by nlinarith
      have h4 : (1 - e) * (1 + 2 * e) ≤ (1 - e) * Real.exp (2 * e) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
    have hexp_pos : 0 < Real.exp (-2 * e) := Real.exp_pos _
    have h5 : Real.exp (-2 * e) * 1 ≤ Real.exp (-2 * e) * ((1 - e) * Real.exp (2 * e)) :=
      mul_le_mul_of_nonneg_left h2 hexp_pos.le
    have hcancel : Real.exp (-2 * e) * ((1 - e) * Real.exp (2 * e)) = 1 - e := by
      calc Real.exp (-2 * e) * ((1 - e) * Real.exp (2 * e))
          = (1 - e) * (Real.exp (-2 * e) * Real.exp (2 * e)) := by ring
        _ = (1 - e) * Real.exp (-2 * e + 2 * e) := by rw [← Real.exp_add]
        _ = 1 - e := by simp
    linarith
  have hlog_det_ge : -4 * e ≤ 2 * Real.log |M.det.val| := by
    have h := (Real.le_log_iff_exp_le (abs_det_frame_pos M)).mpr hexp_le
    linarith
  have hhad := two_mul_log_abs_det_le_sum_log_rowSq M
  let p : Fin m → Prop := fun i => -offDiagNorm M i / 8 ≤ diagErr M i
  have hlog_term : ∀ i : Fin m,
      Real.log (∑ j : Fin m, (matOf M i j) ^ 2) ≤
        2 * diagErr M i + (diagErr M i) ^ 2 + (offDiagNorm M i) ^ 2 := by
    intro i
    have hpos : 0 < ∑ j : Fin m, (matOf M i j) ^ 2 := by
      rw [matOf_row_sq]
      have ha_abs : |diagErr M i| ≤ 1 / 100 := by
        have h1 : |diagErr M i| + offDiagNorm M i ≤ 1 / 100 := hr i
        linarith [offDiagNorm_nonneg M i]
      have ha_b := abs_le.mp ha_abs
      have h1a : 0 < 1 + diagErr M i := by linarith
      have hb0 : 0 ≤ offDiagSq M i := offDiagSq_nonneg M i
      nlinarith
    have h1 := Real.log_le_sub_one_of_pos hpos
    rw [matOf_row_sq, ← offDiagNorm_sq] at h1 ⊢
    linarith
  have hJ_term : ∀ i ∈ Finset.univ.filter p,
      2 * diagErr M i + (diagErr M i) ^ 2 + (offDiagNorm M i) ^ 2 ≤ 3 * rowProxy M i := by
    intro i _
    have hri : rowProxy M i ≤ 1 / 100 := hr i
    unfold rowProxy at hri ⊢
    have ha_le : diagErr M i ≤ |diagErr M i| := le_abs_self _
    have hprod : 0 ≤ |diagErr M i| * offDiagNorm M i :=
      mul_nonneg (abs_nonneg _) (offDiagNorm_nonneg M i)
    nlinarith [sq_abs (diagErr M i), abs_nonneg (diagErr M i), offDiagNorm_nonneg M i]
  have hJc_term : ∀ i ∈ Finset.univ.filter (fun i => ¬p i),
      2 * diagErr M i + (diagErr M i) ^ 2 + (offDiagNorm M i) ^ 2 ≤
        -(1 / 9 : ℝ) * rowProxy M i := by
    intro i hi
    have hnot : diagErr M i < -offDiagNorm M i / 8 := lt_of_not_ge (Finset.mem_filter.mp hi).2
    have hb0 : 0 ≤ offDiagNorm M i := offDiagNorm_nonneg M i
    have ha_neg : diagErr M i < 0 := by linarith
    have habs : |diagErr M i| = -diagErr M i := abs_of_neg ha_neg
    have hri : |diagErr M i| + offDiagNorm M i ≤ 1 / 100 := hr i
    have hb_lt : offDiagNorm M i < 8 * |diagErr M i| := by linarith
    have hb_sq : (offDiagNorm M i) ^ 2 ≤ 64 * |diagErr M i| ^ 2 := by nlinarith
    have ha_le : |diagErr M i| ≤ 1 / 100 := by linarith
    unfold rowProxy
    nlinarith [sq_abs (diagErr M i)]
  have hsum_split : (∑ i : Fin m, (2 * diagErr M i + (diagErr M i) ^ 2 + (offDiagNorm M i) ^ 2)) =
      (∑ i ∈ Finset.univ.filter p,
        (2 * diagErr M i + (diagErr M i) ^ 2 + (offDiagNorm M i) ^ 2)) +
      (∑ i ∈ Finset.univ.filter (fun i => ¬p i),
        (2 * diagErr M i + (diagErr M i) ^ 2 + (offDiagNorm M i) ^ 2)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ p _).symm
  have hsum_le : (∑ i : Fin m, Real.log (∑ j : Fin m, (matOf M i j) ^ 2)) ≤
      3 * (∑ i ∈ Finset.univ.filter p, rowProxy M i) -
        (1 / 9 : ℝ) * (∑ i ∈ Finset.univ.filter (fun i => ¬p i), rowProxy M i) := by
    calc (∑ i : Fin m, Real.log (∑ j : Fin m, (matOf M i j) ^ 2))
        ≤ ∑ i : Fin m, (2 * diagErr M i + (diagErr M i) ^ 2 + (offDiagNorm M i) ^ 2) :=
          Finset.sum_le_sum fun i _ => hlog_term i
      _ ≤ (∑ i ∈ Finset.univ.filter p, 3 * rowProxy M i) +
            (∑ i ∈ Finset.univ.filter (fun i => ¬p i), -(1 / 9 : ℝ) * rowProxy M i) := by
          rw [hsum_split]
          exact add_le_add (Finset.sum_le_sum hJ_term) (Finset.sum_le_sum hJc_term)
      _ = 3 * (∑ i ∈ Finset.univ.filter p, rowProxy M i) -
            (1 / 9 : ℝ) * (∑ i ∈ Finset.univ.filter (fun i => ¬p i), rowProxy M i) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring
  have hRJ_le : (∑ i ∈ Finset.univ.filter p, rowProxy M i) ≤ 460800 * e :=
    sum_J_le hm M hr he
  have hRJc_le : (∑ i ∈ Finset.univ.filter (fun i => ¬p i), rowProxy M i) ≤ 12441636 * e := by
    linarith
  calc rowNormSum (errMat M)
      ≤ ∑ i : Fin m, rowProxy M i := rowNormSum_errMat_le_sum_rowProxy M
    _ = (∑ i ∈ Finset.univ.filter p, rowProxy M i) +
          (∑ i ∈ Finset.univ.filter (fun i => ¬p i), rowProxy M i) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ p _).symm
    _ ≤ 460800 * e + 12441636 * e := add_le_add hRJ_le hRJc_le
    _ ≤ 13000000 * e := by linarith

/-- **Lemma 9.2 (§9 `lem:rowfit`).**
For every invertible linear map `M : Frame m` with `m ≥ 1`, letting `Q = cube m` and
writing `s(A) = rowNormSum A`, there exist absolute constants `c, C > 0` such that
`c * min 1 (⨅ S : {S : Frame m // signedPermutation S}, rowNormSum (LinearMap.toMatrix' (M.toLinearMap - S.val.toLinearMap))) ≤ tv (unif (cube m)) (unif (M '' cube m))`
and
`tv (unif (cube m)) (unif (M '' cube m)) ≤ C * min 1 (⨅ S : {S : Frame m // signedPermutation S}, rowNormSum (LinearMap.toMatrix' (M.toLinearMap - S.val.toLinearMap)))`. -/
theorem lem_rowfit :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (M : Frame m),
        let dRow : ℝ := ⨅ S : {S : Frame m // signedPermutation S},
          rowNormSum (LinearMap.toMatrix' (M.toLinearMap - S.val.toLinearMap))
        c * min 1 dRow ≤ tv (unif (cube m)) (unif (M '' cube m)) ∧
        tv (unif (cube m)) (unif (M '' cube m)) ≤ C * min 1 dRow := by
  refine ⟨e0, 5, by norm_num [e0], by norm_num, fun m hm M => ?_⟩
  intro dRow
  refine ⟨?_, tv_le_five_mul_min_dRow hm M⟩
  set e : ℝ := tv (unif (cube m)) (unif (M '' cube m))
  have he0_pos : 0 < e0 := by norm_num [e0]
  rcases le_or_gt e e0 with he_le | he_gt
  · obtain ⟨S, hS_rows⟩ := exists_signedPerm_small_rows hm M he_le
    let M₁ : Frame m := S.val.symm.trans M
    have he_eq : tv (unif (cube m)) (unif (M₁ '' cube m)) = e :=
      tv_comp_signedPerm_symm M S.val S.property
    have he₁_le : tv (unif (cube m)) (unif (M₁ '' cube m)) ≤ e0 := by
      rwa [he_eq]
    have hM₁_bound : rowNormSum (errMat M₁) ≤ 13000000 * e := by
      rw [← he_eq]
      exact rowNormSum_le_of_small_rows hm M₁ hS_rows he₁_le
    have hS_bound :
        rowNormSum (LinearMap.toMatrix' (M.toLinearMap - S.val.toLinearMap)) ≤ 13000000 * e := by
      rwa [← rowNormSum_comp_signedPerm_symm M S.val S.property]
    have hbdd : BddBelow (Set.range fun T : {S : Frame m // signedPermutation S} =>
        rowNormSum (LinearMap.toMatrix' (M.toLinearMap - T.val.toLinearMap))) :=
      ⟨0, by rintro _ ⟨T, rfl⟩; exact rowNormSum_nonneg _⟩
    have hdRow_le : dRow ≤ 13000000 * e :=
      (ciInf_le hbdd S).trans hS_bound
    have hmin_le : min 1 dRow ≤ 13000000 * e :=
      (min_le_right 1 dRow).trans hdRow_le
    have he_nonneg : 0 ≤ e := (tv_cube_bounds M).1
    have h1 : e0 * min 1 dRow ≤ e0 * (13000000 * e) :=
      mul_le_mul_of_nonneg_left hmin_le he0_pos.le
    have h2 : e0 * (13000000 * e) ≤ e := by
      dsimp only [e0]
      linarith
    exact h1.trans h2
  · have hmin1 : min 1 dRow ≤ 1 := min_le_left 1 dRow
    have h1 : e0 * min 1 dRow ≤ e0 * 1 :=
      mul_le_mul_of_nonneg_left hmin1 he0_pos.le
    linarith

end CubeTV.Proofs.RowNormTV
