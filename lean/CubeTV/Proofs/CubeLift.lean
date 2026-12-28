-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.GroupFit
public import CubeTV.Proofs.RowFitBody
import LogConcaveEntropy278.Even

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeTV.Proofs.CubeLift

/-!
# Section 1: Basic Linear & Signed-Permutation Helpers
-/

private def ebasis {m : ℕ} (i : Fin m) : Space m := Pi.single i 1

private lemma ebasis_apply {m : ℕ} (i j : Fin m) :
    ebasis i j = if j = i then (1 : ℝ) else 0 := Pi.single_apply i 1 j

private lemma ebasis_same {m : ℕ} (i : Fin m) : ebasis i i = 1 := by
  rw [ebasis_apply, if_pos rfl]

private lemma ebasis_of_ne {m : ℕ} {i j : Fin m} (h : j ≠ i) : ebasis i j = 0 := by
  rw [ebasis_apply, if_neg h]

private lemma space_eq_sum_ebasis {m : ℕ} (x : Space m) :
    x = ∑ i : Fin m, x i • ebasis i := by
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · rw [Pi.smul_apply, smul_eq_mul, ebasis_same, mul_one]
  · intro i _ hij
    rw [Pi.smul_apply, smul_eq_mul, ebasis_of_ne (Ne.symm hij), mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma frame_apply_eq_sum {m : ℕ} (F : Frame m) (x : Space m) (i : Fin m) :
    F x i = ∑ j : Fin m, F (ebasis j) i * x j := by
  conv_lhs => rw [space_eq_sum_ebasis x]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma mem_cube_iff {m : ℕ} (x : Space m) :
    x ∈ cube m ↔ ∀ i : Fin m, |x i| ≤ 1 := by
  rw [cube, Set.mem_Icc]
  change ((∀ i : Fin m, (-1 : ℝ) ≤ x i) ∧ (∀ i : Fin m, x i ≤ 1)) ↔ ∀ i : Fin m, |x i| ≤ 1
  exact ⟨fun ⟨h1, h2⟩ i => abs_le.mpr ⟨h1 i, h2 i⟩,
    fun h => ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩⟩

private lemma eq_one_or_neg_one_of_abs_eq_one {s : ℝ} (hs : |s| = 1) : s = 1 ∨ s = -1 := by
  by_cases h : 0 ≤ s
  · left; rwa [abs_of_nonneg h] at hs
  · right; rw [abs_of_neg (lt_of_not_ge h)] at hs; linarith

private lemma sq_eq_one_of_abs_eq_one {s : ℝ} (hs : |s| = 1) : s ^ 2 = 1 := by
  rcases eq_one_or_neg_one_of_abs_eq_one hs with rfl | rfl <;> norm_num

private lemma ne_zero_of_abs_eq_one {s : ℝ} (hs : |s| = 1) : s ≠ 0 := by
  intro h; rw [h, abs_zero] at hs; exact zero_ne_one hs

private lemma signedPermutation_inv {m : ℕ} {S : Frame m} (hS : signedPermutation S) :
    signedPermutation S⁻¹ := by
  rcases hS with ⟨σ, ε, hε, hS_eq⟩
  refine ⟨σ.symm, fun j => ε (σ.symm j), fun j => hε _, fun y j => ?_⟩
  have hy : y (σ.symm j) = ε (σ.symm j) * (S⁻¹ y) j := by
    have h1 : S (S⁻¹ y) (σ.symm j) = y (σ.symm j) := by
      change S (S.symm y) (σ.symm j) = y (σ.symm j)
      rw [S.apply_symm_apply]
    rw [← h1, hS_eq, σ.apply_symm_apply]
  calc (S⁻¹ y) j
      = (ε (σ.symm j)) ^ 2 * (S⁻¹ y) j := by rw [sq_eq_one_of_abs_eq_one (hε _), one_mul]
    _ = ε (σ.symm j) * (ε (σ.symm j) * (S⁻¹ y) j) := by ring
    _ = ε (σ.symm j) * y (σ.symm j) := by rw [← hy]

private lemma signedPermutation_image_cube {m : ℕ} {S : Frame m} (hS : signedPermutation S) :
    S '' cube m = cube m := by
  have hmem : ∀ {T : Frame m}, signedPermutation T → ∀ {x : Space m}, x ∈ cube m → T x ∈ cube m := by
    rintro T ⟨σ, ε, hε, hT_eq⟩ x hx
    rw [mem_cube_iff] at hx ⊢
    intro i; rw [hT_eq, abs_mul, hε i, one_mul]; exact hx (σ i)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hmem hS hx
  · intro hy; exact ⟨S⁻¹ y, hmem (signedPermutation_inv hS) hy, S.apply_symm_apply y⟩

private lemma row_l1_le_one_of_maps_cube {m : ℕ} (F : Frame m)
    (hF : ∀ y : Space m, y ∈ cube m → F y ∈ cube m) (i : Fin m) :
    ∑ j : Fin m, |F (ebasis j) i| ≤ 1 := by
  classical
  let y : Space m := fun j => if 0 ≤ F (ebasis j) i then 1 else -1
  have hy : y ∈ cube m := by
    rw [mem_cube_iff]; intro j
    change |if 0 ≤ F (ebasis j) i then (1 : ℝ) else -1| ≤ 1
    split_ifs <;> norm_num
  have hFyi : F y i ≤ 1 := (abs_le.mp ((mem_cube_iff (F y)).mp (hF y hy) i)).2
  have heq : F y i = ∑ j : Fin m, |F (ebasis j) i| := by
    rw [frame_apply_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change F (ebasis j) i * (if 0 ≤ F (ebasis j) i then (1 : ℝ) else -1) = |F (ebasis j) i|
    by_cases h : 0 ≤ F (ebasis j) i
    · rw [if_pos h, mul_one, abs_of_nonneg h]
    · rw [if_neg h, abs_of_neg (lt_of_not_ge h)]; ring
  linarith

private lemma inv_entry_abs_eq_one_of_preserves_cube {m : ℕ} (F : Frame m)
    (hF : ∀ y : Space m, y ∈ cube m → F y ∈ cube m)
    (hFs : ∀ y : Space m, y ∈ cube m → F.symm y ∈ cube m)
    (i j : Fin m) (hij : F (ebasis j) i ≠ 0) :
    |F.symm (ebasis i) j| = 1 := by
  let a : Fin m → ℝ := fun k => F (ebasis k) i
  let b : Fin m → ℝ := fun k => F.symm (ebasis i) k
  have ha_sum : ∑ k : Fin m, |a k| ≤ 1 := row_l1_le_one_of_maps_cube F hF i
  have hb_le : ∀ k : Fin m, |b k| ≤ 1 := fun k =>
    (Finset.single_le_sum (fun l _ => abs_nonneg (F.symm (ebasis l) k)) (Finset.mem_univ i)).trans
      (row_l1_le_one_of_maps_cube F.symm hFs k)
  have hab_one : ∑ k : Fin m, a k * b k = 1 := by
    have h1 : F (F.symm (ebasis i)) i = 1 := by rw [F.apply_symm_apply, ebasis_same]
    rw [← h1, frame_apply_eq_sum]
  have hab_abs : (1 : ℝ) ≤ ∑ k : Fin m, |a k| * |b k| := by
    rw [← hab_one]
    exact Finset.sum_le_sum fun k _ => by rw [← abs_mul]; exact le_abs_self _
  have hdiff_nonneg : ∀ k : Fin m, 0 ≤ |a k| * (1 - |b k|) := fun k =>
    mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hb_le k))
  have hdiff_sum : ∑ k : Fin m, |a k| * (1 - |b k|) ≤ 0 := by
    have hsplit : ∑ k : Fin m, |a k| * (1 - |b k|) =
        (∑ k : Fin m, |a k|) - ∑ k : Fin m, |a k| * |b k| := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hj_eq : |a j| * (1 - |b j|) = 0 :=
    le_antisymm ((Finset.single_le_sum (fun k _ => hdiff_nonneg k) (Finset.mem_univ j)).trans hdiff_sum)
      (hdiff_nonneg j)
  have h1b : 1 - |b j| = 0 := (mul_eq_zero.mp hj_eq).resolve_left (abs_ne_zero.mpr hij)
  linarith

private lemma signedPermutation_of_preserves_cube {m : ℕ} (T : Frame m)
    (hT : T '' cube m = cube m) : signedPermutation T := by
  have hTf : ∀ y : Space m, y ∈ cube m → T y ∈ cube m := fun y hy => by
    rw [← hT]; exact ⟨y, hy, rfl⟩
  have hTs : ∀ y : Space m, y ∈ cube m → T.symm y ∈ cube m := fun y hy => by
    rw [← hT] at hy; rcases hy with ⟨x, hx, hxy⟩; rw [← hxy, T.symm_apply_apply]; exact hx
  have habs_one : ∀ i j : Fin m, T (ebasis j) i ≠ 0 → |T (ebasis j) i| = 1 := fun i j hij => by
    have hinv := inv_entry_abs_eq_one_of_preserves_cube T hTf hTs i j hij
    exact inv_entry_abs_eq_one_of_preserves_cube T.symm hTs hTf j i (ne_zero_of_abs_eq_one hinv)
  have hex : ∀ i : Fin m, ∃ j : Fin m, T (ebasis j) i ≠ 0 := by
    intro i; by_contra hall; push Not at hall
    have h1 : T (T.symm (ebasis i)) i = 1 := by rw [T.apply_symm_apply, ebasis_same]
    rw [frame_apply_eq_sum] at h1
    have h0 : ∑ j : Fin m, T (ebasis j) i * T.symm (ebasis i) j = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hall j, zero_mul]
    linarith
  let f : Fin m → Fin m := fun i => Classical.choose (hex i)
  have hf_ne : ∀ i : Fin m, T (ebasis (f i)) i ≠ 0 := fun i => Classical.choose_spec (hex i)
  let ε : Space m := fun i => T (ebasis (f i)) i
  have hε : ∀ i : Fin m, |ε i| = 1 := fun i => habs_one i (f i) (hf_ne i)
  have hf_uniq : ∀ i j : Fin m, j ≠ f i → T (ebasis j) i = 0 := by
    intro i j hj; by_contra hne
    have h1 : |T (ebasis j) i| = 1 := habs_one i j hne
    have h2 : |T (ebasis (f i)) i| = 1 := hε i
    have hpair : |T (ebasis j) i| + |T (ebasis (f i)) i| ≤ ∑ k : Fin m, |T (ebasis k) i| := by
      calc |T (ebasis j) i| + |T (ebasis (f i)) i|
          = ∑ k ∈ ({j, f i} : Finset (Fin m)), |T (ebasis k) i| := by rw [Finset.sum_pair hj]
        _ ≤ ∑ k ∈ Finset.univ, |T (ebasis k) i| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
    have hrow := row_l1_le_one_of_maps_cube T hTf i
    linarith
  have hT_apply : ∀ (x : Space m) (i : Fin m), T x i = ε i * x (f i) := by
    intro x i
    rw [frame_apply_eq_sum, Finset.sum_eq_single (f i)]
    · intro j _ hj; rw [hf_uniq i j hj, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ (f i)) hm
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hfi; by_contra hne
    let x : Space m := T.symm (ebasis i₁)
    have hx1 : T x i₁ = 1 := by change T (T.symm (ebasis i₁)) i₁ = 1; rw [T.apply_symm_apply, ebasis_same]
    have hx2 : T x i₂ = 0 := by
      change T (T.symm (ebasis i₁)) i₂ = 0; rw [T.apply_symm_apply, ebasis_of_ne (Ne.symm hne)]
    rw [hT_apply x i₁] at hx1; rw [hT_apply x i₂, ← hfi] at hx2
    have hxf : x (f i₁) = 0 := (mul_eq_zero.mp hx2).resolve_left (ne_zero_of_abs_eq_one (hε i₂))
    rw [hxf, mul_zero] at hx1; exact zero_ne_one hx1
  exact ⟨Equiv.ofBijective f hf_inj.bijective_of_finite, ε, hε, hT_apply⟩

private lemma signedPermutation_eq_of_sqNorm_sub_le_one {m : ℕ} {S₁ S₂ : Frame m}
    (h₁ : signedPermutation S₁) (h₂ : signedPermutation S₂)
    (hclose : ∀ j : Fin m, sqNorm (S₁ (ebasis j) - S₂ (ebasis j)) ≤ 1) :
    S₁ = S₂ := by
  rcases h₁ with ⟨σ₁, ε₁, hε₁, hS₁⟩
  rcases h₂ with ⟨σ₂, ε₂, hε₂, hS₂⟩
  have hbasis : ∀ j : Fin m, S₁ (ebasis j) = S₂ (ebasis j) := by
    intro j
    let w : Space m := S₁ (ebasis j) - S₂ (ebasis j)
    have hw_sq : sqNorm w ≤ 1 := hclose j
    let a₁ : Fin m := σ₁.symm j
    let a₂ : Fin m := σ₂.symm j
    have h1_at : ∀ i : Fin m, S₁ (ebasis j) i = if i = a₁ then ε₁ a₁ else 0 := by
      intro i; rw [hS₁, ebasis_apply]
      by_cases hi : i = a₁
      · subst hi; rw [if_pos (σ₁.apply_symm_apply j), if_pos rfl, mul_one]
      · have hne : σ₁ i ≠ j := fun h => hi (by calc i = σ₁.symm (σ₁ i) := (σ₁.symm_apply_apply i).symm
          _ = a₁ := by rw [h])
        rw [if_neg hne, if_neg hi, mul_zero]
    have h2_at : ∀ i : Fin m, S₂ (ebasis j) i = if i = a₂ then ε₂ a₂ else 0 := by
      intro i; rw [hS₂, ebasis_apply]
      by_cases hi : i = a₂
      · subst hi; rw [if_pos (σ₂.apply_symm_apply j), if_pos rfl, mul_one]
      · have hne : σ₂ i ≠ j := fun h => hi (by calc i = σ₂.symm (σ₂ i) := (σ₂.symm_apply_apply i).symm
          _ = a₂ := by rw [h])
        rw [if_neg hne, if_neg hi, mul_zero]
    have ha_eq : a₁ = a₂ := by
      by_contra hne
      have hwa1 : w a₁ = ε₁ a₁ := by
        change S₁ (ebasis j) a₁ - S₂ (ebasis j) a₁ = ε₁ a₁
        rw [h1_at a₁, h2_at a₁, if_pos rfl, if_neg hne, sub_zero]
      have hwa2 : w a₂ = -ε₂ a₂ := by
        change S₁ (ebasis j) a₂ - S₂ (ebasis j) a₂ = -ε₂ a₂
        rw [h1_at a₂, h2_at a₂, if_neg (Ne.symm hne), if_pos rfl, zero_sub]
      have hpair : (w a₁) ^ 2 + (w a₂) ^ 2 ≤ sqNorm w := by
        calc (w a₁) ^ 2 + (w a₂) ^ 2
            = ∑ i ∈ ({a₁, a₂} : Finset (Fin m)), (w i) ^ 2 := by rw [Finset.sum_pair hne]
          _ ≤ sqNorm w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => sq_nonneg _)
      have hsq1 : (w a₁) ^ 2 = 1 := by rw [hwa1, sq_eq_one_of_abs_eq_one (hε₁ a₁)]
      have hsq2 : (w a₂) ^ 2 = 1 := by rw [hwa2, neg_sq, sq_eq_one_of_abs_eq_one (hε₂ a₂)]
      linarith
    have hε_eq : ε₁ a₁ = ε₂ a₂ := by
      have hwa1 : w a₁ = ε₁ a₁ - ε₂ a₂ := by
        change S₁ (ebasis j) a₁ - S₂ (ebasis j) a₁ = ε₁ a₁ - ε₂ a₂
        rw [h1_at a₁, h2_at a₁, if_pos rfl, if_pos ha_eq]
      have hsingle : (w a₁) ^ 2 ≤ sqNorm w :=
        Finset.single_le_sum (fun i _ => sq_nonneg (w i)) (Finset.mem_univ a₁)
      rw [hwa1] at hsingle
      rcases eq_one_or_neg_one_of_abs_eq_one (hε₁ a₁) with h1s | h1s <;>
        rcases eq_one_or_neg_one_of_abs_eq_one (hε₂ a₂) with h2s | h2s <;>
        (rw [h1s, h2s] at hsingle ⊢; try norm_num at hsingle; try linarith)
    ext i; rw [h1_at i, h2_at i, hε_eq, ha_eq]
  ext x i
  have hx : S₁ x = S₂ x := by
    conv_lhs => rw [space_eq_sum_ebasis x]
    conv_rhs => rw [space_eq_sum_ebasis x]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, hbasis j]
  exact congr_fun hx i

/-!
# Section 2: Upper-Semicontinuous Representative for `EvenLogConcave` & A.e. Invariance
-/

private lemma tv_congr_ae {n : ℕ} {f f' g : Density n} (h : f =ᵐ[volume] f') :
    tv f g = tv f' g := by
  unfold tv
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

private lemma distCube_congr_ae {n : ℕ} {f f' : Density n} (h : f =ᵐ[volume] f') :
    distCube f = distCube f' := by
  unfold distCube
  congr 1; funext A
  exact tv_congr_ae h

private lemma entropy_congr_ae {n : ℕ} {f f' : Density n} (h : f =ᵐ[volume] f') :
    entropy f = entropy f' := by
  unfold entropy
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

private lemma meanVec_congr_ae {n : ℕ} {f f' : Density n} (h : f =ᵐ[volume] f') :
    meanVec f = meanVec f' := by
  funext i
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

private lemma generalCov_congr_ae {n : ℕ} {f f' : Density n} (h : f =ᵐ[volume] f') :
    generalCov f = generalCov f' := by
  ext i j
  simp only [generalCov, Matrix.of_apply, meanVec_congr_ae h]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

private lemma gap_congr_ae {n : ℕ} {f f' : Density n} (h : f =ᵐ[volume] f') :
    gap f = gap f' := by
  unfold gap
  rw [entropy_congr_ae h, generalCov_congr_ae h]

private lemma uniformImage_congr_ae {n : ℕ} {f f' : Density n} (h : f =ᵐ[volume] f') :
    uniformImage f ↔ uniformImage f' := by
  constructor <;> rintro ⟨A, hA⟩
  · exact ⟨A, h.symm.trans hA⟩
  · exact ⟨A, h.trans hA⟩

private lemma exists_logLaw_ae_eq {n : ℕ} {f : Density n} (hf : EvenLogConcave f) :
    ∃ f_usc : Density n, f_usc =ᵐ[volume] f ∧ (∀ x, f_usc (-x) = f_usc x) ∧ LogConcaveEntropy278.LogLaw f_usc := by
  let S : Set (Space n) := {x | 0 < f x}
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hy
    rcases eq_or_lt_of_le hb with rfl | hb'
    · rw [add_zero] at hab; subst hab; simpa using hx
    have hlt1 : b < 1 := by linarith
    have h := hf.concave x y b hb' hlt1
    rw [show 1 - b = a by linarith] at h
    exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hx a) (Real.rpow_pos_of_pos hy b)) h
  have hS_symm : ∀ x, x ∈ S ↔ -x ∈ S := fun x => by simp [S, hf.even]
  have hf_int : Integrable f volume :=
    Integrable.of_integral_ne_zero (by rw [hf.mass]; exact one_ne_zero)
  have hS_vol : 0 < volume S := by
    have hsupp : Function.support f = S := by
      ext x; exact (lt_iff_le_and_ne.trans (and_iff_right (hf.nonneg x)) |>.trans ne_comm).symm
    rw [← hsupp, ← integral_pos_iff_support_of_nonneg hf.nonneg hf_int, hf.mass]
    exact zero_lt_one
  have hU_ne : (interior S).Nonempty := (hS_conv.addHaar_pos_iff_interior_nonempty).mp hS_vol
  let U : Set (Space n) := interior S
  have hU_open : IsOpen U := isOpen_interior
  have hU_conv : Convex ℝ U := hS_conv.interior
  have hU_symm : ∀ x, x ∈ U ↔ -x ∈ U := by
    intro x
    have hhomeo : Homeomorph.neg (Space n) '' U = U := by
      change Homeomorph.neg (Space n) '' interior S = interior S
      rw [Homeomorph.image_interior]
      congr 1; ext y; simp [S, hf.even]
    constructor
    · intro hx; rw [← hhomeo]; exact ⟨x, hx, rfl⟩
    · intro hnx; rw [← hhomeo] at hnx; rcases hnx with ⟨y, hy, hyx⟩
      have : y = x := by
        have := congrArg Neg.neg hyx; simpa using this
      rwa [← this]
  have h0_mem : (0 : Space n) ∈ U := by
    rcases hU_ne with ⟨x, hx⟩
    have hnx : -x ∈ U := (hU_symm x).mp hx
    have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by rw [smul_neg, add_neg_cancel]
    rw [← hmid]
    exact hU_conv hx hnx (by norm_num) (by norm_num) (by norm_num)
  have hf_le_zero : ∀ x ∈ S, f x ≤ f 0 := by
    intro x hx
    have h := hf.concave x (-x) (1 / 2) (by norm_num) (by norm_num)
    have hmid : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • (-x) = 0 := by
      rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num, smul_neg, add_neg_cancel]
    rw [hmid, hf.even, show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num,
      ← Real.rpow_add hx] at h
    norm_num at h
    exact h
  have hf0_pos : 0 < f 0 := interior_subset h0_mem
  have hlog_conc : ConcaveOn ℝ S (fun x => Real.log (f x)) := by
    refine ⟨hS_conv, fun x hx y hy a b ha hb hab => ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simp
    rcases eq_or_lt_of_le hb with rfl | hb'
    · rw [add_zero] at hab; subst hab; simp
    have h := hf.concave x y b hb' (by linarith)
    rw [show 1 - b = a by linarith] at h
    have hx' := Real.rpow_pos_of_pos hx a
    have hy' := Real.rpow_pos_of_pos hy b
    have hl := Real.log_le_log (mul_pos hx' hy') h
    rw [Real.log_mul hx'.ne' hy'.ne', Real.log_rpow hx, Real.log_rpow hy] at hl
    simpa only [smul_eq_mul] using hl
  have hf_cont_U : ContinuousOn f U := by
    have hcont_log : ContinuousOn (fun x => Real.log (f x)) U := hlog_conc.continuousOn_interior
    have hcont_exp : ContinuousOn (fun x => Real.exp (Real.log (f x))) U :=
      Real.continuous_exp.comp_continuousOn hcont_log
    exact hcont_exp.congr fun x hx => (Real.exp_log (interior_subset hx)).symm
  let g : Space n → ℝ := U.indicator f
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x => Set.indicator_nonneg (fun y _ => hf.nonneg y) x
  have hg_le : ∀ x, g x ≤ f 0 := by
    intro x
    dsimp only [g]
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]; exact hf_le_zero x (interior_subset hx)
    · rw [Set.indicator_of_notMem hx]; exact hf0_pos.le
  let f_usc : Density n := fun x => Filter.limsup g (𝓝 x)
  have hbdd_above : ∀ x, IsBoundedUnder (· ≤ ·) (𝓝 x) g :=
    fun _ => isBoundedUnder_of ⟨f 0, hg_le⟩
  have hbdd_ge : ∀ x, IsBoundedUnder (· ≥ ·) (𝓝 x) g :=
    fun _ => isBoundedUnder_of ⟨0, hg_nonneg⟩
  have hbdd_below : ∀ x, IsCoboundedUnder (· ≤ ·) (𝓝 x) g :=
    fun x => (hbdd_ge x).isCoboundedUnder_le
  have hf_usc_nonneg : ∀ x, 0 ≤ f_usc x := fun x =>
    le_limsup_of_le (hbdd_above x) (fun _ h => by
      rcases h.exists with ⟨y, hy⟩; exact (hg_nonneg y).trans hy)
  have hf_usc_le : ∀ x, f_usc x ≤ f 0 := fun x =>
    limsup_le_of_le (hbdd_below x) (Eventually.of_forall hg_le)
  have hf_usc_on_U : ∀ x ∈ U, f_usc x = f x := by
    intro x hx
    have hcont : ContinuousAt g x := by
      have hev : g =ᶠ[𝓝 x] f := by
        filter_upwards [hU_open.mem_nhds hx] with y hy
        exact Set.indicator_of_mem hy f
      exact (hf_cont_U.continuousAt (hU_open.mem_nhds hx)).congr hev.symm
    have hlim : Tendsto g (𝓝 x) (𝓝 (f x)) := by
      simpa only [g, Set.indicator_of_mem hx] using hcont.tendsto
    exact hlim.limsup_eq
  have hf_usc_off_cl : ∀ x, x ∉ closure U → f_usc x = 0 := by
    intro x hx
    have hev : g =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      exact Set.indicator_of_notMem (fun hyU => hy (subset_closure hyU)) f
    have hlim : Tendsto g (𝓝 x) (𝓝 (0 : ℝ)) := tendsto_const_nhds.congr' hev.symm
    exact hlim.limsup_eq
  have hcl_eq : closure U = closure S := by
    apply subset_antisymm (closure_mono interior_subset)
    refine closure_minimal ?_ isClosed_closure
    refine fun x hx => mem_closure_iff_seq_limit.mpr ?_
    refine ⟨fun m : ℕ => (1 - 1 / ((m : ℝ) + 2)) • x + (1 / ((m : ℝ) + 2)) • (0 : Space n), ?_, ?_⟩
    · intro m
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      have hlt1 : 1 / ((m : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      -- Since 0 ∈ U (open), for t ∈ (0, 1), (1-t)•x + t•0 ∈ U!
      have hopen_img : IsOpen ((fun y : Space n => (1 - 1 / ((m : ℝ) + 2)) • x + (1 / ((m : ℝ) + 2)) • y) '' U) := by
        let φ : Space n ≃ₜ Space n :=
          (Homeomorph.smulOfNeZero (1 / ((m : ℝ) + 2)) hpos.ne').trans
            (Homeomorph.addLeft ((1 - 1 / ((m : ℝ) + 2)) • x))
        exact φ.isOpenMap U hU_open
      have hsub_S : (fun y : Space n => (1 - 1 / ((m : ℝ) + 2)) • x + (1 / ((m : ℝ) + 2)) • y) '' U ⊆ S := by
        rintro _ ⟨y, hy, rfl⟩
        exact hS_conv hx (interior_subset hy) (by linarith) hpos.le (by ring)
      exact interior_maximal hsub_S hopen_img ⟨0, h0_mem, rfl⟩
    · have h1 : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 1) := by
        have hdiv : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
          have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp (tendsto_add_atTop_nat 1)
          refine this.congr fun m => ?_
          simp only [Function.comp_def]; push_cast; ring_nf
        simpa using tendsto_const_nhds.sub hdiv
      have hsm : Tendsto (fun m : ℕ => (1 - 1 / ((m : ℝ) + 2)) • x) atTop (𝓝 ((1 : ℝ) • x)) :=
        h1.smul tendsto_const_nhds
      simpa using hsm
  have hfront_null : volume (frontier S) = 0 := hS_conv.addHaar_frontier volume
  have hf_usc_ae : f_usc =ᵐ[volume] f := by
    have hsub : {x | f_usc x ≠ f x} ⊆ frontier S := by
      intro x hx
      by_cases hxU : x ∈ U
      · exact absurd (hf_usc_on_U x hxU) hx
      · by_cases hxCl : x ∈ closure S
        · exact ⟨hxCl, hxU⟩
        · exfalso
          have hxClU : x ∉ closure U := by rwa [hcl_eq]
          have hf0x : f x = 0 := by
            have hnotS : x ∉ S := fun h => hxCl (subset_closure h)
            exact le_antisymm (not_lt.mp hnotS) (hf.nonneg x)
          exact hx (by rw [hf_usc_off_cl x hxClU, hf0x])
    exact measure_mono_null hsub hfront_null
  have hf_usc_mass : (∫ x, f_usc x) = 1 := by
    rw [integral_congr_ae hf_usc_ae, hf.mass]
  have hf_usc_even : ∀ x, f_usc (-x) = f_usc x := by
    intro x
    have hg_even : ∀ y, g (-y) = g y := by
      intro y
      dsimp only [g]
      by_cases hy : y ∈ U
      · rw [Set.indicator_of_mem ((hU_symm y).mp hy), Set.indicator_of_mem hy, hf.even]
      · rw [Set.indicator_of_notMem (fun h => hy ((hU_symm y).mpr h)), Set.indicator_of_notMem hy]
    have hmap : Filter.map (Neg.neg : Space n → Space n) (𝓝 x) = 𝓝 (-x) :=
      (Homeomorph.neg (Space n)).map_nhds_eq x
    change Filter.limsup g (𝓝 (-x)) = Filter.limsup g (𝓝 x)
    rw [Filter.limsup_eq, Filter.limsup_eq]
    congr 1; ext a
    simp only [Set.mem_setOf_eq, ← hmap, Filter.eventually_map, hg_even]
  have hf_usc_usc : UpperSemicontinuous f_usc := by
    intro x c hlt
    obtain ⟨c', hc'1, hc'2⟩ := exists_between hlt
    have hev : ∀ᶠ y in 𝓝 x, g y < c' := eventually_lt_of_limsup_lt hc'1 (hbdd_above x)
    rw [eventually_nhds_iff] at hev
    rcases hev with ⟨V, hV_sub, hV_open, hxV⟩
    filter_upwards [hV_open.mem_nhds hxV] with z hz
    have hz_le : f_usc z ≤ c' :=
      limsup_le_of_le (hbdd_below z)
        (Filter.eventually_of_mem (hV_open.mem_nhds hz) fun y hy => (hV_sub y hy).le)
    exact lt_of_le_of_lt hz_le hc'2
  have hf_usc_conc : logConcave f_usc := by
    intro x y t ht0 ht1
    rcases eq_or_lt_of_le (hf_usc_nonneg x) with hx0 | hx_pos
    · rw [← hx0, Real.zero_rpow (by linarith : (1 - t) ≠ 0), zero_mul]; exact hf_usc_nonneg _
    rcases eq_or_lt_of_le (hf_usc_nonneg y) with hy0 | hy_pos
    · rw [← hy0, Real.zero_rpow ht0.ne', mul_zero]; exact hf_usc_nonneg _
    have hbound : ∀ a b : ℝ, 0 < a → a < f_usc x → 0 < b → b < f_usc y →
        a ^ (1 - t) * b ^ t ≤ f_usc ((1 - t) • x + t • y) := by
      intro a b ha0 hax hb0 hby
      refine le_limsup_of_le (hbdd_above _) fun M hM => ?_
      rw [Metric.eventually_nhds_iff] at hM
      rcases hM with ⟨r, hr_pos, hrM⟩
      have hfreq_x : ∃ᶠ u in 𝓝 x, a < g u := frequently_lt_of_lt_limsup (hbdd_below x) hax
      have hfreq_y : ∃ᶠ v in 𝓝 y, b < g v := frequently_lt_of_lt_limsup (hbdd_below y) hby
      obtain ⟨x', hx'_gt, hx'_ball⟩ := (hfreq_x.and_eventually (Metric.ball_mem_nhds x hr_pos)).exists
      obtain ⟨y', hy'_gt, hy'_ball⟩ := (hfreq_y.and_eventually (Metric.ball_mem_nhds y hr_pos)).exists
      have hx'_U : x' ∈ U := by
        by_contra hnot
        dsimp only [g] at hx'_gt
        rw [Set.indicator_of_notMem hnot] at hx'_gt; linarith
      have hy'_U : y' ∈ U := by
        by_contra hnot
        dsimp only [g] at hy'_gt
        rw [Set.indicator_of_notMem hnot] at hy'_gt; linarith
      dsimp only [g] at hx'_gt hy'_gt
      rw [Set.indicator_of_mem hx'_U] at hx'_gt
      rw [Set.indicator_of_mem hy'_U] at hy'_gt
      let z' : Space n := (1 - t) • x' + t • y'
      have hz'_U : z' ∈ U := hU_conv hx'_U hy'_U (by linarith) ht0.le (by ring)
      have hz'_dist : dist z' ((1 - t) • x + t • y) < r := by
        rw [dist_eq_norm]
        have hdiff : z' - ((1 - t) • x + t • y) = (1 - t) • (x' - x) + t • (y' - y) := by
          dsimp only [z']; module
        rw [hdiff]
        calc ‖(1 - t) • (x' - x) + t • (y' - y)‖
            ≤ ‖(1 - t) • (x' - x)‖ + ‖t • (y' - y)‖ := norm_add_le _ _
          _ = (1 - t) * dist x' x + t * dist y' y := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by linarith), abs_of_nonneg ht0.le, dist_eq_norm, dist_eq_norm]
          _ < (1 - t) * r + t * r := by
              have h1 : (1 - t) * dist x' x < (1 - t) * r :=
                mul_lt_mul_of_pos_left (Metric.mem_ball.mp hx'_ball) (by linarith)
              have h2 : t * dist y' y < t * r :=
                mul_lt_mul_of_pos_left (Metric.mem_ball.mp hy'_ball) ht0
              linarith
          _ = r := by ring
      have hz'_le_M : g z' ≤ M := hrM hz'_dist
      dsimp only [g] at hz'_le_M
      rw [Set.indicator_of_mem hz'_U] at hz'_le_M
      have hpow1 : a ^ (1 - t) ≤ f x' ^ (1 - t) := Real.rpow_le_rpow ha0.le hx'_gt.le (by linarith)
      have hpow2 : b ^ t ≤ f y' ^ t := Real.rpow_le_rpow hb0.le hy'_gt.le ht0.le
      calc a ^ (1 - t) * b ^ t
          ≤ f x' ^ (1 - t) * f y' ^ t :=
            mul_le_mul hpow1 hpow2 (Real.rpow_nonneg hb0.le _) (Real.rpow_nonneg (hf.nonneg x') _)
        _ ≤ f z' := hf.concave x' y' t ht0 ht1
        _ ≤ M := hz'_le_M
    have hseq : ∀ m : ℕ,
        (f_usc x * (1 - 1 / ((m : ℝ) + 2))) ^ (1 - t) * (f_usc y * (1 - 1 / ((m : ℝ) + 2))) ^ t ≤
          f_usc ((1 - t) • x + t • y) := by
      intro m
      have h1 : (0 : ℝ) < 1 - 1 / ((m : ℝ) + 2) := by
        have : 1 / ((m : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        linarith
      have h2 : 1 - 1 / ((m : ℝ) + 2) < 1 := by
        have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
        linarith
      exact hbound _ _ (mul_pos hx_pos h1) (by nlinarith) (mul_pos hy_pos h1) (by nlinarith)
    have htend : Tendsto (fun m : ℕ =>
        (f_usc x * (1 - 1 / ((m : ℝ) + 2))) ^ (1 - t) * (f_usc y * (1 - 1 / ((m : ℝ) + 2))) ^ t)
        atTop (𝓝 (f_usc x ^ (1 - t) * f_usc y ^ t)) := by
      have h1 : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 1) := by
        have hdiv : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
          have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp (tendsto_add_atTop_nat 1)
          refine this.congr fun m => ?_
          simp only [Function.comp_def]; push_cast; ring_nf
        simpa using tendsto_const_nhds.sub hdiv
      have hx_t : Tendsto (fun m : ℕ => (f_usc x * (1 - 1 / ((m : ℝ) + 2))) ^ (1 - t))
          atTop (𝓝 (f_usc x ^ (1 - t))) := by
        have := (tendsto_const_nhds.mul h1).rpow_const (p := 1 - t) (Or.inl (by simpa using hx_pos.ne'))
        simpa using this
      have hy_t : Tendsto (fun m : ℕ => (f_usc y * (1 - 1 / ((m : ℝ) + 2))) ^ t)
          atTop (𝓝 (f_usc y ^ t)) := by
        have := (tendsto_const_nhds.mul h1).rpow_const (p := t) (Or.inl (by simpa using hy_pos.ne'))
        simpa using this
      exact hx_t.mul hy_t
    exact le_of_tendsto htend (Eventually.of_forall hseq)
  exact ⟨f_usc, hf_usc_ae, hf_usc_even, LogConcaveEntropy278.LogLaw.of_rpow hf_usc_nonneg hf_usc_mass hf_usc_usc hf_usc_conc⟩

/-!
# Section 3: Coordinate Equivalence `Space n × Space k ≃ Space (n + k)` & Bridge to `LogConcaveEntropy278`
-/

private def finAddEquiv (n k : ℕ) : (Space n × Space k) ≃ₗ[ℝ] Space (n + k) where
  toFun p i := Sum.elim p.1 p.2 (finSumFinEquiv.symm i)
  invFun z := (fun i => z (finSumFinEquiv (Sum.inl i)), fun j => z (finSumFinEquiv (Sum.inr j)))
  map_add' p q := by
    ext i; cases h : finSumFinEquiv.symm i <;> simp [h]
  map_smul' c p := by
    ext i; cases h : finSumFinEquiv.symm i <;> simp [h]
  left_inv p := by
    ext i <;> simp
  right_inv z := by
    ext i
    change Sum.elim (fun a => z (finSumFinEquiv (Sum.inl a)))
      (fun b => z (finSumFinEquiv (Sum.inr b))) (finSumFinEquiv.symm i) = z i
    cases h : finSumFinEquiv.symm i with
    | inl a =>
      have : finSumFinEquiv (Sum.inl a) = i := by rw [← h, Equiv.apply_symm_apply]
      rw [Sum.elim_inl, this]
    | inr b =>
      have : finSumFinEquiv (Sum.inr b) = i := by rw [← h, Equiv.apply_symm_apply]
      rw [Sum.elim_inr, this]

private lemma finAddEquiv_measurePreserving (n k : ℕ) :
    MeasurePreserving (finAddEquiv n k) (volume.prod volume) volume := by
  let e1 : (Space n × Space k) ≃ᵐ (Fin n ⊕ Fin k → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => ℝ)).symm
  let e2 : (Fin n ⊕ Fin k → ℝ) ≃ᵐ Space (n + k) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (n + k) => ℝ) finSumFinEquiv
  have hmp1 : MeasurePreserving e1 (volume.prod volume) volume :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => (volume : Measure ℝ))).symm
  have hmp2 : MeasurePreserving e2 volume volume :=
    measurePreserving_piCongrLeft (fun _ : Fin (n + k) => (volume : Measure ℝ)) finSumFinEquiv
  have hcomp : (e2 ∘ e1 : Space n × Space k → Space (n + k)) = finAddEquiv n k := by
    funext p; ext i
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    change Equiv.piCongrLeft (fun _ : Fin (n + k) => ℝ) finSumFinEquiv
      ((Equiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => ℝ)).symm p) (finSumFinEquiv s) =
      Sum.elim p.1 p.2 (finSumFinEquiv.symm (finSumFinEquiv s))
    rw [Equiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]
    cases s <;> rfl
  rw [← hcomp]
  exact hmp2.comp hmp1

private lemma box_one_eq_cube (m : ℕ) : LogConcaveEntropy278.Cube.box m 1 = cube m := by
  ext x
  simp only [LogConcaveEntropy278.Cube.box, Set.mem_setOf_eq, mem_cube_iff]

private lemma finAddEquiv_image_box_prod (n k : ℕ) :
    finAddEquiv n k '' (LogConcaveEntropy278.Cube.box n 1 ×ˢ LogConcaveEntropy278.Cube.box k 1) =
      cube (n + k) := by
  ext z
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [mem_cube_iff]; intro i
    change |Sum.elim x y (finSumFinEquiv.symm i)| ≤ 1
    cases finSumFinEquiv.symm i with
    | inl a => exact hx a
    | inr b => exact hy b
  · intro hz
    rw [mem_cube_iff] at hz
    refine ⟨(finAddEquiv n k).symm z, ⟨fun a => hz _, fun b => hz _⟩, (finAddEquiv n k).apply_symm_apply z⟩

private lemma distance_parallels_eq_distCube {n : ℕ} (f : Density n) :
    LogConcaveEntropy278.distance volume (LogConcaveEntropy278.Cube.parallels n) f = distCube f := by
  unfold LogConcaveEntropy278.distance distCube
  have hset : ((fun P => LogConcaveEntropy278.tv volume f (LogConcaveEntropy278.uniform volume P)) ''
      LogConcaveEntropy278.Cube.parallels n) =
      Set.range (fun A : Frame n => tv f (unif (A '' cube n))) := by
    ext r
    simp only [Set.mem_image, LogConcaveEntropy278.Cube.parallels, Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨P, ⟨A, rfl⟩, rfl⟩
      refine ⟨A, ?_⟩
      rw [box_one_eq_cube]
      rfl
    · rintro ⟨A, rfl⟩
      refine ⟨A '' cube n, ⟨A, by rw [box_one_eq_cube]⟩, rfl⟩
  rw [hset]
  rfl

private lemma finAddEquiv_vol {n k : ℕ} (K : Set (Space n × Space k)) :
    vol (finAddEquiv n k '' K) = (volume.prod volume).real K := by
  have hmp := finAddEquiv_measurePreserving n k
  have hpre : finAddEquiv n k ⁻¹' (finAddEquiv n k '' K) = K :=
    Set.preimage_image_eq K (finAddEquiv n k).injective
  unfold vol
  rw [Measure.real_def, Measure.real_def, ← hmp.measure_preimage_emb
    (finAddEquiv n k).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding, hpre]

private lemma finAddEquiv_unif {n k : ℕ} (K : Set (Space n × Space k)) (p : Space n × Space k) :
    unif (finAddEquiv n k '' K) (finAddEquiv n k p) =
      LogConcaveEntropy278.uniform (volume.prod volume) K p := by
  unfold unif LogConcaveEntropy278.uniform
  rw [finAddEquiv_vol K]
  by_cases hp : p ∈ K
  · have hmem : finAddEquiv n k p ∈ finAddEquiv n k '' K := ⟨p, hp, rfl⟩
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hp]
  · have hnot : finAddEquiv n k p ∉ finAddEquiv n k '' K := by
      rintro ⟨q, hq, hqp⟩; exact hp ((finAddEquiv n k).injective hqp ▸ hq)
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hp]

private lemma finAddEquiv_tv {n k : ℕ} (K P : Set (Space n × Space k)) :
    tv (unif (finAddEquiv n k '' K)) (unif (finAddEquiv n k '' P)) =
      LogConcaveEntropy278.tv (volume.prod volume)
        (LogConcaveEntropy278.uniform (volume.prod volume) K)
        (LogConcaveEntropy278.uniform (volume.prod volume) P) := by
  have hmp := finAddEquiv_measurePreserving n k
  have hemb := (finAddEquiv n k).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  unfold tv LogConcaveEntropy278.tv
  have hint := hmp.integral_comp hemb
    (fun z => |unif (finAddEquiv n k '' K) z - unif (finAddEquiv n k '' P) z|)
  rw [← hint]
  simp_rw [finAddEquiv_unif]

private lemma distance_jointParallels_eq_distCube {n k : ℕ} (K : Set (Space n × Space k)) :
    LogConcaveEntropy278.distance (volume.prod volume)
      (LogConcaveEntropy278.Cube.jointParallels n k)
      (LogConcaveEntropy278.uniform (volume.prod volume) K) =
      distCube (unif (finAddEquiv n k '' K)) := by
  unfold LogConcaveEntropy278.distance distCube
  let e := finAddEquiv n k
  have hset : ((fun P => LogConcaveEntropy278.tv (volume.prod volume)
        (LogConcaveEntropy278.uniform (volume.prod volume) K)
        (LogConcaveEntropy278.uniform (volume.prod volume) P)) ''
      LogConcaveEntropy278.Cube.jointParallels n k) =
      Set.range (fun A : Frame (n + k) => tv (unif (e '' K)) (unif (A '' cube (n + k)))) := by
    ext r
    simp only [Set.mem_image, LogConcaveEntropy278.Cube.jointParallels, Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨P, ⟨B, rfl⟩, rfl⟩
      let A : Frame (n + k) := e.symm.trans (B.trans e)
      refine ⟨A, ?_⟩
      have himg : A '' cube (n + k) = e '' (B '' (LogConcaveEntropy278.Cube.box n 1 ×ˢ
          LogConcaveEntropy278.Cube.box k 1)) := by
        rw [← finAddEquiv_image_box_prod n k, Set.image_image, Set.image_image]
        congr 1; funext p; simp [A, e]
      rw [himg, finAddEquiv_tv]
    · rintro ⟨A, rfl⟩
      let B : (Space n × Space k) ≃ₗ[ℝ] (Space n × Space k) := e.trans (A.trans e.symm)
      refine ⟨B '' (LogConcaveEntropy278.Cube.box n 1 ×ˢ LogConcaveEntropy278.Cube.box k 1),
        ⟨B, rfl⟩, ?_⟩
      have himg : e '' (B '' (LogConcaveEntropy278.Cube.box n 1 ×ˢ
          LogConcaveEntropy278.Cube.box k 1)) = A '' cube (n + k) := by
        rw [← finAddEquiv_image_box_prod n k, Set.image_image, Set.image_image]
        congr 1; funext p; simp [B, e]
      rw [← finAddEquiv_tv, himg]
  rw [hset]; rfl

private lemma finAddEquiv_symmBody {n k : ℕ} {K : Set (Space n × Space k)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hvol : 0 < (volume.prod volume).real K)
    (hsymm : ∀ z, z ∈ K ↔ -z ∈ K) :
    SymmBody (finAddEquiv n k '' K) := by
  let e := finAddEquiv n k
  have hcomp' : IsCompact (e '' K) := hcomp.image e.toContinuousLinearEquiv.continuous
  have hconv' : Convex ℝ (e '' K) := hconv.linear_image e.toLinearMap
  have hvol' : 0 < volume (e '' K) := by
    have hv : 0 < vol (e '' K) := by rw [finAddEquiv_vol]; exact hvol
    unfold vol at hv
    exact ENNReal.toReal_pos_iff.mp hv |>.1
  have hint' : (interior (e '' K)).Nonempty :=
    (hconv'.addHaar_pos_iff_interior_nonempty).mp hvol'
  refine ⟨⟨hcomp', hconv', hint'⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨-z, (hsymm z).mp hz, map_neg e z⟩

private lemma finAddEquiv_jointGap_eq_gap {n k : ℕ} {K : Set (Space n × Space k)} :
    LogConcaveEntropy278.jointGap (LogConcaveEntropy278.uniform (volume.prod volume) K) =
      gap (unif (finAddEquiv n k '' K)) := by
  let e := finAddEquiv n k
  have hmp := finAddEquiv_measurePreserving n k
  have hemb := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hent : LogConcaveEntropy278.entropy (volume.prod volume)
      (LogConcaveEntropy278.uniform (volume.prod volume) K) =
      entropy (unif (e '' K)) := by
    unfold LogConcaveEntropy278.entropy entropy
    congr 1
    have h := hmp.integral_comp hemb (fun z => unif (e '' K) z * Real.log (unif (e '' K) z))
    dsimp only [e] at h ⊢
    rw [← h]; simp_rw [finAddEquiv_unif]
  have hmean : ∀ i : Fin n ⊕ Fin k,
      LogConcaveEntropy278.jointMean (LogConcaveEntropy278.uniform (volume.prod volume) K) i =
        meanVec (unif (e '' K)) (finSumFinEquiv i) := by
    intro i
    unfold LogConcaveEntropy278.jointMean meanVec
    have h := hmp.integral_comp hemb (fun z => z (finSumFinEquiv i) * unif (e '' K) z)
    dsimp only [e] at h ⊢
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [finAddEquiv_unif]
    change Sum.elim p.1 p.2 i * _ = Sum.elim p.1 p.2 (finSumFinEquiv.symm (finSumFinEquiv i)) * _
    rw [Equiv.symm_apply_apply]
  have hcov : LogConcaveEntropy278.jointCov (LogConcaveEntropy278.uniform (volume.prod volume) K) =
      Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (generalCov (unif (e '' K))) := by
    ext i j
    simp only [LogConcaveEntropy278.jointCov, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, generalCov, Matrix.of_apply, Pi.sub_apply]
    have h := hmp.integral_comp hemb (fun z =>
      (z (finSumFinEquiv i) - meanVec (unif (e '' K)) (finSumFinEquiv i)) *
      (z (finSumFinEquiv j) - meanVec (unif (e '' K)) (finSumFinEquiv j)) * unif (e '' K) z)
    dsimp only [e] at h ⊢
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [finAddEquiv_unif, hmean i, hmean j]
    change (Sum.elim p.1 p.2 i - _) * (Sum.elim p.1 p.2 j - _) * _ =
      (Sum.elim p.1 p.2 (finSumFinEquiv.symm (finSumFinEquiv i)) - _) *
      (Sum.elim p.1 p.2 (finSumFinEquiv.symm (finSumFinEquiv j)) - _) * _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  unfold LogConcaveEntropy278.jointGap LogConcaveEntropy278.gap gap
  rw [hent, hcov, Matrix.det_reindex_self, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

private lemma cubeGap_eq_gap_of_even {n : ℕ} {f : Density n}
    (hf : LogConcaveEntropy278.LogLaw f) (heven : ∀ x, f (-x) = f x) :
    LogConcaveEntropy278.cubeGap f = gap f := by
  rw [LogConcaveEntropy278.cubeGap_of_even hf heven, gap,
    generalCov_eq_cov_of_even heven]
  rfl

/-!
# Section 4: Lemma 10.1 (`lem:lift`) — Product Splitting & Reverse Distance Bound (`k ≥ 2`)
-/

private def verSignedPermFrame {n k : ℕ} (σ : Equiv.Perm (Fin k)) (b : Fin k → Bool) :
    Frame (n + k) :=
  let vmap : Frame k :=
    { toFun := fun y j => (if b j then (1 : ℝ) else -1) * y (σ j)
      invFun := fun y j => (if b (σ.symm j) then (1 : ℝ) else -1) * y (σ.symm j)
      map_add' := fun x y => by ext j; change _ * (x _ + y _) = _ * x _ + _ * y _; ring
      map_smul' := fun c x => by ext j; change _ * (c * x _) = c * (_ * x _); ring
      left_inv := fun x => by
        ext j; change (if b (σ.symm j) then (1 : ℝ) else -1) *
          ((if b (σ.symm j) then (1 : ℝ) else -1) * x (σ (σ.symm j))) = x j
        rw [σ.apply_symm_apply]; cases h : b (σ.symm j) <;> simp [h]
      right_inv := fun y => by
        ext j; change (if b j then (1 : ℝ) else -1) *
          ((if b (σ.symm (σ j)) then (1 : ℝ) else -1) * y (σ.symm (σ j))) = y j
        rw [σ.symm_apply_apply]; cases h : b j <;> simp [h] }
  (finAddEquiv n k).symm.trans (((LinearEquiv.refl ℝ (Space n)).prodCongr vmap).trans (finAddEquiv n k))

private lemma verSignedPermFrame_apply_inl {n k : ℕ} (σ : Equiv.Perm (Fin k)) (b : Fin k → Bool)
    (x : Space (n + k)) (a : Fin n) :
    verSignedPermFrame (n := n) σ b x (finSumFinEquiv (Sum.inl a)) =
      x (finSumFinEquiv (Sum.inl a)) := by
  simp [verSignedPermFrame, finAddEquiv]

private lemma verSignedPermFrame_apply_inr {n k : ℕ} (σ : Equiv.Perm (Fin k)) (b : Fin k → Bool)
    (x : Space (n + k)) (j : Fin k) :
    verSignedPermFrame (n := n) σ b x (finSumFinEquiv (Sum.inr j)) =
      (if b j then (1 : ℝ) else -1) * x (finSumFinEquiv (Sum.inr (σ j))) := by
  simp [verSignedPermFrame, finAddEquiv]

private def verSignedPermSubgroup (n k : ℕ) : Subgroup (Frame (n + k)) where
  carrier := {g : Frame (n + k) | ∃ (σ : Equiv.Perm (Fin k)) (b : Fin k → Bool),
    g = verSignedPermFrame σ b}
  one_mem' := by
    refine ⟨Equiv.refl _, fun _ => true, ?_⟩
    ext x i
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inl a => symm; exact verSignedPermFrame_apply_inl _ _ x a
    | inr j => symm; rw [verSignedPermFrame_apply_inr]; simp
  mul_mem' := by
    rintro _ _ ⟨σ₁, b₁, rfl⟩ ⟨σ₂, b₂, rfl⟩
    refine ⟨σ₁.trans σ₂, fun j => !(b₁ j ^^ b₂ (σ₁ j)), ?_⟩
    ext x i
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inl a =>
      change verSignedPermFrame σ₁ b₁ (verSignedPermFrame σ₂ b₂ x) (finSumFinEquiv (Sum.inl a)) = _
      rw [verSignedPermFrame_apply_inl, verSignedPermFrame_apply_inl, verSignedPermFrame_apply_inl]
    | inr j =>
      change verSignedPermFrame σ₁ b₁ (verSignedPermFrame σ₂ b₂ x) (finSumFinEquiv (Sum.inr j)) = _
      rw [verSignedPermFrame_apply_inr, verSignedPermFrame_apply_inr, verSignedPermFrame_apply_inr]
      simp only [Equiv.trans_apply]
      cases hb1 : b₁ j <;> cases hb2 : b₂ (σ₁ j) <;> simp [hb1, hb2]
  inv_mem' := by
    rintro _ ⟨σ, b, rfl⟩
    refine ⟨σ.symm, fun j => b (σ.symm j), ?_⟩
    ext x i
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inl a =>
      have h1 := verSignedPermFrame_apply_inl (n := n) σ b ((verSignedPermFrame (n := n) σ b)⁻¹ x) a
      have hap : verSignedPermFrame (n := n) σ b ((verSignedPermFrame (n := n) σ b)⁻¹ x) = x :=
        (verSignedPermFrame (n := n) σ b).apply_symm_apply x
      rw [hap] at h1
      rw [verSignedPermFrame_apply_inl]
      exact h1.symm
    | inr j =>
      have h1 := verSignedPermFrame_apply_inr (n := n) σ b
        ((verSignedPermFrame (n := n) σ b)⁻¹ x) (σ.symm j)
      have hap : verSignedPermFrame (n := n) σ b ((verSignedPermFrame (n := n) σ b)⁻¹ x) = x :=
        (verSignedPermFrame (n := n) σ b).apply_symm_apply x
      rw [hap, σ.apply_symm_apply] at h1
      rw [verSignedPermFrame_apply_inr, h1]
      cases hb : b (σ.symm j) <;> simp [hb]

private instance verSignedPermSubgroup_finite (n k : ℕ) : Finite (verSignedPermSubgroup n k) := by
  let f : Equiv.Perm (Fin k) × (Fin k → Bool) → verSignedPermSubgroup n k :=
    fun p => ⟨verSignedPermFrame p.1 p.2, p.1, p.2, rfl⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨g, σ, b, rfl⟩
    exact ⟨(σ, b), rfl⟩
  exact Finite.of_surjective f hsurj

private lemma signedPerm_invol_one_neg_eigen {m : ℕ} (T : Frame m)
    (hT_sp : signedPermutation T) (hT_inv : ∀ y, T (T y) = y)
    (v : Space m) (hv_ne : v ≠ 0) (hTv : T v = -v)
    (h_rank1 : ∀ y : Space m, ∃ c : ℝ, y - T y = c • v) :
    (∃ (a : Fin m) (c : ℝ), c ≠ 0 ∧ v = c • ebasis a ∧
      (∀ x : Space m, T x = x ↔ x a = 0)) ∨
    (∃ (a b : Fin m) (s c : ℝ), a ≠ b ∧ |s| = 1 ∧ c ≠ 0 ∧
      v = c • (ebasis a + (-s) • ebasis b) ∧
      (∀ x : Space m, T x a = s * x b ∧ T x b = s * x a) ∧
      (∀ x : Space m, ∀ d : Fin m, d ≠ a → d ≠ b → T x d = x d) ∧
      (∀ x : Space m, T x = x ↔ x a = s * x b)) := by
  rcases hT_sp with ⟨σ, ε, hε, hT_eq⟩
  have h_invol : ∀ a : Fin m, σ (σ a) = a ∧ ε (σ a) = ε a := by
    intro a
    let d : Fin m := σ (σ a)
    have h1 : ebasis d a = ε a * ε (σ a) := by
      calc ebasis d a = T (T (ebasis d)) a := by rw [hT_inv]
        _ = ε a * (ε (σ a) * ebasis d d) := by rw [hT_eq, hT_eq]
        _ = ε a * ε (σ a) := by rw [ebasis_same, mul_one]
    have had : a = d := by
      by_contra hne
      rw [ebasis_of_ne hne] at h1
      exact mul_ne_zero (ne_zero_of_abs_eq_one (hε a)) (ne_zero_of_abs_eq_one (hε (σ a))) h1.symm
    have hprod : ε a * ε (σ a) = 1 := by rw [← h1, ← had, ebasis_same]
    have hε_eq : ε (σ a) = ε a := by
      calc ε (σ a) = (ε a) ^ 2 * ε (σ a) := by rw [sq_eq_one_of_abs_eq_one (hε a), one_mul]
        _ = ε a * (ε a * ε (σ a)) := by ring
        _ = ε a := by rw [hprod, mul_one]
    exact ⟨had.symm, hε_eq⟩
  have hT_ebasis : ∀ a : Fin m, T (ebasis a) = ε a • ebasis (σ a) := by
    intro a; ext i; rw [hT_eq, Pi.smul_apply, smul_eq_mul, ebasis_apply, ebasis_apply]
    by_cases hi : i = σ a
    · subst hi; rw [if_pos (h_invol a).1, if_pos rfl, (h_invol a).2]
    · have hne : σ i ≠ a := fun h => hi (by rw [← h, (h_invol i).1])
      rw [if_neg hne, if_neg hi, mul_zero, mul_zero]
  have hex_a : ∃ a : Fin m, ebasis a - T (ebasis a) ≠ 0 := by
    by_contra hall; push Not at hall
    have hTid : ∀ y : Space m, T y = y := fun y => by
      conv_lhs => rw [space_eq_sum_ebasis y]
      conv_rhs => rw [space_eq_sum_ebasis y]
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, (sub_eq_zero.mp (hall a)).symm]
    have h1 := hTid v; rw [hTv] at h1
    apply hv_ne; ext i; have hi := congr_fun h1 i
    change -(v i) = v i at hi; change v i = 0; linarith
  rcases hex_a with ⟨a, ha_ne⟩
  obtain ⟨μ, hμ_eq⟩ := h_rank1 (ebasis a)
  have hμ_ne : μ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hμ_eq; exact ha_ne hμ_eq
  have hv_eq : v = μ⁻¹ • (ebasis a - ε a • ebasis (σ a)) := by
    calc v = (μ⁻¹ * μ) • v := by rw [inv_mul_cancel₀ hμ_ne, one_smul]
      _ = μ⁻¹ • (μ • v) := mul_smul _ _ _
      _ = μ⁻¹ • (ebasis a - T (ebasis a)) := by rw [← hμ_eq]
      _ = μ⁻¹ • (ebasis a - ε a • ebasis (σ a)) := by rw [hT_ebasis a]
  by_cases hσa : σ a = a
  · left
    have hεa : ε a = -1 := by
      rcases eq_one_or_neg_one_of_abs_eq_one (hε a) with h1 | hm1
      · exfalso; apply ha_ne; rw [hT_ebasis a, hσa, h1, one_smul, sub_self]
      · exact hm1
    have hv_a : v = (2 * μ⁻¹) • ebasis a := by
      rw [hv_eq, hσa, hεa]; ext i
      change μ⁻¹ * (ebasis a i - -1 * ebasis a i) = (2 * μ⁻¹) * ebasis a i
      ring
    have hother : ∀ d : Fin m, d ≠ a → T (ebasis d) = ebasis d := by
      intro d hd
      obtain ⟨c, hc⟩ := h_rank1 (ebasis d)
      rw [hv_a, smul_smul] at hc
      have hc0 : c * (2 * μ⁻¹) = 0 := by
        have h1 := congr_fun hc a
        change ebasis d a - T (ebasis d) a = (c * (2 * μ⁻¹)) * ebasis a a at h1
        rw [ebasis_of_ne hd.symm, ebasis_same, mul_one, hT_ebasis d, Pi.smul_apply, smul_eq_mul] at h1
        have hσd : σ d ≠ a := fun h => hd (by calc d = σ (σ d) := (h_invol d).1.symm
          _ = a := by rw [h, hσa])
        rw [ebasis_of_ne hσd.symm, mul_zero, sub_self] at h1
        exact h1.symm
      rw [hc0, zero_smul] at hc
      exact (sub_eq_zero.mp hc).symm
    refine ⟨a, 2 * μ⁻¹, mul_ne_zero (by norm_num) (inv_ne_zero hμ_ne), hv_a, fun x => ?_⟩
    have hTx : ∀ i : Fin m, T x i = if i = a then -x a else x i := by
      intro i
      rw [frame_apply_eq_sum]
      by_cases hi : i = a
      · subst i
        rw [if_pos rfl, Finset.sum_eq_single a]
        · rw [hT_ebasis a, hσa, hεa, Pi.smul_apply, smul_eq_mul, ebasis_same]; ring
        · intro j _ hj; rw [hother j hj, ebasis_of_ne hj.symm, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ a) hm
      · rw [if_neg hi, Finset.sum_eq_single i]
        · rw [hother i hi, ebasis_same, one_mul]
        · intro j _ hj
          by_cases hja : j = a
          · subst j; simp [hT_ebasis a, hσa, ebasis_of_ne hi]
          · rw [hother j hja, ebasis_of_ne (Ne.symm hj), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ i) hm
    constructor
    · intro hfix
      have h1 := congr_fun hfix a; rw [hTx a, if_pos rfl] at h1; linarith
    · intro hxa; ext i; rw [hTx i]; split_ifs with hi
      · subst i; linarith
      · rfl
  · right
    let b : Fin m := σ a
    let s : ℝ := ε a
    have hab : a ≠ b := Ne.symm hσa
    have hs : |s| = 1 := hε a
    have hv_ab : v = μ⁻¹ • (ebasis a + (-s) • ebasis b) := by
      rw [hv_eq]; ext i; change μ⁻¹ * (ebasis a i - s * ebasis b i) = μ⁻¹ * (ebasis a i + (-s) * ebasis b i); ring
    have hother : ∀ d : Fin m, d ≠ a → d ≠ b → T (ebasis d) = ebasis d := by
      intro d hda hdb
      obtain ⟨c, hc⟩ := h_rank1 (ebasis d)
      rw [hv_ab, smul_smul] at hc
      have hσd_a : σ d ≠ a := fun h => hdb (by calc d = σ (σ d) := (h_invol d).1.symm
        _ = b := by rw [h])
      have h1 := congr_fun hc a
      change ebasis d a - T (ebasis d) a = (c * μ⁻¹) * (ebasis a a + (-s) * ebasis b a) at h1
      rw [ebasis_of_ne hda.symm, ebasis_same, ebasis_of_ne hab, mul_zero, add_zero, mul_one,
        hT_ebasis d, Pi.smul_apply, smul_eq_mul, ebasis_of_ne hσd_a.symm, mul_zero, sub_self] at h1
      rw [← h1, zero_smul] at hc
      exact (sub_eq_zero.mp hc).symm
    have hTab : ∀ x : Space m, T x a = s * x b ∧ T x b = s * x a := by
      intro x
      constructor
      · exact hT_eq x a
      · rw [hT_eq]
        change ε (σ a) * x (σ (σ a)) = s * x a
        rw [(h_invol a).1, (h_invol a).2]
    have hTother : ∀ (x : Space m) (d : Fin m), d ≠ a → d ≠ b → T x d = x d := by
      intro x d hda hdb
      rw [frame_apply_eq_sum, Finset.sum_eq_single d]
      · rw [hother d hda hdb, ebasis_same, one_mul]
      · intro j _ hjd
        by_cases hja : j = a
        · subst j; rw [hT_ebasis a, Pi.smul_apply, smul_eq_mul, ebasis_of_ne hdb, mul_zero, zero_mul]
        · by_cases hjb : j = b
          · subst j
            rw [hT_ebasis b, Pi.smul_apply, smul_eq_mul]
            change ε (σ a) * ebasis (σ (σ a)) d * x b = 0
            rw [(h_invol a).1, ebasis_of_ne hda, mul_zero, zero_mul]
          · rw [hother j hja hjb, ebasis_of_ne (Ne.symm hjd), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ d) hm
    refine ⟨a, b, s, μ⁻¹, hab, hs, inv_ne_zero hμ_ne, hv_ab, hTab, hTother, fun x => ?_⟩
    constructor
    · intro hfix
      have h1 := congr_fun hfix a
      rw [(hTab x).1] at h1; exact h1.symm
    · intro hxa
      ext i
      by_cases hia : i = a
      · subst hia; rw [(hTab x).1, hxa]
      · by_cases hib : i = b
        · subst hib; rw [(hTab x).2, hxa, ← mul_assoc, ← sq, sq_eq_one_of_abs_eq_one hs, one_mul]
        · exact hTother x i hia hib

private lemma verInv_parallelotope_is_product {n k : ℕ} (hk : 2 ≤ k) {P : Set (Space (n + k))}
    (hpar : parallelotope P)
    (hinv : ∀ g ∈ verSignedPermSubgroup n k, g '' P = P) :
    ∃ (P_hor : Set (Space n)) (P_ver : Set (Space k)),
      P_hor ∈ LogConcaveEntropy278.Cube.parallels n ∧
      P_ver ∈ LogConcaveEntropy278.Cube.parallels k ∧
      finAddEquiv n k ⁻¹' P = P_hor ×ˢ P_ver := by
  classical
  rcases hpar with ⟨A, rfl⟩
  let B : Frame (n + k) := A⁻¹
  have hAB : ∀ x, A (B x) = x := A.apply_symm_apply
  have hBA : ∀ x, B (A x) = x := A.symm_apply_apply
  have hT_sp : ∀ g ∈ verSignedPermSubgroup n k, signedPermutation (B * g * A) := by
    intro g hg
    apply signedPermutation_of_preserves_cube
    have h1 : (B * g * A) '' cube (n + k) = B '' (g '' (A '' cube (n + k))) := by
      rw [Set.image_image, Set.image_image]; rfl
    rw [h1, hinv g hg, Set.image_image]
    ext y; simp [B]
  let refVer : Fin k → Frame (n + k) := fun j =>
    verSignedPermFrame (Equiv.refl (Fin k)) (fun l => decide (l ≠ j))
  have href_mem : ∀ j : Fin k, refVer j ∈ verSignedPermSubgroup n k :=
    fun j => ⟨Equiv.refl _, fun l => decide (l ≠ j), rfl⟩
  let swapVer : Fin k → Fin k → Frame (n + k) := fun j₁ j₂ =>
    verSignedPermFrame (Equiv.swap j₁ j₂) (fun _ => true)
  have hswap_mem : ∀ j₁ j₂ : Fin k, swapVer j₁ j₂ ∈ verSignedPermSubgroup n k :=
    fun j₁ j₂ => ⟨Equiv.swap j₁ j₂, fun _ => true, rfl⟩
  let vVer : Fin k → Space (n + k) := fun j => B (ebasis (finSumFinEquiv (Sum.inr j)))
  let Tref : Fin k → Frame (n + k) := fun j => B * refVer j * A
  have href_apply : ∀ (j : Fin k) (z : Space (n + k)) (i : Fin (n + k)),
      refVer j z i = if i = finSumFinEquiv (Sum.inr j) then -z i else z i := by
    intro j z i
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inl a =>
      have hne : finSumFinEquiv (Sum.inl a) ≠ finSumFinEquiv (Sum.inr j) := fun h => by
        cases (finSumFinEquiv.injective h)
      rw [if_neg hne]
      exact verSignedPermFrame_apply_inl _ _ z a
    | inr l =>
      rw [verSignedPermFrame_apply_inr]
      by_cases hlj : l = j
      · subst hlj; rw [if_pos rfl]; simp
      · have hne : finSumFinEquiv (Sum.inr l : Fin n ⊕ Fin k) ≠
            finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin k) := fun h =>
          hlj (Sum.inr.inj (finSumFinEquiv.injective h))
        rw [if_neg hne]; simp [hlj]
  have hTref_inv : ∀ j y, Tref j (Tref j y) = y := by
    intro j y
    change B (refVer j (A (B (refVer j (A y))))) = y
    rw [hAB]
    have hrr : refVer j (refVer j (A y)) = A y := by
      ext i; rw [href_apply, href_apply]; split_ifs <;> ring
    rw [hrr]; exact hBA y
  have hTref_v : ∀ j, Tref j (vVer j) = -vVer j := by
    intro j
    change B (refVer j (A (B (ebasis (finSumFinEquiv (Sum.inr j)))))) = -B (ebasis (finSumFinEquiv (Sum.inr j)))
    rw [hAB, ← map_neg B]
    congr 1; ext i; rw [href_apply]
    by_cases hi : i = finSumFinEquiv (Sum.inr j)
    · subst hi; simp [ebasis_same]
    · rw [if_neg hi]; change ebasis (finSumFinEquiv (Sum.inr j)) i = -(ebasis (finSumFinEquiv (Sum.inr j)) i)
      rw [ebasis_of_ne hi, neg_zero]
  have hTref_rank1 : ∀ j y, ∃ c : ℝ, y - Tref j y = c • vVer j := by
    intro j y
    refine ⟨2 * A y (finSumFinEquiv (Sum.inr j)), ?_⟩
    have h1 : A y - refVer j (A y) = (2 * A y (finSumFinEquiv (Sum.inr j))) • ebasis (finSumFinEquiv (Sum.inr j)) := by
      ext i; change A y i - refVer j (A y) i = _
      rw [href_apply, Pi.smul_apply, smul_eq_mul, ebasis_apply]
      split_ifs with hi
      · subst hi; ring
      · ring
    calc y - Tref j y = B (A y) - B (refVer j (A y)) := by rw [hBA]; rfl
      _ = B (A y - refVer j (A y)) := (map_sub B _ _).symm
      _ = B ((2 * A y (finSumFinEquiv (Sum.inr j))) • ebasis (finSumFinEquiv (Sum.inr j))) := by rw [h1]
      _ = (2 * A y (finSumFinEquiv (Sum.inr j))) • vVer j := map_smul B _ _
  have hv_ne : ∀ j, vVer j ≠ 0 := fun j h0 => by
    have := B.injective (h0.trans (map_zero B).symm)
    have h1 := congr_fun this (finSumFinEquiv (Sum.inr j))
    rw [ebasis_same] at h1; exact one_ne_zero h1
  -- Coordinate-splitting helper: if I_ver ⊆ Fin (n + k) satisfies B(hor) ⊆ {I_ver = 0} and B(ver) ⊆ {I_verᶜ = 0}
  have split_of_coord_subspace : ∀ (I_ver : Finset (Fin (n + k))),
      I_ver.card = k →
      (∀ (x : Space n) (a : Fin (n + k)), a ∈ I_ver → B (finAddEquiv n k (x, 0)) a = 0) →
      (∀ (y : Space k) (a : Fin (n + k)), a ∉ I_ver → B (finAddEquiv n k (0, y)) a = 0) →
      ∃ (P_hor : Set (Space n)) (P_ver : Set (Space k)),
        P_hor ∈ LogConcaveEntropy278.Cube.parallels n ∧
        P_ver ∈ LogConcaveEntropy278.Cube.parallels k ∧
        finAddEquiv n k ⁻¹' (A '' cube (n + k)) = P_hor ×ˢ P_ver := by
    intro I_ver hcard hB_hor hB_ver
    have hcard_c : (I_verᶜ : Finset (Fin (n + k))).card = n := by
      have h1 := Finset.card_compl I_ver
      rw [Fintype.card_fin, hcard] at h1; omega
    let eVer : Fin k ≃ I_ver := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    let eHor : Fin n ≃ (I_verᶜ : Finset (Fin (n + k))) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_c])).symm
    let Lhor : Space n →ₗ[ℝ] Space n :=
      { toFun := fun x i => B (finAddEquiv n k (x, 0)) (eHor i).val
        map_add' := fun x₁ x₂ => by
          ext i
          have h : finAddEquiv n k (x₁ + x₂, 0) = finAddEquiv n k (x₁, 0) + finAddEquiv n k (x₂, 0) := by
            rw [← map_add]; congr 1; ext <;> simp
          rw [h, map_add]; rfl
        map_smul' := fun c x => by
          ext i
          have h : finAddEquiv n k (c • x, 0) = c • finAddEquiv n k (x, 0) := by
            rw [← map_smul]; congr 1; ext <;> simp
          rw [h, map_smul]; rfl }
    let Lver : Space k →ₗ[ℝ] Space k :=
      { toFun := fun y j => B (finAddEquiv n k (0, y)) (eVer j).val
        map_add' := fun y₁ y₂ => by
          ext j
          have h : finAddEquiv n k (0, y₁ + y₂) = finAddEquiv n k (0, y₁) + finAddEquiv n k (0, y₂) := by
            rw [← map_add]; congr 1; ext <;> simp
          rw [h, map_add]; rfl
        map_smul' := fun c y => by
          ext j
          have h : finAddEquiv n k (0, c • y) = c • finAddEquiv n k (0, y) := by
            rw [← map_smul]; congr 1; ext <;> simp
          rw [h, map_smul]; rfl }
    have hLhor_inj : Function.Injective Lhor := by
      intro x₁ x₂ hx
      have hB0 : B (finAddEquiv n k (x₁ - x₂, 0)) = 0 := by
        ext a
        by_cases ha : a ∈ I_ver
        · exact hB_hor (x₁ - x₂) a ha
        · have ha' : a ∈ (I_verᶜ : Finset (Fin (n + k))) := Finset.mem_compl.mpr ha
          let i := eHor.symm ⟨a, ha'⟩
          have hi : (eHor i).val = a := congrArg Subtype.val (eHor.apply_symm_apply ⟨a, ha'⟩)
          have hdiff : Lhor (x₁ - x₂) i = 0 := by rw [map_sub, hx, sub_self]; rfl
          simpa [Lhor, hi] using hdiff
      have h0 : finAddEquiv n k (x₁ - x₂, 0) = 0 := B.injective (hB0.trans (map_zero B).symm)
      have hp0 : (x₁ - x₂, (0 : Space k)) = (0, 0) :=
        (finAddEquiv n k).injective (h0.trans (map_zero (finAddEquiv n k)).symm)
      exact sub_eq_zero.mp (Prod.mk.inj hp0).1
    have hLver_inj : Function.Injective Lver := by
      intro y₁ y₂ hy
      have hB0 : B (finAddEquiv n k (0, y₁ - y₂)) = 0 := by
        ext a
        by_cases ha : a ∈ I_ver
        · let j := eVer.symm ⟨a, ha⟩
          have hj : (eVer j).val = a := congrArg Subtype.val (eVer.apply_symm_apply ⟨a, ha⟩)
          have hdiff : Lver (y₁ - y₂) j = 0 := by rw [map_sub, hy, sub_self]; rfl
          simpa [Lver, hj] using hdiff
        · exact hB_ver (y₁ - y₂) a ha
      have h0 : finAddEquiv n k (0, y₁ - y₂) = 0 := B.injective (hB0.trans (map_zero B).symm)
      have hp0 : ((0 : Space n), y₁ - y₂) = (0, 0) :=
        (finAddEquiv n k).injective (h0.trans (map_zero (finAddEquiv n k)).symm)
      exact sub_eq_zero.mp (Prod.mk.inj hp0).2
    let Ehor : Frame n := LinearEquiv.ofBijective Lhor ⟨hLhor_inj, Lhor.surjective_of_injective hLhor_inj⟩
    let Ever : Frame k := LinearEquiv.ofBijective Lver ⟨hLver_inj, Lver.surjective_of_injective hLver_inj⟩
    refine ⟨Ehor.symm '' LogConcaveEntropy278.Cube.box n 1,
      Ever.symm '' LogConcaveEntropy278.Cube.box k 1, ⟨Ehor.symm, rfl⟩, ⟨Ever.symm, rfl⟩, ?_⟩
    ext ⟨x, y⟩
    have hsum : finAddEquiv n k (x, y) = finAddEquiv n k (x, 0) + finAddEquiv n k (0, y) := by
      rw [← map_add]; congr 1; ext <;> simp
    have hmem_A : finAddEquiv n k (x, y) ∈ A '' cube (n + k) ↔ B (finAddEquiv n k (x, y)) ∈ cube (n + k) := by
      constructor
      · rintro ⟨w, hw, hAw⟩; rw [← hAw]; simpa [B] using hw
      · intro hB; exact ⟨B (finAddEquiv n k (x, y)), hB, A.apply_symm_apply _⟩
    simp only [Set.mem_preimage, hmem_A, mem_cube_iff, Set.mem_prod, Set.mem_image,
      box_one_eq_cube]
    rw [hsum, map_add]
    have hhor_iff : (∃ u, (∀ i, |u i| ≤ 1) ∧ Ehor.symm u = x) ↔ ∀ i, |Lhor x i| ≤ 1 := by
      constructor
      · rintro ⟨u, hu, rfl⟩ i; change |Ehor (Ehor.symm u) i| ≤ 1; rw [Ehor.apply_symm_apply]; exact hu i
      · intro hx; exact ⟨Ehor x, hx, Ehor.symm_apply_apply x⟩
    have hver_iff : (∃ v, (∀ j, |v j| ≤ 1) ∧ Ever.symm v = y) ↔ ∀ j, |Lver y j| ≤ 1 := by
      constructor
      · rintro ⟨v, hv, rfl⟩ j; change |Ever (Ever.symm v) j| ≤ 1; rw [Ever.apply_symm_apply]; exact hv j
      · intro hy; exact ⟨Ever y, hy, Ever.symm_apply_apply y⟩
    rw [hhor_iff, hver_iff]
    constructor
    · intro hall
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have h1 := hall (eHor i).val
        have hnot : (eHor i).val ∉ I_ver := Finset.mem_compl.mp (eHor i).property
        change |B (finAddEquiv n k (x, 0)) (eHor i).val + B (finAddEquiv n k (0, y)) (eHor i).val| ≤ 1 at h1
        rw [hB_ver y _ hnot, add_zero] at h1; exact h1
      · have h1 := hall (eVer j).val
        have hmem : (eVer j).val ∈ I_ver := (eVer j).property
        change |B (finAddEquiv n k (x, 0)) (eVer j).val + B (finAddEquiv n k (0, y)) (eVer j).val| ≤ 1 at h1
        rw [hB_hor x _ hmem, zero_add] at h1; exact h1
    · rintro ⟨hhor, hver⟩ a
      change |B (finAddEquiv n k (x, 0)) a + B (finAddEquiv n k (0, y)) a| ≤ 1
      by_cases ha : a ∈ I_ver
      · rw [hB_hor x a ha, zero_add]
        let j := eVer.symm ⟨a, ha⟩
        have hj : (eVer j).val = a := congrArg Subtype.val (eVer.apply_symm_apply ⟨a, ha⟩)
        simpa [Lver, hj] using hver j
      · rw [hB_ver y a ha, add_zero]
        let i := eHor.symm ⟨a, Finset.mem_compl.mpr ha⟩
        have hi : (eHor i).val = a :=
          congrArg Subtype.val (eHor.apply_symm_apply ⟨a, Finset.mem_compl.mpr ha⟩)
        simpa [Lhor, hi] using hhor i
  -- Classify each Tref j
  have hclass : ∀ j : Fin k,
      (∃ (a : Fin (n + k)) (c : ℝ), c ≠ 0 ∧ vVer j = c • ebasis a ∧
        (∀ x : Space (n + k), Tref j x = x ↔ x a = 0)) ∨
      (∃ (a b : Fin (n + k)) (s c : ℝ), a ≠ b ∧ |s| = 1 ∧ c ≠ 0 ∧
        vVer j = c • (ebasis a + (-s) • ebasis b) ∧
        (∀ x : Space (n + k), Tref j x a = s * x b ∧ Tref j x b = s * x a) ∧
        (∀ x : Space (n + k), ∀ d : Fin (n + k), d ≠ a → d ≠ b → Tref j x d = x d) ∧
        (∀ x : Space (n + k), Tref j x = x ↔ x a = s * x b)) := fun j =>
    signedPerm_invol_one_neg_eigen (Tref j) (hT_sp _ (href_mem j)) (hTref_inv j)
      (vVer j) (hv_ne j) (hTref_v j) (hTref_rank1 j)
  -- Helper: conjugation by swapVer maps vVer j₁ to vVer j₂
  have hconj_v : ∀ j₁ j₂ : Fin k, (B * swapVer j₁ j₂ * A) (vVer j₁) = vVer j₂ := by
    intro j₁ j₂
    change B (swapVer j₁ j₂ (A (B (ebasis (finSumFinEquiv (Sum.inr j₁)))))) = B (ebasis (finSumFinEquiv (Sum.inr j₂)))
    rw [hAB]
    congr 1; ext i
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inl a =>
      rw [verSignedPermFrame_apply_inl]
      have hne1 : finSumFinEquiv (Sum.inl a) ≠ finSumFinEquiv (Sum.inr j₁) := fun h => by
        cases (finSumFinEquiv.injective h)
      have hne2 : finSumFinEquiv (Sum.inl a) ≠ finSumFinEquiv (Sum.inr j₂) := fun h => by
        cases (finSumFinEquiv.injective h)
      rw [ebasis_of_ne hne1, ebasis_of_ne hne2]
    | inr l =>
      rw [verSignedPermFrame_apply_inr]
      simp only [↓reduceIte, one_mul, ebasis_apply]
      have hiff : finSumFinEquiv (Sum.inr (Equiv.swap j₁ j₂ l) : Fin n ⊕ Fin k) =
            finSumFinEquiv (Sum.inr j₁ : Fin n ⊕ Fin k) ↔
          finSumFinEquiv (Sum.inr l : Fin n ⊕ Fin k) =
            finSumFinEquiv (Sum.inr j₂ : Fin n ⊕ Fin k) := by
        rw [Equiv.apply_eq_iff_eq, Sum.inr.injEq, Equiv.apply_eq_iff_eq, Sum.inr.injEq,
          Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
      simp [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  have hhor_fixed : ∀ (g : Frame (n + k)), g ∈ verSignedPermSubgroup n k →
      ∀ (x : Space n), (B * g * A) (B (finAddEquiv n k (x, 0))) = B (finAddEquiv n k (x, 0)) := by
    rintro _ ⟨σ, b, rfl⟩ x
    change B (verSignedPermFrame σ b (A (B (finAddEquiv n k (x, 0))))) = B (finAddEquiv n k (x, 0))
    rw [hAB]
    congr 1; ext i
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inl a => exact verSignedPermFrame_apply_inl _ _ _ a
    | inr j =>
      rw [verSignedPermFrame_apply_inr]
      change (if b j then (1 : ℝ) else -1) * Sum.elim x 0 (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr (σ j)))) =
        Sum.elim x 0 (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)))
      simp
  have hB_ver_expand : ∀ (y : Space k),
      B (finAddEquiv n k (0, y)) = ∑ j : Fin k, y j • vVer j := by
    intro y
    have h1 : finAddEquiv n k (0, y) = ∑ j : Fin k, y j • ebasis (finSumFinEquiv (Sum.inr j)) := by
      ext i
      rw [Finset.sum_apply]
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
      cases s with
      | inl a =>
        simp only [finAddEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply]
        symm; refine Finset.sum_eq_zero fun j _ => ?_
        have hne : finSumFinEquiv (Sum.inl a) ≠ finSumFinEquiv (Sum.inr j) := fun h => by
          cases (finSumFinEquiv.injective h)
        rw [Pi.smul_apply, smul_eq_mul, ebasis_of_ne hne, mul_zero]
      | inr l =>
        simp only [finAddEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Equiv.symm_apply_apply, Sum.elim_inr]
        rw [Finset.sum_eq_single l]
        · rw [Pi.smul_apply, smul_eq_mul, ebasis_same, mul_one]
        · intro j _ hjl
          have hne : finSumFinEquiv (Sum.inr l : Fin n ⊕ Fin k) ≠
              finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin k) := fun h =>
            hjl (Sum.inr.inj (finSumFinEquiv.injective h)).symm
          rw [Pi.smul_apply, smul_eq_mul, ebasis_of_ne hne, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ l) hm
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul B _ _
  -- Check Case 1 vs Case 2 on j₀ = ⟨0, by omega⟩
  let j₀ : Fin k := ⟨0, by omega⟩
  let j₁ : Fin k := ⟨1, by omega⟩
  have hj01 : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  rcases hclass j₀ with ⟨a₀, c₀, hc₀, hv₀, _⟩ | ⟨a₀, b₀, s₀, c₀, hab₀, hs₀, hc₀, hv₀, hT0_ab, hT0_oth, hT0_fix⟩
  · -- Case 1: every j is Type 1 because swapVer j₀ j maps vVer j₀ to vVer j via a signed permutation!
    have hall1 : ∀ j : Fin k, ∃ (a : Fin (n + k)) (c : ℝ), c ≠ 0 ∧ vVer j = c • ebasis a := by
      intro j
      rcases hT_sp _ (hswap_mem j₀ j) with ⟨σ, ε, hε, hS_eq⟩
      refine ⟨σ.symm a₀, c₀ * ε (σ.symm a₀), mul_ne_zero hc₀ (ne_zero_of_abs_eq_one (hε _)), ?_⟩
      rw [← hconj_v j₀ j, hv₀]
      ext i
      rw [hS_eq, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        ebasis_apply, ebasis_apply]
      by_cases hi : i = σ.symm a₀
      · subst hi; rw [if_pos (σ.apply_symm_apply a₀), if_pos rfl]; ring
      · have hne : σ i ≠ a₀ := fun h => hi (by calc i = σ.symm (σ i) := (σ.symm_apply_apply i).symm
          _ = σ.symm a₀ := by rw [h])
        rw [if_neg hne, if_neg hi]; ring
    let aFun : Fin k → Fin (n + k) := fun j => Classical.choose (hall1 j)
    have haFun_spec : ∀ j : Fin k, ∃ c : ℝ, c ≠ 0 ∧ vVer j = c • ebasis (aFun j) :=
      fun j => Classical.choose_spec (hall1 j)
    have haFun_inj : Function.Injective aFun := by
      intro i₁ i₂ heq
      by_contra hne
      rcases haFun_spec i₁ with ⟨c₁, hc₁, hv₁⟩
      rcases haFun_spec i₂ with ⟨c₂, hc₂, hv₂⟩
      rw [heq] at hv₁
      have hlin : B (c₂ • ebasis (finSumFinEquiv (Sum.inr i₁)) - c₁ • ebasis (finSumFinEquiv (Sum.inr i₂))) = 0 := by
        rw [map_sub, map_smul, map_smul]
        change c₂ • vVer i₁ - c₁ • vVer i₂ = 0
        rw [hv₁, hv₂, smul_smul, smul_smul, mul_comm c₂ c₁, sub_self]
      have h0 := B.injective (hlin.trans (map_zero B).symm)
      have hval := congr_fun h0 (finSumFinEquiv (Sum.inr i₁))
      have hne_idx : finSumFinEquiv (Sum.inr i₁ : Fin n ⊕ Fin k) ≠
          finSumFinEquiv (Sum.inr i₂ : Fin n ⊕ Fin k) :=
        fun h => hne (Sum.inr.inj (finSumFinEquiv.injective h))
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        ebasis_same, ebasis_of_ne hne_idx, mul_one, mul_zero, sub_zero] at hval
      exact hc₂ hval
    let I_ver : Finset (Fin (n + k)) := Finset.univ.image aFun
    have hcard : I_ver.card = k := by
      rw [Finset.card_image_of_injective _ haFun_inj, Finset.card_univ, Fintype.card_fin]
    refine split_of_coord_subspace I_ver hcard ?_ ?_
    · intro x a ha
      rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
      have hfix := hhor_fixed (refVer j) (href_mem j) x
      rcases hclass j with ⟨a', c', hc', hv', hfix_iff⟩ | ⟨a', b', s', c', hab', hs', hc', hv', _, _, _⟩
      · rcases haFun_spec j with ⟨c, hc, hv⟩
        have ha_eq : aFun j = a' := by
          by_contra hne
          have h1 := congr_fun (hv.symm.trans hv') (aFun j)
          simp [ebasis_same, ebasis_of_ne hne] at h1; exact hc h1
        rw [ha_eq]; exact (hfix_iff _).mp hfix
      · exfalso
        rcases haFun_spec j with ⟨c, hc, hv⟩
        have h1 := congr_fun (hv.symm.trans hv') a'
        have h2 := congr_fun (hv.symm.trans hv') b'
        by_cases hfa : a' = aFun j
        · rw [hfa] at h1 h2 hab'
          simp [ebasis_of_ne hab'.symm, ebasis_same] at h2
          rcases h2 with h | h
          · exact hc' h
          · exact ne_zero_of_abs_eq_one hs' h
        · simp [ebasis_of_ne hfa, ebasis_same, ebasis_of_ne hab'] at h1
          exact hc' h1.symm
    · intro y a ha
      rw [hB_ver_expand y, Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases haFun_spec j with ⟨c, _, hv⟩
      have hne : a ≠ aFun j := fun h => ha (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h.symm⟩)
      rw [Pi.smul_apply, smul_eq_mul, hv, Pi.smul_apply, smul_eq_mul, ebasis_of_ne hne, mul_zero, mul_zero]
  · -- Case 2: j₀ is a signed swap on {a₀, b₀}.
    -- Check j₁: it is also a signed swap on some {a₁, b₁}
    have hj1_case2 : ∃ (a₁ b₁ : Fin (n + k)) (s₁ c₁ : ℝ), a₁ ≠ b₁ ∧ |s₁| = 1 ∧ c₁ ≠ 0 ∧
        vVer j₁ = c₁ • (ebasis a₁ + (-s₁) • ebasis b₁) ∧
        (∀ x : Space (n + k), Tref j₁ x a₁ = s₁ * x b₁ ∧ Tref j₁ x b₁ = s₁ * x a₁) ∧
        (∀ x : Space (n + k), ∀ d : Fin (n + k), d ≠ a₁ → d ≠ b₁ → Tref j₁ x d = x d) ∧
        (∀ x : Space (n + k), Tref j₁ x = x ↔ x a₁ = s₁ * x b₁) := by
      rcases hclass j₁ with ⟨a₁, c₁, hc₁, hv₁, _⟩ | h2
      · exfalso
        rcases hT_sp _ (hswap_mem j₁ j₀) with ⟨σ, ε, hε, hS_eq⟩
        have hv0_1 : vVer j₀ = (c₁ * ε (σ.symm a₁)) • ebasis (σ.symm a₁) := by
          rw [← hconj_v j₁ j₀, hv₁]
          ext i
          rw [hS_eq, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
            ebasis_apply, ebasis_apply]
          by_cases hi : i = σ.symm a₁
          · subst hi; rw [if_pos (σ.apply_symm_apply a₁), if_pos rfl]; ring
          · have hne : σ i ≠ a₁ := fun h => hi (by calc i = σ.symm (σ i) := (σ.symm_apply_apply i).symm
              _ = σ.symm a₁ := by rw [h])
            rw [if_neg hne, if_neg hi]; ring
        have h1 := congr_fun (hv0_1.symm.trans hv₀) a₀
        have h2 := congr_fun (hv0_1.symm.trans hv₀) b₀
        by_cases hfa : a₀ = σ.symm a₁
        · rw [hfa] at h1 h2 hab₀
          simp [ebasis_of_ne hab₀.symm, ebasis_same] at h2
          rcases h2 with h | h
          · exact hc₀ h
          · exact ne_zero_of_abs_eq_one hs₀ h
        · simp [ebasis_of_ne hfa, ebasis_same, ebasis_of_ne hab₀] at h1
          exact hc₀ h1.symm
      · exact h2
    rcases hj1_case2 with ⟨a₁, b₁, s₁, c₁, hab₁, hs₁, hc₁, hv₁, hT1_ab, hT1_oth, hT1_fix⟩
    -- Tref j₀ and Tref j₁ commute because refVer j₀ and refVer j₁ commute!
    have hcomm : ∀ x, Tref j₀ (Tref j₁ x) = Tref j₁ (Tref j₀ x) := by
      intro x
      change B (refVer j₀ (A (B (refVer j₁ (A x))))) = B (refVer j₁ (A (B (refVer j₀ (A x)))))
      rw [hAB, hAB]
      congr 1; ext i
      rw [href_apply, href_apply, href_apply, href_apply]
      split_ifs <;> ring
    -- Since Tref j₀ fixes vVer j₁:
    have hT0_v1 : Tref j₀ (vVer j₁) = vVer j₁ := by
      change B (refVer j₀ (A (B (ebasis (finSumFinEquiv (Sum.inr j₁)))))) = B (ebasis (finSumFinEquiv (Sum.inr j₁)))
      rw [hAB]; congr 1; ext i; rw [href_apply]
      by_cases hi : i = finSumFinEquiv (Sum.inr j₀)
      · subst hi
        have hne : finSumFinEquiv (Sum.inr j₀ : Fin n ⊕ Fin k) ≠
            finSumFinEquiv (Sum.inr j₁ : Fin n ⊕ Fin k) :=
          fun h => hj01 (Sum.inr.inj (finSumFinEquiv.injective h))
        rw [if_pos rfl, ebasis_of_ne hne]; simp
      · rw [if_neg hi]
    -- {a₁, b₁} is either equal to {a₀, b₀} or disjoint from {a₀, b₀}
    have hpair_eq_or_disj : ({a₁, b₁} : Finset (Fin (n + k))) = {a₀, b₀} ∨
        Disjoint ({a₁, b₁} : Finset (Fin (n + k))) {a₀, b₀} := by
      have hfix01 := (hT0_fix (vVer j₁)).mp hT0_v1
      rw [hv₁] at hfix01
      by_cases ha1_in : a₁ ∈ ({a₀, b₀} : Finset (Fin (n + k)))
      · left
        have hb1_in : b₁ ∈ ({a₀, b₀} : Finset (Fin (n + k))) := by
          by_contra hb1_out
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hb1_out
          rw [Finset.mem_insert, Finset.mem_singleton] at ha1_in
          rcases ha1_in with h1 | h1
          · rw [h1] at hfix01
            simp [ebasis_same, ebasis_of_ne hab₀.symm, ebasis_of_ne (Ne.symm hb1_out.1),
              ebasis_of_ne (Ne.symm hb1_out.2)] at hfix01
            exact hc₁ hfix01
          · rw [h1] at hfix01
            simp [ebasis_same, ebasis_of_ne hab₀, ebasis_of_ne (Ne.symm hb1_out.1),
              ebasis_of_ne (Ne.symm hb1_out.2)] at hfix01
            rcases hfix01 with h | h
            · exact ne_zero_of_abs_eq_one hs₀ h
            · exact hc₁ h
        have hsub : ({a₁, b₁} : Finset (Fin (n + k))) ⊆ {a₀, b₀} := by
          intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair hab₀, Finset.card_pair hab₁])
      · by_cases hb1_in : b₁ ∈ ({a₀, b₀} : Finset (Fin (n + k)))
        · exfalso
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ha1_in
          rw [Finset.mem_insert, Finset.mem_singleton] at hb1_in
          rcases hb1_in with h1 | h1
          · rw [h1] at hfix01
            simp [ebasis_same, ebasis_of_ne hab₀.symm, ebasis_of_ne (Ne.symm ha1_in.1),
              ebasis_of_ne (Ne.symm ha1_in.2)] at hfix01
            rcases hfix01 with h | h
            · exact hc₁ h
            · exact ne_zero_of_abs_eq_one hs₁ h
          · rw [h1] at hfix01
            simp [ebasis_same, ebasis_of_ne hab₀, ebasis_of_ne (Ne.symm ha1_in.1),
              ebasis_of_ne (Ne.symm ha1_in.2)] at hfix01
            rcases hfix01 with h | h | h
            · exact ne_zero_of_abs_eq_one hs₀ h
            · exact hc₁ h
            · exact ne_zero_of_abs_eq_one hs₁ h
        · right
          rw [Finset.disjoint_left]
          intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
    rcases hpair_eq_or_disj with hsame | hdisj
    · -- {a₁, b₁} = {a₀, b₀} -> must have k = 2 and I_ver = {a₀, b₀}!
      -- First show for EVERY j, vVer j is supported in {a₀, b₀}!
      have hall_supp : ∀ j : Fin k, ∀ d : Fin (n + k), d ≠ a₀ → d ≠ b₀ → vVer j d = 0 := by
        intro j d hda hdb
        by_cases hj0 : j = j₀
        · subst hj0; rw [hv₀]; simp [ebasis_of_ne hda, ebasis_of_ne hdb]
        · by_cases hj1 : j = j₁
          · subst hj1; rw [hv₁]
            have hda1 : d ≠ a₁ := fun h => by
              have : d ∈ ({a₀, b₀} : Finset (Fin (n + k))) := by rw [← hsame, h]; simp
              simp [hda, hdb] at this
            have hdb1 : d ≠ b₁ := fun h => by
              have : d ∈ ({a₀, b₀} : Finset (Fin (n + k))) := by rw [← hsame, h]; simp
              simp [hda, hdb] at this
            simp [ebasis_of_ne hda1, ebasis_of_ne hdb1]
          · -- Swap j₁ and j: S = B * swapVer j₁ j * A fixes Tref j₀, hence fixes {a₀, b₀}!
            let S : Frame (n + k) := B * swapVer j₁ j * A
            have hS_sp := hT_sp _ (hswap_mem j₁ j)
            have hS_comm : ∀ x, S (Tref j₀ x) = Tref j₀ (S x) := by
              intro x
              change B (swapVer j₁ j (A (B (refVer j₀ (A x))))) = B (refVer j₀ (A (B (swapVer j₁ j (A x)))))
              rw [hAB, hAB]; congr 1; ext i
              obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
              cases s with
              | inl a =>
                rw [verSignedPermFrame_apply_inl, verSignedPermFrame_apply_inl,
                  verSignedPermFrame_apply_inl, verSignedPermFrame_apply_inl]
              | inr l =>
                rw [verSignedPermFrame_apply_inr, verSignedPermFrame_apply_inr,
                  verSignedPermFrame_apply_inr, verSignedPermFrame_apply_inr]
                have hsw0 : Equiv.swap j₁ j l = j₀ ↔ l = j₀ := by
                  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hj01 (Ne.symm hj0)]
                by_cases hl0 : l = j₀
                · subst hl0; simp [Equiv.swap_apply_of_ne_of_ne hj01 (Ne.symm hj0)]
                · have hne : Equiv.swap j₁ j l ≠ j₀ := fun h' => hl0 (hsw0.mp h')
                  simp [hl0, hne]
            rcases hS_sp with ⟨σ, ε, hε, hS_eq⟩
            -- S maps {a₀, b₀} to {a₀, b₀} because S commutes with Tref j₀
            have hσ_pres : σ d ≠ a₀ ∧ σ d ≠ b₀ := by
              have hTd : Tref j₀ (ebasis d) = ebasis d := by
                ext q
                by_cases hqa : q = a₀
                · subst hqa; rw [(hT0_ab _).1, ebasis_of_ne hdb.symm, ebasis_of_ne hda.symm, mul_zero]
                · by_cases hqb : q = b₀
                  · subst hqb; rw [(hT0_ab _).2, ebasis_of_ne hda.symm, ebasis_of_ne hdb.symm, mul_zero]
                  · exact hT0_oth _ q hqa hqb
              have hS_eb : ∀ q, S (ebasis q) = ε (σ.symm q) • ebasis (σ.symm q) := by
                intro q; ext r; rw [hS_eq, Pi.smul_apply, smul_eq_mul, ebasis_apply, ebasis_apply]
                by_cases hr : r = σ.symm q
                · subst hr; rw [if_pos (σ.apply_symm_apply q), if_pos rfl]
                · have hne : σ r ≠ q := fun h => hr (by calc r = σ.symm (σ r) := (σ.symm_apply_apply r).symm
                    _ = σ.symm q := by rw [h])
                  rw [if_neg hne, if_neg hr, mul_zero, mul_zero]
              have hfix_σd : Tref j₀ (ebasis (σ d)) = ebasis (σ d) := by
                have h1 := hS_comm (ebasis (σ d))
                have hS_inv : S (ebasis (σ d)) = ε d • ebasis d := by
                  rw [hS_eb (σ d), σ.symm_apply_apply]
                -- Apply S⁻¹ to Tref j₀ (S (ebasis (σ d))) = S (Tref j₀ (ebasis (σ d)))
                rw [hS_inv, map_smul, hTd, ← hS_inv] at h1
                exact S.injective h1
              constructor
              · intro heq; rw [heq] at hfix_σd
                have := congr_fun hfix_σd a₀
                rw [(hT0_ab _).1, ebasis_of_ne hab₀.symm, ebasis_same, mul_zero] at this
                exact zero_ne_one this
              · intro heq; rw [heq] at hfix_σd
                have := congr_fun hfix_σd b₀
                rw [(hT0_ab _).2, ebasis_of_ne hab₀, ebasis_same, mul_zero] at this
                exact zero_ne_one this
            rw [← hconj_v j₁ j]
            change S (vVer j₁) d = 0
            rw [hS_eq, hv₁]
            have hda1 : σ d ≠ a₁ := fun h => by
              have : σ d ∈ ({a₀, b₀} : Finset (Fin (n + k))) := by rw [← hsame, h]; simp
              simp [hσ_pres.1, hσ_pres.2] at this
            have hdb1 : σ d ≠ b₁ := fun h => by
              have : σ d ∈ ({a₀, b₀} : Finset (Fin (n + k))) := by rw [← hsame, h]; simp
              simp [hσ_pres.1, hσ_pres.2] at this
            simp [ebasis_of_ne hda1, ebasis_of_ne hdb1]
      -- Therefore k = 2 (k linearly independent vectors in 2D space span {e_{a₀}, e_{b₀}}!)
      have hk_eq2 : k = 2 := by
        by_contra hne2
        have hk3 : 3 ≤ k := by omega
        let j₂ : Fin k := ⟨2, by omega⟩
        -- The 3 vectors (vVer j a₀, vVer j b₀) for j ∈ {j₀, j₁, j₂} in ℝ² are linearly dependent!
        let p0a := vVer j₀ a₀; let p0b := vVer j₀ b₀
        let p1a := vVer j₁ a₀; let p1b := vVer j₁ b₀
        let p2a := vVer j₂ a₀; let p2b := vVer j₂ b₀
        let α0 : ℝ := p1a * p2b - p1b * p2a
        let α1 : ℝ := p2a * p0b - p2b * p0a
        let α2 : ℝ := p0a * p1b - p0b * p1a
        have hcomb_a : α0 * p0a + α1 * p1a + α2 * p2a = 0 := by dsimp [α0, α1, α2]; ring
        have hcomb_b : α0 * p0b + α1 * p1b + α2 * p2b = 0 := by dsimp [α0, α1, α2]; ring
        have hB0 : B (α0 • ebasis (finSumFinEquiv (Sum.inr j₀)) +
            α1 • ebasis (finSumFinEquiv (Sum.inr j₁)) +
            α2 • ebasis (finSumFinEquiv (Sum.inr j₂))) = 0 := by
          rw [map_add, map_add, map_smul, map_smul, map_smul]
          ext d
          change α0 * vVer j₀ d + α1 * vVer j₁ d + α2 * vVer j₂ d = 0
          by_cases hda : d = a₀
          · subst hda; exact hcomb_a
          · by_cases hdb : d = b₀
            · subst hdb; exact hcomb_b
            · rw [hall_supp j₀ d hda hdb, hall_supp j₁ d hda hdb, hall_supp j₂ d hda hdb]; ring
        have h0 := B.injective (hB0.trans (map_zero B).symm)
        have hα2 : α2 = 0 := by
          have := congr_fun h0 (finSumFinEquiv (Sum.inr j₂))
          have h20 : finSumFinEquiv (Sum.inr j₂ : Fin n ⊕ Fin k) ≠
              finSumFinEquiv (Sum.inr j₀ : Fin n ⊕ Fin k) := by
            intro h; have := Sum.inr.inj (finSumFinEquiv.injective h); simp [j₀, j₂, Fin.ext_iff] at this
          have h21 : finSumFinEquiv (Sum.inr j₂ : Fin n ⊕ Fin k) ≠
              finSumFinEquiv (Sum.inr j₁ : Fin n ⊕ Fin k) := by
            intro h; have := Sum.inr.inj (finSumFinEquiv.injective h); simp [j₁, j₂, Fin.ext_iff] at this
          simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
            ebasis_same, ebasis_of_ne h20, ebasis_of_ne h21, mul_one, mul_zero, zero_add] at this
          exact this
        -- Yet α2 = p0a * p1b - p0b * p1a ≠ 0 because vVer j₀ and vVer j₁ are linearly independent!
        have hα2_ne : α2 ≠ 0 := by
          -- Actually compute: vVer j₀ is a multiple of e_{a₀} - s₀ e_{b₀}, and Tref j₀ fixes vVer j₁ so p1a = s₀ p1b
          have hfix01 : p1a = s₀ * p1b := (hT0_fix (vVer j₁)).mp hT0_v1
          have hp0a : p0a = c₀ := by dsimp [p0a]; rw [hv₀]; simp [ebasis_same, ebasis_of_ne hab₀]
          have hp0b : p0b = c₀ * (-s₀) := by dsimp [p0b]; rw [hv₀]; simp [ebasis_same, ebasis_of_ne hab₀.symm]
          have hp1b_ne : p1b ≠ 0 := by
            intro hb0
            have ha0 : p1a = 0 := by rw [hfix01, hb0, mul_zero]
            apply hv_ne j₁; ext d
            by_cases hda : d = a₀
            · subst hda; exact ha0
            · by_cases hdb : d = b₀
              · subst hdb; exact hb0
              · exact hall_supp j₁ d hda hdb
          dsimp [α2]; rw [hp0a, hp0b, hfix01]
          have hcalc : c₀ * p1b - c₀ * (-s₀) * (s₀ * p1b) = 2 * c₀ * p1b := by
            have hsq := sq_eq_one_of_abs_eq_one hs₀
            calc c₀ * p1b - c₀ * (-s₀) * (s₀ * p1b) = c₀ * p1b * (1 + s₀ ^ 2) := by ring
              _ = 2 * c₀ * p1b := by rw [hsq]; ring
          rw [hcalc]
          exact mul_ne_zero (mul_ne_zero (by norm_num) hc₀) hp1b_ne
        exact hα2_ne hα2
      -- Now apply split_of_coord_subspace with I_ver = {a₀, b₀}!
      let I_ver : Finset (Fin (n + k)) := {a₀, b₀}
      have hcard : I_ver.card = k := by rw [Finset.card_pair hab₀, hk_eq2]
      refine split_of_coord_subspace I_ver hcard ?_ ?_
      · intro x a ha
        have hfix0 := (hT0_fix _).mp (hhor_fixed (refVer j₀) (href_mem j₀) x)
        have hfix1 := (hT1_fix _).mp (hhor_fixed (refVer j₁) (href_mem j₁) x)
        -- Since Tref j₀ fixes vVer j₁ and Tref j₁ negates vVer j₁, their signs on {a₀, b₀} are opposite!
        have hs_opp : (B (finAddEquiv n k (x, 0)) a₀ = -s₀ * B (finAddEquiv n k (x, 0)) b₀) := by
          have ha1_in : a₁ = a₀ ∨ a₁ = b₀ := by
            have : a₁ ∈ ({a₀, b₀} : Finset (Fin (n + k))) := by rw [← hsame]; simp
            simpa using this
          have hb1_in : b₁ = a₀ ∨ b₁ = b₀ := by
            have : b₁ ∈ ({a₀, b₀} : Finset (Fin (n + k))) := by rw [← hsame]; simp
            simpa using this
          have hfix0_v1 := (hT0_fix (vVer j₁)).mp hT0_v1
          rw [hv₁] at hfix0_v1
          rcases ha1_in with h1a | h1a <;> rcases hb1_in with h1b | h1b
          · exact absurd (h1a.trans h1b.symm) hab₁
          · rw [h1a, h1b] at hfix0_v1 hfix1
            simp [ebasis_same, ebasis_of_ne hab₀, ebasis_of_ne hab₀.symm] at hfix0_v1
            have hs1_eq : s₁ = -s₀ := by
              have hsq := sq_eq_one_of_abs_eq_one hs₀
              have : c₁ * (1 + s₀ * s₁) = 0 := by nlinarith
              have h1 : 1 + s₀ * s₁ = 0 := (mul_eq_zero.mp this).resolve_left hc₁
              calc s₁ = s₀ ^ 2 * s₁ := by rw [hsq, one_mul]
                _ = s₀ * (s₀ * s₁) := by ring
                _ = s₀ * (-1) := by rw [show s₀ * s₁ = -1 by linarith]
                _ = -s₀ := by ring
            rw [hs1_eq] at hfix1; linarith
          · rw [h1a, h1b] at hfix0_v1 hfix1
            simp [ebasis_same, ebasis_of_ne hab₀, ebasis_of_ne hab₀.symm] at hfix0_v1
            have hs1_eq : s₁ = -s₀ := by
              have : c₁ * (s₁ + s₀) = 0 := by nlinarith
              have h1 : s₁ + s₀ = 0 := (mul_eq_zero.mp this).resolve_left hc₁
              linarith
            rw [hs1_eq] at hfix1
            have hsq := sq_eq_one_of_abs_eq_one hs₀
            calc B (finAddEquiv n k (x, 0)) a₀
                = s₀ ^ 2 * B (finAddEquiv n k (x, 0)) a₀ := by rw [hsq, one_mul]
              _ = -s₀ * (-s₀ * B (finAddEquiv n k (x, 0)) a₀) := by ring
              _ = -s₀ * B (finAddEquiv n k (x, 0)) b₀ := by rw [← hfix1]
          · exact absurd (h1a.trans h1b.symm) hab₁
        have hba : B (finAddEquiv n k (x, 0)) a₀ = 0 := by linarith
        have hbb : B (finAddEquiv n k (x, 0)) b₀ = 0 := by
          rw [hba] at hfix0
          exact (mul_eq_zero.mp hfix0.symm).resolve_left (ne_zero_of_abs_eq_one hs₀)
        rw [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
      · intro y a ha
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        rw [hB_ver_expand y, Finset.sum_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, hall_supp j a ha.1 ha.2, mul_zero]
    · -- Disjoint case: IMPOSSIBLE!
      exfalso
      -- First, EVERY Tref j has support disjoint from {a₀, b₀} for j ≠ j₀ (via conjugation by swapVer j₁ j)
      have hall_disj : ∀ j : Fin k, j ≠ j₀ →
          Tref j (ebasis a₀ + s₀ • ebasis b₀) = ebasis a₀ + s₀ • ebasis b₀ := by
        intro j hj0
        -- Show vVer j vanishes at a₀ and b₀, wait: easier! Tref j commutes with Tref j₀ and is conjugate to Tref j₁ via swapVer j₁ j which commutes with Tref j₀!
        have hvj_zero : vVer j a₀ = 0 ∧ vVer j b₀ = 0 := by
          by_cases hj1 : j = j₁
          · subst hj1; rw [hv₁]
            have ha1 : a₀ ≠ a₁ ∧ a₀ ≠ b₁ := by
              have h := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a₀ {b₀})
              simpa [not_or] using h
            have hb1 : b₀ ≠ a₁ ∧ b₀ ≠ b₁ := by
              have h := Finset.disjoint_right.mp hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₀))
              simpa [not_or] using h
            exact ⟨by simp [ebasis_of_ne ha1.1, ebasis_of_ne ha1.2],
              by simp [ebasis_of_ne hb1.1, ebasis_of_ne hb1.2]⟩
          · -- S = B * swapVer j₁ j * A commutes with Tref j₀ -> preserves {a₀, b₀}
            let S : Frame (n + k) := B * swapVer j₁ j * A
            have hS_comm : ∀ x, S (Tref j₀ x) = Tref j₀ (S x) := by
              intro x
              change B (swapVer j₁ j (A (B (refVer j₀ (A x))))) = B (refVer j₀ (A (B (swapVer j₁ j (A x)))))
              rw [hAB, hAB]; congr 1; ext i
              obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
              cases s with
              | inl a =>
                rw [verSignedPermFrame_apply_inl, verSignedPermFrame_apply_inl,
                  verSignedPermFrame_apply_inl, verSignedPermFrame_apply_inl]
              | inr l =>
                rw [verSignedPermFrame_apply_inr, verSignedPermFrame_apply_inr,
                  verSignedPermFrame_apply_inr, verSignedPermFrame_apply_inr]
                have hsw0 : Equiv.swap j₁ j l = j₀ ↔ l = j₀ := by
                  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hj01 (Ne.symm hj0)]
                by_cases hl0 : l = j₀
                · subst hl0; simp [Equiv.swap_apply_of_ne_of_ne hj01 (Ne.symm hj0)]
                · have hne : Equiv.swap j₁ j l ≠ j₀ := fun h' => hl0 (hsw0.mp h')
                  simp [hl0, hne]
            rcases hT_sp _ (hswap_mem j₁ j) with ⟨σ, ε, hε, hS_eq⟩
            have hσ_in : ∀ d ∈ ({a₀, b₀} : Finset (Fin (n + k))), σ d ∈ ({a₀, b₀} : Finset (Fin (n + k))) := by
              intro d hd
              by_contra hout
              rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hout
              have hT_σd : Tref j₀ (ebasis (σ d)) = ebasis (σ d) := by
                ext q
                by_cases hqa : q = a₀
                · subst q; rw [(hT0_ab _).1, ebasis_of_ne (Ne.symm hout.2), ebasis_of_ne (Ne.symm hout.1), mul_zero]
                · by_cases hqb : q = b₀
                  · subst q; rw [(hT0_ab _).2, ebasis_of_ne (Ne.symm hout.1), ebasis_of_ne (Ne.symm hout.2), mul_zero]
                  · exact hT0_oth _ q hqa hqb
              have hS_σd : S (ebasis (σ d)) = ε d • ebasis d := by
                ext r; rw [hS_eq, Pi.smul_apply, smul_eq_mul, ebasis_apply, ebasis_apply]
                by_cases hr : r = d
                · subst hr; rw [if_pos rfl, if_pos rfl]
                · rw [if_neg (σ.injective.ne hr), if_neg hr, mul_zero, mul_zero]
              have h1 := hS_comm (ebasis (σ d))
              rw [hT_σd, hS_σd, map_smul] at h1
              have hTd : Tref j₀ (ebasis d) = ebasis d := by
                have := congrArg (fun z => (ε d)⁻¹ • z) h1.symm
                simpa [smul_smul, inv_mul_cancel₀ (ne_zero_of_abs_eq_one (hε d))] using this
              rw [Finset.mem_insert, Finset.mem_singleton] at hd
              rcases hd with hda | hdb
              · rw [hda] at hTd
                have := congr_fun hTd a₀
                rw [(hT0_ab _).1, ebasis_of_ne hab₀.symm, ebasis_same, mul_zero] at this
                exact zero_ne_one this
              · rw [hdb] at hTd
                have := congr_fun hTd b₀
                rw [(hT0_ab _).2, ebasis_of_ne hab₀, ebasis_same, mul_zero] at this
                exact zero_ne_one this
            have hvanish : ∀ d ∈ ({a₀, b₀} : Finset (Fin (n + k))), vVer j d = 0 := by
              intro d hd
              rw [← hconj_v j₁ j]; change S (vVer j₁) d = 0; rw [hS_eq, hv₁]
              have hmem := hσ_in d hd
              have hnot1 := Finset.disjoint_right.mp hdisj hmem
              rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot1
              simp [ebasis_of_ne hnot1.1, ebasis_of_ne hnot1.2]
            exact ⟨hvanish a₀ (by simp), hvanish b₀ (by simp)⟩
        -- Since Tref j x = x - c • vVer j and vVer j vanishes at a₀, b₀, we deduce Tref j fixes w!
        let w : Space (n + k) := ebasis a₀ + s₀ • ebasis b₀
        obtain ⟨c, hc⟩ := hTref_rank1 j w
        -- Actually check Tref j = B * refVer j * A; since Tref j is a signed permutation with -1-eigenvector vVer j:
        rcases hclass j with ⟨aj, cj, hcj, hvj, hfixj⟩ | ⟨aj, bj, sj, cj, habj, hsj, hcj, hvj, _, _, hfixj⟩
        · have ha0 : a₀ ≠ aj := fun h => by
            subst h; have := hvj_zero.1; rw [hvj] at this; simp [ebasis_same] at this; exact hcj this
          have hb0 : b₀ ≠ aj := fun h => by
            subst h; have := hvj_zero.2; rw [hvj] at this; simp [ebasis_same] at this; exact hcj this
          exact (hfixj w).mpr (by simp [w, ebasis_of_ne ha0.symm, ebasis_of_ne hb0.symm])
        · have ha_ne : aj ≠ a₀ ∧ aj ≠ b₀ := by
            constructor <;> intro h <;> subst h
            · have := hvj_zero.1; rw [hvj] at this; simp [ebasis_same, ebasis_of_ne habj] at this; exact hcj this
            · have := hvj_zero.2; rw [hvj] at this; simp [ebasis_same, ebasis_of_ne habj] at this; exact hcj this
          have hb_ne : bj ≠ a₀ ∧ bj ≠ b₀ := by
            constructor <;> intro h <;> subst h
            · have := hvj_zero.1; rw [hvj] at this; simp [ebasis_same, ebasis_of_ne habj.symm] at this
              rcases this with h | h
              · exact hcj h
              · exact ne_zero_of_abs_eq_one hsj h
            · have := hvj_zero.2; rw [hvj] at this; simp [ebasis_same, ebasis_of_ne habj.symm] at this
              rcases this with h | h
              · exact hcj h
              · exact ne_zero_of_abs_eq_one hsj h
          exact (hfixj w).mpr (by simp [w, ebasis_of_ne ha_ne.1, ebasis_of_ne ha_ne.2,
            ebasis_of_ne hb_ne.1, ebasis_of_ne hb_ne.2])
      -- Now w = ebasis a₀ + s₀ • ebasis b₀ is fixed by EVERY Tref j!
      let w : Space (n + k) := ebasis a₀ + s₀ • ebasis b₀
      have hw_fix_all : ∀ j : Fin k, Tref j w = w := by
        intro j
        by_cases hj0 : j = j₀
        · subst hj0
          refine (hT0_fix w).mpr ?_
          change w a₀ = s₀ * w b₀
          simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ebasis_same,
            ebasis_of_ne hab₀, ebasis_of_ne hab₀.symm, mul_zero, add_zero, zero_add, mul_one]
          rw [← sq, sq_eq_one_of_abs_eq_one hs₀]
        · exact hall_disj j hj0
      -- Therefore A w has zero vertical coordinates!
      have hAw_ver0 : ∀ j : Fin k, A w (finSumFinEquiv (Sum.inr j)) = 0 := by
        intro j
        have h1 : refVer j (A w) = A w := by
          have := congrArg A (hw_fix_all j)
          simpa [Tref, B] using this
        have h2 := congr_fun h1 (finSumFinEquiv (Sum.inr j))
        rw [href_apply, if_pos rfl] at h2
        linarith
      -- Hence swapVer j₀ j₁ fixes A w, so S₀₁ = B * swapVer j₀ j₁ * A fixes w!
      let S01 : Frame (n + k) := B * swapVer j₀ j₁ * A
      have hS01_w : S01 w = w := by
        change B (swapVer j₀ j₁ (A w)) = w
        have hsw : swapVer j₀ j₁ (A w) = A w := by
          ext i
          obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
          cases s with
          | inl a => exact verSignedPermFrame_apply_inl _ _ _ a
          | inr l =>
            rw [verSignedPermFrame_apply_inr]
            simp only [↓reduceIte, one_mul, hAw_ver0]
        rw [hsw]; exact hBA w
      -- YET S01 conjugates Tref j₀ to Tref j₁, so S01 w must satisfy Tref j₁ (S01 w) = ... wait:
      -- S01 maps {a₀, b₀} to {a₁, b₁} because S01 (vVer j₀) = vVer j₁!
      rcases hT_sp _ (hswap_mem j₀ j₁) with ⟨σ, ε, hε, hS_eq⟩
      have hS01_v : S01 (vVer j₀) = vVer j₁ := hconj_v j₀ j₁
      -- Look at coordinate a₀ of S01 w = w:
      have hwa0 : w a₀ = 1 := by simp [w, ebasis_same, ebasis_of_ne hab₀]
      have hSwa0 : ε a₀ * w (σ a₀) = 1 := by
        have := congr_fun hS01_w a₀; rw [hS_eq, hwa0] at this; exact this
      -- So σ a₀ ∈ {a₀, b₀}!
      have hσa0_in : σ a₀ = a₀ ∨ σ a₀ = b₀ := by
        by_contra hnot; rw [not_or] at hnot
        have : w (σ a₀) = 0 := by simp [w, ebasis_of_ne hnot.1, ebasis_of_ne hnot.2]
        rw [this, mul_zero] at hSwa0; exact zero_ne_one hSwa0
      -- Yet coordinate a₀ of S01 (vVer j₀) = vVer j₁ is 0 (since {a₀, b₀} ∩ {a₁, b₁} = ∅)!
      have hv1_a0 : vVer j₁ a₀ = 0 := by
        have hnot1 := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a₀ {b₀})
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot1
        rw [hv₁]; simp [ebasis_of_ne hnot1.1, ebasis_of_ne hnot1.2]
      have hSv0_a0 : ε a₀ * vVer j₀ (σ a₀) = 0 := by
        have := congr_fun hS01_v a₀; rw [hS_eq, hv1_a0] at this; exact this
      have hv0_σa0 : vVer j₀ (σ a₀) = 0 :=
        (mul_eq_zero.mp hSv0_a0).resolve_left (ne_zero_of_abs_eq_one (hε a₀))
      rcases hσa0_in with h | h
      · rw [h, hv₀] at hv0_σa0; simp [ebasis_same, ebasis_of_ne hab₀] at hv0_σa0; exact hc₀ hv0_σa0
      · rw [h, hv₀] at hv0_σa0; simp [ebasis_same, ebasis_of_ne hab₀.symm] at hv0_σa0
        rcases hv0_σa0 with h' | h'
        · exact hc₀ h'
        · exact ne_zero_of_abs_eq_one hs₀ h'

private lemma convexBody_image_cube {m : ℕ} (A : Frame m) : ConvexBody (A '' cube m) := by
  let h : Space m ≃ₜ Space m := A.toContinuousLinearEquiv.toHomeomorph
  have hcoe : (h : Space m → Space m) = A := by ext x; rfl
  refine ⟨?_, (Witnesses.cube_symmBody m).convex.linear_image A.toLinearMap, ?_⟩
  · rw [← hcoe]; exact (Witnesses.cube_symmBody m).compact.image h.continuous
  · rw [← hcoe, ← h.image_interior]; exact (Witnesses.cube_symmBody m).interiorNonempty.image h

private lemma tv_unif_le_one {m : ℕ} (K P : Set (Space m))
    (hK : ConvexBody K) (hP : ConvexBody P) :
    tv (unif K) (unif P) ≤ 1 := by
  rw [tv_unif_overlap hK hP]
  have h1 : 0 ≤ vol (K ∩ P) / max (vol K) (vol P) :=
    div_nonneg (measureReal_nonneg) (le_max_of_le_left hK.vol_pos.le)
  linarith

private lemma distCube_le_one_of_law {n : ℕ} {f : Density n}
    (hf : LogConcaveEntropy278.Law volume f) :
    LogConcaveEntropy278.distance volume (LogConcaveEntropy278.Cube.parallels n) f ≤ 1 := by
  have hmem : LogConcaveEntropy278.Cube.box n 1 ∈ LogConcaveEntropy278.Cube.parallels n :=
    ⟨LinearEquiv.refl ℝ _, by ext x; simp⟩
  have hle := LogConcaveEntropy278.distance_le hmem volume f
  have hQ : LogConcaveEntropy278.Law volume
      (LogConcaveEntropy278.uniform volume (LogConcaveEntropy278.Cube.box n 1)) := by
    rw [box_one_eq_cube]
    exact LogConcaveEntropy278.law_uniform (Witnesses.cube_symmBody n).compact.isClosed.measurableSet
      (Witnesses.cube_symmBody n).vol_pos
  have htv : LogConcaveEntropy278.tv volume f
      (LogConcaveEntropy278.uniform volume (LogConcaveEntropy278.Cube.box n 1)) ≤ 1 := by
    unfold LogConcaveEntropy278.tv
    have hint : (∫ x, |f x - LogConcaveEntropy278.uniform volume (LogConcaveEntropy278.Cube.box n 1) x|) ≤
        ∫ x, (f x + LogConcaveEntropy278.uniform volume (LogConcaveEntropy278.Cube.box n 1) x) := by
      refine integral_mono (hf.integrable.sub hQ.integrable).abs (hf.integrable.add hQ.integrable) fun x => ?_
      calc |f x - LogConcaveEntropy278.uniform volume (LogConcaveEntropy278.Cube.box n 1) x|
          ≤ |f x| + |LogConcaveEntropy278.uniform volume (LogConcaveEntropy278.Cube.box n 1) x| :=
            abs_sub _ _
        _ = f x + LogConcaveEntropy278.uniform volume (LogConcaveEntropy278.Cube.box n 1) x := by
            rw [abs_of_nonneg (hf.nonneg x), abs_of_nonneg (hQ.nonneg x)]
    rw [integral_add hf.integrable hQ.integrable, hf.mass, hQ.mass] at hint
    linarith
  exact hle.trans htv

private lemma cube_lift_reverse_distance :
    ∃ C_rev : ℝ, 0 < C_rev ∧
      ∀ (n k : ℕ), 1 ≤ n → 2 ≤ k →
      ∀ (r : Space n → ℝ),
        let K := LogConcaveEntropy278.Cube.region r k
        IsCompact K → Convex ℝ K → 0 < (volume.prod volume).real K →
        LogConcaveEntropy278.distance volume (LogConcaveEntropy278.Cube.parallels n)
          (LogConcaveEntropy278.Cube.horizontal r k) ≤
          C_rev * LogConcaveEntropy278.distance (volume.prod volume)
            (LogConcaveEntropy278.Cube.jointParallels n k)
            (LogConcaveEntropy278.Cube.joint r k) := by
  obtain ⟨δ₀, C_fit, hδ₀, hC_fit, hfit⟩ := GroupFit.theorem_9_1_proof.1
  let C_rev : ℝ := max C_fit (1 / δ₀)
  have hC_rev_pos : 0 < C_rev := lt_of_lt_of_le hC_fit (le_max_left _ _)
  refine ⟨C_rev, hC_rev_pos, fun n k hn hk r hcomp hconv hvol => ?_⟩
  let K := LogConcaveEntropy278.Cube.region r k
  let e := finAddEquiv n k
  have hK_body : ConvexBody (e '' K) := by
    have hcomp' : IsCompact (e '' K) := hcomp.image e.toContinuousLinearEquiv.continuous
    have hconv' : Convex ℝ (e '' K) := hconv.linear_image e.toLinearMap
    have hvol' : 0 < volume (e '' K) := by
      have hv : 0 < vol (e '' K) := by rw [finAddEquiv_vol]; exact hvol
      exact ENNReal.toReal_pos_iff.mp hv |>.1
    exact ⟨hcomp', hconv', (hconv'.addHaar_pos_iff_interior_nonempty).mp hvol'⟩
  -- Direct bound ≤ 1 for distance_parallels:
  have hdist_le1 : LogConcaveEntropy278.distance volume (LogConcaveEntropy278.Cube.parallels n)
      (LogConcaveEntropy278.Cube.horizontal r k) ≤ 1 := by
    have hmem : LogConcaveEntropy278.Cube.box n 1 ∈ LogConcaveEntropy278.Cube.parallels n :=
      ⟨LinearEquiv.refl ℝ _, by ext x; simp⟩
    have hle := LogConcaveEntropy278.distance_le hmem volume (LogConcaveEntropy278.Cube.horizontal r k)
    have hj_law := LogConcaveEntropy278.law_uniform hcomp.measurableSet hvol
    have hQ : LogConcaveEntropy278.Law volume
        (LogConcaveEntropy278.uniform volume (LogConcaveEntropy278.Cube.box n 1)) := by
      rw [box_one_eq_cube]
      exact LogConcaveEntropy278.law_uniform (Witnesses.cube_symmBody n).compact.isClosed.measurableSet
        (Witnesses.cube_symmBody n).vol_pos
    have hhor_nonneg : ∀ x, 0 ≤ LogConcaveEntropy278.Cube.horizontal r k x := by
      rw [← LogConcaveEntropy278.Cube.marginal_eq hcomp]
      exact fun x => integral_nonneg fun y => hj_law.nonneg (x, y)
    have hhor_int : Integrable (LogConcaveEntropy278.Cube.horizontal r k) volume := by
      rw [← LogConcaveEntropy278.Cube.marginal_eq hcomp]
      exact hj_law.integrable.integral_prod_left
    have hhor_mass : (∫ x, LogConcaveEntropy278.Cube.horizontal r k x) = 1 := by
      rw [← LogConcaveEntropy278.Cube.marginal_eq hcomp]
      have hprod := integral_prod (LogConcaveEntropy278.Cube.joint r k) hj_law.integrable
      have hmass : (∫ z, LogConcaveEntropy278.Cube.joint r k z ∂volume.prod volume) = 1 := hj_law.mass
      rw [hmass] at hprod
      exact hprod.symm
    have htv : LogConcaveEntropy278.tv volume (LogConcaveEntropy278.Cube.horizontal r k)
        (LogConcaveEntropy278.uniform volume (LogConcaveEntropy278.Cube.box n 1)) ≤ 1 := by
      unfold LogConcaveEntropy278.tv
      have hint : (∫ x, |LogConcaveEntropy278.Cube.horizontal r k x -
            LogConcaveEntropy278.uniform volume (LogConcaveEntropy278.Cube.box n 1) x|) ≤
          ∫ x, (LogConcaveEntropy278.Cube.horizontal r k x +
            LogConcaveEntropy278.uniform volume (LogConcaveEntropy278.Cube.box n 1) x) := by
        refine integral_mono (hhor_int.sub hQ.integrable).abs (hhor_int.add hQ.integrable) fun x => ?_
        calc _ ≤ |LogConcaveEntropy278.Cube.horizontal r k x| +
                |LogConcaveEntropy278.uniform volume (LogConcaveEntropy278.Cube.box n 1) x| := abs_sub _ _
          _ = _ := by rw [abs_of_nonneg (hhor_nonneg x), abs_of_nonneg (hQ.nonneg x)]
      rw [integral_add hhor_int hQ.integrable, hhor_mass, hQ.mass] at hint
      linarith
    exact hle.trans htv
  set d := LogConcaveEntropy278.distance (volume.prod volume)
    (LogConcaveEntropy278.Cube.jointParallels n k) (LogConcaveEntropy278.Cube.joint r k)
  rcases le_or_gt δ₀ d with hd_ge | hd_lt
  · calc LogConcaveEntropy278.distance volume (LogConcaveEntropy278.Cube.parallels n)
            (LogConcaveEntropy278.Cube.horizontal r k)
        ≤ 1 := hdist_le1
      _ = (1 / δ₀) * δ₀ := by field_simp
      _ ≤ C_rev * d := mul_le_mul (le_max_right _ _) hd_ge hδ₀.le hC_rev_pos.le
  · -- Small distance d < δ₀: apply GroupFit to μ = law (unif (e '' K)) and Γ = verSignedPermSubgroup n k!
    have hd_eq : d = distCube (unif (e '' K)) := distance_jointParallels_eq_distCube K
    rw [hd_eq] at hd_lt
    -- Check that law (unif (e '' K)) is a probability measure and invariant under verSignedPermSubgroup n k
    have hunif_nonneg : ∀ z, 0 ≤ unif (e '' K) z := fun z =>
      Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr hK_body.vol_pos.le) z
    have hunif_meas : Measurable (unif (e '' K)) :=
      measurable_const.indicator hK_body.compact.isClosed.measurableSet
    have hunif_int : Integrable (unif (e '' K)) volume :=
      (integrable_indicator_iff hK_body.compact.isClosed.measurableSet).mpr
        (integrableOn_const hK_body.compact.measure_lt_top.ne)
    have hunif_mass : (∫ z, unif (e '' K) z) = 1 := by
      unfold unif
      rw [integral_indicator_const _ hK_body.compact.isClosed.measurableSet, smul_eq_mul]
      exact mul_inv_cancel₀ hK_body.vol_pos.ne'
    have hprob : IsProbabilityMeasure (law (unif (e '' K))) := by
      constructor
      rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hunif_int (Eventually.of_forall hunif_nonneg),
        hunif_mass, ENNReal.ofReal_one]
    have hK_ver_inv : ∀ g ∈ verSignedPermSubgroup n k, g '' (e '' K) = e '' K := by
      rintro _ ⟨σ, b, rfl⟩
      have hmem : ∀ p : Space n × Space k, p ∈ K →
          (p.1, fun j => (if b j then (1 : ℝ) else -1) * p.2 (σ j)) ∈ K := by
        intro p hp j
        change |(if b j then (1 : ℝ) else -1) * p.2 (σ j)| ≤ r p.1
        rw [abs_mul]
        have h1 : |if b j then (1 : ℝ) else -1| = 1 := by cases h : b j <;> simp [h]
        rw [h1, one_mul]; exact hp (σ j)
      ext z
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        refine ⟨(p.1, fun j => (if b j then (1 : ℝ) else -1) * p.2 (σ j)), hmem p hp, ?_⟩
        simp [verSignedPermFrame, e]
      · rintro ⟨p, hp, rfl⟩
        let p' : Space n × Space k :=
          (p.1, fun j => (if b (σ.symm j) then (1 : ℝ) else -1) * p.2 (σ.symm j))
        have hp' : p' ∈ K := by
          intro j
          change |(if b (σ.symm j) then (1 : ℝ) else -1) * p.2 (σ.symm j)| ≤ r p.1
          rw [abs_mul]
          have h1 : |if b (σ.symm j) then (1 : ℝ) else -1| = 1 := by cases h : b (σ.symm j) <;> simp [h]
          rw [h1, one_mul]; exact hp (σ.symm j)
        refine ⟨e p', ⟨p', hp', rfl⟩, ?_⟩
        have hback : (p'.1, fun j => (if b j then (1 : ℝ) else -1) * p'.2 (σ j)) = p := by
          ext j
          · rfl
          · change (if b j then (1 : ℝ) else -1) *
              ((if b (σ.symm (σ j)) then (1 : ℝ) else -1) * p.2 (σ.symm (σ j))) = p.2 j
            rw [σ.symm_apply_apply]; cases h : b j <;> simp [h]
        simpa [verSignedPermFrame, e] using congrArg e hback
    have hμ_inv : ∀ g ∈ verSignedPermSubgroup n k,
        (law (unif (e '' K))).map g = law (unif (e '' K)) := by
      intro g hg
      have hgm : Measurable (g : Space (n + k) → Space (n + k)) :=
        g.toLinearMap.continuous_of_finiteDimensional.measurable
      have hg_det : |g.det.val| = 1 := by
        have hv1 := vol_image_frame g (e '' K)
        rw [hK_ver_inv g hg] at hv1
        have hpos := hK_body.vol_pos
        nlinarith
      have hunif_g : ∀ z, unif (e '' K) (g.symm z) = unif (e '' K) z := by
        intro z
        have h := unif_image_frame g (e '' K) z
        rw [hK_ver_inv g hg, hg_det, inv_one, one_mul] at h
        exact h.symm
      apply Measure.ext; intro S hS
      have hpre : MeasurableSet (g ⁻¹' S) := hS.preimage hgm
      rw [Measure.map_apply hgm hS, law, withDensity_apply _ hpre, withDensity_apply _ hS,
        ← lintegral_indicator hpre, ← lintegral_indicator hS]
      have hind1 : (g ⁻¹' S).indicator (fun y => ENNReal.ofReal (unif (e '' K) y)) =
          fun y => ENNReal.ofReal ((g ⁻¹' S).indicator (unif (e '' K)) y) := by
        ext y; by_cases hy : y ∈ g ⁻¹' S <;> simp [hy]
      have hind2 : S.indicator (fun z => ENNReal.ofReal (unif (e '' K) z)) =
          fun z => ENNReal.ofReal (S.indicator (unif (e '' K)) z) := by
        ext z; by_cases hz : z ∈ S <;> simp [hz]
      rw [hind1, hind2,
        ← ofReal_integral_eq_lintegral_ofReal (hunif_int.indicator hpre)
          (Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => hunif_nonneg _) _),
        ← ofReal_integral_eq_lintegral_ofReal (hunif_int.indicator hS)
          (Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => hunif_nonneg _) _)]
      congr 1
      have hcomp := integral_comp_symm g ((g ⁻¹' S).indicator (unif (e '' K)))
      rw [hg_det, one_mul] at hcomp
      rw [← hcomp]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      by_cases hz : z ∈ S
      · have hgz : g.symm z ∈ g ⁻¹' S := by simp [hz]
        rw [Set.indicator_of_mem hgz, Set.indicator_of_mem hz, hunif_g]
      · have hgz : g.symm z ∉ g ⁻¹' S := by simp [hz]
        rw [Set.indicator_of_notMem hgz, Set.indicator_of_notMem hz]
    -- Show LHS ≤ C_fit * (d + η) for every η > 0 with d + η ≤ δ₀
    have hle_eps : ∀ η : ℝ, 0 < η → d + η ≤ δ₀ →
        LogConcaveEntropy278.distance volume (LogConcaveEntropy278.Cube.parallels n)
          (LogConcaveEntropy278.Cube.horizontal r k) ≤ C_fit * (d + η) := by
      intro η hη hη_le
      have hex : ∃ A : Frame (n + k),
          tv (unif (e '' K)) (unif (A '' cube (n + k))) < d + η := by
        have hdd : distCube (unif (e '' K)) < d + η := by
          rw [← hd_eq]; linarith
        exact exists_lt_of_ciInf_lt hdd
      rcases hex with ⟨A, hA_lt⟩
      have hA_body : ConvexBody (A '' cube (n + k)) := convexBody_image_cube A
      have htv_eq : tvMeas (law (unif (e '' K))) (law (unif (A '' cube (n + k)))) =
          tv (unif (e '' K)) (unif (A '' cube (n + k))) := by
        apply tvMeas_law_eq_tv hunif_nonneg
          (fun z => Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr hA_body.vol_pos.le) z)
          hunif_meas (measurable_const.indicator hA_body.compact.isClosed.measurableSet)
          hunif_int ((integrable_indicator_iff hA_body.compact.isClosed.measurableSet).mpr
            (integrableOn_const hA_body.compact.measure_lt_top.ne))
          hunif_mass
          (by change (∫ z, (A '' cube (n + k)).indicator (fun _ => (vol (A '' cube (n + k)))⁻¹) z) = 1
              rw [integral_indicator_const _ hA_body.compact.isClosed.measurableSet, smul_eq_mul]
              exact mul_inv_cancel₀ hA_body.vol_pos.ne')
      have hd_nonneg : 0 ≤ d := by
        rw [hd_eq]
        exact Real.iInf_nonneg fun A' => div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)
      obtain ⟨P', hP'_par, hP'_inv, hP'_tv⟩ :=
        hfit (n + k) (by omega) (law (unif (e '' K))) (verSignedPermSubgroup n k) hμ_inv
          (d + η) (by linarith) hη_le (A '' cube (n + k)) ⟨A, rfl⟩ (by rw [htv_eq]; exact hA_lt.le)
      obtain ⟨P_hor, P_ver, hP_hor, hP_ver, hP'_prod⟩ :=
        verInv_parallelotope_is_product hk hP'_par hP'_inv
      have hP'_img : e '' (P_hor ×ˢ P_ver) = P' := by
        rw [← hP'_prod, Set.image_preimage_eq _ e.surjective]
      have hP'_body : ConvexBody P' := by
        rcases hP'_par with ⟨A', rfl⟩; exact convexBody_image_cube A'
      have htv'_eq : tvMeas (law (unif (e '' K))) (law (unif P')) =
          tv (unif (e '' K)) (unif P') := by
        apply tvMeas_law_eq_tv hunif_nonneg
          (fun z => Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr hP'_body.vol_pos.le) z)
          hunif_meas (measurable_const.indicator hP'_body.compact.isClosed.measurableSet)
          hunif_int ((integrable_indicator_iff hP'_body.compact.isClosed.measurableSet).mpr
            (integrableOn_const hP'_body.compact.measure_lt_top.ne))
          hunif_mass
          (by change (∫ z, P'.indicator (fun _ => (vol P')⁻¹) z) = 1
              rw [integral_indicator_const _ hP'_body.compact.isClosed.measurableSet, smul_eq_mul]
              exact mul_inv_cancel₀ hP'_body.vol_pos.ne')
      rw [htv'_eq, ← hP'_img, finAddEquiv_tv] at hP'_tv
      have hRef_n := LogConcaveEntropy278.Cube.parallel_references n
      have hRef_k := LogConcaveEntropy278.Cube.parallel_references k
      have hj_law := LogConcaveEntropy278.law_uniform hcomp.measurableSet hvol
      calc LogConcaveEntropy278.distance volume (LogConcaveEntropy278.Cube.parallels n)
              (LogConcaveEntropy278.Cube.horizontal r k)
          = LogConcaveEntropy278.distance volume (LogConcaveEntropy278.Cube.parallels n)
              (LogConcaveEntropy278.marginal volume (LogConcaveEntropy278.Cube.joint r k)) := by
            rw [LogConcaveEntropy278.Cube.marginal_eq hcomp]
        _ ≤ LogConcaveEntropy278.tv volume
              (LogConcaveEntropy278.marginal volume (LogConcaveEntropy278.Cube.joint r k))
              (LogConcaveEntropy278.uniform volume P_hor) :=
            LogConcaveEntropy278.distance_le hP_hor _ _
        _ ≤ LogConcaveEntropy278.tv (volume.prod volume)
              (LogConcaveEntropy278.Cube.joint r k)
              (LogConcaveEntropy278.uniform (volume.prod volume) (P_hor ×ˢ P_ver)) :=
            LogConcaveEntropy278.tv_marginal_uniform_le hj_law.integrable
              (hRef_n.measurable P_hor hP_hor) (hRef_n.positive P_hor hP_hor)
              (hRef_k.measurable P_ver hP_ver) (hRef_k.positive P_ver hP_ver)
        _ ≤ C_fit * (d + η) := hP'_tv
    have hle_Cfit : LogConcaveEntropy278.distance volume (LogConcaveEntropy278.Cube.parallels n)
        (LogConcaveEntropy278.Cube.horizontal r k) ≤ C_fit * d := by
      by_contra hgt; push Not at hgt
      set gap_val := LogConcaveEntropy278.distance volume (LogConcaveEntropy278.Cube.parallels n)
        (LogConcaveEntropy278.Cube.horizontal r k) - C_fit * d
      have hgap_pos : 0 < gap_val := by linarith
      let η : ℝ := min ((δ₀ - d) / 2) (gap_val / (2 * C_fit))
      have hη_pos : 0 < η := lt_min (by linarith [distance_jointParallels_eq_distCube K]) (by positivity)
      have hη_le : d + η ≤ δ₀ := by
        have : η ≤ (δ₀ - d) / 2 := min_le_left _ _
        linarith [distance_jointParallels_eq_distCube K]
      have h1 := hle_eps η hη_pos hη_le
      have h2 : C_fit * η ≤ gap_val / 2 := by
        have hle' : η ≤ gap_val / (2 * C_fit) := min_le_right _ _
        have := mul_le_mul_of_nonneg_left hle' hC_fit.le
        have hsimp : C_fit * (gap_val / (2 * C_fit)) = gap_val / 2 := by field_simp
        linarith
      linarith
    have hd_nonneg : 0 ≤ d := by
      rw [hd_eq]
      exact Real.iInf_nonneg fun A => div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)
    exact hle_Cfit.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd_nonneg)

/-!
# Section 5: Theorem 1.1 (`th:law`)
-/

/-- **Theorem 1.1 (`th:law`, §10).**
Proved from `theorem_1_2_proof`, `theorem_9_1_proof`, Lemma 10.1 (`lem:lift`), and the
Fradelizi–Marín Sola cube lift `K_N = {(x, y) : V(x)/N + ‖y‖_∞ ≤ 1}` (`N ≥ 2`) with
dominated convergence. -/
theorem theorem_1_1_proof (hG : Inputs.Goel278G) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (f : Density n), EvenLogConcave f → distCube f ≤ δ →
        c * distCube f ≤ gap f ∧ (gap f = 0 ↔ uniformImage f) := by
  obtain ⟨c_body, δ_body, hc_body, hδ_body, hbody⟩ := RowFitBody.theorem_1_2_proof hG
  obtain ⟨C_rev, hC_rev, hrev⟩ := cube_lift_reverse_distance
  refine ⟨c_body / C_rev, δ_body / 2, div_pos hc_body hC_rev, by linarith, ?_⟩
  intro n hn f hf hdist
  obtain ⟨f_usc, hf_usc_ae, hf_usc_even, hf_usc_law⟩ := exists_logLaw_ae_eq hf
  obtain ⟨hpeak_pos, hpeak_le⟩ := hf_usc_law.peak_zero hf_usc_even
  have hdist_f_usc : LogConcaveEntropy278.distance volume (LogConcaveEntropy278.Cube.parallels n) f_usc < δ_body := by
    rw [distance_parallels_eq_distCube, distCube_congr_ae hf_usc_ae]
    linarith
  have hlow : c_body / C_rev * distCube f ≤ gap f := by
    rw [← distCube_congr_ae hf_usc_ae, ← distance_parallels_eq_distCube f_usc,
      ← gap_congr_ae hf_usc_ae, ← cubeGap_eq_gap_of_even hf_usc_law hf_usc_even]
    refine LogConcaveEntropy278.Cube.transfer_lower_bound hf_usc_law hpeak_pos hpeak_le
      hc_body hC_rev hdist_f_usc ?_ ?_
    · intro k hk
      dsimp only
      intro hcomp hconv hvol
      exact hrev n k hn hk (LogConcaveEntropy278.Cube.roof f_usc (f_usc 0) k) hcomp hconv hvol
    · intro k hk
      dsimp only
      intro hcomp hconv hvol hd_le
      have hsymm := LogConcaveEntropy278.Cube.region_symmetric hf_usc_even (f_usc 0) k
      have hSB := finAddEquiv_symmBody hcomp hconv hvol hsymm
      change LogConcaveEntropy278.distance (volume.prod volume)
        (LogConcaveEntropy278.Cube.jointParallels n k)
        (LogConcaveEntropy278.uniform (volume.prod volume)
          (LogConcaveEntropy278.Cube.region (LogConcaveEntropy278.Cube.roof f_usc (f_usc 0) k) k)) ≤ δ_body at hd_le
      rw [distance_jointParallels_eq_distCube] at hd_le
      change c_body * LogConcaveEntropy278.distance (volume.prod volume)
        (LogConcaveEntropy278.Cube.jointParallels n k)
        (LogConcaveEntropy278.uniform (volume.prod volume)
          (LogConcaveEntropy278.Cube.region (LogConcaveEntropy278.Cube.roof f_usc (f_usc 0) k) k)) ≤
        LogConcaveEntropy278.jointGap
          (LogConcaveEntropy278.uniform (volume.prod volume)
            (LogConcaveEntropy278.Cube.region (LogConcaveEntropy278.Cube.roof f_usc (f_usc 0) k) k))
      rw [distance_jointParallels_eq_distCube, finAddEquiv_jointGap_eq_gap]
      exact (hbody (n + k) (by omega) _ hSB hd_le).2.1
  refine ⟨hlow, ?_⟩
  constructor
  · intro hgap0
    have hd_nonneg : 0 ≤ distCube f :=
      Real.iInf_nonneg fun A => div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)
    have hd0 : distCube f = 0 := by
      have hpos : 0 < c_body / C_rev := div_pos hc_body hC_rev
      nlinarith
    exact (RowFitBody.distCube_eq_zero_iff_uniformImage hn hf).mp hd0
  · rintro ⟨A, hA_ae⟩
    rw [gap_congr_ae hA_ae]
    have hpush : unif (A '' cube n) = fun x => |A.det.val|⁻¹ * unif (cube n) (A.symm x) := by
      funext x; exact unif_image_frame A (cube n) x
    have hK := Witnesses.cube_symmBody n
    have hlog_int : Integrable (fun x => unif (cube n) x * Real.log (unif (cube n) x)) := by
      have hlog : (fun x => unif (cube n) x * Real.log (unif (cube n) x)) =
          (cube n).indicator (fun _ => (vol (cube n))⁻¹ * Real.log (vol (cube n))⁻¹) := by
        ext x; by_cases hx : x ∈ cube n <;> simp [unif, hx]
      rw [hlog]
      exact (integrable_indicator_iff hK.compact.isClosed.measurableSet).mpr
        (integrableOn_const hK.compact.measure_lt_top.ne)
    have hmom_int : ∀ i j : Fin n, Integrable (fun x => x i * x j * unif (cube n) x) := by
      intro i j
      have hsq : (fun x => x i * x j * unif (cube n) x) =
          (cube n).indicator (fun x => x i * x j * (vol (cube n))⁻¹) := by
        ext x; by_cases hx : x ∈ cube n <;> simp [unif, hx]
      rw [hsq]
      exact (integrable_indicator_iff hK.compact.isClosed.measurableSet).mpr
        (((continuous_apply i).mul (continuous_apply j) |>.mul continuous_const).continuousOn.integrableOn_compact hK.compact)
    have hdet_pos : 0 < (cov (unif (cube n))).det := by
      rw [cov_cube, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      positivity
    rw [hpush, linear_gap A (unif (cube n)) hK.evenLogConcave hlog_int hmom_int hdet_pos, gap_cube]

/-!
# Section 6: Corollary 10.2 (Block-Sign-Invariant Version)
-/

private def blockSignSubgroup {n : ℕ} (B : Finpartition (Finset.univ : Finset (Fin n))) :
    Subgroup (Frame n) where
  carrier := {g : Frame n | ∃ s : Fin n → Bool,
    (∀ b ∈ B.parts, ∀ i ∈ b, ∀ j ∈ b, s i = s j) ∧
    ∀ (x : Space n) (i : Fin n), g x i = (if s i then (-1 : ℝ) else 1) * x i}
  one_mem' := ⟨fun _ => false, fun _ _ _ _ _ _ => rfl, fun x i => by simp⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨s₁, hs₁, hg₁⟩ ⟨s₂, hs₂, hg₂⟩
    refine ⟨fun i => xor (s₁ i) (s₂ i), fun b hb i hi j hj => ?_, ?_⟩
    · dsimp only; rw [hs₁ b hb i hi j hj, hs₂ b hb i hi j hj]
    · intro x i
      change g₁ (g₂ x) i = _
      rw [hg₁, hg₂]
      cases h1 : s₁ i <;> cases h2 : s₂ i <;> simp [h1, h2]
  inv_mem' := by
    rintro g ⟨s, hs, hg⟩
    refine ⟨s, hs, fun x i => ?_⟩
    have h1 := hg (g⁻¹ x) i
    change g (g.symm x) i = _ at h1
    rw [g.apply_symm_apply] at h1
    cases hsi : s i
    · simp [hsi] at h1 ⊢; exact h1.symm
    · simp [hsi] at h1 ⊢; linarith

private instance blockSignSubgroup_finite {n : ℕ}
    (B : Finpartition (Finset.univ : Finset (Fin n))) : Finite (blockSignSubgroup B) := by
  let f : blockSignSubgroup B → (Fin n → Bool) := fun g => Classical.choose g.2
  have hf_inj : Function.Injective f := by
    intro g₁ g₂ heq
    have h1 := (Classical.choose_spec g₁.2).2
    have h2 := (Classical.choose_spec g₂.2).2
    apply Subtype.ext; ext x i
    rw [h1, h2]
    have hs : Classical.choose g₁.2 i = Classical.choose g₂.2 i := congr_fun heq i
    rw [hs]
  exact Finite.of_injective f hf_inj

private lemma blockNegFrame_mem_blockSignSubgroup {n : ℕ}
    (B : Finpartition (Finset.univ : Finset (Fin n))) {b : Finset (Fin n)} (hb : b ∈ B.parts) :
    blockNegFrame b ∈ blockSignSubgroup B := by
  classical
  refine ⟨fun i => decide (i ∈ b), ?_, fun x i => ?_⟩
  · intro b' hb' i hi j hj
    by_cases heq : b' = b
    · subst heq; simp [hi, hj]
    · have hdisj := B.supIndep.pairwiseDisjoint hb' hb heq
      have hni : i ∉ b := Finset.disjoint_left.mp hdisj hi
      have hnj : j ∉ b := Finset.disjoint_left.mp hdisj hj
      simp [hni, hnj]
  · change (if i ∈ b then -x i else x i) = (if decide (i ∈ b) then (-1 : ℝ) else 1) * x i
    by_cases hi : i ∈ b <;> simp [hi]

private lemma blockNegFrame_signedPerm {n : ℕ} (b : Finset (Fin n)) :
    signedPermutation (blockNegFrame b) := by
  classical
  refine ⟨Equiv.refl _, fun i => if i ∈ b then -1 else 1, fun i => ?_, fun x i => ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · change (if i ∈ b then -x i else x i) = (if i ∈ b then (-1 : ℝ) else 1) * x i
    split_ifs <;> ring

private lemma map_frame_law {m : ℕ} (B : Frame m) (f g : Density m)
    (hfg : ∀ x : Space m, g x = |B.det.val|⁻¹ * f (B.symm x))
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hfi : Integrable f) (hgi : Integrable g) :
    (law f).map B = law g := by
  have hBm : Measurable (B : Space m → Space m) := B.toLinearMap.continuous_of_finiteDimensional.measurable
  apply Measure.ext
  intro S hS
  have hpre : MeasurableSet (B ⁻¹' S) := hS.preimage hBm
  rw [Measure.map_apply hBm hS, law, law,
    withDensity_apply _ hpre, withDensity_apply _ hS,
    ← MeasureTheory.lintegral_indicator hpre, ← MeasureTheory.lintegral_indicator hS]
  have hind1 : (B ⁻¹' S).indicator (fun y => ENNReal.ofReal (f y)) =
      fun y => ENNReal.ofReal ((B ⁻¹' S).indicator f y) := by
    ext y
    by_cases hy : y ∈ B ⁻¹' S
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, ENNReal.ofReal_zero]
  have hind2 : S.indicator (fun x => ENNReal.ofReal (g x)) =
      fun x => ENNReal.ofReal (S.indicator g x) := by
    ext x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
  rw [hind1, hind2,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hfi.indicator hpre)
      (Eventually.of_forall fun y => Set.indicator_nonneg (fun _ _ => hf0 _) y),
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hgi.indicator hS)
      (Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => hg0 _) x)]
  congr 1
  have hpt : ∀ x : Space m, S.indicator g x = |B.det.val|⁻¹ * (B ⁻¹' S).indicator f (B.symm x) := by
    intro x
    by_cases hx : x ∈ S
    · have hbx : B.symm x ∈ B ⁻¹' S := by
        rw [Set.mem_preimage, B.apply_symm_apply]; exact hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hbx, hfg x]
    · have hbx : B.symm x ∉ B ⁻¹' S := by
        rw [Set.mem_preimage, B.apply_symm_apply]; exact hx
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hbx, mul_zero]
  have hint_eq : (∫ x, S.indicator g x) =
      ∫ x, |B.det.val|⁻¹ * (B ⁻¹' S).indicator f (B.symm x) := by
    congr 1; ext x; exact hpt x
  rw [hint_eq, MeasureTheory.integral_const_mul,
    integral_comp_symm B ((B ⁻¹' S).indicator f), ← mul_assoc,
    inv_mul_cancel₀ (abs_pos.mpr B.det.ne_zero).ne', one_mul]

private lemma measurable_blockNeg {n : ℕ} (b : Finset (Fin n)) :
    Measurable (blockNeg b) := by
  refine measurable_pi_lambda (fun i => ?_)
  by_cases hi : i ∈ b
  · simpa only [blockNeg, ite_eq_left hi, Pi.neg_def] using ((measurable_pi_apply i : Measurable (fun x : Space n => x i))).neg
  · simpa only [blockNeg, ite_eq_right hi] using ((measurable_pi_apply i : Measurable (fun x : Space n => x i)))

private lemma blockSignSubgroup_preserves_law {n : ℕ}
    (B : Finpartition (Finset.univ : Finset (Fin n))) (μ : Measure (Space n))
    (hB : ∀ b ∈ B.parts, μ.map (blockNeg b) = μ)
    {g : Frame n} (hg : g ∈ blockSignSubgroup B) : μ.map g = μ := by
  classical
  rcases hg with ⟨s, hs, hg_eq⟩
  -- Express g as a finite product of blockNeg b over those b ∈ B.parts where s is true on b!
  let T : Finset (Finset (Fin n)) := B.parts.filter fun b => ∃ i ∈ b, s i = true
  have hstep : ∀ (U : Finset (Finset (Fin n))), U ⊆ B.parts →
      μ.map (fun x : Space n => fun i => if ∃ b ∈ U, i ∈ b then -x i else x i) = μ := by
    intro U hU
    induction U using Finset.induction_on with
    | empty => simp [id_def]
    | @insert b₀ U' hb₀ ih =>
      have hb₀_mem : b₀ ∈ B.parts := hU (Finset.mem_insert_self b₀ U')
      have hU'_sub : U' ⊆ B.parts := fun b hb => hU (Finset.mem_insert_of_mem hb)
      let F := fun x : Space n => fun i => if ∃ b ∈ U', i ∈ b then -x i else x i
      have hm : Measurable F := by
        refine measurable_pi_lambda (fun i => ?_)
        by_cases hi : ∃ b ∈ U', i ∈ b
        · simpa only [F, ite_eq_left hi, Pi.neg_def] using ((measurable_pi_apply i : Measurable (fun x : Space n => x i))).neg
        · simpa only [F, ite_eq_right hi] using ((measurable_pi_apply i : Measurable (fun x : Space n => x i)))
      have heq : (fun x : Space n => fun i => if ∃ b ∈ insert b₀ U', i ∈ b then -x i else x i) =
          blockNeg b₀ ∘ F := by
        funext x
        dsimp only [Function.comp, F]
        ext i
        unfold blockNeg
        by_cases hi₀ : i ∈ b₀
        · have hnot : ¬∃ b ∈ U', i ∈ b := by
            rintro ⟨b, hbU', hib⟩
            have hne : b ≠ b₀ := fun h => hb₀ (h ▸ hbU')
            exact Finset.disjoint_left.mp (B.supIndep.pairwiseDisjoint (hU'_sub hbU') hb₀_mem hne) hib hi₀
          have h1 : ∃ b ∈ insert b₀ U', i ∈ b := ⟨b₀, Finset.mem_insert_self _ _, hi₀⟩
          simp [h1, hi₀, hnot]
        · have hiff : (∃ b ∈ insert b₀ U', i ∈ b) ↔ (∃ b ∈ U', i ∈ b) := by
            simp [hi₀]
          by_cases h' : ∃ b ∈ U', i ∈ b
          · simp [hi₀, h', hiff.mpr h']
          · simp [hi₀, h', mt hiff.mp h']
      rw [heq, ← Measure.map_map (measurable_blockNeg b₀) hm, show μ.map F = μ from ih hU'_sub, hB b₀ hb₀_mem]
  have hgx : (g : Space n → Space n) = (fun x : Space n => fun i => if ∃ b ∈ T, i ∈ b then -x i else x i) := by
    funext x
    ext i
    rw [hg_eq]
    obtain ⟨b, hb, hib⟩ := B.exists_mem (Finset.mem_univ i)
    by_cases hsi : s i = true
    · have hbT : b ∈ T := Finset.mem_filter.mpr ⟨hb, i, hib, hsi⟩
      rw [if_pos hsi, if_pos ⟨b, hbT, hib⟩]; ring
    · have hnot : ¬∃ b' ∈ T, i ∈ b' := by
        rintro ⟨b', hb'T, hib'⟩
        rcases Finset.mem_filter.mp hb'T with ⟨hb', j, hjb', hsj⟩
        have hbb' : b' = b := by
          by_contra hne
          exact Finset.disjoint_left.mp (B.supIndep.pairwiseDisjoint hb' hb hne) hib' hib
        subst hbb'
        exact hsi ((hs b' hb' i hib' j hjb').trans hsj)
      rw [if_neg hsi, if_neg hnot, one_mul]
  rw [hgx]
  exact hstep T (Finset.filter_subset _ _)

private lemma block_invariance_frame {n : ℕ}
    (B : Finpartition (Finset.univ : Finset (Fin n))) (μ : Measure (Space n))
    (hB : ∀ b ∈ B.parts, μ.map (blockNeg b) = μ)
    (A : Frame n) (hA : BlockDiagFrame B A) {g : Frame n} (hg : g ∈ blockSignSubgroup B) :
    (μ.map A).map g = μ.map A := by
  refine blockSignSubgroup_preserves_law B (μ.map A) ?_ hg
  intro b hb
  have hm : Measurable (A : Space n → Space n) :=
    A.toLinearMap.continuous_of_finiteDimensional.measurable
  have hcomm : blockNeg b ∘ A = A ∘ blockNeg b := funext fun x => (hA b hb x).symm
  rw [Measure.map_map (measurable_blockNeg b) hm, hcomm,
    ← Measure.map_map hm (measurable_blockNeg b), hB b hb]

private lemma sqNorm_linear_le {m : ℕ} (L : Space m →ₗ[ℝ] Space m) (x : Space m) :
    sqNorm (L x) ≤ (rowNormSum (LinearMap.toMatrix' L)) ^ 2 * sqNorm x := by
  let M : Mat m := LinearMap.toMatrix' L
  have hrow : ∀ i : Fin m, (L x i) ^ 2 ≤ (∑ j : Fin m, (M i j) ^ 2) * sqNorm x := by
    intro i
    have hLx : L x i = ∑ j : Fin m, M i j * x j := by
      have h := congr_fun (LinearMap.toMatrix'_mulVec L x) i
      simpa [M, Matrix.mulVec, dotProduct] using h.symm
    rw [hLx]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) x
  have hsum_sq : ∑ i : Fin m, (∑ j : Fin m, (M i j) ^ 2) ≤ (rowNormSum M) ^ 2 := by
    have hrew : (∑ i : Fin m, ∑ j : Fin m, (M i j) ^ 2) =
        ∑ i : Fin m, (Real.sqrt (∑ j : Fin m, (M i j) ^ 2)) ^ 2 :=
      Finset.sum_congr rfl fun i _ => (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    rw [hrew]
    have aux : ∀ (s : Finset (Fin m)) (g : Fin m → ℝ), (∀ i ∈ s, 0 ≤ g i) →
        ∑ i ∈ s, (g i) ^ 2 ≤ (∑ i ∈ s, g i) ^ 2 := by
      classical
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat]
        have ha := hg a (Finset.mem_insert_self a t)
        have ht : 0 ≤ ∑ i ∈ t, g i := Finset.sum_nonneg fun i hi => hg i (Finset.mem_insert_of_mem hi)
        nlinarith [ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]
    exact aux Finset.univ _ fun _ _ => Real.sqrt_nonneg _
  calc sqNorm (L x) ≤ ∑ i : Fin m, (∑ j : Fin m, (M i j) ^ 2) * sqNorm x :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = (∑ i : Fin m, ∑ j : Fin m, (M i j) ^ 2) * sqNorm x := (Finset.sum_mul _ _ _).symm
    _ ≤ (rowNormSum M) ^ 2 * sqNorm x :=
        mul_le_mul_of_nonneg_right hsum_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma rowNormSum_mul_signedPerm {m : ℕ} (L : Space m →ₗ[ℝ] Space m) {S : Frame m}
    (hS : signedPermutation S) :
    rowNormSum (LinearMap.toMatrix' (L.comp S.toLinearMap)) = rowNormSum (LinearMap.toMatrix' L) := by
  rcases hS with ⟨σ, ε, hε, hS_eq⟩
  unfold rowNormSum
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hS_eb : ∀ j : Fin m, S (ebasis j) = ε (σ.symm j) • ebasis (σ.symm j) := by
    intro j; ext k; rw [hS_eq, Pi.smul_apply, smul_eq_mul, ebasis_apply, ebasis_apply]
    by_cases hk : k = σ.symm j
    · subst hk; rw [if_pos (σ.apply_symm_apply j), if_pos rfl]
    · have hne : σ k ≠ j := fun h => hk (by calc k = σ.symm (σ k) := (σ.symm_apply_apply k).symm
        _ = σ.symm j := by rw [h])
      rw [if_neg hne, if_neg hk, mul_zero, mul_zero]
  have hentry : ∀ j : Fin m,
      (LinearMap.toMatrix' (L.comp S.toLinearMap) i j) ^ 2 =
        (LinearMap.toMatrix' L i (σ.symm j)) ^ 2 := by
    intro j
    rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply, LinearMap.comp_apply]
    change (L (S (ebasis j)) i) ^ 2 = (L (ebasis (σ.symm j)) i) ^ 2
    rw [hS_eb j, map_smul, Pi.smul_apply, smul_eq_mul, mul_pow, sq_eq_one_of_abs_eq_one (hε _), one_mul]
  simp_rw [hentry]
  exact Equiv.sum_comp σ.symm fun k => (LinearMap.toMatrix' L i k) ^ 2

private lemma sqNorm_add_le {m : ℕ} (x y : Space m) :
    sqNorm (x + y) ≤ 2 * sqNorm x + 2 * sqNorm y := by
  have h : ∀ i : Fin m, (x i + y i) ^ 2 ≤ 2 * (x i) ^ 2 + 2 * (y i) ^ 2 := fun i => by
    nlinarith [sq_nonneg (x i - y i)]
  calc sqNorm (x + y) ≤ ∑ i : Fin m, (2 * (x i) ^ 2 + 2 * (y i) ^ 2) :=
        Finset.sum_le_sum fun i _ => h i
    _ = 2 * sqNorm x + 2 * sqNorm y := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl

private lemma sqNorm_sub_le {m : ℕ} (x y : Space m) :
    sqNorm (x - y) ≤ 2 * sqNorm x + 2 * sqNorm y := by
  have h : ∀ i : Fin m, (x i - y i) ^ 2 ≤ 2 * (x i) ^ 2 + 2 * (y i) ^ 2 := fun i => by
    nlinarith [sq_nonneg (x i + y i)]
  calc sqNorm (x - y) ≤ ∑ i : Fin m, (2 * (x i) ^ 2 + 2 * (y i) ^ 2) :=
        Finset.sum_le_sum fun i _ => h i
    _ = 2 * sqNorm x + 2 * sqNorm y := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl

private lemma sqNorm_ebasis {m : ℕ} (j : Fin m) : sqNorm (ebasis j) = 1 := by
  unfold sqNorm
  rw [Finset.sum_eq_single j]
  · rw [ebasis_same]; norm_num
  · intro i _ hij; rw [ebasis_of_ne hij]; norm_num
  · intro hm; exact absurd (Finset.mem_univ j) hm

private lemma blockDiag_of_close_to_id {n : ℕ}
    (B : Finpartition (Finset.univ : Finset (Fin n))) (M : Frame n)
    (hclose : rowNormSum (LinearMap.toMatrix' (M.toLinearMap - LinearMap.id)) ≤ 1 / 16)
    (hinv : ∀ b ∈ B.parts, blockNegFrame b '' (M '' cube n) = M '' cube n) :
    BlockDiagFrame B M := by
  have hM_diff : ∀ x : Space n, sqNorm (M x - x) ≤ (1 / 16 : ℝ) ^ 2 * sqNorm x := by
    intro x
    have h1 := sqNorm_linear_le (M.toLinearMap - LinearMap.id) x
    have hsq : (rowNormSum (LinearMap.toMatrix' (M.toLinearMap - LinearMap.id))) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      have h0 : 0 ≤ rowNormSum (LinearMap.toMatrix' (M.toLinearMap - LinearMap.id)) :=
        Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hMinv_diff : ∀ y : Space n, sqNorm (M.symm y - y) ≤ (1 / 8 : ℝ) ^ 2 * sqNorm y := by
    intro y
    let x := M.symm y
    have hMx : M x = y := M.apply_symm_apply y
    have hdiff : x - y = -(M x - x) := by rw [hMx]; ext i; change x i - y i = -(y i - x i); ring
    have hsq_neg : sqNorm (x - y) = sqNorm (M x - x) := by
      rw [hdiff]; unfold sqNorm; exact Finset.sum_congr rfl fun i _ => by change (-_) ^ 2 = _; ring
    have hsq_x : sqNorm x ≤ 2 * sqNorm y + 2 * sqNorm (x - y) := by
      have : x = y + (x - y) := by ext i; change x i = y i + (x i - y i); ring
      conv_lhs => rw [this]
      exact sqNorm_add_le y (x - y)
    have h1 := hM_diff x
    rw [← hsq_neg] at h1
    have hy0 : 0 ≤ sqNorm y := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  intro b hb
  let R : Frame n := blockNegFrame b
  let T : Frame n := M⁻¹ * R * M
  have hT_sp : signedPermutation T := by
    apply signedPermutation_of_preserves_cube
    have h1 : T '' cube n = (M⁻¹ : Frame n) '' (R '' (M '' cube n)) := by
      ext z
      simp only [T, Set.mem_image, LinearEquiv.mul_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨R (M x), ⟨M x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨w, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    rw [h1, hinv b hb, Set.image_image]
    ext z; simp
  have hR_sp : signedPermutation R := blockNegFrame_signedPerm b
  have hR_sq : ∀ x : Space n, sqNorm (R x) = sqNorm x := by
    intro x; unfold sqNorm
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if i ∈ b then -x i else x i) ^ 2 = (x i) ^ 2
    split_ifs <;> ring
  have hTR : T = R := by
    refine signedPermutation_eq_of_sqNorm_sub_le_one hT_sp hR_sp fun j => ?_
    let x := ebasis j
    have hx1 : sqNorm x = 1 := sqNorm_ebasis j
    -- T x - R x = (M⁻¹ (R (M x)) - R (M x)) + R (M x - x)
    have htele : T x - R x = (M.symm (R (M x)) - R (M x)) + R (M x - x) := by
      ext i
      change M.symm (R (M x)) i - R x i = (M.symm (R (M x)) i - R (M x) i) + R (M x - x) i
      rw [map_sub R]; change _ = (M.symm (R (M x)) i - R (M x) i) + (R (M x) i - R x i); ring
    have hMx_sq : sqNorm (M x) ≤ 4 := by
      have : M x = x + (M x - x) := by ext i; change M x i = x i + (M x i - x i); ring
      have h1 := sqNorm_add_le x (M x - x)
      rw [← this] at h1
      have h2 := hM_diff x; rw [hx1] at h1 h2; linarith
    have ht1 : sqNorm (M.symm (R (M x)) - R (M x)) ≤ 4 * (1 / 8 : ℝ) ^ 2 := by
      have h1 := hMinv_diff (R (M x))
      rw [hR_sq] at h1; linarith
    have ht2 : sqNorm (R (M x - x)) ≤ (1 / 16 : ℝ) ^ 2 := by
      rw [hR_sq]; have h1 := hM_diff x; rw [hx1] at h1; linarith
    rw [htele]
    linarith [sqNorm_add_le (M.symm (R (M x)) - R (M x)) (R (M x - x))]
  intro x
  have h1 := congrArg (fun F : Frame n => M (F x)) hTR
  change M (blockNegFrame b x) = blockNegFrame b (M x)
  simpa [T, R] using h1.symm

/-- **Corollary 10.2 (§10).**
Block-sign-invariant version of Theorem 1.1, proved from `theorem_1_1_proof`, `theorem_9_1_proof`,
and `lem_rowfit`. -/
theorem corollary_10_2_proof (hG : Inputs.Goel278G) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (B : Finpartition (Finset.univ : Finset (Fin n))),
      ∀ (f : Density n), EvenLogConcave f →
        (∀ b ∈ B.parts, (law f).map (blockNeg b) = law f) → distBlock B f ≤ δ →
        c * distBlock B f ≤ gap f := by
  obtain ⟨c_law, δ_law, hc_law, hδ_law, hlaw⟩ := theorem_1_1_proof hG
  obtain ⟨δ_fit, C_fit, hδ_fit, hC_fit, hfit⟩ := GroupFit.theorem_9_1_proof.1
  obtain ⟨c_rf, C_rf, hc_rf, hC_rf, hrf⟩ := RowNormTV.lem_rowfit
  let δ_main : ℝ := min (min δ_law (δ_fit / 2)) (min (c_rf / (64 * (2 + 3 * C_fit))) (1 / 64))
  have hδ_main_pos : 0 < δ_main := by positivity
  let c_main : ℝ := c_law / max 1 C_fit
  have hc_main_pos : 0 < c_main := by positivity
  refine ⟨c_main, δ_main, hc_main_pos, hδ_main_pos, ?_⟩
  intro n hn B f hf hB_inv hdB
  -- Step 1: distCube f ≤ distBlock B f ≤ δ_main ≤ δ_law
  have hdCube_le_dB : distCube f ≤ distBlock B f := by
    have hbdd : BddBelow (Set.range fun A : Frame n => tv f (unif (A '' cube n))) :=
      ⟨0, by rintro _ ⟨A, rfl⟩; exact div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)⟩
    haveI : Nonempty {A : Frame n // BlockDiagFrame B A} :=
      ⟨⟨1, fun _ _ _ => rfl⟩⟩
    exact le_ciInf fun A => ciInf_le hbdd A.val
  have hδ_law_le : distCube f ≤ δ_law :=
    hdCube_le_dB.trans (hdB.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hgap_ge : c_law * distCube f ≤ gap f := (hlaw n hn f hf hδ_law_le).1
  -- Step 2: Show distBlock B f ≤ max 1 C_fit * distCube f!
  have hdB_le : distBlock B f ≤ max 1 C_fit * distCube f := by
    -- Show distBlock B f ≤ C_fit * (distCube f + η) for every small η > 0!
    suffices h_eps : ∀ η : ℝ, 0 < η → η ≤ δ_main →
        distBlock B f ≤ C_fit * (distCube f + η) by
      by_contra hgt; push Not at hgt
      have hdCube_nonneg : 0 ≤ distCube f :=
        Real.iInf_nonneg fun A => div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)
      have hC_ge : C_fit * distCube f < distBlock B f := by
        have : C_fit * distCube f ≤ max 1 C_fit * distCube f :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hdCube_nonneg
        linarith
      let η : ℝ := min δ_main ((distBlock B f - C_fit * distCube f) / (2 * C_fit))
      have hη_pos : 0 < η := lt_min hδ_main_pos (by positivity)
      have h1 := h_eps η hη_pos (min_le_left _ _)
      have h2 : C_fit * η ≤ (distBlock B f - C_fit * distCube f) / 2 := by
        have hle' := mul_le_mul_of_nonneg_left
          (min_le_right δ_main ((distBlock B f - C_fit * distCube f) / (2 * C_fit))) hC_fit.le
        have hsimp : C_fit * ((distBlock B f - C_fit * distCube f) / (2 * C_fit)) =
            (distBlock B f - C_fit * distCube f) / 2 := by field_simp
        linarith
      linarith
    intro η hη hη_le
    -- Pick a block-diagonal frame D with tv f (unif (D '' cube n)) < distBlock B f + η
    haveI : Nonempty {A : Frame n // BlockDiagFrame B A} := ⟨⟨1, fun _ _ _ => rfl⟩⟩
    obtain ⟨⟨D, hD_blk⟩, hD_lt⟩ :=
      exists_lt_of_ciInf_lt (show distBlock B f < distBlock B f + η by linarith)
    -- Push f forward by D⁻¹: f₁ x = |D⁻¹.det|⁻¹ * f (D x)
    let f₁ : Density n := fun x => |D⁻¹.det.val|⁻¹ * f (D x)
    have hf₁_eq : ∀ x, f₁ x = |(D⁻¹).det.val|⁻¹ * f ((D⁻¹).symm x) := fun _ => rfl
    have hDinv_blk : BlockDiagFrame B D⁻¹ := by
      intro b hb x
      have h1 := hD_blk b hb (D⁻¹ x)
      have h2 := congrArg (D⁻¹ : Frame n) h1
      have h3 : blockNeg b (D⁻¹ x) = D⁻¹ (blockNeg b x) := by
        simpa [D.symm_apply_apply, D.apply_symm_apply] using h2
      exact h3.symm
    have htv_D_Q : tv f₁ (unif (cube n)) = tv f (unif (D '' cube n)) := by
      have h1 : unif (cube n) = fun x => |(D⁻¹ : Frame n).det.val|⁻¹ * unif (D '' cube n) (D x) := by
        funext x
        have := unif_image_frame (D⁻¹ : Frame n) (D '' cube n) x
        have himg : (D⁻¹ : Frame n) '' (D '' cube n) = cube n := by
          rw [Set.image_image]; ext z; simp
        rwa [himg] at this
      rw [h1]
      exact tv_pushforward (D⁻¹ : Frame n) f (unif (D '' cube n))
    have hdistCube_f₁ : distCube f₁ = distCube f :=
      distCube_pushforward (D⁻¹ : Frame n) f
    have hdistBlock_f₁ : distBlock B f₁ = distBlock B f := by
      unfold distBlock
      have hbi : Function.Bijective (fun A : {A : Frame n // BlockDiagFrame B A} =>
          (⟨D⁻¹ * A.val, fun b hb x => by
            change D⁻¹ (A.val (blockNeg b x)) = blockNeg b (D⁻¹ (A.val x))
            rw [A.2 b hb x, hDinv_blk b hb]⟩ : {A : Frame n // BlockDiagFrame B A})) := by
        refine ⟨fun A₁ A₂ h => ?_, fun A => ?_⟩
        · apply Subtype.ext
          have := congrArg (fun X : {A : Frame n // BlockDiagFrame B A} => D * X.val) h
          simpa [← mul_assoc] using this
        · refine ⟨⟨D * A.val, fun b hb x => by
            change D (A.val (blockNeg b x)) = blockNeg b (D (A.val x))
            rw [A.2 b hb x, hD_blk b hb]⟩, ?_⟩
          apply Subtype.ext; simp [← mul_assoc]
      rw [← Equiv.iInf_comp (Equiv.ofBijective _ hbi)]
      congr 1; funext A
      change tv f₁ (unif ((D⁻¹ * A.val) '' cube n)) = tv f (unif (A.val '' cube n))
      have himg : (D⁻¹ * A.val) '' cube n = (D⁻¹ : Frame n) '' (A.val '' cube n) := by
        ext z; simp only [Set.mem_image, LinearEquiv.mul_apply]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨A.val x, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      rw [himg]
      have h2 : unif ((D⁻¹ : Frame n) '' (A.val '' cube n)) =
          fun x => |(D⁻¹ : Frame n).det.val|⁻¹ * unif (A.val '' cube n) (D x) := by
        funext x; exact unif_image_frame (D⁻¹ : Frame n) (A.val '' cube n) x
      rw [h2]
      exact tv_pushforward (D⁻¹ : Frame n) f (unif (A.val '' cube n))
    have hf₁_nonneg : ∀ x, 0 ≤ f₁ x := fun x =>
      mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (hf.nonneg _)
    have hf₁_meas : Measurable f₁ :=
      measurable_const.mul (hf.measurable.comp D.toLinearMap.continuous_of_finiteDimensional.measurable)
    have hf₁_mass : (∫ x, f₁ x) = 1 := by
      dsimp only [f₁]
      have hsymm_eq : (fun x => f (D x)) = fun x => f ((D⁻¹ : Frame n).symm x) := rfl
      rw [integral_const_mul, hsymm_eq, integral_comp_symm (D⁻¹ : Frame n) f, hf.mass, mul_one,
        inv_mul_cancel₀ (abs_pos.mpr (LinearEquiv.det D⁻¹).ne_zero).ne']
    have hf₁_int : Integrable f₁ volume :=
      Integrable.of_integral_ne_zero (by rw [hf₁_mass]; exact one_ne_zero)
    have hprob₁ : IsProbabilityMeasure (law f₁) := by
      constructor
      rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hf₁_int (Eventually.of_forall hf₁_nonneg),
        hf₁_mass, ENNReal.ofReal_one]
    have hpush : (law f).map (D⁻¹ : Frame n) = law f₁ :=
      map_frame_law D⁻¹ f f₁ hf₁_eq hf.nonneg hf₁_nonneg
        (Integrable.of_integral_ne_zero (by rw [hf.mass]; exact one_ne_zero)) hf₁_int
    have hμ₁_inv : ∀ g ∈ blockSignSubgroup B, (law f₁).map g = law f₁ := by
      intro g hg
      rw [← hpush]
      exact block_invariance_frame B (law f) hB_inv D⁻¹ hDinv_blk hg
    -- Pick a centered parallelepiped P approximating f₁ within distCube f₁ + η/2
    have hd_lt : distCube f₁ < distCube f₁ + η / 2 := by linarith
    obtain ⟨A, hA_lt⟩ := exists_lt_of_ciInf_lt hd_lt
    have hA_body : ConvexBody (A '' cube n) := convexBody_image_cube A
    have htvA : tvMeas (law f₁) (law (unif (A '' cube n))) = tv f₁ (unif (A '' cube n)) := by
      apply tvMeas_law_eq_tv hf₁_nonneg
        (fun z => Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr hA_body.vol_pos.le) z)
        hf₁_meas (measurable_const.indicator hA_body.compact.isClosed.measurableSet)
        hf₁_int ((integrable_indicator_iff hA_body.compact.isClosed.measurableSet).mpr
          (integrableOn_const hA_body.compact.measure_lt_top.ne))
        hf₁_mass
        (by change (∫ z, (A '' cube n).indicator (fun _ => (vol (A '' cube n))⁻¹) z) = 1
            rw [integral_indicator_const _ hA_body.compact.isClosed.measurableSet, smul_eq_mul]
            exact mul_inv_cancel₀ hA_body.vol_pos.ne')
    have hstep_le : distCube f₁ + η / 2 ≤ δ_fit := by
      rw [hdistCube_f₁]
      have h1 : distCube f ≤ δ_main := hdCube_le_dB.trans hdB
      have h2 : δ_main ≤ δ_fit / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hdCube_nn : 0 ≤ distCube f₁ :=
      Real.iInf_nonneg fun A' => div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)
    obtain ⟨P', ⟨M, rfl⟩, hP'_inv, hP'_tv⟩ :=
      hfit n hn (law f₁) (blockSignSubgroup B) hμ₁_inv (distCube f₁ + η / 2)
        (by linarith) hstep_le (A '' cube n) ⟨A, rfl⟩ (by rw [htvA]; exact hA_lt.le)
    have hM_body : ConvexBody (M '' cube n) := convexBody_image_cube M
    have hM_int : Integrable (unif (M '' cube n)) volume :=
      (integrable_indicator_iff hM_body.compact.isClosed.measurableSet).mpr
        (integrableOn_const hM_body.compact.measure_lt_top.ne)
    have htvM : tvMeas (law f₁) (law (unif (M '' cube n))) = tv f₁ (unif (M '' cube n)) := by
      apply tvMeas_law_eq_tv hf₁_nonneg
        (fun z => Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr hM_body.vol_pos.le) z)
        hf₁_meas (measurable_const.indicator hM_body.compact.isClosed.measurableSet)
        hf₁_int hM_int hf₁_mass
        (by change (∫ z, (M '' cube n).indicator (fun _ => (vol (M '' cube n))⁻¹) z) = 1
            rw [integral_indicator_const _ hM_body.compact.isClosed.measurableSet, smul_eq_mul]
            exact mul_inv_cancel₀ hM_body.vol_pos.ne')
    rw [htvM] at hP'_tv
    -- Triangle inequality: tv (unif (cube n)) (unif (M '' cube n)) ≤ tv (unif (cube n)) f₁ + tv f₁ (unif (M '' cube n))
    have hQ_int : Integrable (unif (cube n)) volume :=
      (integrable_indicator_iff (Witnesses.cube_symmBody n).compact.isClosed.measurableSet).mpr
        (integrableOn_const (Witnesses.cube_symmBody n).compact.measure_lt_top.ne)
    have htv_QM : tv (unif (cube n)) (unif (M '' cube n)) ≤
        tv f₁ (unif (cube n)) + tv f₁ (unif (M '' cube n)) := by
      unfold tv
      have hi1 : Integrable (fun x => |f₁ x - unif (cube n) x|) volume := (hf₁_int.sub hQ_int).abs
      have hi2 : Integrable (fun x => |f₁ x - unif (M '' cube n) x|) volume := (hf₁_int.sub hM_int).abs
      have hint : (∫ x, |unif (cube n) x - unif (M '' cube n) x|) ≤
          (∫ x, |f₁ x - unif (cube n) x|) + ∫ x, |f₁ x - unif (M '' cube n) x| := by
        rw [← integral_add hi1 hi2]
        refine integral_mono (hQ_int.sub hM_int).abs (hi1.add hi2) fun x => ?_
        calc |unif (cube n) x - unif (M '' cube n) x|
            = |(unif (cube n) x - f₁ x) + (f₁ x - unif (M '' cube n) x)| := by ring_nf
          _ ≤ |unif (cube n) x - f₁ x| + |f₁ x - unif (M '' cube n) x| := abs_add_le _ _
          _ = |f₁ x - unif (cube n) x| + |f₁ x - unif (M '' cube n) x| := by rw [abs_sub_comm]
      linarith
    have htv_QM_small : tv (unif (cube n)) (unif (M '' cube n)) ≤ c_rf / 32 := by
      have h1 : tv f₁ (unif (cube n)) ≤ 2 * δ_main := by
        rw [htv_D_Q]; linarith
      have h2 : tv f₁ (unif (M '' cube n)) ≤ C_fit * (2 * δ_main) := by
        have : distCube f₁ + η / 2 ≤ 2 * δ_main := by
          rw [hdistCube_f₁]; linarith [hdCube_le_dB]
        exact hP'_tv.trans (mul_le_mul_of_nonneg_left this hC_fit.le)
      have h3 : δ_main ≤ c_rf / (64 * (2 + 3 * C_fit)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h4 : (2 + 2 * C_fit) * δ_main ≤ c_rf / 32 := by
        have hpos : 0 < 2 + 3 * C_fit := by positivity
        have hmul := mul_le_mul_of_nonneg_left h3 hpos.le
        have hsimp : (2 + 3 * C_fit) * (c_rf / (64 * (2 + 3 * C_fit))) = c_rf / 64 := by
          field_simp
        nlinarith
      linarith
    -- By RowNormTV.lem_rowfit, find signed permutation S with rowNormSum (M - S) ≤ 1/16!
    have hrf_M := (hrf n hn M).1
    set dRow : ℝ := ⨅ S : {S : Frame n // signedPermutation S},
      rowNormSum (LinearMap.toMatrix' (M.toLinearMap - S.val.toLinearMap))
    have hmin_le : min 1 dRow ≤ 1 / 32 := by
      have : c_rf * min 1 dRow ≤ c_rf * (1 / 32) := by linarith
      exact le_of_mul_le_mul_left this hc_rf
    have hdRow_lt : dRow < 1 / 16 := by
      by_cases h1 : dRow ≤ 1
      · rw [min_eq_right h1] at hmin_le; linarith
      · rw [min_eq_left (le_of_not_ge h1)] at hmin_le; norm_num at hmin_le
    haveI : Nonempty {S : Frame n // signedPermutation S} :=
      ⟨⟨1, Equiv.refl _, fun _ => 1, fun _ => abs_one, fun x i => by simp⟩⟩
    obtain ⟨⟨S, hS_sp⟩, hS_lt⟩ := exists_lt_of_ciInf_lt hdRow_lt
    let M₁ : Frame n := M * S⁻¹
    have hM₁_img : M₁ '' cube n = M '' cube n := by
      have hcomp : M₁ '' cube n = M '' ((S⁻¹ : Frame n) '' cube n) := by
        ext z; simp only [M₁, Set.mem_image, LinearEquiv.mul_apply]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨(S⁻¹ : Frame n) x, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      rw [hcomp, signedPermutation_image_cube (signedPermutation_inv hS_sp)]
    have hM₁_close : rowNormSum (LinearMap.toMatrix' (M₁.toLinearMap - LinearMap.id)) ≤ 1 / 16 := by
      have hcomp : M₁.toLinearMap - LinearMap.id = (M.toLinearMap - S.toLinearMap).comp S⁻¹.toLinearMap := by
        apply LinearMap.ext; intro x
        simp [M₁, LinearMap.sub_apply, LinearMap.comp_apply]
      rw [hcomp, rowNormSum_mul_signedPerm _ (signedPermutation_inv hS_sp)]
      exact hS_lt.le
    have hM₁_blk : BlockDiagFrame B M₁ :=
      blockDiag_of_close_to_id B M₁ hM₁_close fun b hb => by
        rw [hM₁_img]
        exact hP'_inv (blockNegFrame b) (blockNegFrame_mem_blockSignSubgroup B hb)
    have hbdd_B : BddBelow (Set.range fun A' : {A' : Frame n // BlockDiagFrame B A'} =>
        tv f₁ (unif (A'.val '' cube n))) :=
      ⟨0, by rintro _ ⟨_, rfl⟩; exact div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)⟩
    calc distBlock B f = distBlock B f₁ := hdistBlock_f₁.symm
      _ ≤ tv f₁ (unif (M₁ '' cube n)) := ciInf_le hbdd_B ⟨M₁, hM₁_blk⟩
      _ = tv f₁ (unif (M '' cube n)) := by rw [hM₁_img]
      _ ≤ C_fit * (distCube f₁ + η / 2) := hP'_tv
      _ ≤ C_fit * (distCube f + η) := by
          rw [hdistCube_f₁]; exact mul_le_mul_of_nonneg_left (by linarith) hC_fit.le
  -- Combine Steps 1 & 2!
  have h1 : c_main * distBlock B f ≤ c_law * distCube f := by
    dsimp only [c_main]
    have hmax_pos : 0 < max (1 : ℝ) C_fit := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [div_mul_eq_mul_div, div_le_iff₀ hmax_pos]
    calc c_law * distBlock B f
        ≤ c_law * (max 1 C_fit * distCube f) := mul_le_mul_of_nonneg_left hdB_le hc_law.le
      _ = c_law * distCube f * max 1 C_fit := by ring
  exact h1.trans hgap_ge

end CubeTV.Proofs.CubeLift
