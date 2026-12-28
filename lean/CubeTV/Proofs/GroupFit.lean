-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.RowNormTV

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeTV.Proofs.GroupFit

/-!
# Section 1: Standard Basis, Cube Membership, and Scalar Helpers
-/

private def ebasis {m : ℕ} (i : Fin m) : Space m :=
  Pi.single i 1

private lemma ebasis_apply {m : ℕ} (i j : Fin m) :
    ebasis i j = if j = i then (1 : ℝ) else 0 :=
  Pi.single_apply i 1 j

private lemma ebasis_same {m : ℕ} (i : Fin m) : ebasis i i = 1 := by
  rw [ebasis_apply, if_pos rfl]

private lemma ebasis_of_ne {m : ℕ} {i j : Fin m} (h : j ≠ i) : ebasis i j = 0 := by
  rw [ebasis_apply, if_neg h]

private lemma ebasis_ne_zero {m : ℕ} (i : Fin m) : ebasis i ≠ 0 := by
  intro h
  have hi : ebasis i i = 0 := congr_fun h i
  rw [ebasis_same] at hi
  exact one_ne_zero hi

private lemma space_eq_sum_ebasis {m : ℕ} (x : Space m) :
    x = ∑ i : Fin m, x i • ebasis i := by
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · rw [Pi.smul_apply, smul_eq_mul, ebasis_same, mul_one]
  · intro i _ hij
    rw [Pi.smul_apply, smul_eq_mul, ebasis_of_ne (Ne.symm hij), mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma linear_apply_eq_sum {m : ℕ} (L : Space m →ₗ[ℝ] Space m) (x : Space m) (i : Fin m) :
    L x i = ∑ j : Fin m, L (ebasis j) i * x j := by
  conv_lhs => rw [space_eq_sum_ebasis x]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma frame_apply_eq_sum {m : ℕ} (F : Frame m) (x : Space m) (i : Fin m) :
    F x i = ∑ j : Fin m, F (ebasis j) i * x j :=
  linear_apply_eq_sum F.toLinearMap x i

private lemma mem_cube_iff {m : ℕ} (x : Space m) :
    x ∈ cube m ↔ ∀ i : Fin m, |x i| ≤ 1 := by
  rw [cube, Set.mem_Icc]
  change ((∀ i : Fin m, (-1 : ℝ) ≤ x i) ∧ (∀ i : Fin m, x i ≤ 1)) ↔ ∀ i : Fin m, |x i| ≤ 1
  exact ⟨fun ⟨h1, h2⟩ i => abs_le.mpr ⟨h1 i, h2 i⟩,
    fun h => ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩⟩

private lemma eq_one_or_neg_one_of_abs_eq_one {s : ℝ} (hs : |s| = 1) :
    s = 1 ∨ s = -1 := by
  by_cases h : 0 ≤ s
  · left; rwa [abs_of_nonneg h] at hs
  · right
    rw [abs_of_neg (lt_of_not_ge h)] at hs
    linarith

private lemma sq_eq_one_of_abs_eq_one {s : ℝ} (hs : |s| = 1) : s ^ 2 = 1 := by
  rcases eq_one_or_neg_one_of_abs_eq_one hs with rfl | rfl <;> norm_num

private lemma ne_zero_of_abs_eq_one {s : ℝ} (hs : |s| = 1) : s ≠ 0 := by
  intro h
  rw [h, abs_zero] at hs
  exact zero_ne_one hs

private lemma abs_add_and_abs_sub_le_one_iff (u w : ℝ) :
    (|u + w| ≤ 1 ∧ |u - w| ≤ 1) ↔ |u| + |w| ≤ 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases abs_le.mp h1 with ⟨h1l, h1u⟩
    rcases abs_le.mp h2 with ⟨h2l, h2u⟩
    by_cases hu : 0 ≤ u <;> by_cases hw : 0 ≤ w
    · rw [abs_of_nonneg hu, abs_of_nonneg hw]; linarith
    · rw [abs_of_nonneg hu, abs_of_neg (lt_of_not_ge hw)]; linarith
    · rw [abs_of_neg (lt_of_not_ge hu), abs_of_nonneg hw]; linarith
    · rw [abs_of_neg (lt_of_not_ge hu), abs_of_neg (lt_of_not_ge hw)]; linarith
  · intro h
    refine ⟨(abs_add_le u w).trans h, ?_⟩
    calc |u - w| = |u + (-w)| := by ring_nf
      _ ≤ |u| + |-w| := abs_add_le u (-w)
      _ = |u| + |w| := by rw [abs_neg]
      _ ≤ 1 := h

/-!
# Section 2: Euclidean Norm, `rowNormSum`, and Small-Perturbation Invertibility
-/

private def euclidNorm {m : ℕ} (x : Space m) : ℝ :=
  Real.sqrt (sqNorm x)

private lemma sqNorm_nonneg {m : ℕ} (x : Space m) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma sqNorm_eq_zero_iff {m : ℕ} (x : Space m) : sqNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi : (x i) ^ 2 ≤ sqNorm x :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    rw [h] at hi
    have hsq : (x i) ^ 2 = 0 := le_antisymm hi (sq_nonneg (x i))
    exact sq_eq_zero_iff.mp hsq
  · rintro rfl
    unfold sqNorm
    simp

private lemma euclidNorm_nonneg {m : ℕ} (x : Space m) : 0 ≤ euclidNorm x :=
  Real.sqrt_nonneg _

private lemma sq_euclidNorm {m : ℕ} (x : Space m) : (euclidNorm x) ^ 2 = sqNorm x :=
  Real.sq_sqrt (sqNorm_nonneg x)

private lemma euclidNorm_neg {m : ℕ} (x : Space m) : euclidNorm (-x) = euclidNorm x := by
  unfold euclidNorm sqNorm
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change (-x i) ^ 2 = (x i) ^ 2
  ring

private lemma euclidNorm_ebasis {m : ℕ} (j : Fin m) : euclidNorm (ebasis j) = 1 := by
  have hsq : sqNorm (ebasis j) = 1 := by
    unfold sqNorm
    rw [Finset.sum_eq_single j]
    · rw [ebasis_same]; norm_num
    · intro i _ hij
      rw [ebasis_of_ne hij]; norm_num
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  unfold euclidNorm
  rw [hsq, Real.sqrt_one]

private lemma euclidNorm_add_le {m : ℕ} (x y : Space m) :
    euclidNorm (x + y) ≤ euclidNorm x + euclidNorm y := by
  have hcs : ∑ i : Fin m, x i * y i ≤ euclidNorm x * euclidNorm y :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y
  have hexp : sqNorm (x + y) = sqNorm x + 2 * (∑ i : Fin m, x i * y i) + sqNorm y := by
    unfold sqNorm
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (x i + y i) ^ 2 = (x i) ^ 2 + 2 * (x i * y i) + (y i) ^ 2
    ring
  have hsq : sqNorm (x + y) ≤ (euclidNorm x + euclidNorm y) ^ 2 := by
    calc sqNorm (x + y)
        = sqNorm x + 2 * (∑ i : Fin m, x i * y i) + sqNorm y := hexp
      _ ≤ sqNorm x + 2 * (euclidNorm x * euclidNorm y) + sqNorm y := by linarith
      _ = (euclidNorm x) ^ 2 + 2 * (euclidNorm x * euclidNorm y) + (euclidNorm y) ^ 2 := by
          rw [sq_euclidNorm x, sq_euclidNorm y]
      _ = (euclidNorm x + euclidNorm y) ^ 2 := by ring
  calc euclidNorm (x + y)
      = Real.sqrt (sqNorm (x + y)) := rfl
    _ ≤ Real.sqrt ((euclidNorm x + euclidNorm y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = euclidNorm x + euclidNorm y :=
        Real.sqrt_sq (add_nonneg (euclidNorm_nonneg x) (euclidNorm_nonneg y))

private lemma rowNormSum_nonneg {m : ℕ} (X : Mat m) : 0 ≤ rowNormSum X :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_t : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg hft
    have hcross : 0 ≤ 2 * f a * (∑ i ∈ t, f i) := by positivity
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    calc (f a) ^ 2 + ∑ i ∈ t, (f i) ^ 2
        ≤ (f a) ^ 2 + (∑ i ∈ t, f i) ^ 2 := by linarith [ih hft]
      _ ≤ (f a) ^ 2 + 2 * f a * (∑ i ∈ t, f i) + (∑ i ∈ t, f i) ^ 2 := by linarith
      _ = (f a + ∑ i ∈ t, f i) ^ 2 := by ring

private lemma euclidNorm_linear_le {m : ℕ} (L : Space m →ₗ[ℝ] Space m) (x : Space m) :
    euclidNorm (L x) ≤ rowNormSum (LinearMap.toMatrix' L) * euclidNorm x := by
  let M : Mat m := LinearMap.toMatrix' L
  have hrow : ∀ i : Fin m,
      (L x i) ^ 2 ≤ (Real.sqrt (∑ j : Fin m, (M i j) ^ 2)) ^ 2 * sqNorm x := by
    intro i
    have hLx : L x i = ∑ j : Fin m, M i j * x j := by
      rw [linear_apply_eq_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change L (ebasis j) i * x j = LinearMap.toMatrix' L i j * x j
      rw [LinearMap.toMatrix'_apply]; rfl
    rw [hLx, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (M i j))]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) x
  have hsum : sqNorm (L x) ≤ (rowNormSum M) ^ 2 * sqNorm x := by
    calc sqNorm (L x)
        = ∑ i : Fin m, (L x i) ^ 2 := rfl
      _ ≤ ∑ i : Fin m, (Real.sqrt (∑ j : Fin m, (M i j) ^ 2)) ^ 2 * sqNorm x :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = (∑ i : Fin m, (Real.sqrt (∑ j : Fin m, (M i j) ^ 2)) ^ 2) * sqNorm x := by
          rw [← Finset.sum_mul]
      _ ≤ (rowNormSum M) ^ 2 * sqNorm x := by
          apply mul_le_mul_of_nonneg_right _ (sqNorm_nonneg x)
          exact sum_sq_le_sq_sum_of_nonneg Finset.univ
            (fun i => Real.sqrt (∑ j : Fin m, (M i j) ^ 2))
            (fun i _ => Real.sqrt_nonneg _)
  have hsq : sqNorm (L x) ≤ (rowNormSum M * euclidNorm x) ^ 2 := by
    calc sqNorm (L x)
        ≤ (rowNormSum M) ^ 2 * sqNorm x := hsum
      _ = (rowNormSum M) ^ 2 * (euclidNorm x) ^ 2 := by rw [sq_euclidNorm x]
      _ = (rowNormSum M * euclidNorm x) ^ 2 := by ring
  calc euclidNorm (L x)
      = Real.sqrt (sqNorm (L x)) := rfl
    _ ≤ Real.sqrt ((rowNormSum M * euclidNorm x) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = rowNormSum M * euclidNorm x :=
        Real.sqrt_sq (mul_nonneg (rowNormSum_nonneg M) (euclidNorm_nonneg x))

private lemma bijective_of_rowNormSum_sub_id_lt_one {m : ℕ} (B : Space m →ₗ[ℝ] Space m)
    (hB : rowNormSum (LinearMap.toMatrix' (B - LinearMap.id)) < 1) :
    Function.Bijective B := by
  have hinj : Function.Injective B := by
    intro x y hxy
    let z : Space m := x - y
    have hBz : B z = 0 := by
      change B (x - y) = 0
      rw [map_sub, hxy, sub_self]
    let D : Space m →ₗ[ℝ] Space m := B - LinearMap.id
    have hEz : D z = -z := by
      dsimp only [D]
      rw [LinearMap.sub_apply, hBz, LinearMap.id_apply, zero_sub]
    have hnorm :
        euclidNorm z ≤ rowNormSum (LinearMap.toMatrix' (B - LinearMap.id)) * euclidNorm z := by
      calc euclidNorm z
          = euclidNorm (-z) := (euclidNorm_neg z).symm
        _ = euclidNorm (D z) := by rw [hEz]
        _ ≤ rowNormSum (LinearMap.toMatrix' D) * euclidNorm z :=
            euclidNorm_linear_le D z
    have hzn : euclidNorm z = 0 := by
      by_contra hne
      have hz_pos : 0 < euclidNorm z := lt_of_le_of_ne (euclidNorm_nonneg z) (Ne.symm hne)
      have hlt :
          rowNormSum (LinearMap.toMatrix' (B - LinearMap.id)) * euclidNorm z < 1 * euclidNorm z :=
        mul_lt_mul_of_pos_right hB hz_pos
      linarith
    have hz0 : z = 0 := by
      apply (sqNorm_eq_zero_iff z).mp
      rw [← sq_euclidNorm z, hzn]
      norm_num
    exact sub_eq_zero.mp hz0
  exact ⟨hinj, B.surjective_of_injective hinj⟩

private lemma rowNormSum_zero {m : ℕ} : rowNormSum (0 : Mat m) = 0 := by
  unfold rowNormSum
  simp

private lemma rowNormSum_smul_of_nonneg {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (X : Mat m) :
    rowNormSum (c • X) = c * rowNormSum X := by
  unfold rowNormSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrow : (∑ j : Fin m, ((c • X) i j) ^ 2) = c ^ 2 * ∑ j : Fin m, (X i j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (c * X i j) ^ 2 = c ^ 2 * (X i j) ^ 2
    ring
  rw [hrow, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma rowNormSum_add_le {m : ℕ} (X Y : Mat m) :
    rowNormSum (X + Y) ≤ rowNormSum X + rowNormSum Y := by
  have h1 : rowNormSum (X + Y) = ∑ i : Fin m, euclidNorm (X i + Y i) := rfl
  have h2 : rowNormSum X + rowNormSum Y = ∑ i : Fin m, (euclidNorm (X i) + euclidNorm (Y i)) :=
    Finset.sum_add_distrib.symm
  rw [h1, h2]
  exact Finset.sum_le_sum fun i _ => euclidNorm_add_le (X i) (Y i)

private lemma rowNormSum_sum_le {m : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Mat m) :
    rowNormSum (∑ g ∈ s, F g) ≤ ∑ g ∈ s, rowNormSum (F g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rowNormSum_zero]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (rowNormSum_add_le (F a) (∑ g ∈ t, F g)).trans (by linarith)

/-!
# Section 3: Signed Permutations and Symmetries of the Cube
-/

private def mkSignedPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) (b : Fin m → Bool) : Frame m where
  toFun x i := (if b i then (1 : ℝ) else -1) * x (σ i)
  invFun y j := (if b (σ.symm j) then (1 : ℝ) else -1) * y (σ.symm j)
  map_add' x y := by
    ext i
    change (if b i then (1 : ℝ) else -1) * (x (σ i) + y (σ i)) =
      (if b i then (1 : ℝ) else -1) * x (σ i) + (if b i then (1 : ℝ) else -1) * y (σ i)
    ring
  map_smul' c x := by
    ext i
    change (if b i then (1 : ℝ) else -1) * (c * x (σ i)) =
      c * ((if b i then (1 : ℝ) else -1) * x (σ i))
    ring
  left_inv x := by
    ext j
    change (if b (σ.symm j) then (1 : ℝ) else -1) *
      ((if b (σ.symm j) then (1 : ℝ) else -1) * x (σ (σ.symm j))) = x j
    rw [σ.apply_symm_apply]
    cases b (σ.symm j) <;> simp
  right_inv y := by
    ext i
    change (if b i then (1 : ℝ) else -1) *
      ((if b (σ.symm (σ i)) then (1 : ℝ) else -1) * y (σ.symm (σ i))) = y i
    rw [σ.symm_apply_apply]
    cases b i <;> simp

private lemma mkSignedPerm_signedPermutation {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (b : Fin m → Bool) :
    signedPermutation (mkSignedPerm σ b) := by
  refine ⟨σ, fun i => if b i then 1 else -1, fun i => ?_, fun _ _ => rfl⟩
  cases h : b i <;> simp [h]

private lemma eq_mkSignedPerm_of_signedPermutation {m : ℕ} {S : Frame m}
    (hS : signedPermutation S) :
    ∃ (σ : Equiv.Perm (Fin m)) (b : Fin m → Bool), S = mkSignedPerm σ b := by
  classical
  rcases hS with ⟨σ, ε, hε, hS_eq⟩
  let b : Fin m → Bool := fun i => if 0 ≤ ε i then true else false
  refine ⟨σ, b, ?_⟩
  ext x i
  rw [hS_eq]
  change ε i * x (σ i) = (if b i = true then (1 : ℝ) else -1) * x (σ i)
  congr 1
  rcases eq_one_or_neg_one_of_abs_eq_one (hε i) with h1 | h2
  · have hb : b i = true := if_pos (by linarith : 0 ≤ ε i)
    rw [hb, h1]; rfl
  · have hb : b i = false := if_neg (by linarith : ¬ 0 ≤ ε i)
    rw [hb, h2]; rfl

private lemma exists_signedPerm_le_iInf {m : ℕ} (M : Frame m) :
    ∃ S : Frame m, signedPermutation S ∧
      rowNormSum (LinearMap.toMatrix' (M.toLinearMap - S.toLinearMap)) ≤
        ⨅ S : {S : Frame m // signedPermutation S},
          rowNormSum (LinearMap.toMatrix' (M.toLinearMap - S.val.toLinearMap)) := by
  haveI : Nonempty (Equiv.Perm (Fin m) × (Fin m → Bool)) := ⟨(Equiv.refl _, fun _ => true)⟩
  obtain ⟨p₀, hp₀⟩ := Finite.exists_min fun p : Equiv.Perm (Fin m) × (Fin m → Bool) =>
    rowNormSum (LinearMap.toMatrix' (M.toLinearMap - (mkSignedPerm p.1 p.2).toLinearMap))
  let S₀ : Frame m := mkSignedPerm p₀.1 p₀.2
  have hS₀ : signedPermutation S₀ := mkSignedPerm_signedPermutation p₀.1 p₀.2
  haveI : Nonempty {S : Frame m // signedPermutation S} := ⟨⟨S₀, hS₀⟩⟩
  refine ⟨S₀, hS₀, le_ciInf fun S => ?_⟩
  obtain ⟨σ, b, hEq⟩ := eq_mkSignedPerm_of_signedPermutation S.2
  rw [hEq]
  exact hp₀ (σ, b)

private lemma signedPermutation_one {m : ℕ} : signedPermutation (1 : Frame m) :=
  ⟨Equiv.refl (Fin m), fun _ => 1, fun _ => abs_one, fun x i => by
    change x i = 1 * x i; ring⟩

private lemma signedPermutation_mul {m : ℕ} {S₁ S₂ : Frame m}
    (h₁ : signedPermutation S₁) (h₂ : signedPermutation S₂) :
    signedPermutation (S₁ * S₂) := by
  rcases h₁ with ⟨σ₁, ε₁, hε₁, hS₁⟩
  rcases h₂ with ⟨σ₂, ε₂, hε₂, hS₂⟩
  refine ⟨σ₁.trans σ₂, fun i => ε₁ i * ε₂ (σ₁ i),
    fun i => by rw [abs_mul, hε₁, hε₂, mul_one], fun x i => ?_⟩
  change S₁ (S₂ x) i = (ε₁ i * ε₂ (σ₁ i)) * x (σ₂ (σ₁ i))
  rw [hS₁, hS₂]
  ring

private lemma signedPermutation_inv {m : ℕ} {S : Frame m}
    (hS : signedPermutation S) : signedPermutation S⁻¹ := by
  rcases hS with ⟨σ, ε, hε, hS_eq⟩
  refine ⟨σ.symm, fun j => ε (σ.symm j), fun j => hε _, fun y j => ?_⟩
  have hy : y (σ.symm j) = ε (σ.symm j) * (S⁻¹ y) j := by
    have h1 : S (S⁻¹ y) (σ.symm j) = y (σ.symm j) := by
      change S (S.symm y) (σ.symm j) = y (σ.symm j)
      rw [S.apply_symm_apply]
    rw [← h1, hS_eq, σ.apply_symm_apply]
  calc (S⁻¹ y) j
      = 1 * (S⁻¹ y) j := (one_mul _).symm
    _ = (ε (σ.symm j)) ^ 2 * (S⁻¹ y) j := by rw [sq_eq_one_of_abs_eq_one (hε _)]
    _ = ε (σ.symm j) * (ε (σ.symm j) * (S⁻¹ y) j) := by ring
    _ = ε (σ.symm j) * y (σ.symm j) := by rw [← hy]

private lemma signedPermutation_euclidNorm {m : ℕ} {S : Frame m}
    (hS : signedPermutation S) (x : Space m) :
    euclidNorm (S x) = euclidNorm x := by
  rcases hS with ⟨σ, ε, hε, hS_eq⟩
  unfold euclidNorm sqNorm
  congr 1
  have hterm : ∀ i : Fin m, (S x i) ^ 2 = (x (σ i)) ^ 2 := by
    intro i
    rw [hS_eq, mul_pow, sq_eq_one_of_abs_eq_one (hε i), one_mul]
  simp_rw [hterm]
  exact Equiv.sum_comp σ (fun i => (x i) ^ 2)

private lemma rowNormSum_signedPerm_mul {m : ℕ} {T : Frame m}
    (hT : signedPermutation T) (L : Space m →ₗ[ℝ] Space m) :
    rowNormSum (LinearMap.toMatrix' (T.toLinearMap * L)) =
      rowNormSum (LinearMap.toMatrix' L) := by
  rcases hT with ⟨σ, ε, hε, hT_eq⟩
  unfold rowNormSum
  have hrow : ∀ i : Fin m,
      Real.sqrt (∑ j : Fin m, (LinearMap.toMatrix' (T.toLinearMap * L) i j) ^ 2) =
        Real.sqrt (∑ j : Fin m, (LinearMap.toMatrix' L (σ i) j) ^ 2) := by
    intro i
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
    change (T (L (ebasis j)) i) ^ 2 = (L (ebasis j) (σ i)) ^ 2
    rw [hT_eq, mul_pow, sq_eq_one_of_abs_eq_one (hε i), one_mul]
  simp_rw [hrow]
  exact Equiv.sum_comp σ (fun k => Real.sqrt (∑ j : Fin m, (LinearMap.toMatrix' L k j) ^ 2))

private lemma signedPermutation_mem_cube {m : ℕ} {S : Frame m}
    (hS : signedPermutation S) {x : Space m} (hx : x ∈ cube m) :
    S x ∈ cube m := by
  rw [mem_cube_iff] at hx ⊢
  rcases hS with ⟨σ, ε, hε, hS_eq⟩
  intro i
  rw [hS_eq, abs_mul, hε i, one_mul]
  exact hx (σ i)

private lemma signedPermutation_image_cube {m : ℕ} {S : Frame m}
    (hS : signedPermutation S) : S '' cube m = cube m := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact signedPermutation_mem_cube hS hx
  · intro hy
    refine ⟨S⁻¹ y, signedPermutation_mem_cube (signedPermutation_inv hS) hy, ?_⟩
    exact S.apply_symm_apply y

private lemma signedPermutation_eq_of_euclidNorm_sub_le_one {m : ℕ} {S₁ S₂ : Frame m}
    (h₁ : signedPermutation S₁) (h₂ : signedPermutation S₂)
    (hclose : ∀ j : Fin m, euclidNorm (S₁ (ebasis j) - S₂ (ebasis j)) ≤ 1) :
    S₁ = S₂ := by
  rcases h₁ with ⟨σ₁, ε₁, hε₁, hS₁⟩
  rcases h₂ with ⟨σ₂, ε₂, hε₂, hS₂⟩
  have hbasis : ∀ j : Fin m, S₁ (ebasis j) = S₂ (ebasis j) := by
    intro j
    let w : Space m := S₁ (ebasis j) - S₂ (ebasis j)
    have hw_norm : euclidNorm w ≤ 1 := hclose j
    have hw_sq : sqNorm w ≤ 1 := by
      have h0 : 0 ≤ euclidNorm w := euclidNorm_nonneg w
      calc sqNorm w
          = (euclidNorm w) ^ 2 := (sq_euclidNorm w).symm
        _ ≤ 1 ^ 2 := by nlinarith
        _ = 1 := by norm_num
    let a₁ : Fin m := σ₁.symm j
    let a₂ : Fin m := σ₂.symm j
    have h1_at : ∀ i : Fin m, S₁ (ebasis j) i = if i = a₁ then ε₁ a₁ else 0 := by
      intro i
      rw [hS₁, ebasis_apply]
      by_cases hi : i = a₁
      · subst hi
        rw [if_pos (σ₁.apply_symm_apply j), if_pos rfl, mul_one]
      · have hne : σ₁ i ≠ j := by
          intro heq
          apply hi
          calc i = σ₁.symm (σ₁ i) := (σ₁.symm_apply_apply i).symm
            _ = σ₁.symm j := by rw [heq]
            _ = a₁ := rfl
        rw [if_neg hne, if_neg hi, mul_zero]
    have h2_at : ∀ i : Fin m, S₂ (ebasis j) i = if i = a₂ then ε₂ a₂ else 0 := by
      intro i
      rw [hS₂, ebasis_apply]
      by_cases hi : i = a₂
      · subst hi
        rw [if_pos (σ₂.apply_symm_apply j), if_pos rfl, mul_one]
      · have hne : σ₂ i ≠ j := by
          intro heq
          apply hi
          calc i = σ₂.symm (σ₂ i) := (σ₂.symm_apply_apply i).symm
            _ = σ₂.symm j := by rw [heq]
            _ = a₂ := rfl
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
        have hsub : ({a₁, a₂} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        calc (w a₁) ^ 2 + (w a₂) ^ 2
            = ∑ i ∈ ({a₁, a₂} : Finset (Fin m)), (w i) ^ 2 := by rw [Finset.sum_pair hne]
          _ ≤ ∑ i ∈ Finset.univ, (w i) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
          _ = sqNorm w := rfl
      have hsq1 : (w a₁) ^ 2 = 1 := by rw [hwa1, sq_eq_one_of_abs_eq_one (hε₁ a₁)]
      have hsq2 : (w a₂) ^ 2 = 1 := by
        rw [hwa2]
        calc (-ε₂ a₂) ^ 2 = (ε₂ a₂) ^ 2 := by ring
          _ = 1 := sq_eq_one_of_abs_eq_one (hε₂ a₂)
      linarith
    have hε_eq : ε₁ a₁ = ε₂ a₂ := by
      have hwa1 : w a₁ = ε₁ a₁ - ε₂ a₂ := by
        change S₁ (ebasis j) a₁ - S₂ (ebasis j) a₁ = ε₁ a₁ - ε₂ a₂
        rw [h1_at a₁, h2_at a₁, if_pos rfl, if_pos ha_eq]
      have hsingle : (w a₁) ^ 2 ≤ sqNorm w :=
        Finset.single_le_sum (fun i _ => sq_nonneg (w i)) (Finset.mem_univ a₁)
      rw [hwa1] at hsingle
      rcases eq_one_or_neg_one_of_abs_eq_one (hε₁ a₁) with h1s | h1s <;>
        rcases eq_one_or_neg_one_of_abs_eq_one (hε₂ a₂) with h2s | h2s
      · rw [h1s, h2s]
      · rw [h1s, h2s] at hsingle; norm_num at hsingle; linarith
      · rw [h1s, h2s] at hsingle; norm_num at hsingle; linarith
      · rw [h1s, h2s]
    ext i
    rw [h1_at i, h2_at i, hε_eq, ha_eq]
  ext x i
  have hx : S₁ x = S₂ x := by
    conv_lhs => rw [space_eq_sum_ebasis x]
    conv_rhs => rw [space_eq_sum_ebasis x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, hbasis j]
  exact congr_fun hx i

private lemma row_l1_le_one_of_maps_cube {m : ℕ} (F : Frame m)
    (hF : ∀ y : Space m, y ∈ cube m → F y ∈ cube m) (i : Fin m) :
    ∑ j : Fin m, |F (ebasis j) i| ≤ 1 := by
  classical
  let y : Space m := fun j => if 0 ≤ F (ebasis j) i then 1 else -1
  have hy : y ∈ cube m := by
    rw [mem_cube_iff]
    intro j
    change |if 0 ≤ F (ebasis j) i then (1 : ℝ) else -1| ≤ 1
    split_ifs <;> norm_num
  have hFy : F y ∈ cube m := hF y hy
  have hFyi : F y i ≤ 1 := (abs_le.mp ((mem_cube_iff (F y)).mp hFy i)).2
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
  have hb_le : ∀ k : Fin m, |b k| ≤ 1 := by
    intro k
    have hrow : ∑ l : Fin m, |F.symm (ebasis l) k| ≤ 1 :=
      row_l1_le_one_of_maps_cube F.symm hFs k
    exact (Finset.single_le_sum (fun l _ => abs_nonneg (F.symm (ebasis l) k))
      (Finset.mem_univ i)).trans hrow
  have hab_one : ∑ k : Fin m, a k * b k = 1 := by
    have h1 : F (F.symm (ebasis i)) i = ebasis i i := by rw [F.apply_symm_apply]
    rw [ebasis_same] at h1
    rw [← h1, frame_apply_eq_sum]
  have hab_abs : (1 : ℝ) ≤ ∑ k : Fin m, |a k| * |b k| := by
    rw [← hab_one]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← abs_mul]
    exact le_abs_self (a k * b k)
  have hdiff_nonneg : ∀ k : Fin m, 0 ≤ |a k| * (1 - |b k|) := fun k =>
    mul_nonneg (abs_nonneg (a k)) (sub_nonneg.mpr (hb_le k))
  have hdiff_sum : ∑ k : Fin m, |a k| * (1 - |b k|) ≤ 0 := by
    have hsplit : ∑ k : Fin m, |a k| * (1 - |b k|) =
        (∑ k : Fin m, |a k|) - ∑ k : Fin m, |a k| * |b k| := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    linarith
  have hj_le : |a j| * (1 - |b j|) ≤ 0 :=
    (Finset.single_le_sum (fun k _ => hdiff_nonneg k) (Finset.mem_univ j)).trans hdiff_sum
  have hj_eq : |a j| * (1 - |b j|) = 0 := le_antisymm hj_le (hdiff_nonneg j)
  have haj_ne : |a j| ≠ 0 := abs_ne_zero.mpr hij
  have h1b : 1 - |b j| = 0 := (mul_eq_zero.mp hj_eq).resolve_left haj_ne
  linarith

private lemma signedPermutation_of_preserves_cube {m : ℕ} (T : Frame m)
    (hT : ∀ y : Space m, T y ∈ cube m ↔ y ∈ cube m) :
    signedPermutation T := by
  have hTf : ∀ y : Space m, y ∈ cube m → T y ∈ cube m := fun y hy => (hT y).mpr hy
  have hTs : ∀ y : Space m, y ∈ cube m → T.symm y ∈ cube m := by
    intro y hy
    have h1 : T (T.symm y) ∈ cube m := by rw [T.apply_symm_apply]; exact hy
    exact (hT (T.symm y)).mp h1
  have habs_one : ∀ i j : Fin m, T (ebasis j) i ≠ 0 → |T (ebasis j) i| = 1 := by
    intro i j hij
    have hinv : |T.symm (ebasis i) j| = 1 :=
      inv_entry_abs_eq_one_of_preserves_cube T hTf hTs i j hij
    have hinv_ne : T.symm (ebasis i) j ≠ 0 := ne_zero_of_abs_eq_one hinv
    exact inv_entry_abs_eq_one_of_preserves_cube T.symm hTs
      (fun y hy => hTf y hy) j i hinv_ne
  have hex : ∀ i : Fin m, ∃ j : Fin m, T (ebasis j) i ≠ 0 := by
    intro i
    by_contra hall
    push_neg at hall
    have h1 : T (T.symm (ebasis i)) i = 1 := by
      rw [T.apply_symm_apply, ebasis_same]
    rw [frame_apply_eq_sum] at h1
    have h0 : ∑ j : Fin m, T (ebasis j) i * T.symm (ebasis i) j = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hall j, zero_mul]
    linarith
  let f : Fin m → Fin m := fun i => Classical.choose (hex i)
  have hf_ne : ∀ i : Fin m, T (ebasis (f i)) i ≠ 0 := fun i => Classical.choose_spec (hex i)
  let ε : Space m := fun i => T (ebasis (f i)) i
  have hε : ∀ i : Fin m, |ε i| = 1 := fun i => habs_one i (f i) (hf_ne i)
  have hf_uniq : ∀ i j : Fin m, j ≠ f i → T (ebasis j) i = 0 := by
    intro i j hj
    by_contra hne
    have h1 : |T (ebasis j) i| = 1 := habs_one i j hne
    have h2 : |T (ebasis (f i)) i| = 1 := hε i
    have hpair : |T (ebasis j) i| + |T (ebasis (f i)) i| ≤ ∑ k : Fin m, |T (ebasis k) i| := by
      calc |T (ebasis j) i| + |T (ebasis (f i)) i|
          = ∑ k ∈ ({j, f i} : Finset (Fin m)), |T (ebasis k) i| := by rw [Finset.sum_pair hj]
        _ ≤ ∑ k ∈ Finset.univ, |T (ebasis k) i| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => abs_nonneg _)
    have hrow : ∑ k : Fin m, |T (ebasis k) i| ≤ 1 := row_l1_le_one_of_maps_cube T hTf i
    linarith
  have hT_apply : ∀ (x : Space m) (i : Fin m), T x i = ε i * x (f i) := by
    intro x i
    rw [frame_apply_eq_sum]
    rw [Finset.sum_eq_single (f i)]
    · intro j _ hj
      rw [hf_uniq i j hj, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ (f i)) hmem
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hfi
    by_contra hne
    let x : Space m := T.symm (ebasis i₁)
    have hx1 : T x i₁ = 1 := by
      change T (T.symm (ebasis i₁)) i₁ = 1
      rw [T.apply_symm_apply, ebasis_same]
    have hx2 : T x i₂ = 0 := by
      change T (T.symm (ebasis i₁)) i₂ = 0
      rw [T.apply_symm_apply, ebasis_of_ne (Ne.symm hne)]
    rw [hT_apply x i₁] at hx1
    rw [hT_apply x i₂, ← hfi] at hx2
    have hε2 : ε i₂ ≠ 0 := ne_zero_of_abs_eq_one (hε i₂)
    have hxf : x (f i₁) = 0 := (mul_eq_zero.mp hx2).resolve_left hε2
    rw [hxf, mul_zero] at hx1
    exact zero_ne_one hx1
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f hf_inj.bijective_of_finite
  exact ⟨σ, ε, hε, hT_apply⟩

/-!
# Section 4: Part 2 — Classification of Unconditional Centered Parallelepipeds
-/

private def vecDot {m : ℕ} (x y : Space m) : ℝ :=
  ∑ i : Fin m, x i * y i

private lemma vecDot_comm {m : ℕ} (x y : Space m) : vecDot x y = vecDot y x := by
  unfold vecDot
  refine Finset.sum_congr rfl fun i _ => mul_comm (x i) (y i)

private lemma vecDot_signedPerm {m : ℕ} {S : Frame m} (hS : signedPermutation S) (x y : Space m) :
    vecDot (S x) (S y) = vecDot x y := by
  rcases hS with ⟨σ, ε, hε, hS_eq⟩
  unfold vecDot
  have hterm : ∀ i : Fin m, S x i * S y i = x (σ i) * y (σ i) := by
    intro i
    rw [hS_eq, hS_eq]
    calc (ε i * x (σ i)) * (ε i * y (σ i))
        = (ε i) ^ 2 * (x (σ i) * y (σ i)) := by ring
      _ = 1 * (x (σ i) * y (σ i)) := by rw [sq_eq_one_of_abs_eq_one (hε i)]
      _ = x (σ i) * y (σ i) := one_mul _
  simp_rw [hterm]
  exact Equiv.sum_comp σ (fun i => x i * y i)

private lemma vecDot_neg_left {m : ℕ} (x y : Space m) : vecDot (-x) y = -vecDot x y := by
  unfold vecDot
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (-x i) * y i = -(x i * y i)
  ring

private lemma vecDot_add_left {m : ℕ} (x₁ x₂ y : Space m) :
    vecDot (x₁ + x₂) y = vecDot x₁ y + vecDot x₂ y := by
  unfold vecDot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (x₁ i + x₂ i) * y i = x₁ i * y i + x₂ i * y i
  ring

private lemma vecDot_smul_left {m : ℕ} (c : ℝ) (x y : Space m) :
    vecDot (c • x) y = c * vecDot x y := by
  unfold vecDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (c * x i) * y i = c * (x i * y i)
  ring

private lemma vecDot_zero_left {m : ℕ} (y : Space m) : vecDot 0 y = 0 := by
  unfold vecDot
  simp

private lemma vecDot_sum_left {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Space m) (y : Space m) :
    vecDot (∑ k ∈ s, f k) y = ∑ k ∈ s, vecDot (f k) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vecDot_zero_left]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, vecDot_add_left, ih]

private lemma vecDot_ebasis_left {m : ℕ} (a : Fin m) (y : Space m) :
    vecDot (ebasis a) y = y a := by
  unfold vecDot
  rw [Finset.sum_eq_single a]
  · rw [ebasis_same, one_mul]
  · intro i _ hia
    rw [ebasis_of_ne hia, zero_mul]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private lemma abs_coordReflect {m : ℕ} (k : Fin m) (x : Space m) (j : Fin m) :
    |coordReflect k x j| = |x j| := by
  unfold coordReflect
  by_cases h : j = k
  · subst h; rw [Function.update_self, abs_neg]
  · rw [Function.update_of_ne h]

private lemma coordReflectFrame_ebasis_self {m : ℕ} (k : Fin m) :
    coordReflectFrame k (ebasis k) = -ebasis k := by
  ext j
  change coordReflect k (ebasis k) j = -(ebasis k j)
  unfold coordReflect
  by_cases h : j = k
  · subst h; rw [Function.update_self]
  · rw [Function.update_of_ne h, ebasis_of_ne h, neg_zero]

private lemma coordReflectFrame_ebasis_ne {m : ℕ} {k l : Fin m} (hkl : l ≠ k) :
    coordReflectFrame k (ebasis l) = ebasis l := by
  ext j
  change coordReflect k (ebasis l) j = ebasis l j
  unfold coordReflect
  by_cases h : j = k
  · subst h
    rw [Function.update_self, ebasis_of_ne (Ne.symm hkl), neg_zero]
  · rw [Function.update_of_ne h]

private lemma sub_coordReflectFrame {m : ℕ} (k : Fin m) (x : Space m) :
    x - coordReflectFrame k x = (2 * x k) • ebasis k := by
  ext j
  change x j - coordReflect k x j = (2 * x k) * ebasis k j
  unfold coordReflect
  by_cases h : j = k
  · subst h
    rw [Function.update_self, ebasis_same]
    ring
  · rw [Function.update_of_ne h, ebasis_of_ne h]
    ring

private lemma unconditional_of_isIntervalDiamondProduct {m : ℕ} {P : Set (Space m)}
    (hP : IsIntervalDiamondProduct P) : Unconditional P := by
  rcases hP with ⟨S₁, S₂, r, _, _, _, _, _, rfl⟩
  intro k x hx
  rcases hx with ⟨hx₁, hx₂⟩
  refine ⟨fun i hi => ?_, fun p hp => ?_⟩
  · rw [abs_coordReflect]; exact hx₁ i hi
  · rw [abs_coordReflect, abs_coordReflect]; exact hx₂ p hp

private def vecSupp {m : ℕ} (w : Space m) : Finset (Fin m) :=
  Finset.univ.filter fun a => w a ≠ 0

private def vecScale {m : ℕ} (w : Space m) : ℝ :=
  (∑ a : Fin m, |w a|) / ((vecSupp w).card : ℝ)

private lemma mem_vecSupp_iff {m : ℕ} (w : Space m) (a : Fin m) :
    a ∈ vecSupp w ↔ w a ≠ 0 := by
  rw [vecSupp, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ a, h⟩⟩

private def IsType1 {m : ℕ} (w : Space m) : Prop :=
  ∃ (a : Fin m) (c : ℝ), c ≠ 0 ∧ w = c • ebasis a

private def IsType2 {m : ℕ} (w : Space m) : Prop :=
  ∃ (a b : Fin m) (s c : ℝ), a < b ∧ |s| = 1 ∧ c ≠ 0 ∧ w = c • (ebasis a + s • ebasis b)

private lemma type1_supp_and_scale {m : ℕ} {a : Fin m} {c : ℝ} (hc : c ≠ 0) :
    vecSupp (c • ebasis a) = {a} ∧
    (vecSupp (c • ebasis a)).card = 1 ∧
    vecScale (c • ebasis a) = |c| := by
  have hsupp : vecSupp (c • ebasis a) = {a} := by
    ext i
    rw [mem_vecSupp_iff, Finset.mem_singleton, Pi.smul_apply, smul_eq_mul, ebasis_apply]
    by_cases h : i = a
    · subst h; rw [if_pos rfl, mul_one]; exact ⟨fun _ => rfl, fun _ => hc⟩
    · rw [if_neg h, mul_zero]; exact ⟨fun h0 => absurd rfl h0, fun hi => absurd hi h⟩
  have hcard : (vecSupp (c • ebasis a)).card = 1 := by
    rw [hsupp, Finset.card_singleton]
  have hscale : vecScale (c • ebasis a) = |c| := by
    unfold vecScale
    rw [hcard, Nat.cast_one, div_one, Finset.sum_eq_single a]
    · rw [Pi.smul_apply, smul_eq_mul, ebasis_same, mul_one]
    · intro i _ hia
      rw [Pi.smul_apply, smul_eq_mul, ebasis_of_ne hia, mul_zero, abs_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  exact ⟨hsupp, hcard, hscale⟩

private lemma type2_apply {m : ℕ} {a b : Fin m} {s c : ℝ} (hab : a < b) :
    (c • (ebasis a + s • ebasis b)) a = c ∧
    (c • (ebasis a + s • ebasis b)) b = c * s ∧
    ∀ i : Fin m, i ≠ a → i ≠ b → (c • (ebasis a + s • ebasis b)) i = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · change c * (ebasis a a + s * ebasis b a) = c
    rw [ebasis_same, ebasis_of_ne (ne_of_lt hab), mul_zero, add_zero, mul_one]
  · change c * (ebasis a b + s * ebasis b b) = c * s
    rw [ebasis_of_ne (ne_of_gt hab), ebasis_same, mul_one, zero_add]
  · intro i hia hib
    change c * (ebasis a i + s * ebasis b i) = 0
    rw [ebasis_of_ne hia, ebasis_of_ne hib, mul_zero, add_zero, mul_zero]

private lemma type2_supp_and_scale {m : ℕ} {a b : Fin m} {s c : ℝ}
    (hab : a < b) (hs : |s| = 1) (hc : c ≠ 0) :
    vecSupp (c • (ebasis a + s • ebasis b)) = {a, b} ∧
    (vecSupp (c • (ebasis a + s • ebasis b))).card = 2 ∧
    vecScale (c • (ebasis a + s • ebasis b)) = |c| := by
  let u : Space m := c • (ebasis a + s • ebasis b)
  have hua : u a = c := (type2_apply (s := s) (c := c) hab).1
  have hub : u b = c * s := (type2_apply (s := s) (c := c) hab).2.1
  have hui : ∀ i : Fin m, i ≠ a → i ≠ b → u i = 0 := (type2_apply (s := s) (c := c) hab).2.2
  have hcs_ne : c * s ≠ 0 := mul_ne_zero hc (ne_zero_of_abs_eq_one hs)
  have hsupp : vecSupp u = {a, b} := by
    ext i
    rw [mem_vecSupp_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hia : i = a
    · subst hia; exact ⟨fun _ => Or.inl rfl, fun _ => by rw [hua]; exact hc⟩
    · by_cases hib : i = b
      · subst hib; exact ⟨fun _ => Or.inr rfl, fun _ => by rw [hub]; exact hcs_ne⟩
      · exact ⟨fun hne => absurd (hui i hia hib) hne,
          fun hor => hor.elim (fun h => absurd h hia) (fun h => absurd h hib)⟩
  have hcard : (vecSupp u).card = 2 := by
    rw [hsupp, Finset.card_pair (ne_of_lt hab)]
  have hscale : vecScale u = |c| := by
    unfold vecScale
    rw [hcard]
    have hsum : ∑ i : Fin m, |u i| = 2 * |c| := by
      have hsub : ∑ i ∈ ({a, b} : Finset (Fin m)), |u i| = ∑ i ∈ Finset.univ, |u i| := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [hui i hi.1 hi.2, abs_zero]
      rw [← hsub, Finset.sum_pair (ne_of_lt hab), hua, hub, abs_mul, hs, mul_one]
      ring
    rw [hsum]
    push_cast
    ring
  exact ⟨hsupp, hcard, hscale⟩

private lemma cols_orthog_and_type {m : ℕ} {B : Frame m}
    (hunc : Unconditional (B '' cube m)) :
    let A : Frame m := B.symm
    let v : Fin m → Space m := fun k => A (ebasis k)
    (∀ k l : Fin m, k ≠ l → vecDot (v k) (v l) = 0) ∧
    (∀ k : Fin m, IsType1 (v k) ∨ IsType2 (v k)) := by
  let A : Frame m := B.symm
  let v : Fin m → Space m := fun k => A (ebasis k)
  have hcol : ∀ k : Fin m,
      (∀ l : Fin m, k ≠ l → vecDot (v k) (v l) = 0) ∧ (IsType1 (v k) ∨ IsType2 (v k)) := by
    intro k
    let R : Frame m := coordReflectFrame k
    let T : Frame m := A * R * A⁻¹
    have hTk_inv : ∀ y : Space m, T (T y) = y := by
      intro y
      change A (R (A.symm (A (R (A.symm y))))) = y
      rw [A.symm_apply_apply]
      have hRR : R (R (A.symm y)) = A.symm y := R.left_inv (A.symm y)
      rw [hRR, A.apply_symm_apply]
    have hTk_fwd : ∀ y : Space m, y ∈ cube m → T y ∈ cube m := by
      intro y hy
      have hBy : B y ∈ B '' cube m := ⟨y, hy, rfl⟩
      have hRBy : R (B y) ∈ B '' cube m := hunc k (B y) hBy
      rcases hRBy with ⟨z, hz, hBz⟩
      have hz_eq : T y = z := by
        change B.symm (R (B y)) = z
        rw [← hBz, B.symm_apply_apply]
      rwa [hz_eq]
    have hTk_cube : ∀ y : Space m, T y ∈ cube m ↔ y ∈ cube m :=
      fun y => ⟨fun hTy => by rw [← hTk_inv y]; exact hTk_fwd (T y) hTy, hTk_fwd y⟩
    have hTk_sp : signedPermutation T := signedPermutation_of_preserves_cube T hTk_cube
    have hTk_A : ∀ x : Space m, T (A x) = A (R x) := by
      intro x
      change A (R (A.symm (A x))) = A (R x)
      rw [A.symm_apply_apply]
    have hTk_vk : T (v k) = -v k := by
      change T (A (ebasis k)) = -A (ebasis k)
      rw [hTk_A, coordReflectFrame_ebasis_self, map_neg]
    have horth_k : ∀ l : Fin m, k ≠ l → vecDot (v k) (v l) = 0 := by
      intro l hkl
      have hTk_vl : T (v l) = v l := by
        change T (A (ebasis l)) = A (ebasis l)
        rw [hTk_A, coordReflectFrame_ebasis_ne (Ne.symm hkl)]
      have hd : vecDot (v k) (v l) = -vecDot (v k) (v l) := by
        calc vecDot (v k) (v l)
            = vecDot (T (v k)) (T (v l)) := (vecDot_signedPerm hTk_sp (v k) (v l)).symm
          _ = vecDot (-v k) (v l) := by rw [hTk_vk, hTk_vl]
          _ = -vecDot (v k) (v l) := vecDot_neg_left (v k) (v l)
      linarith
    have htype_k : IsType1 (v k) ∨ IsType2 (v k) := by
      rcases hTk_sp with ⟨σ, ε, hε, hT_eq⟩
      have h_invol : ∀ a : Fin m, σ (σ a) = a ∧ ε (σ a) = ε a := by
        intro a
        let d : Fin m := σ (σ a)
        have h1 : ebasis d a = ε a * ε (σ a) := by
          calc ebasis d a
              = T (T (ebasis d)) a := by rw [hTk_inv]
            _ = ε a * (T (ebasis d) (σ a)) := hT_eq (T (ebasis d)) a
            _ = ε a * (ε (σ a) * ebasis d (σ (σ a))) := by rw [hT_eq (ebasis d) (σ a)]
            _ = ε a * (ε (σ a) * 1) := by
                change ε a * (ε (σ a) * ebasis d d) = _
                rw [ebasis_same]
            _ = ε a * ε (σ a) := by ring
        have hne : ebasis d a ≠ 0 := by
          rw [h1]
          exact mul_ne_zero (ne_zero_of_abs_eq_one (hε a)) (ne_zero_of_abs_eq_one (hε (σ a)))
        have had : a = d := by
          by_contra h_ne
          exact hne (ebasis_of_ne h_ne)
        have hprod : ε a * ε (σ a) = 1 := by
          rw [← h1, ← had, ebasis_same]
        have hε_eq : ε (σ a) = ε a := by
          calc ε (σ a)
              = (ε a) ^ 2 * ε (σ a) := by rw [sq_eq_one_of_abs_eq_one (hε a), one_mul]
            _ = ε a * (ε a * ε (σ a)) := by ring
            _ = ε a * 1 := by rw [hprod]
            _ = ε a := mul_one _
        exact ⟨had.symm, hε_eq⟩
      have hT_ebasis : ∀ a : Fin m, T (ebasis a) = (ε a) • ebasis (σ a) := by
        intro a
        ext i
        rw [hT_eq, Pi.smul_apply, smul_eq_mul, ebasis_apply, ebasis_apply]
        by_cases hi : i = σ a
        · subst hi
          rw [if_pos (h_invol a).1, if_pos rfl, (h_invol a).2]
        · have hne : σ i ≠ a := by
            intro h_eq
            apply hi
            rw [← h_eq, (h_invol i).1]
          rw [if_neg hne, if_neg hi, mul_zero, mul_zero]
      have hsub_y : ∀ y : Space m, y - T y = (2 * A.symm y k) • v k := by
        intro y
        calc y - T y
            = A (A.symm y) - T (A (A.symm y)) := by rw [A.apply_symm_apply]
          _ = A (A.symm y) - A (R (A.symm y)) := by rw [hTk_A]
          _ = A (A.symm y - R (A.symm y)) := (map_sub A _ _).symm
          _ = A ((2 * A.symm y k) • ebasis k) := by rw [sub_coordReflectFrame]
          _ = (2 * A.symm y k) • v k := map_smul A _ _
      have hex_a : ∃ a : Fin m, ebasis a - T (ebasis a) ≠ 0 := by
        by_contra hall
        push_neg at hall
        have hTid : ∀ y : Space m, T y = y := by
          intro y
          conv_lhs => rw [space_eq_sum_ebasis y]
          conv_rhs => rw [space_eq_sum_ebasis y]
          rw [map_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul, (sub_eq_zero.mp (hall a)).symm]
        have hvk0 : v k = 0 := by
          have h1 : T (v k) = v k := hTid (v k)
          rw [hTk_vk] at h1
          ext i
          have hi : -(v k i) = v k i := congr_fun h1 i
          change v k i = 0
          linarith
        have heb0 : ebasis k = 0 := A.injective (hvk0.trans (map_zero A).symm)
        exact ebasis_ne_zero k heb0
      rcases hex_a with ⟨a, hw_ne⟩
      let μ_a : ℝ := 2 * A.symm (ebasis a) k
      have hw_eq : ebasis a - T (ebasis a) = μ_a • v k := hsub_y (ebasis a)
      have hμ_ne : μ_a ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hw_eq
        exact hw_ne hw_eq
      have hvk_eq : v k = μ_a⁻¹ • (ebasis a - (ε a) • ebasis (σ a)) := by
        calc v k
            = (μ_a⁻¹ * μ_a) • v k := by rw [inv_mul_cancel₀ hμ_ne, one_smul]
          _ = μ_a⁻¹ • (μ_a • v k) := mul_smul _ _ _
          _ = μ_a⁻¹ • (ebasis a - T (ebasis a)) := by rw [← hw_eq]
          _ = μ_a⁻¹ • (ebasis a - (ε a) • ebasis (σ a)) := by rw [hT_ebasis a]
      by_cases hσa : σ a = a
      · left
        have h1ε_ne : 1 - ε a ≠ 0 := by
          intro h0
          apply hw_ne
          rw [hT_ebasis a, hσa]
          ext i
          change ebasis a i - ε a * ebasis a i = 0
          have hε1 : ε a = 1 := by linarith
          rw [hε1, one_mul, sub_self]
        refine ⟨a, μ_a⁻¹ * (1 - ε a), mul_ne_zero (inv_ne_zero hμ_ne) h1ε_ne, ?_⟩
        rw [hvk_eq, hσa]
        ext i
        change μ_a⁻¹ * (ebasis a i - ε a * ebasis a i) = (μ_a⁻¹ * (1 - ε a)) * ebasis a i
        ring
      · right
        let b : Fin m := σ a
        let s₀ : ℝ := -ε a
        have hs₀ : |s₀| = 1 := by
          dsimp only [s₀]
          rw [abs_neg, hε a]
        rcases lt_or_gt_of_ne (Ne.symm hσa) with hab | hba
        · refine ⟨a, b, s₀, μ_a⁻¹, hab, hs₀, inv_ne_zero hμ_ne, ?_⟩
          rw [hvk_eq]
          ext i
          change μ_a⁻¹ * (ebasis a i - ε a * ebasis b i) =
            μ_a⁻¹ * (ebasis a i + (-ε a) * ebasis b i)
          ring
        · refine ⟨b, a, s₀, μ_a⁻¹ * s₀, hba, hs₀,
            mul_ne_zero (inv_ne_zero hμ_ne) (ne_zero_of_abs_eq_one hs₀), ?_⟩
          rw [hvk_eq]
          ext i
          have hs₀_sq : s₀ ^ 2 = 1 := sq_eq_one_of_abs_eq_one hs₀
          change μ_a⁻¹ * (ebasis a i - ε a * ebasis b i) =
            (μ_a⁻¹ * s₀) * (ebasis b i + s₀ * ebasis a i)
          calc μ_a⁻¹ * (ebasis a i - ε a * ebasis b i)
              = μ_a⁻¹ * (1 * ebasis a i + s₀ * ebasis b i) := by dsimp only [s₀]; ring
            _ = μ_a⁻¹ * (s₀ ^ 2 * ebasis a i + s₀ * ebasis b i) := by rw [hs₀_sq]
            _ = (μ_a⁻¹ * s₀) * (ebasis b i + s₀ * ebasis a i) := by ring
    exact ⟨horth_k, htype_k⟩
  exact ⟨fun k l hkl => (hcol k).1 l hkl, fun k => (hcol k).2⟩

private lemma type2_unique_partner {m : ℕ} (A : Frame m)
    (horth : ∀ k l : Fin m, k ≠ l → vecDot (A (ebasis k)) (A (ebasis l)) = 0)
    (htype : ∀ k : Fin m, IsType1 (A (ebasis k)) ∨ IsType2 (A (ebasis k)))
    {k a b : Fin m} {s c_k : ℝ}
    (hab : a < b) (hs : |s| = 1) (hck : c_k ≠ 0)
    (hvk : A (ebasis k) = c_k • (ebasis a + s • ebasis b)) :
    ∃ l : Fin m, l ≠ k ∧
      (∃ c_l : ℝ, c_l ≠ 0 ∧ A (ebasis l) = c_l • (ebasis a + (-s) • ebasis b)) ∧
      (∀ m' : Fin m, m' ≠ k → m' ≠ l → A (ebasis m') a = 0 ∧ A (ebasis m') b = 0) := by
  let v : Fin m → Space m := fun i => A (ebasis i)
  have hs_ne : s ≠ 0 := ne_zero_of_abs_eq_one hs
  have hs_sq : s ^ 2 = 1 := sq_eq_one_of_abs_eq_one hs
  have hdot_vk : ∀ y : Space m, vecDot (v k) y = c_k * (y a + s * y b) := by
    intro y
    change vecDot (A (ebasis k)) y = c_k * (y a + s * y b)
    rw [hvk, vecDot_smul_left, vecDot_add_left, vecDot_ebasis_left, vecDot_smul_left,
      vecDot_ebasis_left]
  have hrel : ∀ m' : Fin m, m' ≠ k → v m' a + s * v m' b = 0 := by
    intro m' hm'
    have h0 : vecDot (v k) (v m') = 0 := horth k m' (Ne.symm hm')
    rw [hdot_vk (v m')] at h0
    exact (mul_eq_zero.mp h0).resolve_left hck
  let u : Space m := ebasis a + (-s) • ebasis b
  have hua : u a = 1 := by
    change ebasis a a + (-s) * ebasis b a = 1
    rw [ebasis_same, ebasis_of_ne (ne_of_lt hab), mul_zero, add_zero]
  have hub : u b = -s := by
    change ebasis a b + (-s) * ebasis b b = -s
    rw [ebasis_of_ne (ne_of_gt hab), ebasis_same, mul_one, zero_add]
  have hdot_vku : vecDot (v k) u = 0 := by
    rw [hdot_vk u, hua, hub]
    calc c_k * (1 + s * (-s)) = c_k * (1 - s ^ 2) := by ring
      _ = c_k * 0 := by rw [hs_sq, sub_self]
      _ = 0 := mul_zero _
  have hdot_uu_pos : (1 : ℝ) ≤ vecDot u u := by
    unfold vecDot
    calc (1 : ℝ) = (u a) ^ 2 := by rw [hua]; norm_num
      _ = u a * u a := sq (u a)
      _ ≤ ∑ i : Fin m, u i * u i :=
          Finset.single_le_sum (fun i _ => mul_self_nonneg (u i)) (Finset.mem_univ a)
  have hu_expand : u = ∑ m' : Fin m, (A.symm u m') • v m' := by
    calc u = A (A.symm u) := (A.apply_symm_apply u).symm
      _ = A (∑ m' : Fin m, (A.symm u m') • ebasis m') := by
          conv_lhs => rw [space_eq_sum_ebasis (A.symm u)]
      _ = ∑ m' : Fin m, (A.symm u m') • v m' := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun m' _ => map_smul A _ _
  have hex_l : ∃ l : Fin m, l ≠ k ∧ vecDot (v l) u ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hduu0 : vecDot u u = 0 := by
      calc vecDot u u
          = vecDot (∑ m' : Fin m, (A.symm u m') • v m') u := by rw [← hu_expand]
        _ = ∑ m' : Fin m, vecDot ((A.symm u m') • v m') u := vecDot_sum_left _ _ _
        _ = 0 := by
          refine Finset.sum_eq_zero fun m' _ => ?_
          rw [vecDot_smul_left]
          by_cases hm' : m' = k
          · subst hm'; rw [hdot_vku, mul_zero]
          · rw [hall m' hm', mul_zero]
    linarith
  rcases hex_l with ⟨l, hlk, hdot_lu⟩
  have hlu_val : vecDot (v l) u = v l a - s * v l b := by
    rw [vecDot_comm]
    change vecDot (ebasis a + (-s) • ebasis b) (v l) = v l a - s * v l b
    rw [vecDot_add_left, vecDot_ebasis_left, vecDot_smul_left, vecDot_ebasis_left]
    ring
  have hrel_l : v l a + s * v l b = 0 := hrel l hlk
  have hvlb_ne : v l b ≠ 0 := by
    intro hb0
    have ha0 : v l a = 0 := by rw [hb0, mul_zero, add_zero] at hrel_l; exact hrel_l
    apply hdot_lu
    rw [hlu_val, ha0, hb0, mul_zero, sub_self]
  have hvla_ne : v l a ≠ 0 := by
    intro ha0
    rw [ha0, zero_add] at hrel_l
    exact hvlb_ne ((mul_eq_zero.mp hrel_l).resolve_left hs_ne)
  have ha_in : a ∈ vecSupp (v l) := (mem_vecSupp_iff (v l) a).mpr hvla_ne
  have hb_in : b ∈ vecSupp (v l) := (mem_vecSupp_iff (v l) b).mpr hvlb_ne
  have hsub_ab : ({a, b} : Finset (Fin m)) ⊆ vecSupp (v l) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha_in
    · exact hb_in
  have hcard_ge : 2 ≤ (vecSupp (v l)).card := by
    calc 2 = ({a, b} : Finset (Fin m)).card := (Finset.card_pair (ne_of_lt hab)).symm
      _ ≤ (vecSupp (v l)).card := Finset.card_le_card hsub_ab
  have hvl_t2 : IsType2 (v l) := by
    rcases htype l with ⟨a', c', hc', hvl1⟩ | ht2
    · exfalso
      have hc1 : (vecSupp (v l)).card = 1 := by
        change (vecSupp (A (ebasis l))).card = 1
        rw [hvl1]
        exact (type1_supp_and_scale hc').2.1
      omega
    · exact ht2
  rcases hvl_t2 with ⟨a', b', s', c_l, ha'b', hs', hcl, hvl_eq⟩
  have hsupp_vl : vecSupp (v l) = {a', b'} := by
    rw [hvl_eq]
    exact (type2_supp_and_scale ha'b' hs' hcl).1
  rw [hsupp_vl, Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
  have ha_eq : a' = a := by
    rcases ha_in with h1 | h2 <;> rcases hb_in with h3 | h4
    · exact h1.symm
    · exact h1.symm
    · exfalso; rw [h2, h3] at hab; exact lt_asymm ha'b' hab
    · exfalso; rw [h2, h4] at hab; exact lt_irrefl b' hab
  have hb_eq : b' = b := by
    rcases ha_in with h1 | h2 <;> rcases hb_in with h3 | h4
    · exfalso; rw [h1, h3] at hab; exact lt_irrefl a' hab
    · exact h4.symm
    · exfalso; rw [h2, h3] at hab; exact lt_asymm ha'b' hab
    · exfalso; rw [h2, h4] at hab; exact lt_irrefl b' hab
  subst a'
  subst b'
  obtain ⟨hvla_val, hvlb_val, _⟩ := type2_apply (s := s') (c := c_l) hab
  have hvla_c : v l a = c_l := by
    rw [hvl_eq]; exact hvla_val
  have hvlb_cs : v l b = c_l * s' := by
    rw [hvl_eq]; exact hvlb_val
  have hs'_eq : s' = -s := by
    rw [hvla_c, hvlb_cs] at hrel_l
    have h1 : c_l * (1 + s * s') = 0 := by linarith
    have h2 : 1 + s * s' = 0 := (mul_eq_zero.mp h1).resolve_left hcl
    calc s' = 1 * s' := (one_mul s').symm
      _ = s ^ 2 * s' := by rw [hs_sq]
      _ = s * (s * s') := by ring
      _ = s * (-1) := by
          have hss' : s * s' = -1 := by linarith
          rw [hss']
      _ = -s := by ring
  rw [hs'_eq] at hvl_eq
  refine ⟨l, hlk, ⟨c_l, hcl, hvl_eq⟩, ?_⟩
  intro m' hm'k hm'l
  have eq1 : v m' a + s * v m' b = 0 := hrel m' hm'k
  have eq2 : v m' a - s * v m' b = 0 := by
    have h0 : vecDot (v l) (v m') = 0 := horth l m' (Ne.symm hm'l)
    rw [hvl_eq, vecDot_smul_left, vecDot_add_left, vecDot_ebasis_left, vecDot_smul_left,
      vecDot_ebasis_left] at h0
    have hsum : v m' a + (-s) * v m' b = 0 := (mul_eq_zero.mp h0).resolve_left hcl
    linarith
  have hm'a : v m' a = 0 := by linarith
  have hsm'b : s * v m' b = 0 := by linarith
  have hm'b : v m' b = 0 := (mul_eq_zero.mp hsm'b).resolve_left hs_ne
  exact ⟨hm'a, hm'b⟩

private structure Type1Data {m : ℕ} (A : Frame m) (k : Fin m) where
  a : Fin m
  c : ℝ
  hc : c ≠ 0
  hvk : A (ebasis k) = c • ebasis a
  hsupp : vecSupp (A (ebasis k)) = {a}
  hcard : (vecSupp (A (ebasis k))).card = 1
  hscale : vecScale (A (ebasis k)) = |c|
  hisol : ∀ m' : Fin m, m' ≠ k → A (ebasis m') a = 0

private structure Type2Data {m : ℕ} (A : Frame m) (k : Fin m) where
  l : Fin m
  a : Fin m
  b : Fin m
  s : ℝ
  c_k : ℝ
  c_l : ℝ
  hlk : l ≠ k
  hab : a < b
  hs : |s| = 1
  hck : c_k ≠ 0
  hcl : c_l ≠ 0
  hvk : A (ebasis k) = c_k • (ebasis a + s • ebasis b)
  hvl : A (ebasis l) = c_l • (ebasis a + (-s) • ebasis b)
  hsupp_k : vecSupp (A (ebasis k)) = {a, b}
  hsupp_l : vecSupp (A (ebasis l)) = {a, b}
  hcard_k : (vecSupp (A (ebasis k))).card = 2
  hscale_k : vecScale (A (ebasis k)) = |c_k|
  hscale_l : vecScale (A (ebasis l)) = |c_l|
  hrest : ∀ m' : Fin m, m' ≠ k → m' ≠ l → A (ebasis m') a = 0 ∧ A (ebasis m') b = 0
  hsupp_iff : ∀ m' : Fin m, vecSupp (A (ebasis m')) = vecSupp (A (ebasis k)) ↔ m' = k ∨ m' = l

private lemma isIntervalDiamondProduct_of_unconditional {m : ℕ} {P : Set (Space m)}
    (hpar : parallelotope P) (hunc : Unconditional P) :
    IsIntervalDiamondProduct P := by
  rcases hpar with ⟨B, rfl⟩
  let A : Frame m := B.symm
  let v : Fin m → Space m := fun k => A (ebasis k)
  obtain ⟨horth, htype⟩ := cols_orthog_and_type hunc
  let supp : Fin m → Finset (Fin m) := fun k => vecSupp (v k)
  let r : Fin m → ℝ := fun k => (vecScale (v k))⁻¹
  let S₁ : Finset (Fin m) := Finset.univ.filter fun k => (supp k).card = 1
  let S₂ : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun p => p.1 < p.2 ∧ supp p.1 = supp p.2

  have hA_coord : ∀ (x : Space m) (a : Fin m), A x a = ∑ m' : Fin m, x m' * v m' a := by
    intro x a
    have hAx : A x = ∑ m' : Fin m, x m' • v m' := by
      conv_lhs => rw [space_eq_sum_ebasis x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m' _ => map_smul A _ _
    rw [hAx, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]

  have htype1_isol : ∀ k : Fin m, IsType1 (v k) → Nonempty (Type1Data A k) := by
    intro k hk1
    rcases hk1 with ⟨a, c, hc, hvk⟩
    obtain ⟨hsupp_c, hcard_c, hscale_c⟩ := type1_supp_and_scale (a := a) hc
    have hsupp_k : vecSupp (A (ebasis k)) = {a} := by
      change vecSupp (v k) = {a}; rw [hvk]; exact hsupp_c
    have hcard_k : (vecSupp (A (ebasis k))).card = 1 := by
      change (vecSupp (v k)).card = 1; rw [hvk]; exact hcard_c
    have hscale_k : vecScale (A (ebasis k)) = |c| := by
      change vecScale (v k) = |c|; rw [hvk]; exact hscale_c
    have hisol : ∀ m' : Fin m, m' ≠ k → A (ebasis m') a = 0 := by
      intro m' hm'
      have h0 : vecDot (v k) (v m') = 0 := horth k m' (Ne.symm hm')
      rw [hvk, vecDot_smul_left, vecDot_ebasis_left] at h0
      exact (mul_eq_zero.mp h0).resolve_left hc
    exact ⟨⟨a, c, hc, hvk, hsupp_k, hcard_k, hscale_k, hisol⟩⟩

  have htype2_part : ∀ k : Fin m, IsType2 (v k) → Nonempty (Type2Data A k) := by
    intro k hk2
    rcases hk2 with ⟨a, b, s, c_k, hab, hs, hck, hvk⟩
    obtain ⟨l, hlk, ⟨c_l, hcl, hvl⟩, hrest⟩ :=
      type2_unique_partner A horth htype hab hs hck hvk
    have hns : |-s| = 1 := by rw [abs_neg, hs]
    obtain ⟨hsupp_ck, hcard_ck, hscale_ck⟩ := type2_supp_and_scale hab hs hck
    obtain ⟨hsupp_cl, _, hscale_cl⟩ := type2_supp_and_scale hab hns hcl
    have hsupp_k : vecSupp (A (ebasis k)) = {a, b} := by
      change vecSupp (v k) = {a, b}; rw [hvk]; exact hsupp_ck
    have hsupp_l : vecSupp (A (ebasis l)) = {a, b} := by
      rw [hvl]; exact hsupp_cl
    have hcard_k : (vecSupp (A (ebasis k))).card = 2 := by
      change (vecSupp (v k)).card = 2; rw [hvk]; exact hcard_ck
    have hscale_k : vecScale (A (ebasis k)) = |c_k| := by
      change vecScale (v k) = |c_k|; rw [hvk]; exact hscale_ck
    have hscale_l : vecScale (A (ebasis l)) = |c_l| := by
      rw [hvl]; exact hscale_cl
    have hsupp_iff : ∀ m' : Fin m,
        vecSupp (A (ebasis m')) = vecSupp (A (ebasis k)) ↔ m' = k ∨ m' = l := by
      intro m'
      constructor
      · intro hsm'
        by_contra hnot
        rw [not_or] at hnot
        have ha0 : A (ebasis m') a = 0 := (hrest m' hnot.1 hnot.2).1
        have hain : a ∈ vecSupp (A (ebasis m')) := by
          rw [hsm', hsupp_k, Finset.mem_insert]
          exact Or.inl rfl
        exact ((mem_vecSupp_iff (A (ebasis m')) a).mp hain) ha0
      · rintro (rfl | rfl)
        · rfl
        · rw [hsupp_l, hsupp_k]
    exact ⟨⟨l, a, b, s, c_k, c_l, hlk, hab, hs, hck, hcl, hvk, hvl,
      hsupp_k, hsupp_l, hcard_k, hscale_k, hscale_l, hrest, hsupp_iff⟩⟩

  have hmem_S₁_iff : ∀ k : Fin m, k ∈ S₁ ↔ IsType1 (v k) := by
    intro k
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_, hcard1⟩
      rcases htype k with h1 | h2
      · exact h1
      · obtain ⟨d⟩ := htype2_part k h2
        have hc2 : (supp k).card = 2 := d.hcard_k
        omega
    · intro h1
      obtain ⟨d⟩ := htype1_isol k h1
      exact ⟨Finset.mem_univ k, d.hcard⟩

  have hcond1 : ∀ i : Fin m, 0 < r i := by
    intro i
    rcases htype i with h1 | h2
    · obtain ⟨d⟩ := htype1_isol i h1
      dsimp only [r, v]
      rw [d.hscale]
      exact inv_pos.mpr (abs_pos.mpr d.hc)
    · obtain ⟨d⟩ := htype2_part i h2
      dsimp only [r, v]
      rw [d.hscale_k]
      exact inv_pos.mpr (abs_pos.mpr d.hck)

  have hcond2 : ∀ p ∈ S₂, p.1 < p.2 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact hp.2.1

  have hcond3 : ∀ p ∈ S₂, p.1 ∉ S₁ ∧ p.2 ∉ S₁ := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨_, hlt, hsupp_eq⟩
    have hp1_not : p.1 ∉ S₁ := by
      intro hp1
      obtain ⟨d⟩ := htype1_isol p.1 ((hmem_S₁_iff p.1).mp hp1)
      have ha_in2 : d.a ∈ supp p.2 := by
        rw [← hsupp_eq]
        change d.a ∈ vecSupp (A (ebasis p.1))
        rw [d.hsupp, Finset.mem_singleton]
      exact ((mem_vecSupp_iff (v p.2) d.a).mp ha_in2) (d.hisol p.2 (ne_of_gt hlt))
    have hp2_not : p.2 ∉ S₁ := by
      intro hp2
      rw [Finset.mem_filter] at hp1_not hp2
      apply hp1_not
      exact ⟨Finset.mem_univ p.1, by rw [hsupp_eq, hp2.2]⟩
    exact ⟨hp1_not, hp2_not⟩

  have hcond4 : ∀ p ∈ S₂, ∀ q ∈ S₂, p ≠ q →
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
    intro p hp q hq hpq
    have hp1_t2 : IsType2 (v p.1) := by
      rcases htype p.1 with h1 | h2
      · exact absurd ((hmem_S₁_iff p.1).mpr h1) (hcond3 p hp).1
      · exact h2
    obtain ⟨d⟩ := htype2_part p.1 hp1_t2
    rw [Finset.mem_filter] at hp hq
    rcases hp with ⟨_, hp_lt, hp_supp⟩
    rcases hq with ⟨_, hq_lt, hq_supp⟩
    have hp2_eq_l : p.2 = d.l := by
      rcases (d.hsupp_iff p.2).mp hp_supp.symm with h_eq | h_eq
      · exact absurd h_eq (ne_of_gt hp_lt)
      · exact h_eq
    have h_same_pair : supp q.1 = supp p.1 → False := by
      intro hqp
      have hq1_mem : q.1 = p.1 ∨ q.1 = p.2 := by
        rw [hp2_eq_l]
        exact (d.hsupp_iff q.1).mp hqp
      have hq2_mem : q.2 = p.1 ∨ q.2 = p.2 := by
        rw [hp2_eq_l]
        exact (d.hsupp_iff q.2).mp (hq_supp.symm.trans hqp)
      have heq_pq : p = q := by
        refine Prod.ext ?_ ?_
        · rcases hq1_mem with h1 | h1 <;> rcases hq2_mem with h2 | h2
          · exfalso; rw [h1, h2] at hq_lt; exact lt_irrefl p.1 hq_lt
          · exact h1.symm
          · exfalso; rw [h1, h2] at hq_lt; exact lt_asymm hp_lt hq_lt
          · exfalso; rw [h1, h2] at hq_lt; exact lt_irrefl p.2 hq_lt
        · rcases hq1_mem with h1 | h1 <;> rcases hq2_mem with h2 | h2
          · exfalso; rw [h1, h2] at hq_lt; exact lt_irrefl p.1 hq_lt
          · exact h2.symm
          · exfalso; rw [h1, h2] at hq_lt; exact lt_asymm hp_lt hq_lt
          · exfalso; rw [h1, h2] at hq_lt; exact lt_irrefl p.2 hq_lt
      exact hpq heq_pq
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact h_same_pair (by rw [← h])
    · intro h; exact h_same_pair (by rw [hq_supp, ← h])
    · intro h; exact h_same_pair (by rw [← h, hp_supp])
    · intro h; exact h_same_pair (by rw [hq_supp, ← h, hp_supp])

  have hcond5 : ∀ k : Fin m, k ∈ S₁ ∨ ∃ p ∈ S₂, k = p.1 ∨ k = p.2 := by
    intro k
    rcases htype k with h1 | h2
    · exact Or.inl ((hmem_S₁_iff k).mpr h1)
    · right
      obtain ⟨d⟩ := htype2_part k h2
      have hkl_supp : supp k = supp d.l := by
        change vecSupp (A (ebasis k)) = vecSupp (A (ebasis d.l))
        rw [d.hsupp_k, d.hsupp_l]
      rcases lt_or_gt_of_ne (Ne.symm d.hlk) with hkl | hlk_lt
      · refine ⟨(k, d.l), ?_, Or.inl rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ (k, d.l), hkl, hkl_supp⟩
      · refine ⟨(d.l, k), ?_, Or.inr rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ (d.l, k), hlk_lt, hkl_supp.symm⟩

  have hS₁_equiv : ∀ k : Fin m, k ∈ S₁ →
      ∃ a : Fin m, supp k = {a} ∧ ∀ x : Space m, (|A x a| ≤ 1 ↔ |x k| ≤ r k) := by
    intro k hk
    obtain ⟨d⟩ := htype1_isol k ((hmem_S₁_iff k).mp hk)
    refine ⟨d.a, d.hsupp, fun x => ?_⟩
    have hAxa : A x d.a = d.c * x k := by
      rw [hA_coord x d.a, Finset.sum_eq_single k]
      · change x k * A (ebasis k) d.a = d.c * x k
        rw [d.hvk, Pi.smul_apply, smul_eq_mul, ebasis_same, mul_one, mul_comm]
      · intro m' _ hm'
        change x m' * A (ebasis m') d.a = 0
        rw [d.hisol m' hm', mul_zero]
      · intro hk_mem
        exact absurd (Finset.mem_univ k) hk_mem
    have hr_pos : 0 < r k := hcond1 k
    have hr_inv : (r k)⁻¹ = |d.c| := by
      dsimp only [r, v]
      rw [inv_inv, d.hscale]
    rw [hAxa, abs_mul, ← hr_inv]
    constructor
    · intro hle
      calc |x k| = r k * ((r k)⁻¹ * |x k|) := by
            rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
        _ ≤ r k * 1 := mul_le_mul_of_nonneg_left hle hr_pos.le
        _ = r k := mul_one _
    · intro hle
      calc (r k)⁻¹ * |x k|
          ≤ (r k)⁻¹ * r k := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hr_pos.le)
        _ = 1 := inv_mul_cancel₀ hr_pos.ne'

  have hS₂_equiv : ∀ p : Fin m × Fin m, p ∈ S₂ →
      ∃ a b : Fin m, supp p.1 = {a, b} ∧
        ∀ x : Space m,
          ((|A x a| ≤ 1 ∧ |A x b| ≤ 1) ↔ |x p.1| / r p.1 + |x p.2| / r p.2 ≤ 1) := by
    intro p hp
    have hp1_t2 : IsType2 (v p.1) := by
      rcases htype p.1 with h1 | h2
      · exact absurd ((hmem_S₁_iff p.1).mpr h1) (hcond3 p hp).1
      · exact h2
    obtain ⟨d⟩ := htype2_part p.1 hp1_t2
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨_, hp_lt, hp_supp⟩
    have hp2_eq_l : p.2 = d.l := by
      rcases (d.hsupp_iff p.2).mp hp_supp.symm with h_eq | h_eq
      · exact absurd h_eq (ne_of_gt hp_lt)
      · exact h_eq
    refine ⟨d.a, d.b, d.hsupp_k, fun x => ?_⟩
    obtain ⟨hvka, hvkb, _⟩ := type2_apply (s := d.s) (c := d.c_k) d.hab
    obtain ⟨hvla, hvlb, _⟩ := type2_apply (s := -d.s) (c := d.c_l) d.hab
    have hAxa : A x d.a = d.c_k * x p.1 + d.c_l * x p.2 := by
      rw [hA_coord x d.a]
      have hsub : ∑ m' ∈ ({p.1, p.2} : Finset (Fin m)), x m' * v m' d.a =
          ∑ m' ∈ Finset.univ, x m' * v m' d.a := by
        refine Finset.sum_subset (Finset.subset_univ _) fun m' _ hm' => ?_
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hm'
        have hm'l : m' ≠ d.l := by rw [← hp2_eq_l]; exact hm'.2
        change x m' * A (ebasis m') d.a = 0
        rw [(d.hrest m' hm'.1 hm'l).1, mul_zero]
      rw [← hsub, Finset.sum_pair (ne_of_lt hp_lt)]
      have h1 : v p.1 d.a = d.c_k := by
        change A (ebasis p.1) d.a = d.c_k; rw [d.hvk]; exact hvka
      have h2 : v p.2 d.a = d.c_l := by
        change A (ebasis p.2) d.a = d.c_l; rw [hp2_eq_l, d.hvl]; exact hvla
      rw [h1, h2]
      ring
    have hAxb : A x d.b = d.s * (d.c_k * x p.1 - d.c_l * x p.2) := by
      rw [hA_coord x d.b]
      have hsub : ∑ m' ∈ ({p.1, p.2} : Finset (Fin m)), x m' * v m' d.b =
          ∑ m' ∈ Finset.univ, x m' * v m' d.b := by
        refine Finset.sum_subset (Finset.subset_univ _) fun m' _ hm' => ?_
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hm'
        have hm'l : m' ≠ d.l := by rw [← hp2_eq_l]; exact hm'.2
        change x m' * A (ebasis m') d.b = 0
        rw [(d.hrest m' hm'.1 hm'l).2, mul_zero]
      rw [← hsub, Finset.sum_pair (ne_of_lt hp_lt)]
      have h1 : v p.1 d.b = d.c_k * d.s := by
        change A (ebasis p.1) d.b = d.c_k * d.s; rw [d.hvk]; exact hvkb
      have h2 : v p.2 d.b = d.c_l * (-d.s) := by
        change A (ebasis p.2) d.b = d.c_l * (-d.s); rw [hp2_eq_l, d.hvl]; exact hvlb
      rw [h1, h2]
      ring
    have habs_b : |A x d.b| = |d.c_k * x p.1 - d.c_l * x p.2| := by
      rw [hAxb, abs_mul, d.hs, one_mul]
    rw [hAxa, habs_b, abs_add_and_abs_sub_le_one_iff]
    have hdiv1 : |d.c_k * x p.1| = |x p.1| / r p.1 := by
      dsimp only [r, v]
      rw [abs_mul, ← d.hscale_k, div_eq_mul_inv, inv_inv, mul_comm]
    have hdiv2 : |d.c_l * x p.2| = |x p.2| / r p.2 := by
      dsimp only [r, v]
      rw [hp2_eq_l, abs_mul, ← d.hscale_l, div_eq_mul_inv, inv_inv, mul_comm]
    rw [hdiv1, hdiv2]

  have hcond6 : B '' cube m =
      {x : Space m |
        (∀ i ∈ S₁, |x i| ≤ r i) ∧
        (∀ p ∈ S₂, |x p.1| / r p.1 + |x p.2| / r p.2 ≤ 1)} := by
    ext x
    have hmemP : x ∈ B '' cube m ↔ ∀ a : Fin m, |A x a| ≤ 1 := by
      rw [← mem_cube_iff (A x)]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hABy : A (B y) = y := B.symm_apply_apply y
        rwa [hABy]
      · intro hAx
        exact ⟨A x, hAx, B.apply_symm_apply x⟩
    rw [hmemP, Set.mem_setOf_eq]
    constructor
    · intro hall
      refine ⟨fun i hi => ?_, fun p hp => ?_⟩
      · obtain ⟨a, _, heq⟩ := hS₁_equiv i hi
        exact (heq x).mp (hall a)
      · obtain ⟨a, b, _, heq⟩ := hS₂_equiv p hp
        exact (heq x).mp ⟨hall a, hall b⟩
    · rintro ⟨hx₁, hx₂⟩ a₀
      have hex_k : ∃ k : Fin m, a₀ ∈ supp k := by
        by_contra hnone
        push_neg at hnone
        let y : Space m := A.symm (ebasis a₀)
        have h1 : A y a₀ = 1 := by
          change A (A.symm (ebasis a₀)) a₀ = 1
          rw [A.apply_symm_apply, ebasis_same]
        rw [hA_coord y a₀] at h1
        have h0 : ∑ k : Fin m, y k * v k a₀ = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hvk0 : v k a₀ = 0 := by
            by_contra hne
            exact hnone k ((mem_vecSupp_iff (v k) a₀).mpr hne)
          rw [hvk0, mul_zero]
        linarith
      rcases hex_k with ⟨k, ha₀_in⟩
      rcases hcond5 k with hk1 | ⟨p, hp, hkp⟩
      · obtain ⟨a, hsupp_k, heq⟩ := hS₁_equiv k hk1
        rw [hsupp_k, Finset.mem_singleton] at ha₀_in
        subst ha₀_in
        exact (heq x).mpr (hx₁ k hk1)
      · obtain ⟨a, b, hsupp_p1, heq⟩ := hS₂_equiv p hp
        have hsupp_eq : supp p.1 = supp p.2 := by
          rw [Finset.mem_filter] at hp
          exact hp.2.2
        have ha₀_p1 : a₀ ∈ supp p.1 := by
          rcases hkp with rfl | rfl
          · exact ha₀_in
          · rwa [hsupp_eq]
        rw [hsupp_p1, Finset.mem_insert, Finset.mem_singleton] at ha₀_p1
        have hab_le : |A x a| ≤ 1 ∧ |A x b| ≤ 1 := (heq x).mpr (hx₂ p hp)
        rcases ha₀_p1 with rfl | rfl
        · exact hab_le.1
        · exact hab_le.2

  exact ⟨S₁, S₂, r, hcond1, hcond2, hcond3, hcond4, hcond5, hcond6⟩

/-!
# Section 5: Part 1 — Measure, Law, and Finite-Group-Invariant Parallelepiped Fit
-/

private lemma tvMeas_nonneg {m : ℕ} (μ ν : Measure (Space m)) : 0 ≤ tvMeas μ ν :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _

private lemma tvMeas_symm {m : ℕ} (μ ν : Measure (Space m)) : tvMeas μ ν = tvMeas ν μ := by
  unfold tvMeas
  congr 1; ext S; congr 1; ext _
  exact abs_sub_comm (μ.real S) (ν.real S)

private lemma tvMeas_le {m : ℕ} {μ ν : Measure (Space m)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ S : Set (Space m), MeasurableSet S → |μ.real S - ν.real S| ≤ c) :
    tvMeas μ ν ≤ c :=
  Real.iSup_le (fun S => Real.iSup_le (fun hS => h S hS) hc) hc

private lemma le_tvMeas {m : ℕ} (μ ν : Measure (Space m))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S : Set (Space m)} (hS : MeasurableSet S) :
    |μ.real S - ν.real S| ≤ tvMeas μ ν := by
  refine le_ciSup₂ (f := fun (A : Set (Space m)) (_ : MeasurableSet A) => |μ.real A - ν.real A|)
    ?_ S hS
  refine ⟨μ.real Set.univ + ν.real Set.univ, ?_⟩
  intro r hr
  rw [Set.mem_iUnion] at hr
  rcases hr with ⟨A, hrA⟩
  rw [Set.mem_range] at hrA
  rcases hrA with ⟨_, rfl⟩
  have hμ0 : 0 ≤ μ.real A := measureReal_nonneg
  have hν0 : 0 ≤ ν.real A := measureReal_nonneg
  have hμu : μ.real A ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ A)
  have hνu : ν.real A ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ A)
  calc |μ.real A - ν.real A|
      = |μ.real A + (-ν.real A)| := by ring_nf
    _ ≤ |μ.real A| + |-ν.real A| := abs_add_le _ _
    _ = μ.real A + ν.real A := by rw [abs_of_nonneg hμ0, abs_neg, abs_of_nonneg hν0]
    _ ≤ μ.real Set.univ + ν.real Set.univ := add_le_add hμu hνu

private lemma tvMeas_triangle {m : ℕ} (μ ν ρ : Measure (Space m))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    tvMeas μ ρ ≤ tvMeas μ ν + tvMeas ν ρ := by
  refine tvMeas_le (add_nonneg (tvMeas_nonneg μ ν) (tvMeas_nonneg ν ρ)) fun S hS => ?_
  calc |μ.real S - ρ.real S|
      = |(μ.real S - ν.real S) + (ν.real S - ρ.real S)| := by ring_nf
    _ ≤ |μ.real S - ν.real S| + |ν.real S - ρ.real S| := abs_add_le _ _
    _ ≤ tvMeas μ ν + tvMeas ν ρ := add_le_add (le_tvMeas μ ν hS) (le_tvMeas ν ρ hS)

private lemma frame_measurable {m : ℕ} (B : Frame m) :
    Measurable (B : Space m → Space m) :=
  B.toLinearMap.continuous_of_finiteDimensional.measurable

private lemma tvMeas_map_frame_le {m : ℕ} (B : Frame m) (μ ν : Measure (Space m))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvMeas (μ.map B) (ν.map B) ≤ tvMeas μ ν := by
  have hBm : Measurable (B : Space m → Space m) := frame_measurable B
  refine tvMeas_le (tvMeas_nonneg μ ν) fun S hS => ?_
  rw [MeasureTheory.map_measureReal_apply hBm hS, MeasureTheory.map_measureReal_apply hBm hS]
  exact le_tvMeas μ ν (hS.preimage hBm)

private lemma tvMeas_map_frame {m : ℕ} (B : Frame m) (μ ν : Measure (Space m))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvMeas (μ.map B) (ν.map B) = tvMeas μ ν := by
  refine le_antisymm (tvMeas_map_frame_le B μ ν) ?_
  have hBm : Measurable (B : Space m → Space m) := frame_measurable B
  have hBsm : Measurable (B.symm : Space m → Space m) := frame_measurable B.symm
  have hcomp : (B.symm : Space m → Space m) ∘ (B : Space m → Space m) = id := by
    funext x; exact B.symm_apply_apply x
  have hμ : (μ.map B).map B.symm = μ := by
    rw [Measure.map_map hBsm hBm, hcomp, Measure.map_id]
  have hν : (ν.map B).map B.symm = ν := by
    rw [Measure.map_map hBsm hBm, hcomp, Measure.map_id]
  calc tvMeas μ ν
      = tvMeas ((μ.map B).map B.symm) ((ν.map B).map B.symm) := by rw [hμ, hν]
    _ ≤ tvMeas (μ.map B) (ν.map B) := tvMeas_map_frame_le B.symm (μ.map B) (ν.map B)

private lemma unif_image_cube_nonneg {m : ℕ} (A : Frame m) (x : Space m) :
    0 ≤ unif (A '' cube m) x := by
  rw [unif_image_frame A (cube m) x]
  exact mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
    ((Witnesses.cube_symmBody m).evenLogConcave.nonneg (A.symm x))

private lemma unif_image_cube_measurable {m : ℕ} (A : Frame m) :
    Measurable (unif (A '' cube m)) := by
  have heq : unif (A '' cube m) = fun x => |A.det.val|⁻¹ * unif (cube m) (A.symm x) := by
    ext x; exact unif_image_frame A (cube m) x
  rw [heq]
  exact measurable_const.mul
    ((Witnesses.cube_symmBody m).evenLogConcave.measurable.comp (frame_measurable A.symm))

private lemma frame_abs_det_ne_zero {m : ℕ} (A : Frame m) : |A.det.val| ≠ 0 := by
  apply abs_ne_zero.mpr
  intro h
  have hv : A.det.val * A.det.inv = 1 := A.det.val_inv
  rw [h, zero_mul] at hv
  exact one_ne_zero hv.symm

private lemma unif_image_cube_integral {m : ℕ} (A : Frame m) :
    (∫ x, unif (A '' cube m) x) = 1 := by
  have heq : (∫ x, unif (A '' cube m) x) = ∫ x, |A.det.val|⁻¹ * unif (cube m) (A.symm x) := by
    congr 1; ext x; exact unif_image_frame A (cube m) x
  rw [heq, MeasureTheory.integral_const_mul, integral_comp_symm A (unif (cube m)),
    (Witnesses.cube_symmBody m).evenLogConcave.mass, mul_one,
    inv_mul_cancel₀ (frame_abs_det_ne_zero A)]

private lemma unif_image_cube_integrable {m : ℕ} (A : Frame m) :
    Integrable (unif (A '' cube m)) := by
  by_contra hni
  have h0 : (∫ x, unif (A '' cube m) x) = 0 := MeasureTheory.integral_undef hni
  rw [unif_image_cube_integral A] at h0
  exact one_ne_zero h0

private lemma law_unif_image_cube_isProb {m : ℕ} (A : Frame m) :
    IsProbabilityMeasure (law (unif (A '' cube m))) := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (unif_image_cube_integrable A)
      (Eventually.of_forall (unif_image_cube_nonneg A)),
    unif_image_cube_integral A, ENNReal.ofReal_one]

private lemma frame_image_image {m : ℕ} (B A : Frame m) (K : Set (Space m)) :
    B '' (A '' K) = (B * A) '' K := by
  rw [Set.image_image]
  rfl

private lemma law_unif_map_frame {m : ℕ} (B A : Frame m) :
    (law (unif (A '' cube m))).map B = law (unif (B '' (A '' cube m))) := by
  have hBm : Measurable (B : Space m → Space m) := frame_measurable B
  let f : Density m := unif (A '' cube m)
  let g : Density m := unif ((B * A) '' cube m)
  have hBA : B '' (A '' cube m) = (B * A) '' cube m := frame_image_image B A (cube m)
  rw [hBA]
  have hfg : ∀ x : Space m, g x = |B.det.val|⁻¹ * f (B.symm x) := by
    intro x
    change unif ((B * A) '' cube m) x = |B.det.val|⁻¹ * unif (A '' cube m) (B.symm x)
    rw [← hBA]
    exact unif_image_frame B (A '' cube m) x
  have hf0 : ∀ x, 0 ≤ f x := unif_image_cube_nonneg A
  have hg0 : ∀ x, 0 ≤ g x := unif_image_cube_nonneg (B * A)
  have hfi : Integrable f := unif_image_cube_integrable A
  have hgi : Integrable g := unif_image_cube_integrable (B * A)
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
    inv_mul_cancel₀ (frame_abs_det_ne_zero B), one_mul]

private lemma tv_symm {m : ℕ} (f g : Density m) : tv f g = tv g f := by
  unfold tv
  congr 1; congr 1; ext x
  exact abs_sub_comm (f x) (g x)

private lemma tv_unif_image_frame {m : ℕ} (F A₁ A₂ : Frame m) :
    tv (unif ((F * A₁) '' cube m)) (unif ((F * A₂) '' cube m)) =
      tv (unif (A₁ '' cube m)) (unif (A₂ '' cube m)) := by
  have h1 : unif ((F * A₁) '' cube m) =
      fun x => |F.det.val|⁻¹ * unif (A₁ '' cube m) (F.symm x) := by
    rw [← frame_image_image F A₁ (cube m)]
    ext x; exact unif_image_frame F (A₁ '' cube m) x
  have h2 : unif ((F * A₂) '' cube m) =
      fun x => |F.det.val|⁻¹ * unif (A₂ '' cube m) (F.symm x) := by
    rw [← frame_image_image F A₂ (cube m)]
    ext x; exact unif_image_frame F (A₂ '' cube m) x
  rw [h1, h2]
  exact tv_pushforward F (unif (A₁ '' cube m)) (unif (A₂ '' cube m))

private lemma tvMeas_law_unif_image_cube {m : ℕ} (A₁ A₂ : Frame m) :
    tvMeas (law (unif (A₁ '' cube m))) (law (unif (A₂ '' cube m))) =
      tv (unif (A₁ '' cube m)) (unif (A₂ '' cube m)) :=
  tvMeas_law_eq_tv
    (unif_image_cube_nonneg A₁) (unif_image_cube_nonneg A₂)
    (unif_image_cube_measurable A₁) (unif_image_cube_measurable A₂)
    (unif_image_cube_integrable A₁) (unif_image_cube_integrable A₂)
    (unif_image_cube_integral A₁) (unif_image_cube_integral A₂)

private lemma one_image_cube {m : ℕ} : (1 : Frame m) '' cube m = cube m :=
  Set.image_id (cube m)

private lemma part1_group_fit :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧
      ∀ (m : ℕ), 1 ≤ m →
      ∀ (μ : Measure (Space m)) [IsProbabilityMeasure μ],
      ∀ (Γ : Subgroup (Frame m)) [Finite Γ],
        (∀ g ∈ Γ, μ.map g = μ) →
      ∀ (δ : ℝ), 0 ≤ δ → δ ≤ δ₀ →
      ∀ (P : Set (Space m)), parallelotope P → tvMeas μ (law (unif P)) ≤ δ →
        ∃ P' : Set (Space m), parallelotope P' ∧
          (∀ g ∈ Γ, g '' P' = P') ∧
          tvMeas μ (law (unif P')) ≤ C * δ := by
  obtain ⟨c_rf, C_rf, hc_pos, hC_pos, h_rowfit⟩ := RowNormTV.lem_rowfit
  let δ₀ : ℝ := c_rf / 16
  let C₁ : ℝ := 2 / c_rf
  let C_tot : ℝ := 1 + C_rf * C₁
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hC₁_pos : 0 < C₁ := by positivity
  have hC_tot_pos : 0 < C_tot := by positivity
  have hC₁_δ₀ : C₁ * δ₀ = 1 / 8 := by
    dsimp only [C₁, δ₀]
    calc (2 / c_rf) * (c_rf / 16)
        = (2 * (c_rf⁻¹ * c_rf)) / 16 := by ring
      _ = (2 * 1) / 16 := by rw [inv_mul_cancel₀ hc_pos.ne']
      _ = 1 / 8 := by norm_num
  refine ⟨δ₀, C_tot, hδ₀_pos, hC_tot_pos, ?_⟩
  intro m hm μ _ Γ _ hμ_inv δ hδ_nonneg hδ_le P hP_par hP_tv
  rcases hP_par with ⟨A, rfl⟩
  letI : Fintype Γ := Fintype.ofFinite Γ
  haveI : Nonempty Γ := ⟨(1 : Γ)⟩
  haveI : IsProbabilityMeasure (law (unif (A '' cube m))) := law_unif_image_cube_isProb A
  let M : Γ → Frame m := fun g => A⁻¹ * g.val * A
  have hM_mul : ∀ g h : Γ, M (g * h) = M g * M h := by
    intro g h
    ext x i
    change (A⁻¹ * (g.val * h.val) * A) x i = ((A⁻¹ * g.val * A) * (A⁻¹ * h.val * A)) x i
    change A.symm (g.val (h.val (A x))) i = A.symm (g.val (A (A.symm (h.val (A x))))) i
    rw [A.apply_symm_apply]
  have hC₁δ_le : C₁ * δ ≤ 1 / 8 := by
    calc C₁ * δ ≤ C₁ * δ₀ := mul_le_mul_of_nonneg_left hδ_le hC₁_pos.le
      _ = 1 / 8 := hC₁_δ₀
  have hC₁δ_nonneg : 0 ≤ C₁ * δ := mul_nonneg hC₁_pos.le hδ_nonneg

  -- Step 2: Approximate each M g by a signed permutation S g
  have hex_S : ∀ g : Γ, ∃ S : Frame m, signedPermutation S ∧
      rowNormSum (LinearMap.toMatrix' ((M g).toLinearMap - S.toLinearMap)) ≤ C₁ * δ := by
    intro g
    haveI : IsProbabilityMeasure (law (unif ((g.val * A) '' cube m))) :=
      law_unif_image_cube_isProb (g.val * A)
    have hAM : A * M g = g.val * A := by
      ext x i
      change A (A.symm (g.val (A x))) i = g.val (A x) i
      rw [A.apply_symm_apply]
    have htv_eq : tv (unif (cube m)) (unif (M g '' cube m)) =
        tv (unif (A '' cube m)) (unif ((g.val * A) '' cube m)) := by
      have hA1 : A * (1 : Frame m) = A := mul_one A
      calc tv (unif (cube m)) (unif (M g '' cube m))
          = tv (unif ((1 : Frame m) '' cube m)) (unif (M g '' cube m)) := by rw [one_image_cube]
        _ = tv (unif ((A * (1 : Frame m)) '' cube m)) (unif ((A * M g) '' cube m)) :=
            (tv_unif_image_frame A 1 (M g)).symm
        _ = tv (unif (A '' cube m)) (unif ((g.val * A) '' cube m)) := by rw [hA1, hAM]
    have hmap_law : law (unif ((g.val * A) '' cube m)) =
        (law (unif (A '' cube m))).map g.val := by
      rw [law_unif_map_frame g.val A, frame_image_image g.val A (cube m)]
    have htv_g : tvMeas μ (law (unif ((g.val * A) '' cube m))) ≤ δ := by
      calc tvMeas μ (law (unif ((g.val * A) '' cube m)))
          = tvMeas (μ.map g.val) ((law (unif (A '' cube m))).map g.val) := by
              rw [hμ_inv g.val g.2, hmap_law]
        _ = tvMeas μ (law (unif (A '' cube m))) :=
              tvMeas_map_frame g.val μ (law (unif (A '' cube m)))
        _ ≤ δ := hP_tv
    have htv_le : tv (unif (cube m)) (unif (M g '' cube m)) ≤ 2 * δ := by
      rw [htv_eq, ← tvMeas_law_unif_image_cube A (g.val * A)]
      calc tvMeas (law (unif (A '' cube m))) (law (unif ((g.val * A) '' cube m)))
          ≤ tvMeas (law (unif (A '' cube m))) μ +
              tvMeas μ (law (unif ((g.val * A) '' cube m))) :=
              tvMeas_triangle (law (unif (A '' cube m))) μ (law (unif ((g.val * A) '' cube m)))
        _ = tvMeas μ (law (unif (A '' cube m))) +
              tvMeas μ (law (unif ((g.val * A) '' cube m))) := by
              rw [tvMeas_symm (law (unif (A '' cube m))) μ]
        _ ≤ δ + δ := add_le_add hP_tv htv_g
        _ = 2 * δ := by ring
    let dRow : ℝ := ⨅ S : {S : Frame m // signedPermutation S},
      rowNormSum (LinearMap.toMatrix' ((M g).toLinearMap - S.val.toLinearMap))
    have hrf_lo : c_rf * min 1 dRow ≤ tv (unif (cube m)) (unif (M g '' cube m)) :=
      (h_rowfit m hm (M g)).1
    have hmin_le : min 1 dRow ≤ C₁ * δ := by
      have hmul : c_rf * min 1 dRow ≤ c_rf * (C₁ * δ) := by
        calc c_rf * min 1 dRow ≤ 2 * δ := hrf_lo.trans htv_le
          _ = (c_rf * c_rf⁻¹) * (2 * δ) := by rw [mul_inv_cancel₀ hc_pos.ne', one_mul]
          _ = c_rf * ((2 / c_rf) * δ) := by ring
          _ = c_rf * (C₁ * δ) := rfl
      exact le_of_mul_le_mul_left hmul hc_pos
    have hdRow_le : dRow ≤ C₁ * δ := by
      by_cases h1 : dRow ≤ 1
      · rwa [min_eq_right h1] at hmin_le
      · push_neg at h1
        rw [min_eq_left h1.le] at hmin_le
        linarith
    obtain ⟨S₀, hS₀_sp, hS₀_le⟩ := exists_signedPerm_le_iInf (M g)
    exact ⟨S₀, hS₀_sp, hS₀_le.trans hdRow_le⟩

  let S : Γ → Frame m := fun g => Classical.choose (hex_S g)
  have hS_sp : ∀ g : Γ, signedPermutation (S g) := fun g => (Classical.choose_spec (hex_S g)).1
  have hS_err : ∀ g : Γ,
      rowNormSum (LinearMap.toMatrix' ((M g).toLinearMap - (S g).toLinearMap)) ≤ C₁ * δ :=
    fun g => (Classical.choose_spec (hex_S g)).2

  -- Step 3: Homomorphism property S g * S h = S (g * h)
  have hM_norm : ∀ (h : Γ) (x : Space m), euclidNorm (M h x) ≤ 2 * euclidNorm x := by
    intro h x
    have hdecomp : M h x = S h x + ((M h).toLinearMap - (S h).toLinearMap) x := by
      rw [LinearMap.sub_apply]
      ext i
      change M h x i = S h x i + (M h x i - S h x i)
      ring
    calc euclidNorm (M h x)
        = euclidNorm (S h x + ((M h).toLinearMap - (S h).toLinearMap) x) := by rw [hdecomp]
      _ ≤ euclidNorm (S h x) + euclidNorm (((M h).toLinearMap - (S h).toLinearMap) x) :=
          euclidNorm_add_le _ _
      _ ≤ euclidNorm x +
            rowNormSum (LinearMap.toMatrix' ((M h).toLinearMap - (S h).toLinearMap)) *
              euclidNorm x := by
          rw [signedPermutation_euclidNorm (hS_sp h) x]
          linarith [euclidNorm_linear_le ((M h).toLinearMap - (S h).toLinearMap) x]
      _ ≤ euclidNorm x + (C₁ * δ) * euclidNorm x := by
          have h1 := mul_le_mul_of_nonneg_right (hS_err h) (euclidNorm_nonneg x)
          linarith
      _ ≤ euclidNorm x + 1 * euclidNorm x := by
          have hle1 : C₁ * δ ≤ 1 := by linarith
          have h2 := mul_le_mul_of_nonneg_right hle1 (euclidNorm_nonneg x)
          linarith
      _ = 2 * euclidNorm x := by ring

  have hS_hom : ∀ g h : Γ, S g * S h = S (g * h) := by
    intro g h
    refine signedPermutation_eq_of_euclidNorm_sub_le_one
      (signedPermutation_mul (hS_sp g) (hS_sp h)) (hS_sp (g * h)) fun j => ?_
    let x : Space m := ebasis j
    have hx_norm : euclidNorm x = 1 := euclidNorm_ebasis j
    have htele : (S g * S h) x - S (g * h) x =
        (S g (((S h).toLinearMap - (M h).toLinearMap) x) +
          ((S g).toLinearMap - (M g).toLinearMap) (M h x)) +
          ((M (g * h)).toLinearMap - (S (g * h)).toLinearMap) x := by
      have hMgh : M (g * h) x = M g (M h x) := by rw [hM_mul]; rfl
      ext i
      change S g (S h x) i - S (g * h) x i =
        (S g (S h x - M h x) i + (S g (M h x) i - M g (M h x) i)) +
          (M (g * h) x i - S (g * h) x i)
      rw [map_sub (S g), hMgh]
      change S g (S h x) i - S (g * h) x i =
        ((S g (S h x) i - S g (M h x) i) + (S g (M h x) i - M g (M h x) i)) +
          (M g (M h x) i - S (g * h) x i)
      ring
    have ht1 : euclidNorm (S g (((S h).toLinearMap - (M h).toLinearMap) x)) ≤ C₁ * δ := by
      rw [signedPermutation_euclidNorm (hS_sp g)]
      have hneg : ((S h).toLinearMap - (M h).toLinearMap) x =
          -(((M h).toLinearMap - (S h).toLinearMap) x) := by
        ext i; change S h x i - M h x i = -(M h x i - S h x i); ring
      rw [hneg, euclidNorm_neg]
      calc euclidNorm (((M h).toLinearMap - (S h).toLinearMap) x)
          ≤ rowNormSum (LinearMap.toMatrix' ((M h).toLinearMap - (S h).toLinearMap)) *
              euclidNorm x := euclidNorm_linear_le _ _
        _ = rowNormSum (LinearMap.toMatrix' ((M h).toLinearMap - (S h).toLinearMap)) := by
            rw [hx_norm, mul_one]
        _ ≤ C₁ * δ := hS_err h
    have ht2 : euclidNorm (((S g).toLinearMap - (M g).toLinearMap) (M h x)) ≤ 2 * (C₁ * δ) := by
      have hneg : ((S g).toLinearMap - (M g).toLinearMap) (M h x) =
          -(((M g).toLinearMap - (S g).toLinearMap) (M h x)) := by
        ext i; change S g (M h x) i - M g (M h x) i = -(M g (M h x) i - S g (M h x) i); ring
      rw [hneg, euclidNorm_neg]
      calc euclidNorm (((M g).toLinearMap - (S g).toLinearMap) (M h x))
          ≤ rowNormSum (LinearMap.toMatrix' ((M g).toLinearMap - (S g).toLinearMap)) *
              euclidNorm (M h x) := euclidNorm_linear_le _ _
        _ ≤ (C₁ * δ) * (2 * euclidNorm x) :=
            mul_le_mul (hS_err g) (hM_norm h x) (euclidNorm_nonneg _) hC₁δ_nonneg
        _ = 2 * (C₁ * δ) := by rw [hx_norm]; ring
    have ht3 : euclidNorm (((M (g * h)).toLinearMap - (S (g * h)).toLinearMap) x) ≤ C₁ * δ := by
      calc euclidNorm (((M (g * h)).toLinearMap - (S (g * h)).toLinearMap) x)
          ≤ rowNormSum (LinearMap.toMatrix' ((M (g * h)).toLinearMap - (S (g * h)).toLinearMap)) *
              euclidNorm x := euclidNorm_linear_le _ _
        _ = rowNormSum (LinearMap.toMatrix' ((M (g * h)).toLinearMap - (S (g * h)).toLinearMap)) := by
            rw [hx_norm, mul_one]
        _ ≤ C₁ * δ := hS_err (g * h)
    rw [htele]
    calc euclidNorm ((S g (((S h).toLinearMap - (M h).toLinearMap) x) +
            ((S g).toLinearMap - (M g).toLinearMap) (M h x)) +
            ((M (g * h)).toLinearMap - (S (g * h)).toLinearMap) x)
        ≤ euclidNorm (S g (((S h).toLinearMap - (M h).toLinearMap) x) +
            ((S g).toLinearMap - (M g).toLinearMap) (M h x)) +
            euclidNorm (((M (g * h)).toLinearMap - (S (g * h)).toLinearMap) x) :=
          euclidNorm_add_le _ _
      _ ≤ (euclidNorm (S g (((S h).toLinearMap - (M h).toLinearMap) x)) +
            euclidNorm (((S g).toLinearMap - (M g).toLinearMap) (M h x))) +
            euclidNorm (((M (g * h)).toLinearMap - (S (g * h)).toLinearMap) x) := by
          linarith [euclidNorm_add_le (S g (((S h).toLinearMap - (M h).toLinearMap) x))
            (((S g).toLinearMap - (M g).toLinearMap) (M h x))]
      _ ≤ (C₁ * δ + 2 * (C₁ * δ)) + C₁ * δ := by linarith
      _ ≤ 1 := by linarith

  -- Step 4: Group averaging B_lin = |Γ|⁻¹ • ∑ g : Γ, (S g)⁻¹ * M g
  have hcard_pos : 0 < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let N_inv : ℝ := (Fintype.card Γ : ℝ)⁻¹
  have hN_inv_nonneg : 0 ≤ N_inv := inv_nonneg.mpr hcard_pos.le
  let B_lin : Space m →ₗ[ℝ] Space m :=
    N_inv • ∑ g : Γ, (S g)⁻¹.toLinearMap * (M g).toLinearMap
  have hsum_id : N_inv • (∑ _g : Γ, (LinearMap.id : Space m →ₗ[ℝ] Space m)) = LinearMap.id := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    exact inv_smul_smul₀ hcard_pos.ne' LinearMap.id
  have hB_sub : B_lin - LinearMap.id =
      N_inv • ∑ g : Γ, (S g)⁻¹.toLinearMap * ((M g).toLinearMap - (S g).toLinearMap) := by
    calc B_lin - LinearMap.id
        = N_inv • (∑ g : Γ, (S g)⁻¹.toLinearMap * (M g).toLinearMap) -
            N_inv • (∑ _g : Γ, (LinearMap.id : Space m →ₗ[ℝ] Space m)) := by rw [hsum_id]
      _ = N_inv • ((∑ g : Γ, (S g)⁻¹.toLinearMap * (M g).toLinearMap) -
            (∑ _g : Γ, (LinearMap.id : Space m →ₗ[ℝ] Space m))) := (smul_sub _ _ _).symm
      _ = N_inv • ∑ g : Γ, ((S g)⁻¹.toLinearMap * (M g).toLinearMap - LinearMap.id) := by
          rw [← Finset.sum_sub_distrib]
      _ = N_inv • ∑ g : Γ, (S g)⁻¹.toLinearMap * ((M g).toLinearMap - (S g).toLinearMap) := by
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          have hinv_cancel : (S g)⁻¹.toLinearMap * (S g).toLinearMap = LinearMap.id := by
            apply LinearMap.ext
            intro x
            ext i
            change (S g).symm (S g x) i = x i
            rw [(S g).symm_apply_apply]
          rw [mul_sub, hinv_cancel]
  let toMat : (Space m →ₗ[ℝ] Space m) ≃ₗ[ℝ] Mat m := LinearMap.toMatrix'
  have hB_row : rowNormSum (LinearMap.toMatrix' (B_lin - LinearMap.id)) ≤ C₁ * δ := by
    change rowNormSum (toMat (B_lin - LinearMap.id)) ≤ C₁ * δ
    rw [hB_sub, map_smul toMat, map_sum toMat, rowNormSum_smul_of_nonneg hN_inv_nonneg]
    calc N_inv * rowNormSum
            (∑ g : Γ, toMat ((S g)⁻¹.toLinearMap * ((M g).toLinearMap - (S g).toLinearMap)))
        ≤ N_inv * ∑ g : Γ,
            rowNormSum (toMat ((S g)⁻¹.toLinearMap * ((M g).toLinearMap - (S g).toLinearMap))) :=
          mul_le_mul_of_nonneg_left (rowNormSum_sum_le _ _) hN_inv_nonneg
      _ = N_inv * ∑ g : Γ,
            rowNormSum (LinearMap.toMatrix' ((M g).toLinearMap - (S g).toLinearMap)) := by
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          exact rowNormSum_signedPerm_mul (signedPermutation_inv (hS_sp g)) _
      _ ≤ N_inv * ∑ _g : Γ, (C₁ * δ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hS_err g) hN_inv_nonneg
      _ = N_inv * ((Fintype.card Γ : ℝ) * (C₁ * δ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (N_inv * (Fintype.card Γ : ℝ)) * (C₁ * δ) := by ring
      _ = C₁ * δ := by rw [inv_mul_cancel₀ hcard_pos.ne', one_mul]
  have hB_bij : Function.Bijective B_lin :=
    bijective_of_rowNormSum_sub_id_lt_one B_lin
      (by linarith : rowNormSum (LinearMap.toMatrix' (B_lin - LinearMap.id)) < 1)
  let B : Frame m := { B_lin, Equiv.ofBijective B_lin hB_bij with }
  have hB_toLin : B.toLinearMap = B_lin := rfl

  have hB_intertwine : ∀ h : Γ, B * M h = S h * B := by
    intro h
    ext x i
    have hvec : B_lin (M h x) = S h (B_lin x) := by
      have hlhs : B_lin (M h x) = N_inv • ∑ g : Γ, (S g)⁻¹ (M (g * h) x) := by
        change (N_inv • ∑ g : Γ, (S g)⁻¹.toLinearMap * (M g).toLinearMap) (M h x) = _
        rw [LinearMap.smul_apply, LinearMap.sum_apply]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        change (S g)⁻¹ (M g (M h x)) = (S g)⁻¹ (M (g * h) x)
        rw [hM_mul]
        rfl
      have hrhs : S h (B_lin x) = N_inv • ∑ g' : Γ, S h ((S g')⁻¹ (M g' x)) := by
        change S h ((N_inv • ∑ g' : Γ, (S g')⁻¹.toLinearMap * (M g').toLinearMap) x) = _
        rw [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
        rfl
      rw [hlhs, hrhs]
      congr 1
      rw [← Equiv.sum_comp (Equiv.mulRight h) (fun g' : Γ => S h ((S g')⁻¹ (M g' x)))]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hS_inv_gh : S h * (S (g * h))⁻¹ = (S g)⁻¹ := by
        rw [← hS_hom g h, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      change (S g)⁻¹ (M (g * h) x) = (S h * (S (g * h))⁻¹) (M (g * h) x)
      rw [hS_inv_gh]
    exact congr_fun hvec i

  -- Step 5: Invariant parallelepiped P' = (A * B⁻¹) '' cube m
  let P' : Set (Space m) := (A * B⁻¹) '' cube m
  have hP'_par : parallelotope P' := ⟨A * B⁻¹, rfl⟩
  have hP'_inv : ∀ g₀ ∈ Γ, g₀ '' P' = P' := by
    intro g₀ hg₀
    let h : Γ := ⟨g₀, hg₀⟩
    have hrel : g₀ * (A * B⁻¹) = (A * B⁻¹) * S h := by
      have hBM : B * M h = S h * B := hB_intertwine h
      have hMBinv : M h * B⁻¹ = B⁻¹ * S h := by
        calc M h * B⁻¹
            = (B⁻¹ * B) * (M h * B⁻¹) := by rw [inv_mul_cancel, one_mul]
          _ = B⁻¹ * (B * M h) * B⁻¹ := by simp only [mul_assoc]
          _ = B⁻¹ * (S h * B) * B⁻¹ := by rw [hBM]
          _ = B⁻¹ * S h * (B * B⁻¹) := by simp only [mul_assoc]
          _ = B⁻¹ * S h := by rw [mul_inv_cancel, mul_one]
      have hAMh : g₀ * A = A * M h := by
        ext x i
        change g₀ (A x) i = A (A.symm (g₀ (A x))) i
        rw [A.apply_symm_apply]
      calc g₀ * (A * B⁻¹)
          = (g₀ * A) * B⁻¹ := (mul_assoc g₀ A B⁻¹).symm
        _ = (A * M h) * B⁻¹ := by rw [hAMh]
        _ = A * (M h * B⁻¹) := mul_assoc A (M h) B⁻¹
        _ = A * (B⁻¹ * S h) := by rw [hMBinv]
        _ = (A * B⁻¹) * S h := (mul_assoc A B⁻¹ (S h)).symm
    calc g₀ '' P'
        = (g₀ * (A * B⁻¹)) '' cube m := frame_image_image g₀ (A * B⁻¹) (cube m)
      _ = ((A * B⁻¹) * S h) '' cube m := by rw [hrel]
      _ = (A * B⁻¹) '' (S h '' cube m) := (frame_image_image (A * B⁻¹) (S h) (cube m)).symm
      _ = (A * B⁻¹) '' cube m := by rw [signedPermutation_image_cube (hS_sp h)]
      _ = P' := rfl

  have hP'_tv : tvMeas μ (law (unif P')) ≤ C_tot * δ := by
    haveI : IsProbabilityMeasure (law (unif P')) := law_unif_image_cube_isProb (A * B⁻¹)
    have htv_AB : tvMeas (law (unif (A '' cube m))) (law (unif P')) =
        tv (unif (cube m)) (unif (B '' cube m)) := by
      have hA1 : A * (1 : Frame m) = A := mul_one A
      have hB1 : B * (1 : Frame m) = B := mul_one B
      calc tvMeas (law (unif (A '' cube m))) (law (unif P'))
          = tv (unif (A '' cube m)) (unif ((A * B⁻¹) '' cube m)) :=
              tvMeas_law_unif_image_cube A (A * B⁻¹)
        _ = tv (unif ((A * (1 : Frame m)) '' cube m)) (unif ((A * B⁻¹) '' cube m)) := by rw [hA1]
        _ = tv (unif ((1 : Frame m) '' cube m)) (unif ((B⁻¹ : Frame m) '' cube m)) :=
              tv_unif_image_frame A 1 B⁻¹
        _ = tv (unif ((B * (1 : Frame m)) '' cube m)) (unif ((B * B⁻¹) '' cube m)) :=
              (tv_unif_image_frame B 1 B⁻¹).symm
        _ = tv (unif (B '' cube m)) (unif (cube m)) := by
              rw [hB1, mul_inv_cancel, one_image_cube]
        _ = tv (unif (cube m)) (unif (B '' cube m)) := tv_symm _ _
    let dRowB : ℝ := ⨅ T : {T : Frame m // signedPermutation T},
      rowNormSum (LinearMap.toMatrix' (B.toLinearMap - T.val.toLinearMap))
    have hrf_up : tv (unif (cube m)) (unif (B '' cube m)) ≤ C_rf * min 1 dRowB :=
      (h_rowfit m hm B).2
    have hdRowB_le : dRowB ≤ C₁ * δ := by
      have hbdd : BddBelow (Set.range fun T : {T : Frame m // signedPermutation T} =>
          rowNormSum (LinearMap.toMatrix' (B.toLinearMap - T.val.toLinearMap))) := by
        refine ⟨0, ?_⟩
        rintro r ⟨_, rfl⟩
        exact rowNormSum_nonneg _
      have hle1 : dRowB ≤
          rowNormSum (LinearMap.toMatrix' (B.toLinearMap - (1 : Frame m).toLinearMap)) :=
        ciInf_le hbdd ⟨1, signedPermutation_one⟩
      have hid_eq : (1 : Frame m).toLinearMap = LinearMap.id := rfl
      rw [hid_eq, hB_toLin] at hle1
      exact hle1.trans hB_row
    have hminB_le : min 1 dRowB ≤ C₁ * δ := (min_le_right 1 dRowB).trans hdRowB_le
    have htvB_le : tv (unif (cube m)) (unif (B '' cube m)) ≤ C_rf * (C₁ * δ) :=
      hrf_up.trans (mul_le_mul_of_nonneg_left hminB_le hC_pos.le)
    calc tvMeas μ (law (unif P'))
        ≤ tvMeas μ (law (unif (A '' cube m))) +
            tvMeas (law (unif (A '' cube m))) (law (unif P')) :=
          tvMeas_triangle μ (law (unif (A '' cube m))) (law (unif P'))
      _ ≤ δ + C_rf * (C₁ * δ) := by
          rw [htv_AB]
          exact add_le_add hP_tv htvB_le
      _ = C_tot * δ := by dsimp only [C_tot]; ring
  exact ⟨P', hP'_par, hP'_inv, hP'_tv⟩

/-- **Theorem 9.1 (`th:fit`, §9).**
Part 1: Finite-group-invariant parallelepiped fit via group averaging `B = |Γ|⁻¹ ∑ S_γ⁻¹ M_γ`.
Part 2: Classification of unconditional centered parallelepipeds as `IsIntervalDiamondProduct`. -/
theorem theorem_9_1_proof :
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
    (∀ (m : ℕ), 1 ≤ m → ∀ (P : Set (Space m)), parallelotope P →
      (Unconditional P ↔ IsIntervalDiamondProduct P)) :=
  ⟨part1_group_fit, fun _ _ _ hpar =>
    ⟨isIntervalDiamondProduct_of_unconditional hpar, unconditional_of_isIntervalDiamondProduct⟩⟩

/-- Converse companion to Theorem 9.1 Part 2: every product of centered intervals and 2D
diamonds covering all coordinates is itself a centered parallelepiped. -/
theorem isIntervalDiamondProduct_parallelotope {m : ℕ} {P : Set (Space m)}
    (hP : IsIntervalDiamondProduct P) : parallelotope P := by
  classical
  rcases hP with ⟨S₁, S₂, r, hr_pos, hS₂_lt, hS₂_not_S₁, hS₂_disj, hcover, rfl⟩
  have huniq1 : ∀ p ∈ S₂, ∀ q ∈ S₂, p.1 = q.1 → p = q := fun p hp q hq h =>
    by_contra fun hne => (hS₂_disj p hp q hq hne).1 h
  have huniq2 : ∀ p ∈ S₂, ∀ q ∈ S₂, p.2 = q.2 → p = q := fun p hp q hq h =>
    by_contra fun hne => (hS₂_disj p hp q hq hne).2.2.2 h
  have hdisj12 : ∀ p ∈ S₂, ∀ q ∈ S₂, p.1 ≠ q.2 := by
    intro p hp q hq h
    by_cases hpq : p = q
    · subst hpq; exact ne_of_lt (hS₂_lt p hp) h
    · exact (hS₂_disj p hp q hq hpq).2.1 h
  let fwd : Space m → Space m := fun u k =>
    if _ : k ∈ S₁ then r k * u k
    else if h1 : ∃ p ∈ S₂, k = p.1 then
      let p := Classical.choose h1
      r p.1 * (u p.1 + u p.2) / 2
    else if h2 : ∃ p ∈ S₂, k = p.2 then
      let p := Classical.choose h2
      r p.2 * (u p.1 - u p.2) / 2
    else 0
  let inv : Space m → Space m := fun x k =>
    if _ : k ∈ S₁ then x k / r k
    else if h1 : ∃ p ∈ S₂, k = p.1 then
      let p := Classical.choose h1
      x p.1 / r p.1 + x p.2 / r p.2
    else if h2 : ∃ p ∈ S₂, k = p.2 then
      let p := Classical.choose h2
      x p.1 / r p.1 - x p.2 / r p.2
    else 0
  have hfwd_S₁ : ∀ u (i : Fin m), i ∈ S₁ → fwd u i = r i * u i := fun u i hi => by
    simp only [fwd, dif_pos hi]
  have hinv_S₁ : ∀ x (i : Fin m), i ∈ S₁ → inv x i = x i / r i := fun x i hi => by
    simp only [inv, dif_pos hi]
  have hfwd_p1 : ∀ u p, p ∈ S₂ → fwd u p.1 = r p.1 * (u p.1 + u p.2) / 2 := by
    intro u p hp
    have hnot : p.1 ∉ S₁ := (hS₂_not_S₁ p hp).1
    have h1 : ∃ q ∈ S₂, p.1 = q.1 := ⟨p, hp, rfl⟩
    simp only [fwd, dif_neg hnot, dif_pos h1]
    have hq_spec := Classical.choose_spec h1
    have hpeq : Classical.choose h1 = p := huniq1 _ hq_spec.1 p hp hq_spec.2.symm
    rw [hpeq]
  have hinv_p1 : ∀ x p, p ∈ S₂ → inv x p.1 = x p.1 / r p.1 + x p.2 / r p.2 := by
    intro x p hp
    have hnot : p.1 ∉ S₁ := (hS₂_not_S₁ p hp).1
    have h1 : ∃ q ∈ S₂, p.1 = q.1 := ⟨p, hp, rfl⟩
    simp only [inv, dif_neg hnot, dif_pos h1]
    have hq_spec := Classical.choose_spec h1
    have hpeq : Classical.choose h1 = p := huniq1 _ hq_spec.1 p hp hq_spec.2.symm
    rw [hpeq]
  have hfwd_p2 : ∀ u p, p ∈ S₂ → fwd u p.2 = r p.2 * (u p.1 - u p.2) / 2 := by
    intro u p hp
    have hnot : p.2 ∉ S₁ := (hS₂_not_S₁ p hp).2
    have hnot1 : ¬ ∃ q ∈ S₂, p.2 = q.1 := by
      rintro ⟨q, hq, heq⟩; exact hdisj12 q hq p hp heq.symm
    have h2 : ∃ q ∈ S₂, p.2 = q.2 := ⟨p, hp, rfl⟩
    simp only [fwd, dif_neg hnot, dif_neg hnot1, dif_pos h2]
    have hq_spec := Classical.choose_spec h2
    have hpeq : Classical.choose h2 = p := huniq2 _ hq_spec.1 p hp hq_spec.2.symm
    rw [hpeq]
  have hinv_p2 : ∀ x p, p ∈ S₂ → inv x p.2 = x p.1 / r p.1 - x p.2 / r p.2 := by
    intro x p hp
    have hnot : p.2 ∉ S₁ := (hS₂_not_S₁ p hp).2
    have hnot1 : ¬ ∃ q ∈ S₂, p.2 = q.1 := by
      rintro ⟨q, hq, heq⟩; exact hdisj12 q hq p hp heq.symm
    have h2 : ∃ q ∈ S₂, p.2 = q.2 := ⟨p, hp, rfl⟩
    simp only [inv, dif_neg hnot, dif_neg hnot1, dif_pos h2]
    have hq_spec := Classical.choose_spec h2
    have hpeq : Classical.choose h2 = p := huniq2 _ hq_spec.1 p hp hq_spec.2.symm
    rw [hpeq]
  let A : Frame m :=
    { toFun := fwd
      invFun := inv
      map_add' := fun u v => by
        ext k
        rcases hcover k with hk | ⟨p, hp, rfl | rfl⟩
        · rw [hfwd_S₁ _ _ hk, Pi.add_apply, Pi.add_apply, hfwd_S₁ _ _ hk, hfwd_S₁ _ _ hk]; ring
        · rw [hfwd_p1 _ _ hp, Pi.add_apply, Pi.add_apply, Pi.add_apply,
            hfwd_p1 _ _ hp, hfwd_p1 _ _ hp]; ring
        · rw [hfwd_p2 _ _ hp, Pi.add_apply, Pi.add_apply, Pi.add_apply,
            hfwd_p2 _ _ hp, hfwd_p2 _ _ hp]; ring
      map_smul' := fun c u => by
        ext k
        rcases hcover k with hk | ⟨p, hp, rfl | rfl⟩
        · simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hfwd_S₁ _ _ hk]; ring
        · simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hfwd_p1 _ _ hp]; ring
        · simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hfwd_p2 _ _ hp]; ring
      left_inv := fun u => by
        ext k
        rcases hcover k with hk | ⟨p, hp, rfl | rfl⟩
        · rw [hinv_S₁ _ _ hk, hfwd_S₁ _ _ hk]
          have hr : r k ≠ 0 := (hr_pos k).ne'
          field_simp [hr]
        · rw [hinv_p1 _ _ hp, hfwd_p1 _ _ hp, hfwd_p2 _ _ hp]
          have hr1 : r p.1 ≠ 0 := (hr_pos p.1).ne'
          have hr2 : r p.2 ≠ 0 := (hr_pos p.2).ne'
          field_simp [hr1, hr2]; ring
        · rw [hinv_p2 _ _ hp, hfwd_p1 _ _ hp, hfwd_p2 _ _ hp]
          have hr1 : r p.1 ≠ 0 := (hr_pos p.1).ne'
          have hr2 : r p.2 ≠ 0 := (hr_pos p.2).ne'
          field_simp [hr1, hr2]; ring
      right_inv := fun x => by
        ext k
        rcases hcover k with hk | ⟨p, hp, rfl | rfl⟩
        · rw [hfwd_S₁ _ _ hk, hinv_S₁ _ _ hk]
          have hr : r k ≠ 0 := (hr_pos k).ne'
          field_simp [hr]
        · rw [hfwd_p1 _ _ hp, hinv_p1 _ _ hp, hinv_p2 _ _ hp]
          have hr1 : r p.1 ≠ 0 := (hr_pos p.1).ne'
          have hr2 : r p.2 ≠ 0 := (hr_pos p.2).ne'
          field_simp [hr1, hr2]; ring
        · rw [hfwd_p2 _ _ hp, hinv_p1 _ _ hp, hinv_p2 _ _ hp]
          have hr1 : r p.1 ≠ 0 := (hr_pos p.1).ne'
          have hr2 : r p.2 ≠ 0 := (hr_pos p.2).ne'
          field_simp [hr1, hr2]; ring }
  refine ⟨A, ?_⟩
  ext x
  constructor
  · rintro ⟨hx₁, hx₂⟩
    refine ⟨A.symm x, ?_, A.apply_symm_apply x⟩
    rw [mem_cube_iff]
    intro k
    rcases hcover k with hk | ⟨p, hp, rfl | rfl⟩
    · change |inv x k| ≤ 1
      rw [hinv_S₁ x k hk, abs_div, abs_of_pos (hr_pos k), div_le_one (hr_pos k)]
      exact hx₁ k hk
    · change |inv x p.1| ≤ 1
      rw [hinv_p1 x p hp]
      have h12 : |x p.1 / r p.1| + |x p.2 / r p.2| ≤ 1 := by
        rw [abs_div, abs_div, abs_of_pos (hr_pos p.1), abs_of_pos (hr_pos p.2)]
        exact hx₂ p hp
      exact ((abs_add_and_abs_sub_le_one_iff _ _).mpr h12).1
    · change |inv x p.2| ≤ 1
      rw [hinv_p2 x p hp]
      have h12 : |x p.1 / r p.1| + |x p.2 / r p.2| ≤ 1 := by
        rw [abs_div, abs_div, abs_of_pos (hr_pos p.1), abs_of_pos (hr_pos p.2)]
        exact hx₂ p hp
      exact ((abs_add_and_abs_sub_le_one_iff _ _).mpr h12).2
  · rintro ⟨u, hu, rfl⟩
    have hu' : ∀ k : Fin m, |u k| ≤ 1 := (mem_cube_iff u).mp hu
    have hinv_u : ∀ k : Fin m, |inv (A u) k| ≤ 1 := fun k => by
      have : inv (A u) = u := A.symm_apply_apply u
      rw [this]
      exact hu' k
    refine ⟨fun i hi => ?_, fun p hp => ?_⟩
    · have h1 := hinv_u i
      rw [hinv_S₁ (A u) i hi, abs_div, abs_of_pos (hr_pos i), div_le_one (hr_pos i)] at h1
      exact h1
    · have h1 := hinv_u p.1
      have h2 := hinv_u p.2
      rw [hinv_p1 (A u) p hp] at h1
      rw [hinv_p2 (A u) p hp] at h2
      have hsum := (abs_add_and_abs_sub_le_one_iff _ _).mp ⟨h1, h2⟩
      rwa [abs_div, abs_div, abs_of_pos (hr_pos p.1), abs_of_pos (hr_pos p.2)] at hsum

end CubeTV.Proofs.GroupFit
