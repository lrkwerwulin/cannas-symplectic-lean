import CannasHarness.Chapter28ActualBookDedupNativePrimitivePresentation
import Mathlib.LinearAlgebra.Basis.SMul

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 28500000
noncomputable section

open Set Module
namespace RawActualBookDedupSharedSquareFacet
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualBookSignedEdgeSimplex
open CannasHarness.Chapter28ActualBookSignedRadialBallMark
open CannasHarness.Chapter28ActualBookNearestFiniteVHalfspaceLabels
open CannasHarness.Chapter28ActualBookDedupStrictExteriorWitness
open CannasHarness.Chapter28ActualBookDedupNativePrimitivePresentation

local notation "K" => Fin 2
local notation "R" => (K → ℝ)
local notation "V" => (R →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)
local notation "Label" => Z × ℝ
local notation "c" => actualBookMomentCoordinates 2
local notation "m" => actualBookPrimitiveOutwardVector
local notation "atVertex" => actualBookVertexNormalBound

private def square : Set V :=
  (c).symm '' (univ.pi fun _ : K ↦ Icc (0:ℝ) 2)

private theorem sq_mem (x : V) : x∈square ↔ ∀ i : K, 0 ≤ c x i ∧ c x i ≤ 2 := by
  constructor
  · rintro ⟨r,hr,rfl⟩
    intro i
    rw [(c).apply_symm_apply]
    exact mem_univ_pi.mp hr i
  · intro h
    exact ⟨c x,mem_univ_pi.mpr h,(c).symm_apply_apply x⟩

private theorem interval_ext (x : ℝ) : x∈(Icc (0:ℝ) 2).extremePoints ℝ ↔ x=0 ∨ x=2 := by
  constructor
  · intro hx
    by_cases h0 : x=0
    · exact Or.inl h0
    by_cases h2 : x=2
    · exact Or.inr h2
    exfalso
    have hxI := extremePoints_subset hx
    have hxP := lt_of_le_of_ne hxI.1 (fun h ↦ h0 h.symm)
    have hx2 := lt_of_le_of_ne hxI.2 h2
    have hOpen : x∈openSegment ℝ 0 2 := by
      rw [openSegment_eq_image']
      refine ⟨x/2,⟨by linarith,by linarith⟩,?_⟩
      change (0:ℝ)+(x/2)*(2-0) = x
      ring
    exact h0 (hx.2 (by norm_num) (by norm_num) hOpen).symm
  · rintro (rfl | rfl)
    · refine ⟨by norm_num,?_⟩
      rintro a ha b hb ⟨r,s,hr,hs,_,he⟩
      change r*a+s*b = 0 at he
      by_contra hn
      have h1 := mul_pos hr (lt_of_le_of_ne ha.1 (fun h ↦ hn h.symm))
      linarith only [he,h1,mul_nonneg hs.le hb.1]
    · refine ⟨by norm_num,?_⟩
      rintro a ha b hb ⟨r,s,hr,hs,hrs,he⟩
      change r*a+s*b = 2 at he
      by_contra hn
      have h1 := mul_lt_mul_of_pos_left (lt_of_le_of_ne ha.2 hn) hr
      have h2 := mul_le_mul_of_nonneg_left hb.2 hs.le
      linarith only [he,h1,h2,hrs]

private theorem corner_iff (x : V) : x∈square.extremePoints ℝ ↔
    ∀ i : K, c x i = 0 ∨ c x i = 2 := by
  rw [square,←image_extremePoints (𝕜:=ℝ) (c).symm,extremePoints_pi]
  constructor
  · rintro ⟨r,hr,rfl⟩ i
    rw [(c).apply_symm_apply]
    exact (interval_ext _).mp (mem_univ_pi.mp hr i)
  · intro h
    exact ⟨c x,mem_univ_pi.mpr fun i ↦ (interval_ext _).mpr (h i),(c).symm_apply_apply x⟩

private theorem square_convex : Convex ℝ square := by
  intro x hx y hy a b ha hb hab
  rw [sq_mem] at hx hy ⊢
  intro i
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1),?_⟩
  calc
    _ ≤ a*2+b*2 := add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha)
      (mul_le_mul_of_nonneg_left (hy i).2 hb)
    _ = _ := by rw [←add_mul,hab,one_mul]

private theorem square_compact : IsCompact square :=
  (isCompact_univ_pi fun _ : K ↦ isCompact_Icc).image (c).symm.continuous

private theorem corners_finite : (square.extremePoints ℝ).Finite := by
  classical
  let P : (K → Bool) → V := fun b ↦ (c).symm fun i ↦ if b i then 2 else 0
  apply (Set.finite_range P).subset
  intro v hv
  have hc := (corner_iff v).mp hv
  let b : K → Bool := fun i ↦ decide (c v i=2)
  refine ⟨b,?_⟩
  apply (c).injective
  funext i
  change c ((c).symm (fun j ↦ if b j then 2 else 0)) i = c v i
  rw [(c).apply_symm_apply]
  rcases hc i with hz | ht
  · simp [b,hz]
  · simp [b,ht]

private def signs (q : V) (i : K) : ℤˣ := if c q i=0 then 1 else -1
private def coordB (q : V) : Basis K ℤ Z := (Pi.basisFun ℤ K).unitsSMul (signs q)
private abbrev B (v : ↥(square.extremePoints ℝ)) := coordB v.val

private theorem basis_read (q : V) (i j : K) :
    coordB q i j = if j=i then (signs q i : ℤ) else 0 := by
  simp only [coordB,Basis.unitsSMul_apply,Units.smul_def,Pi.smul_apply,Pi.basisFun_apply,smul_eq_mul]
  by_cases h : j=i
  · subst j
    simp
  · simp [h]

private theorem physical_outward_coord (q : V) (i j : K) :
    m (coordB q) i j = (if c q i=0 then (-1:ℝ) else 1) * (Pi.basisFun ℝ K i) j := by
  let o := actualIntegerOutwardBasis (coordB q) i
  have hRule : o j * (signs q j : ℤ) = -(if j=i then (1:ℤ) else 0) := by
    calc
      _ = (∑ k : K, o k * coordB q j k) := by
        symm
        rw [Finset.sum_eq_single j]
        · rw [basis_read,if_pos rfl]
        · intro k _ hk
          rw [basis_read,if_neg hk,mul_zero]
        · simp
      _ = _ := actualIntegerOutwardBasis_pairing (coordB q) i j
  change (o j : ℝ) = _
  by_cases hji : j=i
  · subst j
    rw [Pi.basisFun_apply,Pi.single_eq_same,mul_one]
    by_cases hz : c q i=0
    · have h0 : o i = -1 := by simpa [signs,hz] using hRule
      rw [if_pos hz]
      exact_mod_cast h0
    · have h0 : o i = 1 := by simpa [signs,hz,mul_neg] using hRule
      rw [if_neg hz]
      exact_mod_cast h0
  · have hp : o j * (signs q j : ℤ) = 0 := by simpa only [if_neg hji,neg_zero] using hRule
    have he : o j=0 := (mul_eq_zero.mp hp).resolve_right (Units.ne_zero _)
    simp [he,Pi.basisFun_apply,hji]

private theorem normal_read (q d : V) (i : K) :
    d (m (coordB q) i) = (if c q i=0 then (-1:ℝ) else 1) * c d i := by
  have he : m (coordB q) i = (if c q i=0 then (-1:ℝ) else 1) • Pi.basisFun ℝ K i :=
    funext (physical_outward_coord q i)
  rw [he,map_smul,←actualBookMomentCoordinates_eval,smul_eq_mul]

private theorem square_signed (v : ↥(square.extremePoints ℝ)) :
    ActualBookLiteralSignedRadialCone square v.val (B v) := by
  intro d
  have hCorner := (corner_iff v.val).mp v.property
  constructor
  · rintro ⟨t,ht,hStep⟩ i
    have hP := (sq_mem _).mp hStep i
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hP
    rw [normal_read]
    by_cases h0 : c v.val i = 0
    · rw [if_pos h0,neg_one_mul]
      by_contra! hneg
      have hV := mul_neg_of_pos_of_neg ht (by linarith only [hneg])
      linarith only [hP.1,h0,hV]
    · rw [if_neg h0,one_mul]
      have h2 := (hCorner i).resolve_left h0
      by_contra! hp
      linarith only [hP.2,h2,mul_pos ht hp]
  · intro h
    let S := ∑ i : K, |c d i|
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    let t := 1/(1+S)
    have hDen : 0<1+S := by linarith only [hS]
    have ht : 0<t := div_pos one_pos hDen
    refine ⟨t,ht,(sq_mem _).mpr ?_⟩
    intro i
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have hCo : |c d i| ≤ S :=
      Finset.single_le_sum (s:=Finset.univ) (f:=fun j : K ↦ |c d j|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hSmall : t*|c d i| ≤ 1 := calc
      _ ≤ t*(1+S) := mul_le_mul_of_nonneg_left (by linarith only [hCo]) ht.le
      _ = _ := div_mul_cancel₀ _ hDen.ne'
    have hUp := mul_le_mul_of_nonneg_left (le_abs_self (c d i)) ht.le
    have hLo := mul_le_mul_of_nonneg_left (neg_abs_le (c d i)) ht.le
    have hi := h i
    rw [normal_read] at hi
    by_cases h0 : c v.val i=0
    · rw [if_pos h0,neg_one_mul] at hi
      rw [h0,zero_add]
      exact ⟨mul_nonneg ht.le (neg_nonpos.mp hi),by linarith only [hSmall,hUp]⟩
    · rw [if_neg h0,one_mul] at hi
      rw [(hCorner i).resolve_left h0]
      refine ⟨?_,by linarith only [mul_nonpos_of_nonneg_of_nonpos ht.le hi]⟩
      rw [mul_neg] at hLo
      linarith only [hSmall,hLo]

private def leftLow : ↥(square.extremePoints ℝ) :=
  ⟨0,(corner_iff 0).mpr (fun _ ↦ Or.inl (by simp))⟩

private def leftHigh : ↥(square.extremePoints ℝ) := by
  let v := (c).symm (fun j ↦ if j=0 then (0:ℝ) else 2)
  refine ⟨v,(corner_iff v).mpr ?_⟩
  intro i
  change c ((c).symm (fun j ↦ if j=0 then (0:ℝ) else 2)) i = 0 ∨
    c ((c).symm (fun j ↦ if j=0 then (0:ℝ) else 2)) i = 2
  rw [(c).apply_symm_apply]
  by_cases h : i=0 <;> simp [h]

private theorem Fin_one_ne_zero : (1 : K) ≠ 0 := by decide

private theorem corners_left_different : leftLow ≠ leftHigh := by
  intro he
  have h := congrArg (fun v : ↥(square.extremePoints ℝ) ↦ c v.val 1) he
  change c 0 1 = c ((c).symm (fun j ↦ if j=0 then (0:ℝ) else 2)) 1 at h
  rw [(c).apply_symm_apply,map_zero,Pi.zero_apply,if_neg Fin_one_ne_zero] at h
  norm_num at h

private theorem left_rows_equal : atVertex B leftLow 0 = atVertex B leftHigh 0 := by
  have h0 : c leftLow.val 0=0 := by
    change c 0 0 = 0
    rw [map_zero,Pi.zero_apply]
  have h1 : c leftHigh.val 0=0 := by
    change c ((c).symm (fun j ↦ if j=0 then (0:ℝ) else 2)) 0 = 0
    rw [(c).apply_symm_apply,if_pos rfl]
  apply Prod.ext
  · funext j
    apply Int.cast_injective (α:=ℝ)
    change m (coordB leftLow.val) 0 j = m (coordB leftHigh.val) 0 j
    rw [physical_outward_coord,physical_outward_coord,h0,h1]
  · change leftLow.val (m (coordB leftLow.val) 0) = leftHigh.val (m (coordB leftHigh.val) 0)
    rw [normal_read,normal_read,h0,h1]

private def leftLabel : Label := atVertex B leftLow 0
private def labels : Finset Label := actualBookFullDedupNormalBounds corners_finite B

private theorem left_mem : leftLabel ∈ labels :=
  (mem_actualBookFullDedupNormalBounds corners_finite B _).mpr ⟨leftLow,0,rfl⟩

/-- The real original square has two different corners producing
exactly one shared left label. Its strict deletion witness satisfies
every different deduplicated inequality strictly. -/
theorem raw_actual_square_shared_left_label_strictly_irredundant :
    leftLow ≠ leftHigh ∧ atVertex B leftLow 0 = atVertex B leftHigh 0 ∧
    ∃ z : V, leftLabel.2 < z (realRow leftLabel.1) ∧
      ∀ j ∈ labels, j ≠ leftLabel → z (realRow j.1) < j.2 :=
  ⟨corners_left_different,left_rows_equal,
    actualBookFullDedupNormalBounds_strict_irredundant corners_finite square_convex B
      square_signed leftLabel left_mem⟩

/-- The actual primitive presentation keeps all labels, yet deleting
the shared one strictly enlarges the same physical square. -/
theorem raw_actual_square_keeps_full_labels_and_shared_deletion_enlarges :
    let A := actualBookFullDedupPrimitiveFacetPresentation corners_finite square_compact
      ⟨leftLow.val,extremePoints_subset leftLow.property⟩ square_convex B square_signed
    A.indices = labels ∧ square ⊂ {x : V | ∀ j ∈ labels, j ≠ leftLabel → x (realRow j.1) ≤ j.2} :=
  ⟨rfl,actualBookFullDedupNormalBounds_deletion_strictly_enlarges corners_finite square_convex B
    square_signed leftLabel left_mem⟩

#print axioms raw_actual_square_shared_left_label_strictly_irredundant
#print axioms raw_actual_square_keeps_full_labels_and_shared_deletion_enlarges
end RawActualBookDedupSharedSquareFacet
