import CannasHarness.Chapter11ActualS3NativeNormalizedContactField

/-! Actual two-component coordinates for the kernel in one true chart.
On the open nonzero pivot locus the two explicit vector fields are
smooth. Their retained components are precisely the two standard basis
vectors; the missing component is determined by the original covector. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5300000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11OriginalVolumeContraction
open Set
open scoped Manifold ContDiff BigOperators

local instance ch11ContactPlaneCoordinatePivot_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11ContactPlaneCoordinatePivot_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

abbrev ActualContactFrameModel := Fin 2 → ℝ

def actualContactPivotVector (l : Cov) (j : Fin 3) (i : Fin 2) : X :=
  coordinateBasis3 (j.succAbove i) -
    (l (coordinateBasis3 (j.succAbove i)) / l (coordinateBasis3 j)) • coordinateBasis3 j

theorem actual_contact_pivot_vector_retained_coordinates
    (l : Cov) (j : Fin 3) (i k : Fin 2) :
    actualContactPivotVector l j i (j.succAbove k) = if k = i then 1 else 0 := by
  change coordinateBasis3 (j.succAbove i) (j.succAbove k) -
    (l (coordinateBasis3 (j.succAbove i)) / l (coordinateBasis3 j)) *
      coordinateBasis3 j (j.succAbove k) = _
  rw [coordinate_basis3_apply,coordinate_basis3_apply,
    if_neg (j.succAbove_ne k),mul_zero,sub_zero]
  simp only [Fin.succAbove_right_inj]

theorem actual_contact_pivot_vector_lies_in_kernel
    (l : Cov) (j : Fin 3) (hj : l (coordinateBasis3 j) ≠ 0) (i : Fin 2) :
    l (actualContactPivotVector l j i) = 0 := by
  rw [actualContactPivotVector,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hj,sub_self]

def actualContactPivotSynthesis (l : Cov) (j : Fin 3) (u : ActualContactFrameModel) : X :=
  ∑ i : Fin 2, u i • actualContactPivotVector l j i

theorem actual_contact_pivot_synthesis_reads_back
    (l : Cov) (j : Fin 3) (u : ActualContactFrameModel) (k : Fin 2) :
    actualContactPivotSynthesis l j u (j.succAbove k) = u k := by
  simp [actualContactPivotSynthesis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    actual_contact_pivot_vector_retained_coordinates,mul_ite]

theorem actual_contact_pivot_synthesis_lies_in_kernel
    (l : Cov) (j : Fin 3) (hj : l (coordinateBasis3 j) ≠ 0) (u : ActualContactFrameModel) :
    l (actualContactPivotSynthesis l j u) = 0 := by
  rw [actualContactPivotSynthesis,map_sum]
  simp only [map_smul,actual_contact_pivot_vector_lies_in_kernel l j hj,smul_zero,Finset.sum_const_zero]

theorem actual_contact_pivot_kernel_vector_determined_by_retained_coordinates
    (l : Cov) (j : Fin 3) (hj : l (coordinateBasis3 j) ≠ 0)
    {u v : X} (hu : l u = 0) (hv : l v = 0)
    (h : ∀ k : Fin 2, u (j.succAbove k) = v (j.succAbove k)) :
    u = v := by
  have hd : u - v = (u j - v j) • coordinateBasis3 j := by
    funext k
    change u k - v k = (u j - v j) * coordinateBasis3 j k
    rw [coordinate_basis3_apply]
    by_cases he : k = j
    · subst k
      simp
    · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq he
      rw [h i,sub_self,if_neg (j.succAbove_ne i),mul_zero]
  have h0 : l (u - v) = 0 := by rw [map_sub,hu,hv,sub_zero]
  rw [hd,map_smul,smul_eq_mul] at h0
  have hz : u j - v j = 0 := (mul_eq_zero.mp h0).resolve_right hj
  apply sub_eq_zero.mp
  rw [hd,hz,zero_smul]

def actualContactPivotEquiv (l : Cov) (j : Fin 3) (hj : l (coordinateBasis3 j) ≠ 0) :
    ActualContactFrameModel ≃ₗ[ℝ] l.toLinearMap.ker where
  toFun u := ⟨actualContactPivotSynthesis l j u, actual_contact_pivot_synthesis_lies_in_kernel l j hj u⟩
  invFun v := fun k => (v : X) (j.succAbove k)
  left_inv u := funext fun k => actual_contact_pivot_synthesis_reads_back l j u k
  right_inv v := by
    let u : ActualContactFrameModel := fun k => (v : X) (j.succAbove k)
    apply Subtype.ext
    change actualContactPivotSynthesis l j u = (v : X)
    apply actual_contact_pivot_kernel_vector_determined_by_retained_coordinates l j hj
    · exact actual_contact_pivot_synthesis_lies_in_kernel l j hj u
    · exact v.2
    · intro k
      exact actual_contact_pivot_synthesis_reads_back l j u k
  map_add' u v := by
    apply Subtype.ext
    change actualContactPivotSynthesis l j (u + v) =
      actualContactPivotSynthesis l j u + actualContactPivotSynthesis l j v
    simp only [actualContactPivotSynthesis,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c u := by
    apply Subtype.ext
    change actualContactPivotSynthesis l j (c • u) = c • actualContactPivotSynthesis l j u
    simp only [actualContactPivotSynthesis,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,mul_smul]

def actualContactPivotBasis (l : Cov) (j : Fin 3) (hj : l (coordinateBasis3 j) ≠ 0) :
    Module.Basis (Fin 2) ℝ l.toLinearMap.ker :=
  (Pi.basisFun ℝ (Fin 2)).map (actualContactPivotEquiv l j hj)

theorem actual_contact_pivot_basis_is_literal_vector
    (l : Cov) (j : Fin 3) (hj : l (coordinateBasis3 j) ≠ 0) (i : Fin 2) :
    (actualContactPivotBasis l j hj i : X) = actualContactPivotVector l j i := by
  rw [actualContactPivotBasis,Module.Basis.map_apply]
  change (∑ k : Fin 2, ((Pi.basisFun ℝ (Fin 2)) i k) • actualContactPivotVector l j k) =
    actualContactPivotVector l j i
  simp [Pi.basisFun_apply,Pi.single_apply,ite_smul]

def actualS3ContactPivotOpen (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1) (j : Fin 3) : Set X :=
  {x | actualS3NativeCovectorPullback α s hs x (coordinateBasis3 j) ≠ 0}

theorem actual_s3_contact_pivot_locus_is_open
    {α : NativeCotangentField} (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) :
    IsOpen (actualS3ContactPivotOpen α s hs j) := by
  change IsOpen ((fun x => actualS3NativeCovectorPullback α s hs x (coordinateBasis3 j)) ⁻¹' ({0}ᶜ : Set ℝ))
  exact isClosed_singleton.isOpen_compl.preimage
    ((hα s hs).clm_apply (contDiff_const : ContDiff ℝ ∞ (fun _ : X => coordinateBasis3 j))).continuous

theorem actual_s3_contact_pivot_coordinate_field_smooth
    {α : NativeCotangentField} (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => actualContactPivotVector (actualS3NativeCovectorPullback α s hs x) j i)
      (actualS3ContactPivotOpen α s hs j) := by
  let U := actualS3ContactPivotOpen α s hs j
  have hCoeff (k : Fin 3) :
      ContDiffOn ℝ ∞ (fun x => actualS3NativeCovectorPullback α s hs x (coordinateBasis3 k)) U :=
    ((hα s hs).clm_apply (contDiff_const : ContDiff ℝ ∞ (fun _ : X => coordinateBasis3 k))).contDiffOn
  have hDiv := (hCoeff (j.succAbove i)).fun_div (hCoeff j) (show ∀ x ∈ U,
    actualS3NativeCovectorPullback α s hs x (coordinateBasis3 j) ≠ 0 from fun _ hx => hx)
  exact contDiffOn_const.sub (hDiv.smul contDiffOn_const)

theorem actual_s3_contact_pivots_cover_for_unit_field
    (α : NativeCotangentField) (R : ActualS3NativeTangentField)
    (hR : ∀ p, α p (R p) = 1) (s : ℝ) (hs : s^2 = 1) (x : X) :
    ∃ j : Fin 3, x ∈ actualS3ContactPivotOpen α s hs j := by
  classical
  let l := actualS3NativeCovectorPullback α s hs x
  let v := actualS3NativeVectorInTrueStereo R s hs x
  have hOne : l v = 1 :=
    (actual_s3_native_speed_is_true_chart_evaluation α R s hs x).trans (hR ((actualStereo s hs).symm x))
  by_contra h
  have hz (j : Fin 3) : l (coordinateBasis3 j) = 0 := by
    by_contra hn
    exact h ⟨j,hn⟩
  have hBasis : (∑ j : Fin 3, v j • coordinateBasis3 j) = v := by
    simpa only [coordinateBasis3,Pi.basisFun_repr] using coordinateBasis3.sum_repr v
  have hZero : l v = 0 := by
    rw [← hBasis,map_sum]
    simp only [map_smul,hz,smul_zero,Finset.sum_const_zero]
  exact one_ne_zero (hOne.symm.trans hZero)

#print axioms actual_contact_pivot_vector_retained_coordinates
#print axioms actual_contact_pivot_vector_lies_in_kernel
#print axioms actual_contact_pivot_synthesis_reads_back
#print axioms actual_contact_pivot_synthesis_lies_in_kernel
#print axioms actual_contact_pivot_kernel_vector_determined_by_retained_coordinates
#print axioms actual_contact_pivot_basis_is_literal_vector
#print axioms actual_s3_contact_pivot_locus_is_open
#print axioms actual_s3_contact_pivot_coordinate_field_smooth
#print axioms actual_s3_contact_pivots_cover_for_unit_field
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
