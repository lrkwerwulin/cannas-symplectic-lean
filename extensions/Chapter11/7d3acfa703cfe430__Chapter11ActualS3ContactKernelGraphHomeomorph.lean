import CannasHarness.Chapter11ActualS3ContactPlaneCoordinatePivot

/-! Local product coordinates on the subspace topology of an actual
kernel graph. The topology here is inherited from \(P\times X\), not
introduced by the proposed coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11OriginalVolumeContraction
open scoped BigOperators

def actual_contact_swap_nested_subtypes {Z : Type*} [TopologicalSpace Z]
    (f g : Z → Prop) : {z : Subtype f // g z.1} ≃ₜ {z : Subtype g // f z.1} where
  toFun z := ⟨⟨z.1.1,z.2⟩,z.1.2⟩
  invFun z := ⟨⟨z.1.1,z.2⟩,z.1.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

def actualContactKernelGraphHomeomorph {P : Type*} [TopologicalSpace P]
    (l : P → Cov) (hl : Continuous l) (j : Fin 3)
    (hj : ∀ p, l p (coordinateBasis3 j) ≠ 0) :
    {u : P × X // l u.1 u.2 = 0} ≃ₜ P × ActualContactFrameModel where
  toFun z := (z.1.1, fun i => z.1.2 (j.succAbove i))
  invFun z := ⟨(z.1,actualContactPivotSynthesis (l z.1) j z.2),
    actual_contact_pivot_synthesis_lies_in_kernel (l z.1) j (hj z.1) z.2⟩
  left_inv z := by
    apply Subtype.ext
    let u : ActualContactFrameModel := fun i => z.1.2 (j.succAbove i)
    have hU := actual_contact_pivot_synthesis_lies_in_kernel (l z.1.1) j (hj z.1.1) u
    have hEq := actual_contact_pivot_kernel_vector_determined_by_retained_coordinates (l z.1.1) j
      (hj z.1.1) hU z.2 (fun k => actual_contact_pivot_synthesis_reads_back (l z.1.1) j u k)
    exact Prod.ext rfl hEq
  right_inv z := Prod.ext rfl (funext fun k => actual_contact_pivot_synthesis_reads_back _ _ _ k)
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_pi fun i => (continuous_apply (j.succAbove i)).comp
      (continuous_snd.comp continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_fst.prodMk
    have hCoeff (i : Fin 3) : Continuous (fun p => l p (coordinateBasis3 i)) :=
      hl.clm_apply continuous_const
    have hE (i : Fin 2) : Continuous (fun p => actualContactPivotVector (l p) j i) :=
      continuous_const.sub (((hCoeff (j.succAbove i)).div (hCoeff j) hj).smul continuous_const)
    unfold actualContactPivotSynthesis
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_snd).smul ((hE i).comp continuous_fst)

theorem actual_contact_kernel_graph_forward {P : Type*} [TopologicalSpace P]
    (l : P → Cov) (hl : Continuous l) (j : Fin 3)
    (hj : ∀ p, l p (coordinateBasis3 j) ≠ 0)
    (z : {u : P × X // l u.1 u.2 = 0}) :
    actualContactKernelGraphHomeomorph l hl j hj z = (z.1.1, fun i => z.1.2 (j.succAbove i)) := rfl

theorem actual_contact_kernel_graph_reverse {P : Type*} [TopologicalSpace P]
    (l : P → Cov) (hl : Continuous l) (j : Fin 3)
    (hj : ∀ p, l p (coordinateBasis3 j) ≠ 0) (z : P × ActualContactFrameModel) :
    ((actualContactKernelGraphHomeomorph l hl j hj).symm z).1 =
      (z.1,actualContactPivotSynthesis (l z.1) j z.2) := rfl

#print axioms actualContactKernelGraphHomeomorph
#print axioms actual_contact_kernel_graph_forward
#print axioms actual_contact_kernel_graph_reverse
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
