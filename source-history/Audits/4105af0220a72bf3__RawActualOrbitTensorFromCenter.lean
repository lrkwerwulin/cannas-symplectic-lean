import CannasHarness.Chapter28ActualOrbitTensorFromCenter

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set
open scoped Manifold ContDiff
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitTensorFromCenter
namespace RawActualOrbitTensorFromCenter

abbrev Plane := ℝ×ℝ
local notation "I" => 𝓘(ℝ,Plane)

def actualPlaneShift (c:Plane) : Diffeomorph I I Plane Plane ∞ where
  toEquiv := Equiv.addRight c
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

theorem actualPlaneShift_derivative (c p:Plane) :
    (mfderiv I I (actualPlaneShift c:Plane→Plane) p : Plane→L[ℝ]Plane)=
      ContinuousLinearMap.id ℝ Plane :=
  ((hasFDerivAt_id p).add_const c).hasMFDerivAt.mfderiv

/-- Two different genuine Euclidean charts have the same entire
transported tangent tensor after a nonzero translation. The
constant form may be any alternating two-tensor on the plane. -/
theorem actual_native_tensor_at_translated_point
    (A : Plane [⋀^Fin 2]→L[ℝ]ℝ) :
    ∀u v:Plane,
      actualChartTensor (actualPlaneShift (5,2)).toPartialDiffeomorph (fun _=>A) (3,-2) u v=
      actualChartTensor (actualPlaneShift 0).toPartialDiffeomorph (fun _=>A) (3,-2) u v := by
  let t : Plane := (3,-2)
  let σ := actualPlaneShift t
  let e₀ := (actualPlaneShift (0:Plane)).toPartialDiffeomorph
  let e₁ := (actualPlaneShift (5,2)).toPartialDiffeomorph
  let η : Form Plane Plane 2 := fun _=>A
  have hAction (c:Plane) (x:Plane) :
      (actualPlaneShift c).toPartialDiffeomorph (σ x)=σ ((actualPlaneShift c).toPartialDiffeomorph x) := by
    change (x+t)+c=(x+c)+t
    exact add_right_comm x t c
  have hInv (x u v:Plane) :
      let S : Plane→L[ℝ]Plane := mfderiv I I (σ:Plane→Plane) x
      Form.eval₂ η (σ x) (S u) (S v)=Form.eval₂ η x u v := by
    change A ![(mfderiv I I (actualPlaneShift t:Plane→Plane) x : Plane→L[ℝ]Plane) u,
      (mfderiv I I (actualPlaneShift t:Plane→Plane) x : Plane→L[ℝ]Plane) v]=A ![u,v]
    simp only [actualPlaneShift_derivative]
    rfl
  have hTensor (c p u v:Plane) :
      actualChartTensor (actualPlaneShift c).toPartialDiffeomorph η p u v=A ![u,v] := by
    change A ![(mfderiv I I (actualPlaneShift c:Plane→Plane) p : Plane→L[ℝ]Plane) u,
      (mfderiv I I (actualPlaneShift c:Plane→Plane) p : Plane→L[ℝ]Plane) v]=_
    simp only [actualPlaneShift_derivative]
    rfl
  have hr := actualTwoChartTensor_eq_transported e₀ e₁ η η σ σ σ
    σ.contMDiff σ.contMDiff (fun x _↦hAction 0 x) (fun x _↦hAction (5,2) x)
    hInv hInv (0:Plane)
    (⟨mem_univ _,mem_univ _⟩) (⟨mem_univ _,mem_univ _⟩)
    (fun u v↦(hTensor _ _ u v).trans (hTensor _ _ u v).symm)
  have hσ : σ 0=t := zero_add t
  simpa only [hσ] using hr

end RawActualOrbitTensorFromCenter

#print axioms CannasHarness.Chapter28ActualOrbitTensorFromCenter.actualChartTensor_transport
#print axioms CannasHarness.Chapter28ActualOrbitTensorFromCenter.actualTwoChartTensor_eq_transported
#print axioms CannasHarness.Chapter28ActualOrbitTensorFromCenter.actualMarkedWholeOrbitTensor_of_identityCenter
#print axioms RawActualOrbitTensorFromCenter.actual_native_tensor_at_translated_point

