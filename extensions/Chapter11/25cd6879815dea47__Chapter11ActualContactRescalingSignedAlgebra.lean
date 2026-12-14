import CannasHarness.Chapter11ActualS3NativeOneTwoWedge
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Exact two-slot signed product rule and the contact-volume
cancellation in the actual topological wedge convention. The latter
is an identity of real alternating maps, not a norm-space proxy. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8100000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3PrimitiveCoordinates
open scoped BigOperators

section Wedge
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

def actualSignedOneOneAlternating (l m : E →L[ℝ] ℝ) : E [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  let A := AlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) m.toLinearMap
  AlternatingMap.alternatizeUncurryFin (l.toLinearMap.smulRight A)

theorem actual_signed_one_one_alternating_slots (l m : E →L[ℝ] ℝ) (u : Fin 2 → E) :
    actualSignedOneOneAlternating l m u = l (u 0) * m (u 1) - l (u 1) * m (u 0) := by
  rw [actualSignedOneOneAlternating,AlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  change (1 : ℤ) • (l (u 0) * m (u 1)) + (-1 : ℤ) • (l (u 1) * m (u 0)) = _
  simp only [one_zsmul,neg_zsmul,sub_eq_add_neg]

def actualTopologicalSignedWedgeOneOne (l m : E →L[ℝ] ℝ) : E [⋀^Fin 2]→L[ℝ] ℝ := by
  refine { actualSignedOneOneAlternating l m with cont := ?_ }
  change Continuous (fun u : Fin 2 → E => actualSignedOneOneAlternating l m u)
  simp only [actual_signed_one_one_alternating_slots]
  exact ((l.continuous.comp (continuous_apply 0)).mul (m.continuous.comp (continuous_apply 1))).sub
    ((l.continuous.comp (continuous_apply 1)).mul (m.continuous.comp (continuous_apply 0)))

theorem actual_topological_signed_one_one_slots (l m : E →L[ℝ] ℝ) (u : Fin 2 → E) :
    actualTopologicalSignedWedgeOneOne l m u = l (u 0) * m (u 1) - l (u 1) * m (u 0) :=
  actual_signed_one_one_alternating_slots l m u

theorem actual_topological_signed_one_one_restriction_zero (l m : E →L[ℝ] ℝ) (u : Fin 2 → E)
    (h : ∀ i, m (u i) = 0) : actualTopologicalSignedWedgeOneOne l m u = 0 := by
  rw [actual_topological_signed_one_one_slots,h 0,h 1,mul_zero,mul_zero,sub_self]

theorem actual_topological_one_two_three_literal_slots
    (l : E →L[ℝ] ℝ) (B : E [⋀^Fin 2]→L[ℝ] ℝ) (u : Fin 3 → E) :
    actualTopologicalWedgeOneTwo l B u =
      l (u 0) * B ![u 1,u 2] - l (u 1) * B ![u 0,u 2] + l (u 2) * B ![u 0,u 1] := by
  rw [actual_topological_wedge_one_two_omitted_slots,Fin.sum_univ_three]
  have h0 : (0 : Fin 3).removeNth u = ![u 1,u 2] := by funext i; fin_cases i <;> rfl
  have h1 : (1 : Fin 3).removeNth u = ![u 0,u 2] := by funext i; fin_cases i <;> rfl
  have h2 : (2 : Fin 3).removeNth u = ![u 0,u 1] := by funext i; fin_cases i <;> rfl
  rw [h0,h1,h2]
  change (1 : ℤ) • (l (u 0) * B ![u 1,u 2]) + (-1 : ℤ) • (l (u 1) * B ![u 0,u 2]) +
    (1 : ℤ) • (l (u 2) * B ![u 0,u 1]) = _
  simp only [one_zsmul,neg_zsmul,sub_eq_add_neg]

theorem actual_topological_contact_volume_after_signed_rescaling
    (c : ℝ) (l m : E →L[ℝ] ℝ) (B : E [⋀^Fin 2]→L[ℝ] ℝ) :
    actualTopologicalWedgeOneTwo (c • l) (c • B + actualTopologicalSignedWedgeOneOne m l) =
      c^2 • actualTopologicalWedgeOneTwo l B := by
  apply ContinuousAlternatingMap.ext
  intro u
  rw [actual_topological_one_two_three_literal_slots]
  change
    c*l (u 0) * (c*B ![u 1,u 2] + actualTopologicalSignedWedgeOneOne m l ![u 1,u 2]) -
      c*l (u 1) * (c*B ![u 0,u 2] + actualTopologicalSignedWedgeOneOne m l ![u 0,u 2]) +
      c*l (u 2) * (c*B ![u 0,u 1] + actualTopologicalSignedWedgeOneOne m l ![u 0,u 1]) =
      c^2 * actualTopologicalWedgeOneTwo l B u
  rw [actual_topological_one_two_three_literal_slots,
    actual_topological_signed_one_one_slots,actual_topological_signed_one_one_slots,
    actual_topological_signed_one_one_slots]
  change
    c*l (u 0) * (c*B ![u 1,u 2] + (m (u 1)*l (u 2)-m (u 2)*l (u 1))) -
      c*l (u 1) * (c*B ![u 0,u 2] + (m (u 0)*l (u 2)-m (u 2)*l (u 0))) +
      c*l (u 2) * (c*B ![u 0,u 1] + (m (u 0)*l (u 1)-m (u 1)*l (u 0))) =
      c^2 * (l (u 0)*B ![u 1,u 2] - l (u 1)*B ![u 0,u 2] + l (u 2)*B ![u 0,u 1])
  ring
end Wedge

theorem actual_coordinate_signed_exterior_rescaling_leibniz
    {f : X → ℝ} {A : X → Cov} {x : X}
    (hf : DifferentiableAt ℝ f x) (hA : DifferentiableAt ℝ A x) :
    actualCoordinateExterior (fun y => f y • A y) x =
      f x • actualCoordinateExterior A x + actualTopologicalSignedWedgeOneOne (fderiv ℝ f x) (A x) := by
  apply ContinuousAlternatingMap.ext
  intro u
  have hMul : DifferentiableAt ℝ (fun y => f y • A y) x := hf.smul hA
  rw [actual_coordinate_exterior_on_slots hMul u,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,actual_coordinate_exterior_on_slots hA,
    actual_topological_signed_one_one_slots,fderiv_fun_smul hf hA]
  change (f x * fderiv ℝ A x (u 0) (u 1) + fderiv ℝ f x (u 0) * A x (u 1)) -
    (f x * fderiv ℝ A x (u 1) (u 0) + fderiv ℝ f x (u 1) * A x (u 0)) =
    f x * (fderiv ℝ A x (u 0) (u 1) - fderiv ℝ A x (u 1) (u 0)) +
      (fderiv ℝ f x (u 0) * A x (u 1) - fderiv ℝ f x (u 1) * A x (u 0))
  ring

#print axioms actual_topological_signed_one_one_slots
#print axioms actual_topological_signed_one_one_restriction_zero
#print axioms actual_topological_one_two_three_literal_slots
#print axioms actual_topological_contact_volume_after_signed_rescaling
#print axioms actual_coordinate_signed_exterior_rescaling_leibniz
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
