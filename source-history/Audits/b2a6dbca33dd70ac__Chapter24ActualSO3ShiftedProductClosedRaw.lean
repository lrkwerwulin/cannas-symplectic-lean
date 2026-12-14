import CannasHarness.Chapter24ActualSO3ShiftedProductClosed

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology BigOperators

namespace AuditCannasCh24ActualSO3ShiftedProductClosed
open CannasHarness Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3ShiftedProductClosed

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold
local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))

theorem literal_signed_product_native_exterior_sum_is_zero
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx)
    (q : NativeCotangent × ActualAxialOrbit x) :
    letI := actualCoadjointRotatedChartedSpace A
    let IO := 𝓘(ℝ,OrthogonalPlane x)
    let IS := ModelWithCorners.prod IC IO
    let IM := ModelWithCorners.prod (𝓘(ℝ,W)) IO
    let e := extChartAt IS q
    ∀ u ∈ e.target, ∀ v : Fin 3 → W × OrthogonalPlane x,
      (∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
        fderivWithin ℝ
          (fun w : W × OrthogonalPlane x =>
            (actualNativeShiftForm A (e.symm w)).compContinuousLinearMap (mfderiv IM IS e.symm w))
          e.target u (v i) (Fin.removeNth i v)) = 0 := by
  letI := actualCoadjointRotatedChartedSpace A
  dsimp only
  intro u hu v
  rw [← ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    actualNativeSignedProduct_extChart_exterior_zero A q u hu]
  rfl

#print axioms literal_signed_product_native_exterior_sum_is_zero
end AuditCannasCh24ActualSO3ShiftedProductClosed
