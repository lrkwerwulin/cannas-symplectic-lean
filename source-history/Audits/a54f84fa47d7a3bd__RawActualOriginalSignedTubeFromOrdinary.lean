import CannasHarness.Chapter28ActualOriginalRawSignedTubeFromOrdinary

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.RawActualOriginalSignedTubeFromOrdinary
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualRawSignedFrameFlip
open CannasHarness.Chapter28ActualRawSignedNativeFiber

abbrev N := Unit⊕Unit
abbrev L := Unit→Circle
abbrev A := Unit→ℂ
abbrev D := CircleProductModel Unit
abbrev X := L×(ℝ×A)
local instance freeAtlas : ChartedSpace D L := standardCircleProductChartedSpace Unit
local instance mixedAtlas : ChartedSpace (D×(ℝ×A)) X := prodChartedSpace D L (ℝ×A) (ℝ×A)

def flip : Unit→Bool := fun _↦true
def b : Basis N ℤ (N→ℤ) := Pi.basisFun ℤ N

/-- Sign correction reverses the actual primitive active column and
therefore the true active circle, without altering the other
original ambient stock coordinate. -/
theorem literal_negative_primitive_stock_phase (z:Circle) :
    let g := integerTorusHom
      (fun n (i:Unit)↦actualRawSignedIntegralBasis flip b (Sum.inl i) n) (fun _↦z)
    g (Sum.inl ())=z⁻¹ ∧ g (Sum.inr ())=1 := by
  constructor
  · change (∏ i:Unit,z^actualRawSignedIntegralBasis flip b (Sum.inl i) (Sum.inl ()))=_
    simp [actualRawSignedIntegralBasis_active,flip,b,Pi.basisFun_apply]
  · change (∏ i:Unit,z^actualRawSignedIntegralBasis flip b (Sum.inl i) (Sum.inr ()))=_
    simp [actualRawSignedIntegralBasis_active,flip,b,Pi.basisFun_apply]

/-- The actual native complex chart, not just a linear label, sends
+i to -i while leaving the free coordinate and center unchanged. -/
theorem literal_native_axis_and_center (y:ℝ) :
    let f := actualRawSignedFiberDiffeomorph (J:=Unit) (Y:=ℝ) flip
    f ((1:L),y,fun _ : Unit↦Complex.I)=((1:L),y,fun _ : Unit↦-Complex.I) ∧
      f ((1:L),(0:ℝ),(0:A))=((1:L),(0:ℝ),(0:A)) := by
  constructor
  · refine Prod.ext rfl (Prod.ext rfl (funext fun i↦?_ ))
    change actualRawSignedComplexFlip flip (fun _ : Unit↦Complex.I) i= -Complex.I
    rw [actualRawSignedComplexFlip_apply]
    simp [flip]
  · exact Prod.ext rfl (map_zero (actualRawSignedFiber (Y:=ℝ) flip))

#print axioms literal_negative_primitive_stock_phase
#print axioms literal_native_axis_and_center
end CannasHarness.RawActualOriginalSignedTubeFromOrdinary
