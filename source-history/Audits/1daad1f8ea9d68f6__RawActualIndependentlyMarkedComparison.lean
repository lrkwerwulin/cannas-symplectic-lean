import CannasHarness.Chapter28ActualIndependentlyMarkedRawTubeComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.RawActualIndependentlyMarkedComparison
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockFreeAngleShearDiffeomorph

abbrev L := (Unit→Circle)
abbrev A := (Unit→ℂ)
abbrev D := CircleProductModel Unit
abbrev X := L×(ℝ×A)
local instance freeAtlas : ChartedSpace D L := standardCircleProductChartedSpace Unit
local instance mixedAtlas : ChartedSpace (D×(ℝ×A)) X := prodChartedSpace D L (ℝ×A) (ℝ×A)

def inverseSquare : L→*L := integerTorusHom (fun (_ _:Unit)↦(-2:ℤ))

def actualTwistedProductShear : Diffeomorph 𝓘(ℝ,D×(ℝ×A)) 𝓘(ℝ,D×(ℝ×A)) X X ∞ :=
  actualStockFreeAngleShearDiffeomorph (MulEquiv.refl L) inverseSquare
    (Equiv.refl Unit) contMDiff_id contMDiff_id (integerTorusHom_smooth _)

/-- Actual complex slice of the changed chart, with genuinely
angle-dependent inverse-square phase on the nonzero slice. -/
theorem literalChangedComplexAxis (a:Circle) (y:ℝ) (z:ℂ) :
    (actualTwistedProductShear ((fun _↦a),y,(fun _↦z))).2.2 ()=((a^(-2:ℤ):Circle):ℂ)*z := by
  have h : inverseSquare (fun _↦a) ()=a^(-2:ℤ) := by
    change (∏ _ : Unit,a^(-2:ℤ))=_
    simp
  change ((inverseSquare (fun _↦a) ():Circle):ℂ)*z=_
  rw [h]

/-- The same smooth inverse is defined on the entire collapsed
axis, where division by z would not pass. -/
theorem literalCollapsedAxisAndInverse (a:Circle) (y:ℝ) :
    let x:X := ((fun _↦a),y,0)
    actualTwistedProductShear x=x ∧ actualTwistedProductShear.symm x=x := by
  let x:X := ((fun _↦a),y,0)
  have h : actualTwistedProductShear x=x := by
    refine Prod.ext rfl (Prod.ext rfl (funext fun i↦?_))
    change ((inverseSquare (fun _↦a) i:Circle):ℂ)*0=0
    rw [mul_zero]
  exact ⟨h,(congrArg actualTwistedProductShear.symm h).symm.trans (actualTwistedProductShear.symm_apply_apply x)⟩

#print axioms literalChangedComplexAxis
#print axioms literalCollapsedAxisAndInverse
end CannasHarness.RawActualIndependentlyMarkedComparison
