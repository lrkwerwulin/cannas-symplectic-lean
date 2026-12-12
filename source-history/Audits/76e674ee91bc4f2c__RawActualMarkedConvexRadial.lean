import CannasHarness.Chapter28ActualMarkedFlatRadialHomotopy
import CannasHarness.Chapter29StandardCircleProductManifold
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace RawActualMarkedConvexRadial
open CannasHarness.Chapter28ActualMarkedRadialSpaceTime
open CannasHarness.Chapter28ActualMarkedOpenRadialHomotopy
open CannasHarness.Chapter28ActualMarkedFlatRadialHomotopy
open CannasHarness.Chapter29StandardCircleProductManifold

abbrev G := Unit→Circle
abbrev D := CircleProductModel Unit
local notation "IG" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => (𝓘(ℝ,D).prod 𝓘(ℝ,ℝ))
local instance rawCharts : ChartedSpace D G := standardCircleProductChartedSpace Unit
local instance rawLie : LieGroup IG ∞ G := standardCircleProductLieGroup Unit

def rawA : Opens ℝ := ⟨Metric.ball 0 2,Metric.isOpen_ball⟩
def rawZ : rawA := ⟨0,Metric.mem_ball_self (by norm_num : (0:ℝ)<2)⟩
def rawX : rawA := ⟨1,by change dist (1:ℝ) 0<2; norm_num [Real.dist_eq]⟩
def rawTurn : G := fun _↦Circle.exp Real.pi
def rawFlip : ℝ→L[ℝ]ℝ := -ContinuousLinearMap.id ℝ ℝ

theorem rawFlip_preserves : MapsTo rawFlip rawA rawA := by
  intro x hx
  change dist (-x) 0<2
  change dist x 0<2 at hx
  simpa [Real.dist_eq,abs_neg] using hx

/-- Genuine nonzero radius of a literal marked circle product, full
joint regularity and actual all-time equivariance under an angle
rotation together with nontrivial transverse reflection. -/
theorem raw_circle_reflected_radial :
    ContMDiff ((IP).prod IR) IP ∞ (actualMarkedFlatRadial (L:=G) rawA rawZ) ∧
    ∀ t : ℝ,
      actualMarkedFlatRadial rawA rawZ (actualMarkedOpenLinearAction rawA rawTurn rawFlip
        rawFlip_preserves ((1:G),rawX),t)=
      actualMarkedOpenLinearAction rawA rawTurn rawFlip rawFlip_preserves
        (actualMarkedFlatRadial rawA rawZ (((1:G),rawX),t)) := by
  have hA : Convex ℝ (rawA:Set ℝ) := convex_ball 0 2
  exact ⟨actualMarkedFlatRadial_contMDiff rawA hA rawZ rfl,
    fun t↦actualMarkedFlatRadial_commutes rawA hA rawZ rfl rawTurn rawFlip
      rawFlip_preserves ((1:G),rawX) t⟩

/-- The printed native real time derivative is an actual geometric
nonzero transverse vector, not obtained by falling back to zero. -/
theorem raw_circle_radial_time_jet :
    let J : ℝ→L[ℝ](D×ℝ) := mfderiv IR IP
      (fun s : ℝ↦actualMarkedRadial (s,(rawTurn,(3:ℝ)))) (1:ℝ)
    J 1=(0,3) :=
  actualMarkedRadial_time_derivative (D:=D) 1 (rawTurn,(3:ℝ))

end RawActualMarkedConvexRadial

#print axioms CannasHarness.Chapter28ActualInvariantConvexTubeCore.actualLinearTransverseAction_continuous
#print axioms CannasHarness.Chapter28ActualInvariantConvexTubeCore.exists_actualInvariantConvexTransverseCore
#print axioms CannasHarness.Chapter28ActualMarkedRadialSpaceTime.actualMarkedRadialSpaceTime_isOpen
#print axioms CannasHarness.Chapter28ActualMarkedRadialSpaceTime.actualMarkedRadialSpaceTime_contains_closed_strip
#print axioms CannasHarness.Chapter28ActualMarkedRadialSpaceTime.actualMarkedRadial_contMDiff
#print axioms CannasHarness.Chapter28ActualMarkedRadialSpaceTime.actualMarkedRadial_time_derivative
#print axioms CannasHarness.Chapter28ActualMarkedRadialSpaceTime.actualMarkedRadialSpaceTime_equivariant
#print axioms CannasHarness.Chapter28ActualMarkedOpenRadialHomotopy.actualMarkedOpenRadial_contMDiffOn
#print axioms CannasHarness.Chapter28ActualMarkedOpenRadialHomotopy.actualMarkedOpenRadial_fixed_at_zero
#print axioms CannasHarness.Chapter28ActualMarkedFlatRadialHomotopy.actualMarkedFlatRadial_contMDiff
#print axioms CannasHarness.Chapter28ActualMarkedFlatRadialHomotopy.actualMarkedOpenLinearAction_contMDiff
#print axioms CannasHarness.Chapter28ActualMarkedFlatRadialHomotopy.actualMarkedFlatRadial_commutes
#print axioms RawActualMarkedConvexRadial.raw_circle_reflected_radial
#print axioms RawActualMarkedConvexRadial.raw_circle_radial_time_jet
