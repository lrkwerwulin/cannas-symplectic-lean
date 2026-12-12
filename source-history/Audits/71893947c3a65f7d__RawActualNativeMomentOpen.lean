import CannasHarness.Chapter28ActualMomentMatchingOnInvariantOpen
import CannasHarness.Chapter29StandardCircleProductManifold

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function TopologicalSpace
open scoped Manifold ContDiff
namespace ActualNativeMomentOpenRAW
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualMomentMatchingOnInvariantOpen
open CannasHarness.Chapter29StandardCircleProductManifold

local notation "L" => (Unit→Circle)
local notation "D" => (CircleProductModel Unit)
local notation "IL" => 𝓘(ℝ,D)
local instance rawAtlas : ChartedSpace D L := standardCircleProductChartedSpace Unit
local instance rawLie : LieGroup IL ∞ L := standardCircleProductLieGroup Unit

def rawRotate : SmoothAction D L D L where
  action g x := g*x
  one := one_mul
  mul := mul_assoc
  smooth := contMDiff_fst.mul contMDiff_snd

def rawAllCircle : Opens L := ⊤
def rawIdentity : rawAllCircle := ⟨1,mem_univ _⟩

theorem raw_actual_native_restricted_circle_jet (u : D) :
    (mfderiv IL IL
      (actualInvariantOpenOrbit rawRotate rawAllCircle (fun _ _↦mem_univ _) rawIdentity) (1:L) :
      D→L[ℝ]D) u=u := by
  rw [actualInvariantOpenOrbit_jet]
  change (mfderiv IL IL (fun g : L↦g*1) (1:L) : D→L[ℝ]D) u=u
  have h : (fun g : L↦g*1)=id := funext mul_one
  rw [h,mfderiv_id]
  rfl

/-- Naturality uses the actual native circle right shift and the
actual original left action (not a stipulated tangent relation). -/
theorem raw_actual_native_right_shift_natural (g : L) (v : D) :
    let f : rawAllCircle→L := fun x↦x.val*g
    (mfderiv IL IL f rawIdentity : D→L[ℝ]D) (rawRotate.fundamental v (1:L))=
      rawRotate.fundamental v g := by
  let f : rawAllCircle→L := fun x↦x.val*g
  have hf : ContMDiff IL IL ∞ f := contMDiff_subtype_val.mul contMDiff_const
  have he (b : L) (x : rawAllCircle) :
      f (actualInvariantOpenOrbit rawRotate rawAllCircle (fun _ _↦mem_univ _) x b)=rawRotate.action b (f x) :=
    mul_assoc b x.val g
  have h := actualInvariantOpenComparison_fundamental rawRotate rawRotate rawAllCircle
    (fun _ _↦mem_univ _) f hf he rawIdentity v
  change (mfderiv IL IL f rawIdentity : D→L[ℝ]D) (rawRotate.fundamental v (1:L))=
    rawRotate.fundamental v ((1:L)*g) at h
  rw [one_mul] at h
  exact h

end ActualNativeMomentOpenRAW

#print axioms CannasHarness.Chapter28ActualMomentMatchingOnInvariantOpen.actualInvariantOpenOrbit
#print axioms CannasHarness.Chapter28ActualMomentMatchingOnInvariantOpen.actualInvariantOpenOrbit_smooth
#print axioms CannasHarness.Chapter28ActualMomentMatchingOnInvariantOpen.actualInvariantOpenOrbit_jet
#print axioms CannasHarness.Chapter28ActualMomentMatchingOnInvariantOpen.actualInvariantOpenComparison_fundamental
#print axioms CannasHarness.Chapter28ActualMomentMatchingOnInvariantOpen.actualInvariantOpenComparisonMoment_mfderiv
#print axioms CannasHarness.Chapter28ActualMomentMatchingOnInvariantOpen.actualInvariantOpenComparisonMoment_eq
#print axioms ActualNativeMomentOpenRAW.raw_actual_native_restricted_circle_jet
#print axioms ActualNativeMomentOpenRAW.raw_actual_native_right_shift_natural
