import CannasHarness.Chapter28ActualLocalNativeComparisonClosed
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace RawActualLocalNativeComparisonClosed
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualLocalNativeComparisonSmooth
open CannasHarness.Chapter28ActualLocalNativeComparisonClosed

abbrev P := ℝ×ℝ
local notation "Iₚ" => 𝓘(ℝ,P)

def rawHalfPlane : PartialDiffeomorph Iₚ Iₚ P P ∞ where
  __ := OpenPartialHomeomorph.ofSet {x:P|x.1<10} (isOpen_lt continuous_fst continuous_const)
  contMDiffOn_toFun := contMDiff_id.contMDiffOn
  contMDiffOn_invFun := contMDiff_id.contMDiffOn

def rawSwappedHalfPlane : PartialDiffeomorph Iₚ Iₚ P P ∞ :=
  rawHalfPlane.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toDiffeomorph.toPartialDiffeomorph

theorem raw_swapped_halfplane_actual_open_coefficients
    (A B:Form P P 1) (hA:A.IsSmooth) (hB:B.IsSmooth) :
    ∀ p:P,ContDiffOn ℝ ∞
      (Form.inChart (Form.pullback (rawSwappedHalfPlane:P→P) B-A) p)
      (actualNativeCoefficientDomain (E:=P) rawSwappedHalfPlane.source p) :=
  actualNativeComparisonDifference_coefficients_smooth rawSwappedHalfPlane A B hA hB

theorem raw_closed_swapped_native_halfplane
    (A B:Form P P 2) (hA:A.IsSmooth) (hCA:A.IsClosed) (hB:B.IsSmooth) (hCB:B.IsClosed)
    (x:P) (hx:x.1<10) :
    Form.exteriorDerivative (Form.pullback (rawSwappedHalfPlane:P→P) B-A) x=0 := by
  have h : x∈rawSwappedHalfPlane.source := by
    change x∈({y:P|y.1<10}:Set P)∩((id:P→P)⁻¹' (Set.univ:Set P))
    exact ⟨hx,mem_univ _⟩
  exact actualNativeComparisonDifference_exterior_zero rawSwappedHalfPlane A B hA hCA hB hCB x h

#print axioms actualNativeCoefficientDomain_open
#print axioms actualNativeLocalPullback_inChart
#print axioms actualNativeLocalPullback_coefficients_smooth
#print axioms actualNativeInChart_sub
#print axioms actualNativeComparisonDifference_coefficients_smooth
#print axioms actualNativeExterior_eq_zero_of_closed
#print axioms actualNativeExterior_sub_at
#print axioms actualNativeComparisonDifference_exterior_zero
#print axioms actualNativeSymplecticComparisonDifference_smooth_closed
#print axioms raw_swapped_halfplane_actual_open_coefficients
#print axioms raw_closed_swapped_native_halfplane
end RawActualLocalNativeComparisonClosed
