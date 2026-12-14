import CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
import CannasHarness.Chapter28ActualBookMarkedMomentCoframe
import CannasHarness.Chapter29FiniteFacetSupportPolar

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped Topology
namespace CannasHarness.Chapter28ActualNativeBookPhysicalImageCalibration
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter29FiniteFacetSupportPolar

variable {N F M P : Type} [Fintype N]
local notation "Pᵈ" => (CircleProductModel N →L[ℝ] ℝ)
local notation "V" => ((N → ℝ) →L[ℝ] ℝ)

/-- The actual physical moment covectors and literal book
period-one coordinates differ by the continuous linear
equivalence induced by the already checked native jet. -/
def actualNativeToBookFaceMomentEquiv (N : Type) [Fintype N] :
    (CircleProductModel N →L[ℝ] ℝ) ≃L[ℝ] ((N → ℝ) →L[ℝ] ℝ) :=
  (actualStockPeriodEquiv N).symm.toContinuousLinearEquiv.arrowCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)

theorem actualNativeToBookFaceMomentEquiv_apply (v : Pᵈ) :
    actualNativeToBookFaceMomentEquiv N v = v.comp (actualStockPeriodExponentialJet (K:=N)) := by
  ext w
  rfl

theorem actualNativeMomentRange_eq_bookPreimage (μ : M → Pᵈ) (Q : Set V)
    (h : range (actualOriginalActiveFaceMoment μ) = Q) :
    range μ = (actualNativeToBookFaceMomentEquiv N) ⁻¹' Q := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    change actualNativeToBookFaceMomentEquiv N (μ x) ∈ Q
    rw [actualNativeToBookFaceMomentEquiv_apply,←h]
    exact mem_range_self x
  · intro hv
    have he : (actualNativeToBookFaceMomentEquiv N) v ∈ range (actualOriginalActiveFaceMoment μ) :=
      h.symm ▸ hv
    obtain ⟨x,hx⟩ := he
    exact ⟨x,(actualNativeToBookFaceMomentEquiv N).injective
      ((actualNativeToBookFaceMomentEquiv_apply (μ x)).trans hx)⟩

/-- Same exact book-calibrated range means same physical moment
range, not equality after an arbitrary rank identification. -/
theorem actualNativeMomentRange_eq_of_same_bookRange (μ : M → Pᵈ) (ν : P → Pᵈ) (Q : Set V)
    (hμ : range (actualOriginalActiveFaceMoment μ) = Q)
    (hν : range (actualOriginalActiveFaceMoment ν) = Q) :
    range μ = range ν :=
  (actualNativeMomentRange_eq_bookPreimage μ Q hμ).trans (actualNativeMomentRange_eq_bookPreimage ν Q hν).symm

/-- Convexity here is obtained from the very finite half-space
presentation that supplies the original active directions. -/
theorem actualBookFiniteHalfspace_convex (normals : F → (N → ℝ)) (bound : F → ℝ) (rows : Finset F) :
    Convex ℝ (finiteHalfspacePolytope normals bound rows) := by
  intro x hx y hy a b ha hb hab i hi
  change a * x (normals i) + b * y (normals i) ≤ bound i
  calc
    _ ≤ a * bound i + b * bound i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i hi) ha) (mul_le_mul_of_nonneg_left (hy i hi) hb)
    _ = bound i := by rw [←add_mul,hab,one_mul]

theorem actualNativeMomentRange_convex_and_interior_of_bookImage (μ : M → Pᵈ) (Q : Set V)
    (h : range (actualOriginalActiveFaceMoment μ) = Q)
    (hC : Convex ℝ Q) (hi : (interior Q).Nonempty) :
    Convex ℝ (range μ) ∧ (interior (range μ)).Nonempty := by
  let e := actualNativeToBookFaceMomentEquiv N
  have hEq : range μ = e ⁻¹' Q := actualNativeMomentRange_eq_bookPreimage μ Q h
  refine ⟨hEq.symm ▸ hC.linear_preimage e.toLinearMap,?_⟩
  obtain ⟨y,hy⟩ := hi
  have hx : e.symm y ∈ e ⁻¹' (interior Q) := by change e (e.symm y) ∈ interior Q; simpa only [e.apply_symm_apply]
  have hOp : IsOpen (e ⁻¹' (interior Q)) := isOpen_interior.preimage e.continuous
  have hSub : e ⁻¹' (interior Q) ⊆ range μ := hEq.symm ▸ preimage_mono interior_subset
  exact ⟨e.symm y,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hOp.mem_nhds hx) hSub)⟩

#print axioms actualNativeToBookFaceMomentEquiv_apply
#print axioms actualNativeMomentRange_eq_of_same_bookRange
#print axioms actualBookFiniteHalfspace_convex
#print axioms actualNativeMomentRange_convex_and_interior_of_bookImage
end CannasHarness.Chapter28ActualNativeBookPhysicalImageCalibration
