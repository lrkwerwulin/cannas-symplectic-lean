import CannasHarness.Chapter29ActualFacetRegularChartTransport
import CannasHarness.Chapter29ActualFacetNativePhaseTangent

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff
namespace CannasHarness.Chapter29ActualFacetRegularSliceForm
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetRegularChartTransport

variable {K I J : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (B : ActualPrimitiveFacetPresentation K J P)

local instance facetSliceTargetNorm (D : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget D) := inferInstance

local instance facetSliceTargetSpace (D : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget D) := inferInstance

variable {z : facetLevel A} (C : FacetRegularChart A z)

def facetRegularSlice (u : facetLevelTangentKernel A z.val) : ↥A.indices → ℂ :=
  C.coordinates.symm (0,u)

def facetRegularSliceDomain : Set (facetLevelTangentKernel A z.val) :=
  {u | (0,u) ∈ C.coordinates.target}

theorem facetRegularSliceDomain_open : IsOpen (facetRegularSliceDomain A C) :=
  C.coordinates.open_target.preimage (continuous_const.prodMk continuous_id)

theorem facetRegularSlice_zero_level (u : facetLevelTangentKernel A z.val)
    (hu : u ∈ facetRegularSliceDomain A C) :
    facetAffineKernelLevel A (facetRegularSlice A C u) := by
  apply (facetRestrictedMoment_zero_iff A _).mp
  rw [← C.moment_coordinate]
  exact congrArg Prod.fst (C.coordinates.right_inv hu)

theorem facetRegularSlice_differentiableAt (u : facetLevelTangentKernel A z.val)
    (hu : u ∈ facetRegularSliceDomain A C) :
    DifferentiableAt ℝ (facetRegularSlice A C) u := by
  have h := (C.inverse_smooth.contDiffAt (C.coordinates.open_target.mem_nhds hu)).differentiableAt (by simp)
  exact h.comp u ((differentiableAt_const (0 : facetRestrictedMomentTarget A)).prodMk differentiableAt_id)

def facetRegularSliceBookTensor (u v w : facetLevelTangentKernel A z.val) : ℝ :=
  let L := fderiv ℝ (facetRegularSlice A C) u
  (2*Real.pi)⁻¹ * facetAmbientStandardTensor A (L v) (L w)

variable (e : ↥A.indices ≃ ↥B.indices)
  (he : ∀ i, actualPrimitiveFacetNormalBound A i = actualPrimitiveFacetNormalBound B (e i))

local notation "L" => facetAmbientRelabel A B e
local notation "T" => facetLevelTangentRelabel A B e he z.val
local notation "Jt" => facetRegularTargetRelabel A B e he z
local notation "CB" => facetRelabelRegularChart A B e he z C

theorem facetRegularSliceDomain_relabel (u : facetLevelTangentKernel A z.val) :
    T u ∈ facetRegularSliceDomain B CB ↔ u ∈ facetRegularSliceDomain A C := by
  have h : Jt (0,u) = (0,T u) := by
    change ((facetRestrictedMomentTargetRelabel A B e he) 0,T u) = (0,T u)
    rw [map_zero]
  change (Jt).symm (0,T u) ∈ C.coordinates.target ↔ (0,u) ∈ C.coordinates.target
  rw [← h,(Jt).symm_apply_apply]

theorem facetRegularSlice_relabel (u : facetLevelTangentKernel A z.val) :
    facetRegularSlice B CB (T u) = L (facetRegularSlice A C u) :=
  facetRelabelRegularCoordinates_slice A B e he z C u

/-- The tangent comparison is valid throughout the actual allowed slice,
not only at the point where the original regular chart was normalized. -/
theorem facetRegularSlice_fderiv_relabel (u : facetLevelTangentKernel A z.val)
    (hu : u ∈ facetRegularSliceDomain A C) :
    (fderiv ℝ (facetRegularSlice B CB) (T u)).comp (T).toContinuousLinearMap =
      (L).toContinuousLinearMap.comp (fderiv ℝ (facetRegularSlice A C) u) := by
  have hB := (facetRegularSlice_differentiableAt B CB (T u)
    ((facetRegularSliceDomain_relabel A B C e he u).mpr hu)).hasFDerivAt.comp u
      ((T).toContinuousLinearMap.hasFDerivAt (x:=u))
  have hA := (L).toContinuousLinearMap.hasFDerivAt.comp u
    (facetRegularSlice_differentiableAt A C u hu).hasFDerivAt
  have hF : facetRegularSlice B CB ∘ T = (L).toContinuousLinearMap ∘ facetRegularSlice A C :=
    funext (facetRegularSlice_relabel A B C e he)
  rw [hF] at hB
  exact hB.unique hA

/-- The actual (2π)⁻¹-scaled two-form pulled back to the regular slice is
unchanged by the facet labels, at every allowed slice point. This uses
native Fréchet derivatives of the actual inverse normal charts. -/
theorem facetRegularSliceBookTensor_relabel
    (u v w : facetLevelTangentKernel A z.val)
    (hu : u ∈ facetRegularSliceDomain A C) :
    facetRegularSliceBookTensor B CB (T u) (T v) (T w) =
      facetRegularSliceBookTensor A C u v w := by
  let DA := fderiv ℝ (facetRegularSlice A C) u
  let DB := fderiv ℝ (facetRegularSlice B CB) (T u)
  have h (x : facetLevelTangentKernel A z.val) : DB (T x) = L (DA x) :=
    DFunLike.congr_fun (facetRegularSlice_fderiv_relabel A B C e he u hu) x
  change (2*Real.pi)⁻¹ * facetAmbientStandardTensor B (DB (T v)) (DB (T w)) =
    (2*Real.pi)⁻¹ * facetAmbientStandardTensor A (DA v) (DA w)
  rw [h v,h w]
  exact facetAmbientBookTensor_reindex A B e (DA v) (DA w)

/-- When actual local quotient projection jets are available and lift
the given two tensors, the equality descends through the same
surjective source jet. This makes no quotient manifold existence claim. -/
theorem facetDescendedTensor_from_compatible_onto_slice_jets
    {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (u : facetLevelTangentKernel A z.val) (hu : u ∈ facetRegularSliceDomain A C)
    (pA : facetLevelTangentKernel A z.val →L[ℝ] F)
    (pB : facetLevelTangentKernel B (facetLevelHomeomorph A B e he z).val →L[ℝ] G)
    (p : F →L[ℝ] G) (hP : pB.comp (T).toContinuousLinearMap = p.comp pA)
    (hOnto : Surjective pA) (ΓA : F → F → ℝ) (ΓB : G → G → ℝ)
    (hA : ∀ v w, ΓA (pA v) (pA w) = facetRegularSliceBookTensor A C u v w)
    (hB : ∀ v w, ΓB (pB v) (pB w) = facetRegularSliceBookTensor B CB (T u) v w) :
    ∀ a b, ΓB (p a) (p b) = ΓA a b := by
  intro a b
  obtain ⟨v,rfl⟩ := hOnto a
  obtain ⟨w,rfl⟩ := hOnto b
  have h (x : facetLevelTangentKernel A z.val) : pB (T x) = p (pA x) :=
    DFunLike.congr_fun hP x
  rw [← h v,← h w,hA,hB]
  exact facetRegularSliceBookTensor_relabel A B C e he u v w hu

#print axioms facetRegularSlice_zero_level
#print axioms facetRegularSliceDomain_relabel
#print axioms facetRegularSlice_fderiv_relabel
#print axioms facetRegularSliceBookTensor_relabel
#print axioms facetDescendedTensor_from_compatible_onto_slice_jets
end CannasHarness.Chapter29ActualFacetRegularSliceForm
