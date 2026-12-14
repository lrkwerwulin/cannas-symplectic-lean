import CannasHarness.Chapter29ActualFacetZeroKernelPhaseNativeJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace RawActualFacetZeroNativeFixedPhase
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativePhaseTangent
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroNativeInclusionJet
open CannasHarness.Chapter29ActualFacetZeroSmoothCorestriction
open CannasHarness.Chapter29ActualFacetZeroKernelPhaseDiffeomorph
open CannasHarness.Chapter29ActualFacetZeroKernelPhaseNativeJet

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)

local notation "Eamb" => (↥A.indices → ℂ)
local notation "H" => facetZeroModel A
local notation "Iz" => 𝓘(ℝ, H)
local notation "Ia" => 𝓘(ℝ, Eamb)
local notation "Atlas" => facetZeroNativeChartedSpace A hP hV
local notation "Incl" => (Subtype.val : facetLevel A → Eamb)
local notation "Lin" => facetZeroNativeTangentEquiv A hP hV
local notation "Kernel" => (facetPhaseNormal A).ker
local notation "Dif" => facetKernelPhaseDiffeomorph A hP hV
local notation "Rot(" g ")" => facetLevelRotation A (g : Kernel).val
local notation "Der(" g "," x ")" => mfderiv Iz Iz (Rot(g)) x

section Source
variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  [TopologicalSpace N] [ChartedSpace G N] (J : ModelWithCorners ℝ F G)
  (f : N → facetLevel A)

theorem raw_ambient_corestriction_at (p : N) :
    letI := Atlas
    ContMDiffAt J Ia ∞ (Incl ∘ f) p ↔ ContMDiffAt J Iz ∞ f p :=
  (facetZero_contMDiffAt_iff_ambient A hP hV J f p).symm

theorem raw_ambient_corestriction_global :
    letI := Atlas
    ContMDiff J Ia ∞ (Incl ∘ f) ↔ ContMDiff J Iz ∞ f :=
  (facetZero_contMDiff_iff_ambient A hP hV J f).symm
end Source

theorem raw_actual_fixed_phase_smooth (g : Kernel) :
    letI := Atlas
    ContMDiff Iz Iz ∞ (Rot(g)) :=
  facetKernelPhase_contMDiff A hP hV g

theorem raw_actual_fixed_original_diffeomorph (g : Kernel) :
    letI := Atlas
    ∃ F : Diffeomorph Iz Iz (facetLevel A) (facetLevel A) ∞,
      (∀ x, F x = Rot(g) x) ∧ ∀ x, F.symm x = Rot(g⁻¹) x :=
  ⟨Dif g,fun _ ↦ rfl,fun _ ↦ rfl⟩

theorem raw_actual_old_action (g : Kernel) (x : facetLevel A) :
    letI := Atlas
    letI := facetKernelAction A
    Dif g x = g • x ∧ (Dif g).symm x = g⁻¹ • x :=
  ⟨rfl,rfl⟩

theorem raw_actual_fixed_natural_tangent (g : Kernel) (x : facetLevel A) :
    letI := Atlas
    ∀ u : TangentSpace Iz x,
      Lin (Rot(g) x) (Der(g,x) u) = facetKernelPhaseTangent A g x (Lin x u) := by
  letI := Atlas
  intro u
  rw [facetKernelPhase_mfderiv A hP hV]
  exact (Lin (Rot(g) x)).apply_symm_apply _

theorem raw_actual_native_hasMFDeriv (g : Kernel) (x : facetLevel A) :
    letI := Atlas
    HasMFDerivAt Iz Iz (Dif g) x
      ((((Lin x).trans (facetKernelPhaseTangent A g x)).trans (Lin (Rot(g) x)).symm).toContinuousLinearMap) :=
  facetKernelPhase_hasMFDerivAt A hP hV g x

theorem raw_native_derivative_bijective (g : Kernel) (x : facetLevel A) :
    letI := Atlas
    Bijective (Der(g,x)) := by
  letI := Atlas
  rw [facetKernelPhase_mfderiv A hP hV]
  exact (facetKernelPhaseNativeTangentEquiv A hP hV g x).bijective

theorem raw_literal_ambient_tangent_rotation (g : Kernel) (x : facetLevel A) :
    letI := Atlas
    ∀ u : TangentSpace Iz x,
      (Lin (Rot(g) x) (Der(g,x) u)).val = facetRotation A g.val ((Lin x u).val) := by
  letI := Atlas
  intro u
  rw [raw_actual_fixed_natural_tangent A hP hV]
  rfl

theorem raw_actual_book_scaled_tangent_form (g : Kernel) (x : facetLevel A) :
    letI := Atlas
    ∀ u v : TangentSpace Iz x,
      (2 * Real.pi)⁻¹ * facetAmbientStandardTensor A
        (Lin (Rot(g) x) (Der(g,x) u)).val (Lin (Rot(g) x) (Der(g,x) v)).val =
        (2 * Real.pi)⁻¹ * facetAmbientStandardTensor A (Lin x u).val (Lin x v).val :=
  facetKernelPhase_mfderiv_preserves_bookTensor A hP hV g x

#print axioms raw_ambient_corestriction_at
#print axioms raw_ambient_corestriction_global
#print axioms raw_actual_fixed_phase_smooth
#print axioms raw_actual_fixed_original_diffeomorph
#print axioms raw_actual_old_action
#print axioms raw_actual_fixed_natural_tangent
#print axioms raw_actual_native_hasMFDeriv
#print axioms raw_native_derivative_bijective
#print axioms raw_literal_ambient_tangent_rotation
#print axioms raw_actual_book_scaled_tangent_form
end RawActualFacetZeroNativeFixedPhase
