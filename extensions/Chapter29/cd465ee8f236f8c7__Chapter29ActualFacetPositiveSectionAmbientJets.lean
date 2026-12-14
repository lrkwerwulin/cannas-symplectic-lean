import CannasHarness.Chapter29ActualFacetVertexSmoothRadial
import CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
import CannasHarness.Chapter29NativeOpenInclusionDifferential
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetPositiveSectionAmbientJets
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexSmoothRadial
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29NativeOpenInclusionDifferential

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (m : FacetQuotientVertexMark A)
local notation "J" => facetPhysicalActive A m.vertex
local notation "J₀" => facetPhysicalInactive A m.vertex
local notation "X" => (J → ℂ)
local notation "E" => (↥A.indices → ℂ)
local notation "Z" => facetLevel A
local notation "Ez" => facetZeroModel A
local notation "Ix" => 𝓘(ℝ,X)
local notation "Ia" => 𝓘(ℝ,E)
local notation "Iz" => 𝓘(ℝ,Ez)
local notation "Rv" => facetVertexRadialOpens A m.vertex m.isVertex m.dual
local notation "r" => facetVertexRadialTuple A m.vertex m.isVertex m.dual
local notation "S" => facetVertexPositiveSection A m.vertex m.isVertex m.dual
local notation "Inc" => facetZeroAmbientInclusion A

/-- Literal positive representative into the already existing zero level,
on the actual open set of active complex coordinates of this vertex. -/
def facetActualVertexPositiveLevelSection (u : Rv) : Z := (S u).val

/-- Canonical native tangent readout of the original open set by its
literal inclusion into the complex-coordinate normed model. -/
def facetActualVertexRadialTangentReadout (u : Rv) : X ≃L[ℝ] X :=
  nativeOpenInclusion_mfderiv_equiv Ix Rv u

/-- The genuine Fréchet derivative of the actual ambient radial tuple,
at a point of the actual open radial source. -/
def facetActualVertexRadialDerivative (u : Rv) : X →L[ℝ] E :=
  fderiv ℝ r u.val

local notation "Dr" => facetActualVertexRadialDerivative A m
local notation "σ" => facetActualVertexPositiveLevelSection A m
local notation "Lr" => facetActualVertexRadialTangentReadout A m

theorem facetActualVertexRadialTuple_hasFDerivAt (u : Rv) :
    HasFDerivAt r (Dr u) u.val :=
  (((facetVertexRadialTuple_contDiffOn A m.vertex m.isVertex m.dual).contDiffAt
    ((Rv).isOpen.mem_nhds u.property)).differentiableAt (by simp)).hasFDerivAt

theorem facetActualVertexRadialDerivative_active (u : Rv) (a : X) (i : J) :
    (Dr u a) i.val = a i := by
  let p : E →L[ℝ] ℂ := ContinuousLinearMap.proj i.val
  let q : X →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have hEq : p ∘ r = q := funext fun w ↦ facetVertexRadialTuple_active A m.vertex m.isVertex m.dual w i
  have h := (p.hasFDerivAt (x := r u.val)).comp u.val
    (facetActualVertexRadialTuple_hasFDerivAt A m u)
  rw [hEq] at h
  have hh : p.comp (Dr u) = q := h.unique q.hasFDerivAt
  exact DFunLike.congr_fun hh a

theorem facetActualVertexRadialDerivative_inactive_im_zero (u : Rv) (a : X) (i : J₀) :
    ((Dr u a) i.val).im = 0 := by
  let p : E →L[ℝ] ℝ := facetImProjection A i.val
  have hEq : p ∘ r = fun _ : X ↦ (0 : ℝ) := by
    funext w
    change (r w i.val).im = 0
    rw [facetVertexRadialTuple_inactive A m.vertex m.isVertex m.dual w i,Complex.ofReal_im]
  have h := (p.hasFDerivAt (x := r u.val)).comp u.val
    (facetActualVertexRadialTuple_hasFDerivAt A m u)
  rw [hEq] at h
  have hh : p.comp (Dr u) = 0 := h.unique (hasFDerivAt_const (0 : ℝ) u.val)
  exact DFunLike.congr_fun hh a

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "VI" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP VI

theorem facetActualVertexPositiveLevelSection_contMDiff :
    letI := ZA
    ContMDiff Ix Iz ∞ σ :=
  facetVertexPositiveSection_contMDiff_level A m.vertex m.isVertex m.dual hP VI

/-- The two literal chain rules agree. The native derivative of an
actual section followed by the original level inclusion is the genuine
radial Fréchet derivative after the canonical open tangent readout. -/
theorem facetActualVertexPositiveLevelSection_ambientJet (u : Rv) :
    letI := ZA
    (mfderiv Iz Ia Inc (σ u)).comp (mfderiv Ix Iz σ u) =
      (Dr u).comp (Lr u).toContinuousLinearMap := by
  letI := ZA
  let j : Rv → X := Subtype.val
  have hS := ((facetActualVertexPositiveLevelSection_contMDiff A m hP hInt) u).mdifferentiableAt (by simp)
  have hI := ((facetZeroAmbientInclusion_contMDiff A hP VI) (σ u)).mdifferentiableAt (by simp)
  have hR : HasMFDerivAt Ix Ia r u.val (Dr u) :=
    (facetActualVertexRadialTuple_hasFDerivAt A m u).hasMFDerivAt
  have hj : MDifferentiableAt Ix Ix j u :=
    (contMDiff_subtype_val (I := Ix) (n := ∞) u).mdifferentiableAt (by simp)
  have hE : Inc ∘ σ = r ∘ j := rfl
  let L : X →L[ℝ] E := (mfderiv Iz Ia Inc (σ u)).comp (mfderiv Ix Iz σ u)
  let R : X →L[ℝ] E := (Dr u).comp (Lr u).toContinuousLinearMap
  let d₁ : X →L[ℝ] E := mfderiv Ix Ia (Inc ∘ σ) u
  let d₂ : X →L[ℝ] E := mfderiv Ix Ia (r ∘ j) u
  have h₁ : d₁ = L := mfderiv_comp u hI hS
  have h₂ : d₁ = d₂ := by
    change mfderiv Ix Ia (Inc ∘ σ) u = mfderiv Ix Ia (r ∘ j) u
    rw [hE]
  have h₃ : d₂ = R := (hR.comp u hj.hasMFDerivAt).mfderiv
  exact h₁.symm.trans (h₂.trans h₃)

#print axioms facetActualVertexPositiveLevelSection
#print axioms facetActualVertexRadialTangentReadout
#print axioms facetActualVertexRadialTuple_hasFDerivAt
#print axioms facetActualVertexRadialDerivative_active
#print axioms facetActualVertexRadialDerivative_inactive_im_zero
#print axioms facetActualVertexPositiveLevelSection_contMDiff
#print axioms facetActualVertexPositiveLevelSection_ambientJet
end CannasHarness.Chapter29ActualFacetPositiveSectionAmbientJets
