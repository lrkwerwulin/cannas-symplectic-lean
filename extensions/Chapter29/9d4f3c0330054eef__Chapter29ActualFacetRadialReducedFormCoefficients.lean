import CannasHarness.Chapter29ActualFacetPositiveSectionAmbientJets
import CannasHarness.Chapter29ActualFacetOriginalReducedTwoFormPointwise
import CannasHarness.Chapter29ActualFacetVertexNativeProductOverQuotient

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter29ActualFacetRadialReducedFormCoefficients
open CannasHarness.Chapter29NativeHorizontalBilinearFactor
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth
open CannasHarness.Chapter29ActualFacetBookCharacteristicLinear
open CannasHarness.Chapter29ActualFacetOriginalZeroCharacteristic
open CannasHarness.Chapter29ActualFacetOriginalReducedBilinear
open CannasHarness.Chapter29ActualFacetOriginalReducedTwoFormPointwise
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexSmoothRadial
open CannasHarness.Chapter29ActualFacetVertexNativeProductOverQuotient
open CannasHarness.Chapter29ActualFacetPositiveSectionAmbientJets

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (m : FacetQuotientVertexMark A)
local notation "J" => facetPhysicalActive A m.vertex
local notation "J₀" => facetPhysicalInactive A m.vertex
local notation "X" => (J → ℂ)
local notation "E" => (↥A.indices → ℂ)
local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A
local notation "Ez" => facetZeroModel A
local notation "Ered" => (K → ℂ)
local notation "Ix" => 𝓘(ℝ,X)
local notation "Ia" => 𝓘(ℝ,E)
local notation "Iz" => 𝓘(ℝ,Ez)
local notation "Iq" => 𝓘(ℝ,Ered)
local notation "Rv" => facetVertexRadialOpens A m.vertex m.isVertex m.dual
local notation "π" => facetActualOrbitProject A
local notation "Inc" => facetZeroAmbientInclusion A
local notation "Dr" => facetActualVertexRadialDerivative A m
local notation "σ" => facetActualVertexPositiveLevelSection A m
local notation "Lr" => facetActualVertexRadialTangentReadout A m

private def facetActiveRe (i : J) : X →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.proj i)
private def facetActiveIm (i : J) : X →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.proj i)

/-- One constant book-normalized real bilinear tensor in the exact
original active coordinates of this vertex, not a different chart. -/
def facetActualVertexConstantBookBilinear : X →L[ℝ] X →L[ℝ] ℝ :=
  (2 * Real.pi)⁻¹ • ∑ i : J,
    (((facetActiveRe A m i).smulRight (facetActiveIm A m i)) -
      ((facetActiveIm A m i).smulRight (facetActiveRe A m i)))

local notation "B₀" => facetActualVertexConstantBookBilinear A m

theorem facetActualVertexConstantBookBilinear_eval (a b : X) :
    B₀ a b = (2 * Real.pi)⁻¹ * (∑ i : J, ((a i).re * (b i).im - (a i).im * (b i).re)) := by
  simp only [facetActualVertexConstantBookBilinear,facetActiveRe,facetActiveIm,smul_apply,sum_apply,
    sub_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul]

theorem facetActualVertexConstantBookBilinear_self (a : X) : B₀ a a = 0 := by
  rw [facetActualVertexConstantBookBilinear_eval]
  simp [mul_comm]

def facetActualVertexConstantBookTwoForm : X [⋀^Fin 2]→L[ℝ] ℝ :=
  realContinuousBilinear_toTwoForm B₀ (facetActualVertexConstantBookBilinear_self A m)

theorem facetActualVertexRadialDerivative_bookTensor (u : Rv) (a b : X) :
    facetBookAmbientTensorCLM A (Dr u a) (Dr u b) = B₀ a b := by
  classical
  rw [facetBookAmbientTensorCLM_eval,facetActualVertexConstantBookBilinear_eval,facetAmbientStandardTensor]
  let f (i : ↥A.indices) :=
    ((Dr u a) i).re * ((Dr u b) i).im - ((Dr u a) i).im * ((Dr u b) i).re
  let p (i : ↥A.indices) : Prop := m.vertex (realRow (A.rows i.val)) = A.bounds i.val
  let U := (Finset.univ : Finset ↥A.indices).filter p
  have hsub : (Finset.univ : Finset ↥A.indices).subtype p = (Finset.univ : Finset J) := by
    ext i
    simp
  have ha : (∑ i : J, f i.val) = ∑ i ∈ U, f i := by
    rw [← hsub,Finset.sum_subtype_eq_sum_filter]
  have hU : (∑ i ∈ U, f i) = ∑ i, f i := by
    apply Finset.sum_subset (Finset.subset_univ U)
    intro i hi hni
    have hnp : ¬ p i := fun h ↦ hni (Finset.mem_filter.mpr ⟨hi,h⟩)
    let k : J₀ := ⟨i,hnp⟩
    have ia : ((Dr u a) i).im = 0 := facetActualVertexRadialDerivative_inactive_im_zero A m u a k
    have ib : ((Dr u b) i).im = 0 := facetActualVertexRadialDerivative_inactive_im_zero A m u b k
    simp [f,ia,ib]
  have hact : (∑ i : J, f i.val) = ∑ i : J, ((a i).re * (b i).im - (a i).im * (b i).re) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [f,facetActualVertexRadialDerivative_active A m u a i,
      facetActualVertexRadialDerivative_active A m u b i]
  change (2 * Real.pi)⁻¹ * (∑ i, f i) = _
  rw [← hU,← ha,hact]

/-- The actual inverse of the quotient window in its original active
coordinates, expressed by its own true positive representative. -/
def facetActualVertexRadialQuotientMap : Rv → Q := π ∘ σ

local notation "q" => facetActualVertexRadialQuotientMap A m

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "VI" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP VI
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "B" => facetActualReducedBilinear A hP hInt
local notation "β" => facetZeroNativeBookRestrictedBilinear A hP hInt
local notation "Ω" => facetActualReducedTwoFormAt A hP hInt
local notation "Ψ" => facetVertexQuotientWindowDiffeomorph A m hP hInt

theorem facetActualVertexRadialQuotientMap_window_inv (u : Rv) :
    letI := QA
    q u = ((Ψ).symm u).val :=
  (facetVertexQuotientWindowDiffeomorph_symm_project A m hP hInt u).symm

theorem facetActualVertexRadialQuotientMap_contMDiff :
    letI := QA
    ContMDiff Ix Iq ∞ q := by
  letI := QA
  letI := ZA
  exact (facetActualOrbitProject_contMDiff A hP hInt).comp
    (facetActualVertexPositiveLevelSection_contMDiff A m hP hInt)

/-- Jet of the actual inverse quotient window, in its literal open
coordinate model as read by the original open inclusion derivative. -/
def facetActualVertexRadialQuotientJet (u : Rv) : X →L[ℝ] Ered :=
  letI := QA
  (mfderiv Ix Iq q u).comp ((Lr u).symm.toContinuousLinearMap)

local notation "Dq" => facetActualVertexRadialQuotientJet A m hP hInt

/-- Positive inactive coordinates contribute exactly zero, not a
variable correction: the same reduced tensor pulls back along the
actual native inverse quotient-window jet to its constant dx∧dy sum. -/
theorem facetActualVertexRadialReducedBilinear_constant (u : Rv) (a b : X) :
    B (q u) (Dq u a) (Dq u b) = B₀ a b := by
  letI := QA
  letI := ZA
  let z : Z := σ u
  let p : Ez →L[ℝ] Ered := mfderiv Iz Iq π z
  let j : Ez →L[ℝ] E := mfderiv Iz Ia Inc z
  let s : X →L[ℝ] Ez := mfderiv Ix Iz σ u
  let L : X ≃L[ℝ] X := Lr u
  have hq : mfderiv Ix Iq q u = p.comp s :=
    mfderiv_comp u ((facetActualOrbitProject_contMDiff A hP hInt z).mdifferentiableAt (by simp))
      ((facetActualVertexPositiveLevelSection_contMDiff A m hP hInt u).mdifferentiableAt (by simp))
  have hx (a : X) : Dq u a = p (s (L.symm a)) := by
    change mfderiv Ix Iq q u (L.symm a) = _
    exact DFunLike.congr_fun hq (L.symm a)
  have hA (a : X) : j (s (L.symm a)) = Dr u a := by
    have h := DFunLike.congr_fun (facetActualVertexPositiveLevelSection_ambientJet A m hP hInt u) (L.symm a)
    change j (s (L.symm a)) = Dr u (L (L.symm a)) at h
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
  have hB (w v : Ez) : B (π z) (p w) (p v) = β z w v :=
    DFunLike.congr_fun (DFunLike.congr_fun (facetActualReducedBilinear_pullback A hP hInt z) w) v
  rw [hx a,hx b]
  change B (π z) (p (s (L.symm a))) (p (s (L.symm b))) = _
  rw [hB,facetZeroNativeBookRestrictedBilinear_pullback]
  change facetBookAmbientTensorCLM A (j (s (L.symm a))) (j (s (L.symm b))) = _
  rw [hA a,hA b]
  exact facetActualVertexRadialDerivative_bookTensor A m u a b

theorem facetActualVertexRadialReducedTwoForm_constant (u : Rv) :
    (Ω (q u)).compContinuousLinearMap (Dq u) = facetActualVertexConstantBookTwoForm A m := by
  apply ContinuousAlternatingMap.ext
  intro v
  exact facetActualVertexRadialReducedBilinear_constant A m hP hInt u (v 0) (v 1)

#print axioms facetActualVertexConstantBookBilinear_eval
#print axioms facetActualVertexConstantBookBilinear_self
#print axioms facetActualVertexConstantBookTwoForm
#print axioms facetActualVertexRadialDerivative_bookTensor
#print axioms facetActualVertexRadialQuotientMap_window_inv
#print axioms facetActualVertexRadialQuotientMap_contMDiff
#print axioms facetActualVertexRadialQuotientJet
#print axioms facetActualVertexRadialReducedBilinear_constant
#print axioms facetActualVertexRadialReducedTwoForm_constant
end CannasHarness.Chapter29ActualFacetRadialReducedFormCoefficients
