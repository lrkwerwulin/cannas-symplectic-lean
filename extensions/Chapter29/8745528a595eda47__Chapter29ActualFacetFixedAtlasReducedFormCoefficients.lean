import CannasHarness.Chapter29ActualFacetRadialReducedFormCoefficients

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter29ActualFacetFixedAtlasReducedFormCoefficients
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29NativeHorizontalBilinearFactor
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalReducedTwoFormPointwise
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexSmoothRadial
open CannasHarness.Chapter29NativeOpenInclusionDifferential
open CannasHarness.Chapter29ActualFacetPositiveSectionAmbientJets
open CannasHarness.Chapter29ActualFacetRadialReducedFormCoefficients

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (m : FacetQuotientVertexMark A)
local notation "J" => facetPhysicalActive A m.vertex
local notation "X" => (J → ℂ)
local notation "Q" => facetQuotient A
local notation "Ered" => (K → ℂ)
local notation "Ix" => 𝓘(ℝ,X)
local notation "Iq" => 𝓘(ℝ,Ered)
local notation "Rv" => facetVertexRadialOpens A m.vertex m.isVertex m.dual
local notation "q" => facetActualVertexRadialQuotientMap A m
local notation "L" => facetQuotientComplexCoordinates A m
local notation "Id₀" => facetQuotientActiveIndexEquiv A m
local notation "C" => facetQuotientFixedComplexChart A m

theorem facetActualVertexFixedChart_mem_target (u : Rv) : L u.val ∈ (C).target := by
  rw [facetQuotientFixedComplexChart_target]
  change (L).symm (L u.val) ∈ (Rv : Set X)
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact u.property

/-- The actual chosen fixed-model atlas chart inverse, not just a
diffeomorphic substitute window, is the same positive section's orbit. -/
theorem facetActualVertexFixedChart_positive_inverse (u : Rv) : (C).symm (L u.val) = q u := by
  have hu := facetActualVertexFixedChart_mem_target A m u
  have he := facetQuotientFixedComplexChart_positive A m hu
  let u' : Rv := ⟨(L).symm (L u.val),hu⟩
  have hU : u' = u := Subtype.ext ((L).symm_apply_apply u.val)
  change (C).symm (L u.val) = q u' at he
  exact he.trans (congrArg q hU)

/-- The literal chart centre with every active complex slot collapsed is
part of the formula's honest open domain, not a deleted puncture. -/
theorem facetActualVertexFixedChart_zero_mem_target : (0 : Ered) ∈ (C).target := by
  have hc : facetVertexAffineCovector A m.vertex m.isVertex m.dual (0 : X) = m.vertex := by
    apply facetVertexAffineCovector_eq
    intro i
    simpa [Complex.normSq_zero] using i.property
  have hv : m.vertex ∈ finiteHalfspacePolytope (realRow ∘ A.rows) A.bounds A.indices :=
    A.carrier ▸ m.isVertex.1
  rw [facetQuotientFixedComplexChart_target]
  change (L).symm 0 ∈ (Rv : Set X)
  rw [map_zero]
  intro i
  rw [hc]
  exact lt_of_le_of_ne (hv i.val.val i.val.property) i.property

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "Ω" => facetActualReducedTwoFormAt A hP hInt
local notation "Dq" => facetActualVertexRadialQuotientJet A m hP hInt

/-- In the actual fixed atlas take derivatives of the honest nearby
identity of the inverse chart and the original positive-section map.
The exact reindexing is the only model change. -/
theorem facetActualVertexFixedChart_inverse_derivative (u : Rv) :
    letI := QA
    (mfderiv Iq Iq ((C).symm : Ered → Q) (L u.val)).comp (L).toContinuousLinearMap = Dq u := by
  letI := QA
  let f : Ered → Q := (C).symm
  let s : X → Rv := nativeOpenPointCorestriction Rv u
  let l : X →L[ℝ] Ered := (L).toContinuousLinearMap
  have he : f ∘ l =ᶠ[𝓝 u.val] q ∘ s := by
    filter_upwards [(Rv).isOpen.mem_nhds u.property] with a ha
    have h₁ := facetActualVertexFixedChart_positive_inverse A m (⟨a,ha⟩ : Rv)
    have h₂ : s a = ⟨a,ha⟩ := nativeOpenPointCorestriction_inside Rv u ha
    exact h₁.trans (congrArg q h₂.symm)
  have hf : MDifferentiableAt Iq Iq f (l u.val) :=
    ((facetQuotientFixedComplexChart_symm_contMDiffOn A hP hInt m).contMDiffAt
      ((C).open_target.mem_nhds (facetActualVertexFixedChart_mem_target A m u))).mdifferentiableAt (by simp)
  have hl : HasMFDerivAt Ix Iq l u.val l := l.hasFDerivAt.hasMFDerivAt
  have hs := (nativeOpenPointCorestriction_contMDiffAt Ix Rv u).mdifferentiableAt (by simp)
  have hq := ((facetActualVertexRadialQuotientMap_contMDiff A m hP hInt) u).mdifferentiableAt (by simp)
  have h₁ : mfderiv Ix Iq (f ∘ l) u.val = (mfderiv Iq Iq f (l u.val)).comp l :=
    (hf.hasMFDerivAt.comp u.val hl).mfderiv
  have hs0 : s u.val = u := nativeOpenPointCorestriction_coe Rv u u
  have h₂ : mfderiv Ix Iq (q ∘ s) u.val = Dq u := by
    let D : Rv → (X →L[ℝ] Ered) := fun v ↦ mfderiv Ix Iq q v
    have hh : mfderiv Ix Iq (q ∘ s) u.val = (D (s u.val)).comp (mfderiv Ix Ix s u.val) :=
      mfderiv_comp_of_eq hq hs hs0
    have hD : D (s u.val) = D u := congrArg D hs0
    have hFix : (D (s u.val)).comp (mfderiv Ix Ix s u.val) =
        (D u).comp (mfderiv Ix Ix s u.val) :=
      congrArg (fun T : X →L[ℝ] Ered ↦ T.comp (mfderiv Ix Ix s u.val)) hD
    exact hh.trans hFix
  exact h₁.symm.trans ((he.mfderiv_eq (I := Ix) (I' := Iq)).trans h₂)

/-- Constant coefficients on the entire true target of the very same
fixed atlas chart, read using the genuine native inverse derivative. -/
theorem facetActualReducedTwoForm_in_fixedChart_constant (y : Ered) (hy : y ∈ (C).target) :
    letI := QA
    (Ω ((C).symm y)).compContinuousLinearMap (mfderiv Iq Iq ((C).symm : Ered → Q) y) =
      (facetActualVertexConstantBookTwoForm A m).compContinuousLinearMap (L).symm.toContinuousLinearMap := by
  letI := QA
  let u : Rv := ⟨(L).symm y,hy⟩
  have hLu : L u.val = y := (L).apply_symm_apply y
  have hq : (C).symm y = q u := (congrArg (fun x : Ered ↦ (C).symm x) hLu).symm.trans
    (facetActualVertexFixedChart_positive_inverse A m u)
  let d : Ered →L[ℝ] Ered := mfderiv Iq Iq ((C).symm : Ered → Q) y
  have hD (a : Ered) : d a = Dq u ((L).symm a) := by
    have h := DFunLike.congr_fun (facetActualVertexFixedChart_inverse_derivative A m hP hInt u) ((L).symm a)
    change mfderiv Iq Iq ((C).symm : Ered → Q) (L u.val) (L ((L).symm a)) = _ at h
    rwa [hLu,ContinuousLinearEquiv.apply_symm_apply] at h
  apply ContinuousAlternatingMap.ext
  intro v
  change Ω ((C).symm y) (fun i ↦ d (v i)) =
    facetActualVertexConstantBookTwoForm A m (fun i ↦ (L).symm (v i))
  rw [hq,show (fun i ↦ d (v i)) = (fun i ↦ Dq u ((L).symm (v i))) by funext i; exact hD (v i)]
  exact DFunLike.congr_fun (facetActualVertexRadialReducedTwoForm_constant A m hP hInt u)
    (fun i ↦ (L).symm (v i))

theorem facetActualVertexFixedChart_reindexed_complex_slot (a : Ered) (i : J) :
    (L).symm a i = a (Id₀ i) := by
  have h := congrFun ((L).apply_symm_apply a) (Id₀ i)
  rw [facetQuotientComplexCoordinates_apply,Equiv.symm_apply_apply] at h
  exact h

/-- The reader can see the literal positive 1/(2π) times the standard
dx_k∧dy_k sum in the fixed physical index type, independent of y and m. -/
theorem facetActualReducedTwoForm_in_fixedChart_formula (y : Ered) (hy : y ∈ (C).target)
    (v : Fin 2 → Ered) :
    letI := QA
    (Ω ((C).symm y)).compContinuousLinearMap (mfderiv Iq Iq ((C).symm : Ered → Q) y) v =
      (2 * Real.pi)⁻¹ * (∑ k : K, (((v 0 k).re * (v 1 k).im) - ((v 0 k).im * (v 1 k).re))) := by
  letI := QA
  rw [facetActualReducedTwoForm_in_fixedChart_constant A m hP hInt y hy]
  change facetActualVertexConstantBookBilinear A m ((L).symm (v 0)) ((L).symm (v 1)) = _
  rw [facetActualVertexConstantBookBilinear_eval]
  simp only [facetActualVertexFixedChart_reindexed_complex_slot]
  exact congrArg ((2 * Real.pi)⁻¹ * ·)
    ((Id₀).sum_comp (fun k : K ↦ (v 0 k).re * (v 1 k).im - (v 0 k).im * (v 1 k).re))

#print axioms facetActualVertexFixedChart_mem_target
#print axioms facetActualVertexFixedChart_positive_inverse
#print axioms facetActualVertexFixedChart_zero_mem_target
#print axioms facetActualVertexFixedChart_inverse_derivative
#print axioms facetActualReducedTwoForm_in_fixedChart_constant
#print axioms facetActualVertexFixedChart_reindexed_complex_slot
#print axioms facetActualReducedTwoForm_in_fixedChart_formula
end CannasHarness.Chapter29ActualFacetFixedAtlasReducedFormCoefficients
