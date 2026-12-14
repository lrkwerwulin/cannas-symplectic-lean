import CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends
import CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSplit
import CannasHarness.Chapter29ActualFacetStockTorusJointRotation
import CannasHarness.Chapter29ActualFacetSmoothSignedKernelFill
import Mathlib.Geometry.Manifold.Algebra.SMul

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2200000
noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetOriginalResidualTorusSmooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetMonomialRightInverse
open CannasHarness.Chapter29ActualFacetSmoothSignedKernelFill
open CannasHarness.Chapter29ActualFacetStockTorusJointRotation
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSplit
open CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A
local notation "G" => (↥A.indices → Circle)
local notation "T" => (K → Circle)
local notation "π" => facetActualOrbitProject A
local notation "ρ" => facetLevelRotation A
local notation "R" => facetActualQuotientStockRotation A
local notation "Ares" => facetActualResidualRotation A hP hInt
local notation "hV" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP hV
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "GA" => standardCircleProductChartedSpace ↥A.indices
local notation "TA" => standardCircleProductChartedSpace K
local notation "Iz" => 𝓘(ℝ,facetZeroModel A)
local notation "Iq" => 𝓘(ℝ,K → ℂ)
local notation "Ig" => 𝓘(ℝ,CircleProductModel ↥A.indices)
local notation "It" => 𝓘(ℝ,CircleProductModel K)

/-- The descended coordinate torus acts jointly smoothly. Around every
genuine quotient point use its actual marked-vertex open section;
the temporary total map is used only on that section's open germ. -/
theorem facetActualQuotientStockRotation_contMDiff :
    letI := GA
    letI := QA
    ContMDiff ((Ig).prod Iq) Iq ∞ (fun p : G × Q ↦ R p.1 p.2) := by
  letI := GA
  letI := QA
  letI := ZA
  rintro ⟨g,q⟩
  obtain ⟨z,rfl⟩ := Quotient.exists_rep q
  let m := facetQuotientActualMarkAt A hP hInt (π z)
  let a : facetQuotientLevelOpens A m := facetQuotientChosenLevelPoint A hP hInt z
  let f := facetQuotientPointedSectionGerm A m a
  let p : G × Q := (g,π z)
  change ContMDiffAt ((Ig).prod Iq) Iq ∞ (fun w : G × Q ↦ R w.1 w.2) p
  have hf : ContMDiffAt Iq Iz ∞ f (π z) :=
    facetQuotientPointedSectionGerm_contMDiffAt A hP hInt m a
  let F (w : G × Q) : G × Z := (w.1,f w.2)
  have hFst : ContMDiffAt ((Ig).prod Iq) Ig ∞ (Prod.fst : G × Q → G) p := contMDiffAt_fst
  have hSnd : ContMDiffAt ((Ig).prod Iq) Iq ∞ (Prod.snd : G × Q → Q) p := contMDiffAt_snd
  have hF : ContMDiffAt ((Ig).prod Iq) ((Ig).prod Iz) ∞ F p :=
    hFst.prodMk (hf.comp p hSnd)
  let r (w : G × Z) := ρ w.1 w.2
  have hR : ContMDiffAt ((Ig).prod Iq) Iz ∞ (r ∘ F) p :=
    ((facetStockTorusJointRotation_contMDiff A hP hV) (F p)).comp p hF
  have hPi : ContMDiffAt ((Ig).prod Iq) Iq ∞ (π ∘ (r ∘ F)) p :=
    ((facetActualOrbitProject_contMDiff A hP hInt) (r (F p))).comp p hR
  apply hPi.congr_of_eventuallyEq
  have hG : π ∘ f =ᶠ[𝓝 p.2] (id : Q → Q) :=
    facetQuotientPointedSectionGerm_project_eventually A m a
  have hNear : ∀ᶠ w : G × Q in 𝓝 p, π (f w.2) = w.2 :=
    continuous_snd.continuousAt hG
  filter_upwards [hNear] with w he
  change R w.1 w.2 = π (ρ w.1 (f w.2))
  exact (congrArg (R w.1) he.symm).trans
    (facetActualQuotientStockRotation_project A w.1 (f w.2))

/-- The true residual stock torus is jointly C∞ on the literal Q in
the fixed complex atlas. One fixed actual signed monomial section,
chosen at the point being tested, gives exactly the canonical action
at every pair, so no regularity of a vertex-selection function is used. -/
theorem facetActualResidualRotation_contMDiff :
    letI := TA
    letI := QA
    ContMDiff ((It).prod Iq) Iq ∞ (fun p : T × Q ↦ Ares p.1 p.2) := by
  letI := TA
  letI := QA
  letI := GA
  intro p
  let m := facetQuotientActualMarkAt A hP hInt p.2
  let s := facetActiveMonomialSection A m.vertex m.dual
  have hs : ContMDiff It Ig ∞ (s : T → G) :=
    facetActiveMonomialSection_contMDiff A m.vertex m.dual
  have hFst : ContMDiff ((It).prod Iq) It ∞ (Prod.fst : T × Q → T) := contMDiff_fst
  have hSnd : ContMDiff ((It).prod Iq) Iq ∞ (Prod.snd : T × Q → Q) := contMDiff_snd
  have hF : ContMDiff ((It).prod Iq) ((Ig).prod Iq) ∞ (fun w : T × Q ↦ (s w.1,w.2)) :=
    (hs.comp hFst).prodMk hSnd
  have hR := (facetActualQuotientStockRotation_contMDiff A hP hInt).comp hF
  have he : (fun w : T × Q ↦ Ares w.1 w.2) = fun w ↦ R (s w.1) w.2 :=
    funext (fun w ↦ facetActualResidualRotation_eq_section A hP hInt m w.1 w.2)
  rw [he]
  exact hR p

theorem facetActualResidualMulAction_contMDiffSMul :
    letI := TA
    letI := QA
    letI := facetActualResidualMulAction A hP hInt
    ContMDiffSMul It Iq ∞ T Q := by
  letI := TA
  letI := QA
  letI := facetActualResidualMulAction A hP hInt
  exact ⟨facetActualResidualRotation_contMDiff A hP hInt⟩

#print axioms facetActualQuotientStockRotation_contMDiff
#print axioms facetActualResidualRotation_contMDiff
#print axioms facetActualResidualMulAction_contMDiffSMul
end CannasHarness.Chapter29ActualFacetOriginalResidualTorusSmooth
