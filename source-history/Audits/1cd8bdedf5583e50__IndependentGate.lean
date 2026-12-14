import CannasHarness.Chapter30ActualFreeNativePrincipalPullback

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreeNativePrincipalRaw
open Ch30ActualBetaBorelGluing Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas
open Ch30ActualFreeOriginalReduction Ch30ActualPhaseCoarea Ch30ActualPhaseHaar
open CannasHarness.Chapter29StandardCircleProductManifold

attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.actionH

variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension I n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IF" => 𝓘(ℝ,EF)
local notation "ID" => 𝓘(ℝ,D)
local instance independentGateCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace I
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel I→L[ℝ]ℝ)
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "p" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
variable (hω : ψ.IsSymplectic w)
  (hR : ∀ x : ActualNativeFixedLevel μ c,
    Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel I→L[ℝ]ℝ) μ x.val :
      RealCoordinates (2*n)→L[ℝ](CircleProductModel I→L[ℝ]ℝ)))
  (hFree : ∀ x : ActualNativeFixedLevel μ c,ψ.stabilizer x.val=⊥)

/-- The original orbit projection itself is a smooth surjective
submersion. Every q has a true principal trivialization on its
exact inverse image, equivariant for the original action. -/
theorem raw_actual_original_free_principal_bundle :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    ContMDiff IL IF ∞ p ∧ Surjective p ∧
    (∀ z : L,Surjective (mfderiv IL IF p z : EL→L[ℝ]EF)) ∧
    ContMDiff ((ID).prod IL) IL ∞ (actualOriginalFreeLevelAction hμ c) ∧
    (∀ (g : G) (x : L),actualOriginalFreeLevelAction hμ c (g,x)=x ↔ g=1) ∧
    ∀ q : Q,∃ U : Opens Q,q∈U ∧
      let V : Opens L := ⟨p⁻¹'(U:Set Q),
        U.isOpen.preimage (actual_coarea_original_level_class_isOpenQuotientMap hμ c).continuous⟩
      ∃ T : Diffeomorph ((ID).prod IF) IL (G×U) V ∞,
        (∀ t,p (T t).val=t.2.val) ∧
        ∀ (g : G) (t : G×U),(T (g*t.1,t.2)).val=actualOriginalFreeLevelAction hμ c (g,(T t).val) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  refine ⟨actual_original_free_principal_projection_smooth hμ c hω hR hFree,
    (actual_coarea_original_level_class_isOpenQuotientMap hμ c).surjective,
    actual_original_free_principal_projection_surjective_mfderiv hμ c hω hR hFree,
    actual_original_free_level_action_smooth hμ c hR,actual_original_free_level_action_free hμ c hFree,?_⟩
  intro q
  let P := actualFreeOriginalQuotientPatchAt hμ c hω hR hFree q
  have hq' : q∈P.chart.source := actual_free_original_quotient_patchAt_mem hμ c hω hR hFree q
  have hq : q∈P.val.openImage :=
    (congrArg (fun U : Set Q=>q∈U) P.chart_source).mp hq'
  exact ⟨P.val.openImage,hq,P.principalDiffeomorph hR hω hFree,
    P.principalDiffeomorph_class hR hω hFree,P.principalDiffeomorph_phase hR hω hFree⟩

/-- Full, signed equality for an arbitrary native tangent tuple
at every actual original level point, including vertical/mixed. -/
theorem raw_actual_original_free_principal_level_tensor :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    ∀ (z : L) (v : Fin 2→EL),
      (actualFreeOriginalReducedSymplectic hμ c hω hR hFree).form (p z)
        (fun j=>mfderiv IL IF p z (v j)) =
        w.form z.val (fun j=>mfderiv IL IS (Subtype.val : L→M) z (v j)) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  intro z v
  exact congrArg (fun α : Form EL L 2=>α z v)
    (actual_original_free_principal_level_reduced_pullback hμ c hω hR hFree)

#print axioms raw_actual_original_free_principal_bundle
#print axioms raw_actual_original_free_principal_level_tensor
end CannasHarness.Smooth.Ch30ActualFreeNativePrincipalRaw
