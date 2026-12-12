import CannasHarness.Chapter30ActualRegularChartLiouvilleFactor

/-! Actual simultaneous phase/slice parameters of the original
orbit projection. The frame is calibrated to the literal
Euclidean coordinates used by the original Liouville measure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
noncomputable section
open Set Function Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30FiniteCoverVolume
open Ch30ActualCoverLiouville Ch30ActualTopWedge Ch30ActualFreePhaseReduction

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace X] [ChartedSpace B X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "IP" => ModelWithCorners.prod ID IB
local notation "IQ" => 𝓘(ℝ,TD×KS)
local notation "IJ" => 𝓘(ℝ,D×(TD×KS))

variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)
  (P : PartialDiffeomorph 𝓘(ℝ,D) 𝓘(ℝ,D) D G ∞)
  (a : PartialDiffeomorph 𝓘(ℝ,B)
      𝓘(ℝ,(D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) X
      ((D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) ∞)

def actualCoareaProductParam (v : D×(TD×KS)) : M :=
  W.ambient (P v.1,a.symm v.2)

def actualCoareaProductDomain : Set (D×(TD×KS)) :=
  P.source ×ˢ a.target

omit [CommGroup G] in
theorem actual_coarea_product_domain_open : IsOpen (actualCoareaProductDomain P a) :=
  P.open_source.prod a.open_target

def actualCoareaChartPhaseJet (u : D) (hu : u∈P.source) : D≃L[ℝ]D :=
  (show IsLocalDiffeomorphAt ID ID ∞ (P : D→G) u from
    ⟨P,hu,fun _ _=>rfl⟩).mfderivToContinuousLinearEquiv (by simp)

theorem actual_coarea_product_param_smoothAt (v : D×(TD×KS)) (hv : v∈actualCoareaProductDomain P a) :
    ContMDiffAt IJ IS ∞ (actualCoareaProductParam W P a) v := by
  let f₁ : (D×(TD×KS))→L[ℝ]D := ContinuousLinearMap.fst ℝ D (TD×KS)
  let f₂ : (D×(TD×KS))→L[ℝ](TD×KS) := ContinuousLinearMap.snd ℝ D (TD×KS)
  have h₁ := (P.contMDiffOn_toFun.contMDiffAt (P.open_source.mem_nhds hv.1)).comp v f₁.contMDiff.contMDiffAt
  have h₂ := (a.contMDiffOn_invFun.contMDiffAt (a.open_target.mem_nhds hv.2)).comp v f₂.contMDiff.contMDiffAt
  exact W.ambient_localDiff.contMDiff.contMDiffAt.comp v (h₁.prodMk h₂)

theorem actual_coarea_product_param_jet (v : D×(TD×KS)) (hv : v∈actualCoareaProductDomain P a) :
    HasMFDerivAt IJ IS (actualCoareaProductParam W P a) v
      (actualCoareaProductJet W a (P v.1) v.2 hv.2
        (actualCoareaChartPhaseJet P v.1 hv.1)).toContinuousLinearMap := by
  let T := actualCoareaChartPhaseJet P v.1 hv.1
  let A := actualCoareaSplitInverseJet a v.2 hv.2
  let f₁ : (D×(TD×KS))→L[ℝ]D := ContinuousLinearMap.fst ℝ D (TD×KS)
  let f₂ : (D×(TD×KS))→L[ℝ](TD×KS) := ContinuousLinearMap.snd ℝ D (TD×KS)
  have h₁ : HasMFDerivAt ID ID (P : D→G) v.1 T.toContinuousLinearMap :=
    ((P.contMDiffOn_toFun.contMDiffAt (P.open_source.mem_nhds hv.1)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h₂ : HasMFDerivAt IQ IB (a.symm : TD×KS→X) v.2 A.toContinuousLinearMap :=
    ((a.contMDiffOn_invFun.contMDiffAt (a.open_target.mem_nhds hv.2)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hp₁ : HasMFDerivAt IJ ID f₁ v f₁ := f₁.hasFDerivAt.hasMFDerivAt
  have hp₂ : HasMFDerivAt IJ IQ f₂ v f₂ := f₂.hasFDerivAt.hasMFDerivAt
  let F : (D×B)→L[ℝ]ES := mfderiv IP IS W.ambient (P v.1,a.symm v.2)
  have hf : HasMFDerivAt IP IS W.ambient (P v.1,a.symm v.2) F :=
    (W.ambient_localDiff.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  exact hf.comp v ((h₁.comp v hp₁).prodMk (h₂.comp v hp₂))

variable [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
variable {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(D→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (hmul : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,D) ∞ (fun t : G×G => t.1*t.2))
  (hFirst : ∀ x∈a.source,(a x).1=W.moment μ x)

include hμ hFirst in
theorem actual_coarea_product_param_moment (v : D×(TD×KS)) (hv : v∈actualCoareaProductDomain P a) :
    μ (actualCoareaProductParam W P a v) = v.2.1 := by
  exact (congrArg μ (W.ambient_apply (P v.1,a.symm v.2))).trans
    ((actual_original_phase_moment_action_invariant ψ w μ hμ (P v.1) (W.slice (a.symm v.2))).trans
      (actual_coarea_split_moment_value a (W.moment μ) hFirst v.2 hv.2))

#print axioms actual_coarea_product_param_jet
#print axioms actual_coarea_product_param_moment
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
