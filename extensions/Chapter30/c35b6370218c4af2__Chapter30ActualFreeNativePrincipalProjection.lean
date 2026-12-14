import CannasHarness.Chapter30ActualFreeNativePrincipalTrivialization

/-! The literal orbit class of the original regular level is
smooth and differentially onto, from the true local principal
trivializations. The actual original action remains free. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4950000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
open Ch30ActualBetaBorelGluing Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualPhaseHaar
open Ch30ActualCoarseBetaAgreement
open CannasHarness.Chapter29StandardCircleProductManifold

attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.hausdorffSlice
  ActualOriginalCoarseBetaWindow.finiteH ActualOriginalCoarseBetaWindow.actionH

variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension I n)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IF" => 𝓘(ℝ,EF)
local notation "ID" => 𝓘(ℝ,D)
local instance chapter30ActualFreeNativePrincipalProjectionCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace I
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel I→L[ℝ]ℝ)
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "p" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c

theorem actual_original_free_level_action_free
    (hFree : ∀ x : ActualNativeFixedLevel μ c,ψ.stabilizer x.val=⊥)
    (g : G) (x : L) :
    actualOriginalFreeLevelAction hμ c (g,x)=x ↔ g=1 := by
  constructor
  · intro he
    have hg : g∈ψ.stabilizer x.val := congrArg (Subtype.val : L→M) he
    exact Subgroup.mem_bot.mp (hFree x ▸ hg)
  · rintro rfl
    exact Subtype.ext (ψ.one x.val)

variable [T2Space M] (hω : ψ.IsSymplectic w)
  (hR : ∀ x : ActualNativeFixedLevel μ c,
    Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel I→L[ℝ]ℝ) μ x.val :
      RealCoordinates (2*n)→L[ℝ](CircleProductModel I→L[ℝ]ℝ)))
  (hFree : ∀ x : ActualNativeFixedLevel μ c,ψ.stabilizer x.val=⊥)

theorem actual_free_original_principal_patchAt_contains (z : L) :
    z∈(actualFreeOriginalQuotientPatchAt hμ c hω hR hFree (p z)).originalPrincipalWindow := by
  let P := actualFreeOriginalQuotientPatchAt hμ c hω hR hFree (p z)
  have hz : p z∈P.chart.source := actual_free_original_quotient_patchAt_mem hμ c hω hR hFree (p z)
  exact (congrArg (fun V : Set Q=>p z∈V) P.chart_source).mp hz

theorem actual_original_free_principal_projection_smooth :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    ContMDiff IL IF ∞ p := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  intro z
  let P := actualFreeOriginalQuotientPatchAt hμ c hω hR hFree (p z)
  let T := P.principalDiffeomorph hR hω hFree
  let x : P.originalPrincipalWindow := ⟨z,actual_free_original_principal_patchAt_contains hμ c hω hR hFree z⟩
  let a : P.originalPrincipalWindow→Q := fun y=>(T.symm y).2.val
  have ha : ContMDiff IL IF ∞ a :=
    contMDiff_subtype_val.comp (contMDiff_snd.comp T.symm.contMDiff)
  have he : a=(fun y : P.originalPrincipalWindow=>p y.val) := by
    funext y
    exact (P.principalDiffeomorph_class hR hω hFree (T.symm y)).symm.trans
      (congrArg (fun t : P.originalPrincipalWindow=>p t.val) (T.apply_symm_apply y))
  have hx : ContMDiffAt IL IF ∞ (fun y : P.originalPrincipalWindow=>p y.val) x := he ▸ ha x
  exact contMDiffAt_subtype_iff.mp hx

theorem actual_original_free_principal_projection_surjective_mfderiv (z : L) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    Surjective (mfderiv IL IF p z : EL→L[ℝ]EF) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  let P := actualFreeOriginalQuotientPatchAt hμ c hω hR hFree (p z)
  let T := P.principalDiffeomorph hR hω hFree
  let x : P.originalPrincipalWindow := ⟨z,actual_free_original_principal_patchAt_contains hμ c hω hR hFree z⟩
  let y := T.symm x
  let s : P.val.openImage→L := fun q=>(T (y.1,q)).val
  let j : P.val.openImage→Q := Subtype.val
  have hs : ContMDiff IF IL ∞ s :=
    contMDiff_subtype_val.comp (T.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  have hsz : s y.2=z :=
    congrArg (Subtype.val : P.originalPrincipalWindow→L) (T.apply_symm_apply x)
  have he : p∘s=j := funext fun q=>P.principalDiffeomorph_class hR hω hFree (y.1,q)
  have hp := actual_original_free_principal_projection_smooth hμ c hω hR hFree
  have hd₀ := mfderiv_comp y.2 ((hp (s y.2)).mdifferentiableAt (by simp))
    ((hs y.2).mdifferentiableAt (by simp))
  have hd : (mfderiv IF IF j y.2 : EF→L[ℝ]EF)=
      (mfderiv IL IF p z).comp (mfderiv IF IL s y.2) := by
    rw [he,hsz] at hd₀
    exact hd₀
  let A : EF≃L[ℝ]EF :=
    (actual_free_native_open_val_localDiff (E:=EF) P.val.openImage y.2).mfderivToContinuousLinearEquiv (by simp)
  intro v
  obtain ⟨a,ha⟩ := A.surjective v
  refine ⟨mfderiv IF IL s y.2 a,?_⟩
  exact (congrArg (fun F : EF→L[ℝ]EF=>F a) hd).symm.trans ha

#print axioms actual_original_free_level_action_free
#print axioms actual_free_original_principal_patchAt_contains
#print axioms actual_original_free_principal_projection_smooth
#print axioms actual_original_free_principal_projection_surjective_mfderiv
end CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
