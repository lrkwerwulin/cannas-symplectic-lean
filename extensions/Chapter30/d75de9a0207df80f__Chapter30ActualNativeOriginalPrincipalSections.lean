import CannasHarness.Chapter30ActualFreeNativePrincipalProjection

/-! The genuine principal diffeomorphisms of the original quotient
give actual native local sections and phase coordinates, with
faithful reconstruction by the original action. Values outside
the original opens play no role in smoothness or reconstruction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5050000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
open Ch30ActualBetaBorelGluing Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas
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
local instance actualNativeOriginalPrincipalSectionCircleCharts : ChartedSpace D G :=
  standardCircleProductChartedSpace I
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  {hμ : IsMomentMap ψ w μ} {c : CircleProductModel I→L[ℝ]ℝ}
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "p" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c

namespace ActualFreeOriginalQuotientPatch
variable (P : ActualFreeOriginalQuotientPatch hμ c)

def originalPrincipalCenter : P.val.openImage :=
  ⟨P.val.window.originalOrbitAnchor μ hμ c P.val.center,⟨P.val.center,P.val.center_mem,rfl⟩⟩

variable [T2Space M] (hω : ψ.IsSymplectic w)
  (hR : ∀ x : ActualNativeFixedLevel μ c,
    Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel I→L[ℝ]ℝ) μ x.val :
      RealCoordinates (2*n)→L[ℝ](CircleProductModel I→L[ℝ]ℝ)))
  (hFree : ∀ x : ActualNativeFixedLevel μ c,ψ.stabilizer x.val=⊥)

def originalPrincipalSection (y : Q) : L := by
  classical
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  let d := P.principalDiffeomorph hR hω hFree
  exact if h : y∈P.val.openImage then (d (1,⟨y,h⟩)).val
    else (d (1,P.originalPrincipalCenter)).val

theorem originalPrincipalSection_on (y : P.val.openImage) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    P.originalPrincipalSection hω hR hFree y.val=
      ((P.principalDiffeomorph hR hω hFree) (1,y)).val := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  simp only [originalPrincipalSection,dif_pos y.property]

theorem originalPrincipalSection_project (y : Q) (hy : y∈P.val.openImage) :
    p (P.originalPrincipalSection hω hR hFree y)=y := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  exact (congrArg p (P.originalPrincipalSection_on hω hR hFree ⟨y,hy⟩)).trans
    (P.principalDiffeomorph_class hR hω hFree ((1:G),(⟨y,hy⟩:P.val.openImage)))

theorem originalPrincipalSection_smoothOn :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    ContMDiffOn IF IL ∞ (P.originalPrincipalSection hω hR hFree) P.val.openImage := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  let T := P.principalDiffeomorph hR hω hFree
  let s : P.val.openImage→L := fun y=>(T (1,y)).val
  have hs : ContMDiff IF IL ∞ s :=
    contMDiff_subtype_val.comp (T.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  have h : (fun y : P.val.openImage=>P.originalPrincipalSection hω hR hFree y.val)=s :=
    funext (P.originalPrincipalSection_on hω hR hFree)
  intro y hy
  have hp : ContMDiffAt IF IL ∞
      (fun z : P.val.openImage=>P.originalPrincipalSection hω hR hFree z.val) (⟨y,hy⟩:P.val.openImage) :=
    h.symm ▸ hs ⟨y,hy⟩
  exact (contMDiffAt_subtype_iff.mp hp).contMDiffWithinAt

def originalPrincipalPhase (z : L) : G := by
  classical
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  let d := P.principalDiffeomorph hR hω hFree
  exact if h : z∈P.originalPrincipalWindow then (d.symm ⟨z,h⟩).1 else 1

theorem originalPrincipalPhase_on (z : P.originalPrincipalWindow) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    P.originalPrincipalPhase hω hR hFree z.val=
      ((P.principalDiffeomorph hR hω hFree).symm z).1 := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  simp only [originalPrincipalPhase,dif_pos z.property]

theorem originalPrincipalPhase_smoothOn :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    ContMDiffOn IL ID ∞ (P.originalPrincipalPhase hω hR hFree) (p ⁻¹' (P.val.openImage:Set Q)) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  let T := P.principalDiffeomorph hR hω hFree
  let a : P.originalPrincipalWindow→G := fun z=>(T.symm z).1
  have ha : ContMDiff IL ID ∞ a := contMDiff_fst.comp T.symm.contMDiff
  have h : (fun z : P.originalPrincipalWindow=>P.originalPrincipalPhase hω hR hFree z.val)=a :=
    funext (P.originalPrincipalPhase_on hω hR hFree)
  intro z hz
  have hp : ContMDiffAt IL ID ∞
      (fun z : P.originalPrincipalWindow=>P.originalPrincipalPhase hω hR hFree z.val)
      (⟨z,hz⟩:P.originalPrincipalWindow) := h.symm ▸ ha ⟨z,hz⟩
  exact (contMDiffAt_subtype_iff.mp hp).contMDiffWithinAt

theorem originalPrincipalPhase_recovers (z : L) (hz : p z∈P.val.openImage) :
    actualOriginalFreeLevelAction hμ c
      (P.originalPrincipalPhase hω hR hFree z,P.originalPrincipalSection hω hR hFree (p z))=z := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  let T := P.principalDiffeomorph hR hω hFree
  let y : P.originalPrincipalWindow := ⟨z,hz⟩
  let t := T.symm y
  have hEq : (T t).val=z :=
    congrArg (Subtype.val : P.originalPrincipalWindow→L) (T.apply_symm_apply y)
  have hB : t.2.val=p z :=
    (P.principalDiffeomorph_class hR hω hFree t).symm.trans (congrArg p hEq)
  have ha : P.originalPrincipalPhase hω hR hFree z=t.1 :=
    P.originalPrincipalPhase_on hω hR hFree y
  have hs : P.originalPrincipalSection hω hR hFree (p z)=(T (1,t.2)).val :=
    (congrArg (P.originalPrincipalSection hω hR hFree) hB).symm.trans
      (P.originalPrincipalSection_on hω hR hFree t.2)
  rw [ha,hs]
  have hF := (P.principalDiffeomorph_phase hR hω hFree t.1 ((1:G),t.2)).symm
  change actualOriginalFreeLevelAction hμ c (t.1,(T (1,t.2)).val)=
    (T (t.1*(1:G),t.2)).val at hF
  rw [mul_one] at hF
  exact hF.trans hEq

end ActualFreeOriginalQuotientPatch
#print axioms ActualFreeOriginalQuotientPatch.originalPrincipalSection_project
#print axioms ActualFreeOriginalQuotientPatch.originalPrincipalSection_smoothOn
#print axioms ActualFreeOriginalQuotientPatch.originalPrincipalPhase_smoothOn
#print axioms ActualFreeOriginalQuotientPatch.originalPrincipalPhase_recovers
end CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
