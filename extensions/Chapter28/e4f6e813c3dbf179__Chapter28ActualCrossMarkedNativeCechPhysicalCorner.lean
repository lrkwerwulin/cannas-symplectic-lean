import CannasHarness.Chapter28ActualCrossMarkedNativeCechPhases
import CannasHarness.Chapter28ActualPhysicalCechPeriodDefect
import CannasHarness.Chapter28ActualThreeMarkPhysicalCorner

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualCrossMarkedNativeCechPhysicalCorner
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
open CannasHarness.Chapter28ActualOriginalWindowMeridianSection
open CannasHarness.Chapter28ActualThreeMarkMomentOverlap
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualRepeatedSaturatedComparison
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualMarkedNativeCechWalkDomain
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualGeneratingPotentialSubcorner
open CannasHarness.Chapter28ActualGeneratingPotentialCommonCorner
open CannasHarness.Chapter28ActualStockPhysicalSubcornerNeighborhood
open CannasHarness.Chapter28ActualOriginalChartGaugePhysicalPotential
open CannasHarness.Chapter28ActualThreeMarkPhysicalCorner
open CannasHarness.Chapter28ActualCrossMarkedNativeCechPhases
open CannasHarness.Chapter28ActualPhysicalCechPeriodDefect
open CannasHarness.Chapter28ActualCrossMarkPhysicalAffineRemainder

variable {ι I₀ J₀ I₁ J₁ I₂ J₂ N E F M P:Type}
  [Fintype I₀] [Fintype J₀] [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "IP" => 𝓘(ℝ,F)
local notation "T" => PartialDiffeomorph IP IP P P ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local notation "D₀" => CircleProductModel J₀
local notation "L₀" => (J₀→Circle)
local notation "F₀" => (J₀→ℝ)
local notation "W₀" => (I₀→Complex)
local notation "X₀" => ActualGaugeStockSpace I₀ J₀
local notation "I₀ₓ" => 𝓘(ℝ,D₀×(F₀×W₀))
local instance angleAtlas₀ : ChartedSpace D₀ L₀ := standardCircleProductChartedSpace J₀
local instance stockAtlas₀ : ChartedSpace (D₀×(F₀×W₀)) X₀ := prodChartedSpace D₀ L₀ (F₀×W₀) (F₀×W₀)
local notation "D₁" => CircleProductModel J₁
local notation "L₁" => (J₁→Circle)
local notation "F₁" => (J₁→ℝ)
local notation "W₁" => (I₁→Complex)
local notation "X₁" => ActualGaugeStockSpace I₁ J₁
local notation "I₁ₓ" => 𝓘(ℝ,D₁×(F₁×W₁))
local instance angleAtlas₁ : ChartedSpace D₁ L₁ := standardCircleProductChartedSpace J₁
local instance stockAtlas₁ : ChartedSpace (D₁×(F₁×W₁)) X₁ := prodChartedSpace D₁ L₁ (F₁×W₁) (F₁×W₁)
local notation "D₂" => CircleProductModel J₂
local notation "L₂" => (J₂→Circle)
local notation "F₂" => (J₂→ℝ)
local notation "W₂" => (I₂→Complex)
local notation "X₂" => ActualGaugeStockSpace I₂ J₂
local notation "I₂ₓ" => 𝓘(ℝ,D₂×(F₂×W₂))
local instance angleAtlas₂ : ChartedSpace D₂ L₂ := standardCircleProductChartedSpace J₂
local instance stockAtlas₂ : ChartedSpace (D₂×(F₂×W₂)) X₂ := prodChartedSpace D₂ L₂ (F₂×W₂) (F₂×W₂)

variable [DecidableEq I₀]

/-- The descended phase on the actual walk has precisely the
physical corner's own actual anchor factor. -/
theorem actualMarkedNativeCechEdgePhase_reconstruct
    (ν:P→V) (e:PartialDiffeomorph I₀ₓ IP X₀ P ∞) (t:T)
    (B:Basis (I₀⊕J₀) ℤ (N→ℤ)) (R:Basis (I₀⊕J₀) ℝ (N→ℝ))
    (hR:∀k:I₀⊕J₀,realIntegerLatticePoint (B k)=R k)
    (g:ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e t e) (ν∘e))
    (S:Finset I₀) (c ξ:V)
    (p:ActualStockGaugeCornerPhysicalWitness S R c (actualNativeMarkedTransition e t e) (ν∘e) g.down ξ)
    (Y:Set V) (h:Y⊆ν '' actualOriginalGaugeChartWindow e t) (v:Y) (hv:v.val∈p.domain) :
    p.anchorPhase B*actualStockPeriodExp (p.physicalAngle v.val)=actualMarkedNativeCechEdgePhase ν e t B g Y h v := by
  let u := actualOriginalGaugeChartMomentProjection e t ν ⟨v.val,h v.property⟩
  exact p.physicalPhase_reconstruct B hR v.val hv u.property

variable (φ:SmoothAction (CircleProductModel N) (N→Circle) F P) (ν:P→CircleProductModel N→L[ℝ]ℝ)
  (A₀:ActualOriginalFullMarkedStockGaugeChart I₀ J₀ φ ν)
  (A₁:ActualOriginalFullMarkedStockGaugeChart I₁ J₁ φ ν)
  (A₂:ActualOriginalFullMarkedStockGaugeChart I₂ J₂ φ ν)
  {a:(N→Circle)→M→M} {μ:M→CircleProductModel N→L[ℝ]ℝ} {Ω:Form E M 2} {Λ:Form F P 2}
  (S:ActualNativeComparisonAtlas ι a φ.action μ ν Ω Λ) (i j k:ι)
local notation "e₀" => A₀.affine.nativeChart
local notation "e₁" => A₁.affine.nativeChart
local notation "e₂" => A₂.affine.nativeChart
local notation "B₀" => (S.transition i j)
local notation "B₁" => (S.transition j k)
local notation "B₂" => (S.transition i k)
local notation "U₀" => (actualOriginalGaugeChartWindow e₀ B₀)
local notation "U₁" => (actualOriginalGaugeChartWindow e₁ B₁)
local notation "U₂" => (actualOriginalGaugeChartWindow e₂ B₂)
local notation "U" => (actualMarkedNativeCechWalkDomain e₀ e₁ e₂ B₀ B₁ B₂)
local notation "Y" => (ν '' U)
local notation "G₀" => (ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e₀ B₀ e₀) (ν∘e₀))
local notation "G₁" => (ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e₁ B₁ e₁) (ν∘e₁))
local notation "G₂" => (ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e₂ B₂ e₂) (ν∘e₂))

/-- Construct a genuine smaller closed convex physical corner
at an attained common walk value, using the actual open cut from
the first edge and freely imposing another true relative neighborhood. -/
theorem exists_actualMarkedCechWalkPhysicalCorner
    (hInv:∀g:G,∀x:P,ν (φ.action g x)=ν x) (g₀:G₀) (S₀:Finset I₀) (c q:V)
    (p:ActualStockGaugeCornerPhysicalWitness S₀ A₀.realBasis c (actualNativeMarkedTransition e₀ B₀ e₀) (ν∘e₀) g₀.down q)
    (hq:q∈Y) (D:Set V) (hD:ActualPhysicalRelativeNeighborhood Y q D) :
    ∃ε>0,ε≤p.epsilon ∧
      let Q := actualStockPhysicalPotentialCorner S₀ A₀.realBasis c q p.radius ε
      IsClosed Q ∧ Convex ℝ Q ∧ (interior Q).Nonempty ∧ q∈Q ∧ Q⊆Y ∧ Q⊆p.domain ∧
        Q⊆D ∧ ActualPhysicalRelativeNeighborhood Y q Q := by
  let Y₀ := actualStockGaugePairMomentImage (actualNativeMarkedTransition e₀ B₀ e₀) (ν∘e₀)
  have heY : Y₀=ν '' U₀ := actualOriginalGaugeChartWindow_momentImage e₀ B₀ ν
  have hYY : Y⊆Y₀ := heY.symm ▸ image_mono inter_subset_left
  obtain ⟨O,ho,he⟩ := actualMarkedNativeCechWalkDomain_openCut φ ν A₀ A₁ A₂ B₀ B₁ B₂ hInv
    (S.transition_checked i j).action_source (S.transition_checked j k).action_source (S.transition_checked i k).action_source
  have hcut : O∩Y₀=Y := by rw [heY]; exact he
  have hqO : q∈O := (show q∈O∩Y₀ from hcut.symm ▸ hq).1
  obtain ⟨P,hP,hqP,hDR⟩ := hD
  obtain ⟨ε,hε,hε',hIn⟩ := exists_actualStockPhysicalPotentialCorner_shrink_into S₀ A₀.realBasis c q
    p.radius p.epsilon p.epsilon_pos (O∩P) (ho.inter hP) ⟨hqO,hqP⟩
  let Q := actualStockPhysicalPotentialCorner S₀ A₀.realBasis c q p.radius ε
  obtain ⟨hz,_,_,_,_,_,hCov,_,_,_,_,_,_,_,_⟩ := p.core
  obtain ⟨hCl,hCv,hInt,hqQ,hImage,_⟩ := actualStockPhysicalPotentialCorner_data S₀ A₀.realBasis c q
    p.radius ε p.radius_pos hε hz
  have hPD : Q⊆p.domain :=
    fun _ hv↦actualGeneratingPotentialSubcorner_mono S₀ (actualStockMixedMomentEncode S₀ A₀.realBasis c q)
      p.radius_pos.le le_rfl hε' hv
  have hYQ : Q⊆Y :=
    fun v hv↦hcut ▸ (show v∈O∩Y₀ from ⟨(hIn hv).1,p.domain_subset_attained (hPD hv)⟩)
  obtain ⟨L,hL,hqL,hQL⟩ := actualGeneratingPotentialSubcorner_relativeCover_resize S₀ A₀.realBasis c q Y₀ Y hYY
    p.radius p.epsilon p.radius ε p.radius_pos hε hz hCov
  refine ⟨ε,hε,hε',hCl,hCv,hInt,hqQ,hYQ,hPD,fun _ hv↦hDR ⟨(hIn hv).2,hYQ hv⟩,L,hL,hqL,?_⟩
  rw [hImage]
  exact hQL

variable [DecidableEq I₁] [DecidableEq I₂]

/-- The actual phase multiplication of different native comparison
arrows sends three arbitrary anchored potentials on a true common
physical corner to the exact physical affine Čech defect. -/
theorem actualCrossMarkedNativeCechPhysicalDefect
    (hνc:Continuous ν) (hInv:∀g:G,∀x:P,ν (φ.action g x)=ν x)
    (hR₀:∀x:I₀⊕J₀,realIntegerLatticePoint (A₀.lattice x)=A₀.realBasis x)
    (hR₁:∀x:I₁⊕J₁,realIntegerLatticePoint (A₁.lattice x)=A₁.realBasis x)
    (hR₂:∀x:I₂⊕J₂,realIntegerLatticePoint (A₂.lattice x)=A₂.realBasis x)
    (g₀:G₀) (g₁:G₁) (g₂:G₂)
    (S₀:Finset I₀) (S₁:Finset I₁) (S₂:Finset I₂) (c₀ c₁ c₂ ξ₀ ξ₁ ξ₂:V)
    (p₀:ActualStockGaugeCornerPhysicalWitness S₀ A₀.realBasis c₀ (actualNativeMarkedTransition e₀ B₀ e₀) (ν∘e₀) g₀.down ξ₀)
    (p₁:ActualStockGaugeCornerPhysicalWitness S₁ A₁.realBasis c₁ (actualNativeMarkedTransition e₁ B₁ e₁) (ν∘e₁) g₁.down ξ₁)
    (p₂:ActualStockGaugeCornerPhysicalWitness S₂ A₂.realBasis c₂ (actualNativeMarkedTransition e₂ B₂ e₂) (ν∘e₂) g₂.down ξ₂)
    (Q:Set V) (hQ:Convex ℝ Q) (hi:(interior Q).Nonempty) (q:V) (hq:q∈Q) (hY:Q⊆Y)
    (hD₀:Q⊆p₀.domain) (hD₁:Q⊆p₁.domain) (hD₂:Q⊆p₂.domain) :
    ActualCrossMarkPhysicalAffineDefect p₂.physicalAngle (fun v↦p₁.physicalAngle v+p₀.physicalAngle v)
      p₂.physicalScalar (fun v↦p₁.physicalScalar v+p₀.physicalScalar v)
      (p₂.anchorPhase A₂.lattice) (p₁.anchorPhase A₁.lattice*p₀.anchorPhase A₀.lattice) Q q := by
  let t := actualMarkedNativeCechWalk_attained_projections φ ν A₀ A₁ A₂ B₀ B₁ B₂
    (S.transition_checked i j).physical_moment
  have hC := actualCrossMarkedNativeCechPhase φ ν A₀ A₁ A₂ S i j k hνc hInv g₀ g₁ g₂
  apply actualPhysicalCechPeriodDefect_of_phaseCocycle Q hQ hi q hq _ _ _ _ _ _ _ _ _
    (p₀.physicalAngle_continuousOn.mono hD₀) (p₁.physicalAngle_continuousOn.mono hD₁)
    (p₂.physicalAngle_continuousOn.mono hD₂)
    (p₀.physicalScalar_hasFDerivWithinAt Q hD₀) (p₁.physicalScalar_hasFDerivWithinAt Q hD₁)
    (p₂.physicalScalar_hasFDerivWithinAt Q hD₂)
  intro v hv
  let u:Y := ⟨v,hY hv⟩
  have h₀ := actualMarkedNativeCechEdgePhase_reconstruct ν e₀ B₀ A₀.lattice A₀.realBasis hR₀
    g₀ S₀ c₀ ξ₀ p₀ Y t.1 u (hD₀ hv)
  have h₁ := actualMarkedNativeCechEdgePhase_reconstruct ν e₁ B₁ A₁.lattice A₁.realBasis hR₁
    g₁ S₁ c₁ ξ₁ p₁ Y t.2.1 u (hD₁ hv)
  have h₂ := actualMarkedNativeCechEdgePhase_reconstruct ν e₂ B₂ A₂.lattice A₂.realBasis hR₂
    g₂ S₂ c₂ ξ₂ p₂ Y t.2.2 u (hD₂ hv)
  exact h₂.trans ((hC.cocycle u).trans (congrArg₂ (· * ·) h₁.symm h₀.symm))

#print axioms actualMarkedNativeCechEdgePhase_reconstruct
#print axioms exists_actualMarkedCechWalkPhysicalCorner
#print axioms actualCrossMarkedNativeCechPhysicalDefect
end CannasHarness.Chapter28ActualCrossMarkedNativeCechPhysicalCorner
