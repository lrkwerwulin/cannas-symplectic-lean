import CannasHarness.Chapter28ActualStockPhysicalSubcornerNeighborhood
import CannasHarness.Chapter28ActualCrossMarkPhysicalAffineRemainder
import CannasHarness.Chapter28ActualCrossMarkCommonAttainedMomentOpen

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualCrossMarkSharedPhysicalCorner
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualGeneratingPotentialSubcorner
open CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential
open CannasHarness.Chapter28ActualGeneratingPotentialCommonCorner
open CannasHarness.Chapter28ActualStockPhysicalSubcornerNeighborhood
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
open CannasHarness.Chapter28ActualCrossMarkRelativeFreeDomain
open CannasHarness.Chapter28ActualOriginalCrossMarkGaugeAgreement
open CannasHarness.Chapter28ActualCrossMarkCommonAttainedMomentOpen
open CannasHarness.Chapter28ActualOriginalChartGaugePhysicalPotential
open CannasHarness.Chapter28ActualCrossMarkPhysicalAffineRemainder

variable {I J I' J' N E M:Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [Fintype N]
  [DecidableEq I] [DecidableEq I']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "D" => CircleProductModel J
local notation "D'" => CircleProductModel J'
local notation "L" => (J→Circle)
local notation "L'" => (J'→Circle)
local notation "F" => (J→ℝ)
local notation "F'" => (J'→ℝ)
local notation "W" => (I→Complex)
local notation "W'" => (I'→Complex)
local notation "X" => ActualGaugeStockSpace I J
local notation "X'" => ActualGaugeStockSpace I' J'
local notation "Iₓ" => 𝓘(ℝ,D×(F×W))
local notation "Iₓ'" => 𝓘(ℝ,D'×(F'×W'))
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "T" => PartialDiffeomorph Iₘ Iₘ M M ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance angleAtlas' : ChartedSpace D' L' := standardCircleProductChartedSpace J'
local instance stockAtlas : ChartedSpace (D×(F×W)) X := prodChartedSpace D L (F×W) (F×W)
local instance stockAtlas' : ChartedSpace (D'×(F'×W')) X' := prodChartedSpace D' L' (F'×W') (F'×W')

variable {ψ:SmoothAction (CircleProductModel N) (N→Circle) E M}
  {μ:M→CircleProductModel N→L[ℝ]ℝ}
  {A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ}
  {A':ActualOriginalFullMarkedStockGaugeChart I' J' ψ μ}
  {b:PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M ∞}
  {g:ActualOriginalStockMomentGaugeArrow
    (actualNativeMarkedTransition A.affine.nativeChart b A.affine.nativeChart) (μ∘A.affine.nativeChart)}
  {g':ActualOriginalStockMomentGaugeArrow
    (actualNativeMarkedTransition A'.affine.nativeChart b A'.affine.nativeChart) (μ∘A'.affine.nativeChart)}
  {S:Finset I} {S':Finset I'} {c c' ν:CircleProductModel N→L[ℝ]ℝ}
local notation "P₀" => (ActualStockGaugeCornerPhysicalWitness S A.realBasis c
  (actualNativeMarkedTransition A.affine.nativeChart b A.affine.nativeChart) (μ∘A.affine.nativeChart) g.down ν)
local notation "P₁" => (ActualStockGaugeCornerPhysicalWitness S' A'.realBasis c'
  (actualNativeMarkedTransition A'.affine.nativeChart b A'.affine.nativeChart) (μ∘A'.affine.nativeChart) g'.down ν)
local notation "U" => (actualOriginalCrossMarkWindow A.affine.nativeChart A'.affine.nativeChart b)

/-- An actual common moment anchor yields a genuine shared
full-dimensional physical corner for the two differently marked
potentials. Shrink in the first signed coordinates using both true
relative opens. No common interior point is assumed. -/
theorem exists_actualCrossMarkSharedPhysicalCorner
    (p:P₀) (p':P₁) (hν:ν∈μ '' U)
    (hInv:∀g:G,∀q:M,μ (ψ.action g q)=μ q)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q)) :
    ∃ε>0,ε≤p.epsilon ∧
      let Q := actualStockPhysicalPotentialCorner S A.realBasis c ν p.radius ε
      IsClosed Q ∧ Convex ℝ Q ∧ (interior Q).Nonempty ∧ ν∈Q ∧
        Q⊆μ '' U ∧ Q⊆p.domain ∧ Q⊆p'.domain ∧
        ∃O:Set V,IsOpen O ∧ ν∈O ∧ O∩(μ '' U)⊆Q := by
  let e := A.affine.nativeChart
  let e' := A'.affine.nativeChart
  let Y₀ := actualStockGaugePairMomentImage (actualNativeMarkedTransition e b e) (μ∘e)
  let Y₁ := actualStockGaugePairMomentImage (actualNativeMarkedTransition e' b e') (μ∘e')
  have hY₀ := actualOriginalGaugeChartWindow_momentImage e b μ
  have hY₁ := actualOriginalGaugeChartWindow_momentImage e' b μ
  have hs₀ : μ '' U⊆Y₀ := by
    change μ '' U⊆actualStockGaugePairMomentImage (actualNativeMarkedTransition e b e) (μ∘e)
    rw [hY₀]
    exact image_mono inter_subset_left
  have hs₁ : μ '' U⊆Y₁ := by
    change μ '' U⊆actualStockGaugePairMomentImage (actualNativeMarkedTransition e' b e') (μ∘e')
    rw [hY₁]
    exact image_mono inter_subset_right
  obtain ⟨O₀,_,hO₀,_,he₀,_⟩ := actualOriginalCrossMarkCommonAttainedMoment_ambientOpen ψ μ hInv A A' b hb
  have hCut : O₀∩Y₀=μ '' U := by
    change O₀∩actualStockGaugePairMomentImage (actualNativeMarkedTransition e b e) (μ∘e)=μ '' U
    rw [hY₀]
    exact he₀
  have hν₀ : ν∈O₀ := (show ν∈O₀∩Y₀ from hCut.symm ▸ hν).1
  obtain ⟨hz,_,_,_,_,_,hCov,_,_,_,_,_,_,_,_⟩ := p.core
  obtain ⟨_,_,_,_,_,_,hCov',_,_,_,_,_,_,_,_⟩ := p'.core
  obtain ⟨O₁,hO₁,hν₁,hC₁⟩ := hCov'
  obtain ⟨ε,he,he',hO⟩ := exists_actualStockPhysicalPotentialCorner_shrink_into S A.realBasis c ν
    p.radius p.epsilon p.epsilon_pos (O₀∩O₁) (hO₀.inter hO₁) ⟨hν₀,hν₁⟩
  let Q := actualStockPhysicalPotentialCorner S A.realBasis c ν p.radius ε
  let E' := actualStockMixedMomentEncode S' A'.realBasis c'
  obtain ⟨hCl,hCv,hInt,hq,hIm,_⟩ := actualStockPhysicalPotentialCorner_data S A.realBasis c ν p.radius ε p.radius_pos he hz
  have hD₀ : Q⊆p.domain := by
    intro v hv
    exact actualGeneratingPotentialSubcorner_mono S (actualStockMixedMomentEncode S A.realBasis c ν)
      p.radius_pos.le le_rfl he' hv
  have hCommon : Q⊆μ '' U := fun v hv↦hCut ▸ (show v∈O₀∩Y₀ from ⟨(hO hv).1,p.domain_subset_attained (hD₀ hv)⟩)
  have hD₁ : Q⊆p'.domain := by
    intro v hv
    obtain ⟨w,hw,hwv⟩ := hC₁ ⟨(hO hv).2,hs₁ (hCommon hv)⟩
    have hA := (actualStockMixedMomentEncode_read S' A'.realBasis c' w).symm.trans (congrArg E' hwv)
    change E' v∈actualGeneratingPotentialSubcorner S' (E' ν) p'.radius p'.epsilon
    exact hA ▸ hw
  obtain ⟨O,hO',hν',hL⟩ := actualGeneratingPotentialSubcorner_relativeCover_resize S A.realBasis c ν Y₀
    (μ '' U) hs₀ p.radius p.epsilon p.radius ε p.radius_pos he hz hCov
  have hCovQ : O∩(μ '' U)⊆Q := by
    change O∩(μ '' U)⊆actualStockPhysicalPotentialCorner S A.realBasis c ν p.radius ε
    rw [hIm]
    exact hL
  exact ⟨ε,he,he',hCl,hCv,hInt,hq,hCommon,hD₀,hD₁,O,hO',hν',hCovQ⟩

/-- With a genuine common physical anchor of the two already
constructed original gauges, the common corner is constructed
internally and both physical within derivatives actually agree
there. This is one compatible overlap, not a global glue. -/
theorem exists_actualCrossMarkSameAnchorPhysicalGluingInput
    (p:P₀) (p':P₁) (hν:ν∈μ '' U)
    (hG:ActualOriginalCrossMarkPhaseAgreement ψ μ A A' b g g')
    (hInv:∀g:G,∀q:M,μ (ψ.action g q)=μ q)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q))
    (hR:∀i:I⊕J,realIntegerLatticePoint (A.lattice i)=A.realBasis i)
    (hR':∀i:I'⊕J',realIntegerLatticePoint (A'.lattice i)=A'.realBasis i) :
    ∃ε>0,ε≤p.epsilon ∧
      let Q := actualStockPhysicalPotentialCorner S A.realBasis c ν p.radius ε
      IsClosed Q ∧ Convex ℝ Q ∧ (interior Q).Nonempty ∧ ν∈Q ∧
        Q⊆μ '' U ∧ Q⊆p.domain ∧ Q⊆p'.domain ∧
        (∃O:Set V,IsOpen O ∧ ν∈O ∧ O∩(μ '' U)⊆Q) ∧
        EqOn p.physicalAngle p'.physicalAngle Q ∧ EqOn p.physicalScalar p'.physicalScalar Q ∧
        EqOn (fderivWithin ℝ p.physicalScalar Q) (fderivWithin ℝ p'.physicalScalar Q) Q := by
  obtain ⟨ε,he,he',hCl,hCv,hInt,hq,hCommon,hD,hD',hCov⟩ :=
    exists_actualCrossMarkSharedPhysicalCorner p p' hν hInv hb
  let Q := actualStockPhysicalPotentialCorner S A.realBasis c ν p.radius ε
  have h := (actualCrossMarkGaugePotential_physicalAffineDefect ψ μ A A' b g g' hG hR hR'
    S S' c ν c' ν p p' Q hCv hInt hCommon hD hD' ν hq).2 rfl hq
  exact ⟨ε,he,he',hCl,hCv,hInt,hq,hCommon,hD,hD',hCov,h⟩

#print axioms exists_actualCrossMarkSharedPhysicalCorner
#print axioms exists_actualCrossMarkSameAnchorPhysicalGluingInput
end CannasHarness.Chapter28ActualCrossMarkSharedPhysicalCorner
