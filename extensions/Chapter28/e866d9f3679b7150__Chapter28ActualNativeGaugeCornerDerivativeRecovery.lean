import CannasHarness.Chapter28ActualNativePhysicalSymplecticGauge
import CannasHarness.Chapter28ActualCrossMarkedNativeCechNormalized

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeGaugeCornerDerivativeRecovery
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualMarkedGaugeAnglePairing
open CannasHarness.Chapter28ActualGeneratingPotentialSubcorner
open CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport
open CannasHarness.Chapter28ActualOriginalChartGaugePhysicalPotential
open CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
open CannasHarness.Chapter28ActualThreeMarkMomentOverlap
open CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph

variable {I J N E M:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "Vᵃ" => (N→ℝ)
local notation "D" => CircleProductModel J
local notation "L" => (J→Circle)
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "X" => ActualGaugeStockSpace I J
local notation "Iₓ" => 𝓘(ℝ,D×(F×W))
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "T" => PartialDiffeomorph Iₘ Iₘ M M ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(F×W)) X := prodChartedSpace D L (F×W) (F×W)

/-- The certified corner potential stays smooth within its
physical domain after transport through its exact signed affine
encoder. There is no extension beyond the true corner in this claim. -/
theorem actualStockGaugeCornerPhysicalWitness_scalar_contDiffOn
    {S:Finset I} {R:Basis (I⊕J) ℝ Vᵃ} {c ξ:V} {δ:PartialDiffeomorph Iₓ Iₓ X X ∞}
    {m:X→V} {k:actualStockGaugePairMomentImage δ m→(L×(I→Circle))}
    (p:ActualStockGaugeCornerPhysicalWitness S R c δ m k ξ) :
    ContDiffOn ℝ ∞ p.physicalScalar p.domain := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hF,_,_,_,_,_⟩ := p.core
  have hEnc : ContDiff ℝ ∞ (actualStockMixedMomentEncode S R c) := by
    have h : ContDiff ℝ ∞ (fun v:V↦actualStockMixedMomentEncodeLinear S R v+actualStockMixedMomentEncode S R c 0) :=
      (actualStockMixedMomentEncodeLinear S R).contDiff.add contDiff_const
    rw [show actualStockMixedMomentEncode S R c=_
      from funext (actualStockMixedMomentEncode_affine S R c)]
    exact h
  let enc := actualStockMixedMomentEncode S R c
  let f := actualStockCornerGeneratingPotential S R (enc ξ) p.angles
  let K := actualGeneratingPotentialSubcorner S (enc ξ) p.radius p.epsilon
  have hmap : MapsTo enc p.domain K := fun _ hx↦hx
  have hs := ContDiffOn.comp (f:=enc) (g:=f) (s:=p.domain) (t:=K) hF hEnc.contDiffOn hmap
  exact hs

/-- A certified physical potential really recovers the previously
constructed original comparison on its attained physical corner,
using df and the original retained anchor phase. -/
theorem actualNativePhysicalGaugeMap_recovers_original
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (hInv:∀g:G,∀x:M,μ (ψ.action g x)=μ x)
    (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ) (b:T)
    (hbμ:∀x∈b.source,μ (b x)=μ x)
    (hR:∀i:I⊕J,realIntegerLatticePoint (A.lattice i)=A.realBasis i)
    (g:ActualOriginalStockMomentGaugeArrow
      (actualNativeMarkedTransition A.affine.nativeChart b A.affine.nativeChart) (μ∘A.affine.nativeChart))
    (S:Finset I) (c ξ:V)
    (p:ActualStockGaugeCornerPhysicalWitness S A.realBasis c
      (actualNativeMarkedTransition A.affine.nativeChart b A.affine.nativeChart) (μ∘A.affine.nativeChart) g.down ξ)
    (Q:Set V) (hUn:UniqueDiffOn ℝ Q) (hD:Q⊆p.domain) (x:M)
    (hx:x∈actualOriginalGaugeChartWindow A.affine.nativeChart b) (hv:μ x∈Q) :
    actualNativePhysicalGaugeMap ψ μ Q p.physicalScalar (p.anchorPhase A.lattice) x=b x := by
  let e := A.affine.nativeChart
  let y : μ '' actualOriginalGaugeChartWindow e b := ⟨μ x,mem_image_of_mem μ hx⟩
  let u := actualOriginalGaugeChartMomentProjection e b μ y
  have hA := actualPhysicalGaugeAngle_of_hasFDerivWithinAt Q p.physicalScalar (μ x) (p.physicalAngle (μ x)) (hUn _ hv)
    (p.physicalScalar_hasFDerivWithinAt Q hD _ hv)
  have hP := p.physicalPhase_reconstruct A.lattice hR (μ x) (hD hv) u.property
  have hO := actualOriginalGaugeChartWindowPhase_action ψ μ hInv A b hbμ g x hx y.property
  change ψ.action (p.anchorPhase A.lattice*actualStockPeriodExp (actualPhysicalGaugeAngle Q p.physicalScalar (μ x))) x=b x
  rw [hA,hP]
  exact hO.symm

omit [Fintype I] [Fintype J] [DecidableEq I] in
/-- The actual scalar difference gives the ratio of the literal
original phases, with the ratio of constant phases retained. -/
theorem actualNativePhysicalGaugeMap_sub_phase
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (Q:Set V) (f g:V→ℝ) (C C':G)
    (x:M) (hu:UniqueDiffWithinAt ℝ Q (μ x))
    (hf:DifferentiableWithinAt ℝ f Q (μ x)) (hg:DifferentiableWithinAt ℝ g Q (μ x)) :
    actualNativePhysicalGaugeMap ψ μ Q (fun v↦f v-g v) (C/C') x=
      ψ.action ((C*actualStockPeriodExp (actualPhysicalGaugeAngle Q f (μ x)))/
        (C'*actualStockPeriodExp (actualPhysicalGaugeAngle Q g (μ x)))) x := by
  let a := actualPhysicalGaugeAngle Q f (μ x)
  let b := actualPhysicalGaugeAngle Q g (μ x)
  have he : actualStockPeriodExp (a-b)=actualStockPeriodExp a/actualStockPeriodExp b := by
    apply mul_right_cancel (b:=actualStockPeriodExp b)
    rw [←actualStockPeriodExp_add,sub_add_cancel,div_mul_cancel]
  change ψ.action ((C/C')*actualStockPeriodExp (actualPhysicalGaugeAngle Q (fun v↦f v-g v) (μ x))) x=_
  rw [actualPhysicalGaugeAngle_sub Q f g (μ x) hu hf hg,show actualPhysicalGaugeAngle Q f (μ x)=a from rfl,
    show actualPhysicalGaugeAngle Q g (μ x)=b from rfl,he]
  congr 1
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

omit [Fintype I] [Fintype J] [DecidableEq I] in
/-- A relative physical corner neighborhood gives an ordinary
open invariant ORIGINAL correction window through the point.
Use the actual attained image of the original set. -/
theorem exists_actualOriginalGaugeCorrectionWindow
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (hc:Continuous μ)
    (hInv:∀g:G,∀x:M,μ (ψ.action g x)=μ x)
    (Vorig:Set M) (hW:IsOpen Vorig) (hG:∀g:G,∀x∈Vorig,ψ.action g x∈Vorig)
    (x:M) (hx:x∈Vorig) (Q:Set V) (hCov:ActualPhysicalRelativeNeighborhood (μ '' Vorig) (μ x) Q) :
    ∃O:Set V,IsOpen O ∧ μ x∈O ∧
      let U := Vorig∩μ ⁻¹' O
      IsOpen U ∧ x∈U ∧ MapsTo μ U Q ∧ (∀g:G,∀x∈U,ψ.action g x∈U) := by
  obtain ⟨O,hO,ho,hQ⟩ := hCov
  refine ⟨O,hO,ho,hW.inter (hO.preimage hc),⟨hx,ho⟩,?_,?_⟩
  · exact fun z hz↦hQ ⟨hz.2,mem_image_of_mem μ hz.1⟩
  · intro g z hz
    refine ⟨hG g z hz.1,?_⟩
    change μ (ψ.action g z)∈O
    rw [hInv g z]
    exact hz.2

#print axioms actualStockGaugeCornerPhysicalWitness_scalar_contDiffOn
#print axioms actualNativePhysicalGaugeMap_recovers_original
#print axioms actualNativePhysicalGaugeMap_sub_phase
#print axioms exists_actualOriginalGaugeCorrectionWindow
end CannasHarness.Chapter28ActualNativeGaugeCornerDerivativeRecovery
