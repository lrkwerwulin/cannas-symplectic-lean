import CannasHarness.Chapter28ActualOriginalChartGaugePhysicalPotential
import CannasHarness.Chapter28ActualOriginalCrossMarkGaugeAgreement
import CannasHarness.Chapter28ActualPhysicalPeriodAngleDifference

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualCrossMarkPhysicalAffineRemainder
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
open CannasHarness.Chapter28ActualCrossMarkRelativeFreeDomain
open CannasHarness.Chapter28ActualOriginalCrossMarkGaugeAgreement
open CannasHarness.Chapter28ActualPhysicalPeriodAngleDifference
open CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport
open CannasHarness.Chapter28ActualOriginalChartGaugePhysicalPotential

variable {I J I' J' N E M:Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [Fintype N]
  [DecidableEq I] [DecidableEq I']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "Rᵖ" => (N→ℝ)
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

/-- Exact physical affine defect and both literal within
differentials on the same actual physical domain. -/
def ActualCrossMarkPhysicalAffineDefect
    (a a':V→Rᵖ) (f f':V→ℝ) (C C':G) (Q:Set V) (q:V) : Prop :=
  let κ := a q-a' q
  let d := fun v↦f v-f' v
  let ℓ := actualOriginalPhysicalAngleCovector κ
  actualStockPeriodExp κ=C'/C ∧ EqOn (fun x↦a x-a' x) (fun _↦κ) Q ∧
    (∀x∈Q,HasFDerivWithinAt d ℓ Q x) ∧
    EqOn (fderivWithin ℝ d Q) (fun _↦ℓ) Q ∧
    EqOn (fun x↦fderivWithin ℝ f Q x-fderivWithin ℝ f' Q x) (fun _↦ℓ) Q ∧
    EqOn d (fun x↦d q+(x-q) (actualStockPeriodExponentialJet κ)) Q

/-- Two actual normalized original gauge potentials in different
marks, perhaps at different anchors, have only the stated physical
affine defect. The comparison is on a true shared convex physical
domain with nonempty interior. A common physical anchor within
that domain kills both affine terms, including their exact jets. -/
theorem actualCrossMarkGaugePotential_physicalAffineDefect
    (ψ:SmoothAction Dɢ G E M) (μ:M→V)
    (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ)
    (A':ActualOriginalFullMarkedStockGaugeChart I' J' ψ μ) (b:T)
    (g:ActualOriginalStockMomentGaugeArrow
      (actualNativeMarkedTransition A.affine.nativeChart b A.affine.nativeChart) (μ∘A.affine.nativeChart))
    (g':ActualOriginalStockMomentGaugeArrow
      (actualNativeMarkedTransition A'.affine.nativeChart b A'.affine.nativeChart) (μ∘A'.affine.nativeChart))
    (hG:ActualOriginalCrossMarkPhaseAgreement ψ μ A A' b g g')
    (hR:∀i:I⊕J,realIntegerLatticePoint (A.lattice i)=A.realBasis i)
    (hR':∀i:I'⊕J',realIntegerLatticePoint (A'.lattice i)=A'.realBasis i)
    (S:Finset I) (S':Finset I') (c ν c' ν':V)
    (p:ActualStockGaugeCornerPhysicalWitness S A.realBasis c
      (actualNativeMarkedTransition A.affine.nativeChart b A.affine.nativeChart) (μ∘A.affine.nativeChart) g.down ν)
    (p':ActualStockGaugeCornerPhysicalWitness S' A'.realBasis c'
      (actualNativeMarkedTransition A'.affine.nativeChart b A'.affine.nativeChart) (μ∘A'.affine.nativeChart) g'.down ν')
    (Q:Set V) (hQ:Convex ℝ Q) (hInt:(interior Q).Nonempty)
    (hCommon:Q⊆μ '' actualOriginalCrossMarkWindow A.affine.nativeChart A'.affine.nativeChart b)
    (hD:Q⊆p.domain) (hD':Q⊆p'.domain) (q:V) (hq:q∈Q) :
    ActualCrossMarkPhysicalAffineDefect (p.physicalAngle) (p'.physicalAngle)
      (p.physicalScalar) (p'.physicalScalar) (p.anchorPhase A.lattice) (p'.anchorPhase A'.lattice) Q q ∧
    (ν=ν'→ν∈Q→EqOn p.physicalAngle p'.physicalAngle Q ∧ EqOn p.physicalScalar p'.physicalScalar Q ∧
      EqOn (fderivWithin ℝ p.physicalScalar Q) (fderivWithin ℝ p'.physicalScalar Q) Q) := by
  let e := A.affine.nativeChart
  let e' := A'.affine.nativeChart
  let U := actualOriginalCrossMarkWindow e e' b
  let a := p.physicalAngle
  let a' := p'.physicalAngle
  let f := p.physicalScalar
  let f' := p'.physicalScalar
  let C := p.anchorPhase A.lattice
  let C' := p'.anchorPhase A'.lattice
  let κ := a q-a' q
  let ℓ := actualOriginalPhysicalAngleCovector κ
  obtain ⟨_,_,_,_,_,_,hPhaseEq,_,_⟩ := hG
  have hPh (v:V) (hv:v∈Q) :
      C*actualStockPeriodExp (a v)=C'*actualStockPeriodExp (a' v) := by
    let y : μ '' U := ⟨v,hCommon hv⟩
    let y₀ := actualOriginalGaugeChartMomentProjection e b μ (actualOriginalCrossMarkMomentLeft e e' b μ y)
    let y₁ := actualOriginalGaugeChartMomentProjection e' b μ (actualOriginalCrossMarkMomentRight e e' b μ y)
    have hX := hPhaseEq y
    change actualStockOverlapPairMark A.lattice (g.down y₀)=actualStockOverlapPairMark A'.lattice (g'.down y₁) at hX
    exact (p.physicalPhase_reconstruct A.lattice hR v (hD hv) y₀.property).trans
      (hX.trans (p'.physicalPhase_reconstruct A'.lattice hR' v (hD' hv) y₁.property).symm)
  obtain ⟨hRatio,hAngle⟩ := actualOriginalPhysicalPeriodAngleDifference_constant
    Q hQ.isPreconnected q hq a a' (p.physicalAngle_continuousOn.mono hD) (p'.physicalAngle_continuousOn.mono hD') C C' hPh
  have hUn := uniqueDiffOn_convex hQ hInt
  have hF (v:V) (hv:v∈Q) : HasFDerivWithinAt f (actualOriginalPhysicalAngleCovector (a v)) Q v :=
    p.physicalScalar_hasFDerivWithinAt Q hD v hv
  have hF' (v:V) (hv:v∈Q) : HasFDerivWithinAt f' (actualOriginalPhysicalAngleCovector (a' v)) Q v :=
    p'.physicalScalar_hasFDerivWithinAt Q hD' v hv
  obtain ⟨hDer,hDer',hAff⟩ := actualOriginalPhysicalGeneratingPotential_affine_transport Q hQ hUn q hq f f' a a' κ hAngle hF hF'
  have hDiff : EqOn (fun x↦fderivWithin ℝ f Q x-fderivWithin ℝ f' Q x) (fun _↦ℓ) Q := by
    intro x hx
    change fderivWithin ℝ f Q x-fderivWithin ℝ f' Q x=ℓ
    rw [(hF x hx).fderivWithin (hUn x hx),(hF' x hx).fderivWithin (hUn x hx)]
    exact (_root_.map_sub (actualOriginalPhysicalAngleCovector (N:=N)) (a x) (a' x)).symm.trans
      (congrArg actualOriginalPhysicalAngleCovector (hAngle hx))
  refine ⟨⟨hRatio,hAngle,hDer,hDer',hDiff,hAff⟩,?_⟩
  intro hν hνQ
  obtain ⟨hA₀,hF₀⟩ := p.physicalAnchor_zero
  obtain ⟨hA₁,hF₁⟩ := p'.physicalAnchor_zero
  change a ν=0 at hA₀
  change f ν=0 at hF₀
  have hA₁' : a' ν=0 := (congrArg a' hν).trans hA₁
  have hF₁' : f' ν=0 := (congrArg f' hν).trans hF₁
  have hκ : κ=0 := by
    have h := hAngle hνQ
    change a ν-a' ν=κ at h
    rw [hA₀,hA₁',sub_self] at h
    exact h.symm
  have hAeq : EqOn a a' Q := fun _ hu↦sub_eq_zero.mp ((hAngle hu).trans hκ)
  have hConst (v:V) (hv:v∈Q) : f v-f' v=f q-f' q := by
    have h := hAff hv
    change f v-f' v=(f q-f' q)+(v-q) (actualStockPeriodExponentialJet κ) at h
    simpa only [hκ,map_zero,add_zero] using h
  have hq₀ : f q-f' q=0 := by
    have h := hConst ν hνQ
    rw [hF₀,hF₁',sub_self] at h
    exact h.symm
  refine ⟨hAeq,fun _ hu↦sub_eq_zero.mp ((hConst _ hu).trans hq₀),?_⟩
  intro v hv
  change fderivWithin ℝ f Q v=fderivWithin ℝ f' Q v
  rw [(hF v hv).fderivWithin (hUn v hv),(hF' v hv).fderivWithin (hUn v hv),hAeq hv]

#print axioms actualCrossMarkGaugePotential_physicalAffineDefect
end CannasHarness.Chapter28ActualCrossMarkPhysicalAffineRemainder
