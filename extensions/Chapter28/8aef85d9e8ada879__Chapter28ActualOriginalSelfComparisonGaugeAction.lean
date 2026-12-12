import CannasHarness.Chapter28ActualMarkedGaugeAnglePairing
import CannasHarness.Chapter28ActualOriginalCalibratedStockGauge

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualOriginalSelfComparisonGaugeAction
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockFreeMomentCalibration
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockPairGauge
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualStockGaugeDescendedCocycle
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualOriginalCornerGaugeAngleLift
open CannasHarness.Chapter28ActualMarkedGaugeAnglePairing

variable {I J N E M:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "D" => CircleProductModel J
local notation "L" => (J→Circle)
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "Vᵃ" => (N→ℝ)
local notation "X" => (L×(F×W))
local notation "Iₓ" => 𝓘(ℝ,D×(F×W))
local notation "T" => PartialDiffeomorph Iₓ Iₓ X X ∞
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Y" => ActualMixedMomentCoordinates J
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(F×W)) X := prodChartedSpace D L (F×W) (F×W)

omit [DecidableEq I] in
/-- In one actual marked chart the free-moment calibration
commutes with each genuine stock pair action on the *original*
chart source. The proof uses the original invariant moment;
there is no symplectic assumption on the free calibration. -/
theorem actualOriginalStockFreeCalibration_commutes_onSource
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (hInv:∀a:G,∀q:M,μ (ψ.action a q)=μ q)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (a:P) (x:X) (hx:x∈A.nativeChart.source) :
    let c := μ (A.nativeChart (1,0))
    let s := actualStockFreeMomentCalibration R c A.coframe A.tail A.tail_smooth
    s (actualStockOverlapPairAction a x)=actualStockOverlapPairAction a (s x) := by
  intro c s
  obtain ⟨hS,he⟩ := actualStockAffineChart_pairAction ψ μ B R H χ hMark A a x hx
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change (s (actualStockOverlapPairAction a x)).2.1=(s x).2.1
  calc
    _ = actualStockFreeMomentRead R (μ (A.nativeChart (actualStockOverlapPairAction a x))) :=
      actualStockFreeMomentCalibration_eq_original ψ μ B R H χ A _ hS
    _ = actualStockFreeMomentRead R (μ (A.nativeChart x)) := by rw [he,hInv]
    _ = _ := (actualStockFreeMomentCalibration_eq_original ψ μ B R H χ A x hx).symm

omit [DecidableEq I] in
/-- A moment-preserving original self-comparison in the *same*
normalized chart is literally translation by the full descended
native gauge. This removes both calibrated tails rather than
assuming that arbitrary coordinate charts are symplectic. -/
theorem actualOriginalSelfComparison_isPhysicalGauge
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (hInv:∀a:G,∀q:M,μ (ψ.action a q)=μ q)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (b:PartialDiffeomorph Iₘ Iₘ M M ∞) (hbμ:∀q∈b.source,μ (b q)=μ q) :
    let δ := actualNativeMarkedTransition A.nativeChart b A.nativeChart
    let m := μ∘A.nativeChart
    ∀(g:actualStockGaugeOpen δ→P),ActualStockPairGauge δ g→
      ∀(k:actualStockGaugePairMomentImage δ m→P),ActualStockMomentGaugeDescends δ m g k→
      ∀x:actualStockGaugeOpen δ,b (A.nativeChart x.1)=
        ψ.action (actualStockOverlapPairMark B (k (actualStockGaugeMomentProjection δ m x))) (A.nativeChart x.1) := by
  intro δ m g hg k hk x
  let c := μ (A.nativeChart (1,0))
  let s := actualStockFreeMomentCalibration R c A.coframe A.tail A.tail_smooth
  obtain ⟨hx,_,hT⟩ := (actualNativeMarkedTransition_source A.nativeChart b A.nativeChart x.1).mp x.property
  have hcal : s (δ x.1)=actualStockOverlapPairAction (g x) (s x.1) :=
    Prod.ext (hg.angle x).symm (Prod.ext
      (actualStockOverlap_preservesCalibratedFreeMoment ψ μ ψ μ B R H χ A A b hbμ x.1 x.property)
      (funext fun i↦(hg.slice x i).symm))
  have hδ : δ x.1=actualStockOverlapPairAction (g x) x.1 := s.injective (hcal.trans
    (actualOriginalStockFreeCalibration_commutes_onSource ψ μ hInv B R H χ hMark A (g x) x.1 hx).symm)
  have hc : A.nativeChart (δ x.1)=b (A.nativeChart x.1) := A.nativeChart.right_inv hT
  rw [hk.2 x,←hc,hδ]
  exact (actualStockAffineChart_pairAction ψ μ B R H χ hMark A (g x) x.1 hx).2

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Reconstruct the actual original self-comparison on a whole
ordinary neighborhood of an original point over the smooth
positive interior, using the already derived physical period-one
angle, not just along the selected section. -/
theorem actualOriginalSelfComparison_periodGauge_germ
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V) (hμ:IsMomentMap ψ η μ)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i) (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (b:PartialDiffeomorph Iₘ Iₘ M M ∞) (hbμ:∀q∈b.source,μ (b q)=μ q) (S:Finset I) :
    let δ := actualNativeMarkedTransition A.nativeChart b A.nativeChart
    let m := μ∘A.nativeChart
    let c := μ (A.nativeChart (1,0))
    let Eₘ := actualStockMixedMomentEncode S R c
    let Rₘ := actualStockMixedMomentRead S R c
    let Yₘ := actualStockGaugePairMomentImage δ m
    ∀(g:actualStockGaugeOpen δ→P),ActualStockPairGauge δ g→
      ∀(k:Yₘ→P),ActualStockMomentGaugeDescends δ m g k→
      ∀(U:Set (Y S)),IsOpen U→∀(ℓ:Y S→Uᵃ)(k₀:P),
      (∀u∈U,∀hu:Rₘ u∈Yₘ,k₀*actualStockCornerPairPeriodExp (ℓ u)=k ⟨Rₘ u,hu⟩)→
      ∀x:actualStockGaugeOpen δ,Eₘ (m x.1)∈U→
      (b:M→M)=ᶠ[𝓝 (A.nativeChart x.1)] fun y↦ψ.action
        (actualStockOverlapPairMark B k₀*actualStockPeriodExp (actualStockMarkedAngleVector R (ℓ (Eₘ (μ y))))) y := by
  intro δ m c Eₘ Rₘ Yₘ g hg k hk U hU ℓ k₀ hRec x hxU
  let e := A.nativeChart
  let p := e x.1
  have hx := ((actualNativeMarkedTransition_source e b e x.1).mp x.property).1
  have hp : p∈e.target := e.map_source hx
  have hs : ContinuousAt e.symm p := (e.symm.contMDiffOn.continuousOn p hp).continuousAt (e.open_target.mem_nhds hp)
  have hh : e.symm p∈δ.source := (e.left_inv hx).symm ▸ x.property
  have hP : ∀ᶠ y in 𝓝 p,e.symm y∈δ.source := hs (δ.open_source.mem_nhds hh)
  have hL : ∀ᶠ y in 𝓝 p,Eₘ (μ y)∈U := ((actualStockMixedMomentEncode_continuous S R c).comp
    hμ.smooth.continuous).continuousAt (hU.mem_nhds hxU)
  filter_upwards [hP,hL,e.open_target.mem_nhds hp] with y hy hV hT
  let z : actualStockGaugeOpen δ := ⟨e.symm y,hy⟩
  have hE : e z.1=y := e.right_inv hT
  have hm : m z.1=μ y := congrArg μ hE
  have hRead : Rₘ (Eₘ (μ y))=m z.1 := (actualStockMixedMomentRead_encode S R c (μ y)).trans hm.symm
  have hY : Rₘ (Eₘ (μ y))∈Yₘ := hRead.symm ▸ mem_image_of_mem m hy
  have hz : (⟨Rₘ (Eₘ (μ y)),hY⟩:Yₘ)=actualStockGaugeMomentProjection δ m z := Subtype.ext hRead
  have hK := hRec _ hV hY
  rw [hz] at hK
  have hM := congrArg (actualStockOverlapPairMark B) hK
  rw [map_mul,actualStockMarkedAngleVector_periodExp B R hR] at hM
  have hG := actualOriginalSelfComparison_isPhysicalGauge ψ μ (actualOriginalMoment_invariant_of_abelian ψ η μ hμ)
    B R H χ hMark A b hbμ g hg k hk z
  exact (congrArg b hE).symm.trans (hG.trans ((congrArg₂ (fun a:G↦ψ.action a) hM.symm hE)))

#print axioms actualOriginalStockFreeCalibration_commutes_onSource
#print axioms actualOriginalSelfComparison_isPhysicalGauge
#print axioms actualOriginalSelfComparison_periodGauge_germ
end CannasHarness.Chapter28ActualOriginalSelfComparisonGaugeAction
