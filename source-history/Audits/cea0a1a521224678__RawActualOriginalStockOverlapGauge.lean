import CannasHarness.Chapter28ActualStockGaugeAttainedMoment

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace RawActualOriginalStockOverlapGauge
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockGlobalAxisPhase
open CannasHarness.Chapter28ActualStockFreeMomentCalibration
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockPairGauge
open CannasHarness.Chapter28ActualOriginalCalibratedStockGauge
open CannasHarness.Chapter28ActualStockGaugeAttainedMoment

local notation "I" => Fin 2
local notation "J" => Fin 1
local notation "N" => Fin 3
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold Iɢ ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

def quadraticFreeTail (R:Basis (I⊕J) ℝ (N→ℝ)) (w:W) : V :=
  Complex.normSq (w 0) • actualBookMarkedNativeMomentRead R 0 (1:F) 0

theorem quadraticFreeTail_smooth (R:Basis (I⊕J) ℝ (N→ℝ)) :
    ContDiff ℝ ∞ (quadraticFreeTail R) := by
  have h := actualComplexRadiusSquare_smooth.comp (contDiff_apply ℝ Complex (0:I) (n:=∞))
  have hp : ContDiff ℝ ∞ (fun w:W↦Complex.normSq (w 0)) := by
    simpa only [Function.comp_def,Complex.sq_norm] using h
  exact hp.smul contDiff_const

/-- An actual nonzero quadratic tail in the genuine marked free
column. Equal calibrated values do not imply equal raw free
variables before even comparing the two original charts. -/
theorem truePhysicalFreeCalibration_can_have_different_raw_inputs
    (R:Basis (I⊕J) ℝ (N→ℝ)) :
    let s := actualStockFreeMomentCalibration R (0:V) (ContinuousLinearEquiv.refl ℝ F)
      (quadraticFreeTail R) (quadraticFreeTail_smooth R)
    let t := actualStockFreeMomentCalibration R (0:V) (ContinuousLinearEquiv.refl ℝ F)
      (fun _ : W↦(0:V)) contDiff_const
    ∃x y:X,x.1=y.1 ∧ x.2.2=y.2.2 ∧ x.2.1≠y.2.1 ∧ (s x).2.1=(t y).2.1 := by
  intro s t
  let x : X := (1,0,1)
  let y : X := (1,1,1)
  refine ⟨x,y,rfl,rfl,?_,?_⟩
  · intro h
    exact zero_ne_one (congrFun h (0:J))
  · have hA : actualStockFreeMomentRead R (actualBookMarkedNativeMomentRead R 0 (1:F) 0)=1 := by
      funext j
      rw [actualStockFreeMomentRead_apply,←actualBookMarkedNativeBasis_apply R (Sum.inr j),
        actualBookMarkedNativeMomentRead_apply_basis]
      simp
    have hTail : quadraticFreeTail R (1:W)=actualBookMarkedNativeMomentRead R 0 (1:F) 0 := by
      simp [quadraticFreeTail]
    change (ContinuousLinearEquiv.refl ℝ F (0:F))+actualStockFreeMomentOffset R 0 (quadraticFreeTail R) 1=
      (ContinuousLinearEquiv.refl ℝ F (1:F))+actualStockFreeMomentOffset R 0 (fun _:W↦(0:V)) 1
    simp [actualStockFreeMomentOffset,hTail,hA]

variable {E M E' M':Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace M'] [ChartedSpace E' M']
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iₘ'" => 𝓘(ℝ,E')

/-- Three original physical periods, two active slots and one
free angle. The actual native gauge and its continuous attained
moment-image representative agree even on an input where BOTH
complex coordinates are zero. -/
theorem sameMarkTwoCollapsedSlots_actualGaugeOnPhysicalMomentImage
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V) (hμ:IsMomentMap ψ η μ)
    (ψ':SmoothAction Dɢ G E' M') (μ':M'→V)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (A':ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ' μ')
    (b:PartialDiffeomorph Iₘ Iₘ' M M' ∞)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ'.action g (b q))
    (hbμ:∀q∈b.source,μ' (b q)=μ q)
    (hCenter:∀i:I,let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
      μ (A.nativeChart (1,0)) ξ=μ' (A'.nativeChart (1,0)) ξ)
    (x:X) (hx:x∈(actualNativeMarkedTransition A.nativeChart b A'.nativeChart).source)
    (hZero:x.2.2=0) :
    let δ := actualNativeMarkedTransition A.nativeChart b A'.nativeChart
    let m := μ∘A.nativeChart
    let s := actualStockFreeMomentCalibration R (μ (A.nativeChart (1,0))) A.coframe A.tail A.tail_smooth
    let t := actualStockFreeMomentCalibration R (μ' (A'.nativeChart (1,0))) A'.coframe A'.tail A'.tail_smooth
    let Y := m '' δ.source
    ∃ g:actualStockGaugeOpen δ→P,∃ k:Y→P,
      ActualCalibratedOverlapGauge B δ s t m g ∧ Continuous k ∧
      (∀y:actualStockGaugeOpen δ,k ⟨m y.1,mem_image_of_mem m y.property⟩=g y) ∧
      (δ x).2.2=0 ∧ t (δ x)=actualStockOverlapPairAction (k ⟨m x,mem_image_of_mem m hx⟩) (s x) := by
  intro δ m s t Y
  have hI := actualOriginalMoment_invariant_of_abelian ψ η μ hμ
  obtain ⟨g,hg⟩ := exists_actualOriginalCalibratedStockGauge ψ η μ hμ ψ' μ' B R H χ hMark A A' b hb hbμ hCenter
  have hS : δ.source⊆A.nativeChart.source := fun u hu↦
    ((actualNativeMarkedTransition_source A.nativeChart b A'.nativeChart u).mp hu).1
  have hO (a:P) (u:X) (hu:u∈δ.source) : actualStockOverlapPairAction a u∈δ.source :=
    (actualStockAffineOverlap_pairAction ψ μ ψ' μ' B R H χ hMark A A' b hb a u hu).1
  obtain ⟨k,hk,hkEq⟩ := exists_actualStockGaugeOnAttainedMoment ψ μ hI B R H χ hMark A δ hS hO g hg.pair
  let x₀ : actualStockGaugeOpen δ := ⟨x,hx⟩
  have hN : (δ x).2.2=0 := by
    funext i
    have hv := hg.pair.slice x₀ i
    change ((g x₀).2 i:Complex)*x.2.2 i=(δ x).2.2 i at hv
    rw [hZero] at hv
    exact hv.symm.trans (mul_zero _)
  refine ⟨g,k,hg,hk,hkEq,hN,?_⟩
  rw [show k ⟨m x,mem_image_of_mem m hx⟩=g x₀ from hkEq x₀]
  exact hg.compare x₀

#print axioms truePhysicalFreeCalibration_can_have_different_raw_inputs
#print axioms sameMarkTwoCollapsedSlots_actualGaugeOnPhysicalMomentImage
end RawActualOriginalStockOverlapGauge
