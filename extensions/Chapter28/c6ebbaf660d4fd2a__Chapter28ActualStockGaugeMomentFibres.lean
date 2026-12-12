import CannasHarness.Chapter28ActualStockPairGauge

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockGaugeMomentFibres
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockAffineOverlapSelectedAxis
open CannasHarness.Chapter28ActualStockFreeMomentCalibration
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockPairGauge

/-- Even at radius zero two complex numbers with equal norms are in
one actual Circle orbit. No nonzero quotient is used at the origin. -/
theorem exists_actualCirclePhase_for_sameNorm (z w:Complex) (h:‖z‖=‖w‖) :
    ∃a:Circle,(a:Complex)*z=w := by
  by_cases hz:z=0
  · have hw : w=0 := norm_eq_zero.mp (h.symm.trans (by simp [hz]))
    exact ⟨1,by rw [hz,hw,mul_zero]⟩
  · have hN : ‖w/z‖=1 := by rw [norm_div,←h,div_self (norm_ne_zero_iff.mpr hz)]
    exact ⟨⟨w/z,mem_sphere_zero_iff_norm.mpr hN⟩,div_mul_cancel₀ w hz⟩

variable {I J:Type} [Fintype I] [Fintype J]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

omit [Fintype I] [Fintype J] in
theorem exists_actualStockPair_to_sameNorm
    (x y:X) (h:∀i:I,‖x.2.2 i‖=‖y.2.2 i‖) :
    ∃a:P,actualStockOverlapPairAction a x=(y.1,x.2.1,y.2.2) := by
  choose t ht using fun i:I↦exists_actualCirclePhase_for_sameNorm (x.2.2 i) (y.2.2 i) (h i)
  refine ⟨(y.1/x.1,t),Prod.ext ?_ (Prod.ext rfl (funext ht))⟩
  change y.1/x.1*x.1=y.1
  simp [div_eq_mul_inv,mul_assoc]

variable {N E M:Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N

/-- On one actual native stock chart, two points in the same
physical original moment fibre are related by the full marked
stock action, even when arbitrarily many of the active coordinates
vanish. Raw free equality is deduced only *after* aligning the
complex positions so the two free tail evaluations agree. -/
theorem actualStockAffineChart_sameMoment_pairOrbit
    (ψ:SmoothAction Dɢ G E M) (μ:M→V)
    (hInv:∀g:G,∀q:M,μ (ψ.action g q)=μ q)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀t:C,(χ.symm t).val=integerTorusHom (fun n i↦B (Sum.inl i) n) t)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (x y:X) (hx:x∈A.nativeChart.source) (hy:y∈A.nativeChart.source)
    (hxy:μ (A.nativeChart x)=μ (A.nativeChart y)) :
    ∃a:P,actualStockOverlapPairAction a x=y := by
  have hN (i:I) : ‖x.2.2 i‖=‖y.2.2 i‖ := by
    let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
    let c := μ (A.nativeChart (1,0)) ξ
    have hxN : μ (A.nativeChart x) ξ=c-‖x.2.2 i‖^2 :=
      actualStockAffineChart_selectedMoment ψ μ B R H χ A i x hx
    have hyN : μ (A.nativeChart y) ξ=c-‖y.2.2 i‖^2 :=
      actualStockAffineChart_selectedMoment ψ μ B R H χ A i y hy
    have hE : c-‖x.2.2 i‖^2=c-‖y.2.2 i‖^2 :=
      hxN.symm.trans ((congrArg (fun v:V↦v ξ) hxy).trans hyN)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [hE])
  obtain ⟨a,ha⟩ := exists_actualStockPair_to_sameNorm x y hN
  let u := actualStockOverlapPairAction a x
  obtain ⟨hs,he⟩ := actualStockAffineChart_pairAction ψ μ B R H χ hMark A a x hx
  have hA : μ (A.nativeChart u)=μ (A.nativeChart y) :=
    (congrArg μ he).trans ((hInv (actualStockOverlapPairMark B a) (A.nativeChart x)).trans hxy)
  have hl := actualStockFreeMomentCalibration_eq_original ψ μ B R H χ A u hs
  have hr := actualStockFreeMomentCalibration_eq_original ψ μ B R H χ A y hy
  let c := μ (A.nativeChart (1,0))
  let S := actualStockFreeMomentCalibration R c A.coframe A.tail A.tail_smooth
  have he' : (S u).2.1=(S y).2.1 :=
    hl.trans ((congrArg (actualStockFreeMomentRead R) hA).trans hr.symm)
  change u=(y.1,x.2.1,y.2.2) at ha
  rw [ha,actualStockFreeMomentCalibration_apply,actualStockFreeMomentCalibration_apply] at he'
  have hf : A.coframe x.2.1+actualStockFreeMomentOffset R c A.tail y.2.2=
      A.coframe y.2.1+actualStockFreeMomentOffset R c A.tail y.2.2 := he'
  have hyFree : x.2.1=y.2.1 := A.coframe.injective (add_right_cancel hf)
  exact ⟨a,ha.trans (Prod.ext rfl (Prod.ext hyFree rfl))⟩

/-- A native stock gauge, already invariant under the exact full
pair action, is constant on every actual physical moment fibre of
the same pairwise source. There is no regular-locus restriction. -/
theorem actualStockPairGauge_invariant_onMomentFibres
    (ψ:SmoothAction Dɢ G E M) (μ:M→V)
    (hInv:∀g:G,∀q:M,μ (ψ.action g q)=μ q)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀t:C,(χ.symm t).val=integerTorusHom (fun n i↦B (Sum.inl i) n) t)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (δ:PartialDiffeomorph Iₓ Iₓ X X ∞) (hS:δ.source⊆A.nativeChart.source)
    (g:actualStockGaugeOpen δ→P) (hg:ActualStockPairGauge δ g)
    (x y:actualStockGaugeOpen δ) (hxy:μ (A.nativeChart x.1)=μ (A.nativeChart y.1)) :
    g x=g y := by
  obtain ⟨a,ha⟩ := actualStockAffineChart_sameMoment_pairOrbit ψ μ hInv B R H χ hMark A
    x.1 y.1 (hS x.property) (hS y.property) hxy
  have hT : actualStockOverlapPairAction a x.1∈δ.source := ha.symm ▸ y.property
  have he : (⟨actualStockOverlapPairAction a x.1,hT⟩:actualStockGaugeOpen δ)=y := Subtype.ext ha
  exact (hg.invariant a x hT).symm.trans (congrArg g he)

#print axioms exists_actualCirclePhase_for_sameNorm
#print axioms actualStockAffineChart_sameMoment_pairOrbit
#print axioms actualStockPairGauge_invariant_onMomentFibres
end CannasHarness.Chapter28ActualStockGaugeMomentFibres
