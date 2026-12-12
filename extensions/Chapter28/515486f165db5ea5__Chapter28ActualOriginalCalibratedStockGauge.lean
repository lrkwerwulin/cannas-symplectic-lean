import CannasHarness.Chapter28ActualStockGaugeMomentFibres

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 19500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalCalibratedStockGauge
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
open CannasHarness.Chapter28ActualStockGaugeMomentFibres

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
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
local notation "T" => PartialDiffeomorph Iₓ Iₓ X X ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold Iɢ ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

omit [DecidableEq I] in
/-- Same-stock genuine pair gauge after physical free-moment
calibration. Its marked image is a smooth point-dependent element
of the original stock torus, constant on the entire actual fibres. -/
structure ActualCalibratedOverlapGauge (B:Basis (I⊕J) ℤ (N→ℤ)) (δ:T)
    (s t:Diffeomorph Iₓ Iₓ X X ∞) (m:X→V) (g:actualStockGaugeOpen δ→P) : Prop where
  pair : ActualStockPairGauge δ g
  marked_smooth : ContMDiff Iₓ Iɢ ∞ (actualStockOverlapPairMark B∘g)
  compare : ∀x:actualStockGaugeOpen δ,t (δ x.1)=actualStockOverlapPairAction (g x) (s x.1)
  fibre : ∀x y:actualStockGaugeOpen δ,m x.1=m y.1→g x=g y

variable {E M E' M':Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace M'] [ChartedSpace E' M']
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iₘ'" => 𝓘(ℝ,E')

/-- From the actual two normalized affine charts and their true
original moment-preserving comparison. The only center equalities
are in the marked active columns; each free center and each free
tail is included in its own actual calibration, rather than
silently equating raw free variables. -/
theorem exists_actualOriginalCalibratedStockGauge_ofInvariant
    (ψ:SmoothAction Dɢ G E M) (μ:M→V)
    (hInv:∀g:G,∀q:M,μ (ψ.action g q)=μ q)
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
      μ (A.nativeChart (1,0)) ξ=μ' (A'.nativeChart (1,0)) ξ) :
    let δ := actualNativeMarkedTransition A.nativeChart b A'.nativeChart
    let s := actualStockFreeMomentCalibration R (μ (A.nativeChart (1,0))) A.coframe A.tail A.tail_smooth
    let t := actualStockFreeMomentCalibration R (μ' (A'.nativeChart (1,0))) A'.coframe A'.tail A'.tail_smooth
    ∃g,ActualCalibratedOverlapGauge B δ s t (fun x↦μ (A.nativeChart x)) g := by
  intro δ s t
  have hEq := actualStockAffineOverlap_pairAction ψ μ ψ' μ' B R H χ hMark A A' b hb
  have hRad (i:I) (x:X) (hx:x∈δ.source) : ‖(δ x).2.2 i‖=‖x.2.2 i‖ :=
    (actualStockAffineOverlap_selectedAxis_laws ψ μ ψ' μ' B R H χ hMark A A' b hb hbμ i
      (hCenter i) x hx).2
  obtain ⟨g,hg⟩ := exists_actualStockPairGauge δ hEq hRad
  have hS : δ.source⊆A.nativeChart.source := fun x hx↦
    ((actualNativeMarkedTransition_source A.nativeChart b A'.nativeChart x).mp hx).1
  refine ⟨g,⟨hg,(actualStockOverlapPairMark_smooth B).comp hg.smooth,?_,?_⟩⟩
  · intro x
    refine Prod.ext (hg.angle x).symm (Prod.ext ?_ (funext ?_))
    · exact actualStockOverlap_preservesCalibratedFreeMoment ψ μ ψ' μ' B R H χ A A' b hbμ x.1 x.property
    · intro i
      exact (hg.slice x i).symm
  · exact actualStockPairGauge_invariant_onMomentFibres ψ μ hInv B R H χ hMark A δ hS g hg

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The Hamiltonian original entry point: the fibre invariance
comes from the actual abelian equivariant-moment law, with no
supplied invariance or fibre-connectedness provider. -/
theorem exists_actualOriginalCalibratedStockGauge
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
      μ (A.nativeChart (1,0)) ξ=μ' (A'.nativeChart (1,0)) ξ) :
    let δ := actualNativeMarkedTransition A.nativeChart b A'.nativeChart
    let s := actualStockFreeMomentCalibration R (μ (A.nativeChart (1,0))) A.coframe A.tail A.tail_smooth
    let t := actualStockFreeMomentCalibration R (μ' (A'.nativeChart (1,0))) A'.coframe A'.tail A'.tail_smooth
    ∃g,ActualCalibratedOverlapGauge B δ s t (fun x↦μ (A.nativeChart x)) g :=
  exists_actualOriginalCalibratedStockGauge_ofInvariant ψ μ
    (actualOriginalMoment_invariant_of_abelian ψ η μ hμ) ψ' μ' B R H χ hMark A A' b hb hbμ hCenter

#print axioms exists_actualOriginalCalibratedStockGauge_ofInvariant
#print axioms exists_actualOriginalCalibratedStockGauge
end CannasHarness.Chapter28ActualOriginalCalibratedStockGauge
