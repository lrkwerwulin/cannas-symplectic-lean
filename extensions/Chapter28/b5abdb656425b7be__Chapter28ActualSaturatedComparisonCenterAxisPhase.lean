import CannasHarness.Chapter28ActualOriginalSignedChartSelectedOverlapPhase
import CannasHarness.Chapter28ActualStockMarkedSaturatedComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualSaturatedComparisonCenterAxisPhase
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualStockAffineWholeCenterFiber
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualStockMarkedSaturatedComparison
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockSelectedAxisParameters
open CannasHarness.Chapter28ActualOriginalSignedChartSelectedOverlapPhase
open CannasHarness.Chapter28ActualEvenSquaredRadius
open CannasHarness.Chapter28ActualCircleSingularRadialFactor

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "D" => CircleProductModel J
local notation "L" => (J→Circle)
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "C" => (I→Circle)
local notation "V★" => (Dɢ→L[ℝ]ℝ)
local notation "Pₐ" => StockSelectedAxisParameters J
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N

def ActualStockSelectedCenterPhase (δ:PartialDiffeomorph Iₓ Iₓ X X ∞) (i:I) : Prop :=
  let p := actualStockAxisParameterRead i (1:L) ((1:L),(0:F×W))
  let K := actualStockNativeAxisInsert i (1:L)
  ∃r>0,let Box := closedBall p r
    complexRadiusBox Box r⊆actualStockNativeAxisInput i (1:L) ∧
    MapsTo K (complexRadiusBox Box r) δ.source ∧
    ∃a:Pₐ i×ℝ→Complex,ContDiffOn ℝ ∞ a (squaredRadiusBox Box r) ∧
      (∀x∈squaredRadiusBox Box r,‖a x‖=1) ∧
      (∀x∈complexRadiusBox Box r,(x.1,‖x.2‖^2)∈squaredRadiusBox Box r ∧
        (δ (K x)).2.2 i=x.2*a (x.1,‖x.2‖^2)) ∧
      a (p,0)=fderiv ℝ (fun x:Pₐ i × Complex↦(δ (K x)).2.2 i) (p,0) (0,1)

variable {E M E' M':Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ,E') ∞ M'] [T2Space M'] [CompactSpace M']
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iₘ'" => 𝓘(ℝ,E')

/-- The actual saturated comparison of two original normalized
affine charts supplies the real common overlap point automatically:
its target center fiber is the entire target chart axis orbit.
The returned comparison still preserves the full original forms
and the full marked action. A phase is produced for each selected
axis separately, with all other coordinates legitimate parameters. -/
theorem exists_actualSaturatedComparison_withSelectedCenterPhases
    (ψ:SmoothAction Dɢ G E M) (Ω:SymplecticForm E M) (μ:M→V★)
    (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (ψ':SmoothAction Dɢ G E' M') (Ω':SymplecticForm E' M') (μ':M'→V★)
    (hψ':ψ'.IsSymplectic Ω') (hμ':IsMomentMap ψ' Ω' μ')
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀j:I⊕J,realIntegerLatticePoint (B j)=R j)
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (A':ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ' μ')
    (hCenter:μ (A.nativeChart (1,0))=μ' (A'.nativeChart (1,0)))
    (hConn:IsPreconnected (μ ⁻¹' ({μ (A.nativeChart (1,0))}:Set V★)))
    (hConn':IsPreconnected (μ' ⁻¹' ({μ' (A'.nativeChart (1,0))}:Set V★))) :
    ∃ (O:Set V★)(b:PartialDiffeomorph Iₘ Iₘ' M M' ∞),
      IsOpen O ∧ μ (A.nativeChart (1,0))∈O ∧ b.source=μ ⁻¹' O ∧ b.target=μ' ⁻¹' O ∧
      (∀g:G,∀x∈b.source,ψ.action g x∈b.source ∧ b (ψ.action g x)=ψ'.action g (b x)) ∧
      (∀x∈b.source,μ' (b x)=μ x ∧ Form.pullback (E:=E) («F»:=E') (b:M→M') Ω'.form x=Ω.form x) ∧
      (let δ := actualNativeMarkedTransition A.nativeChart b A'.nativeChart
       (1,0)∈δ.source ∧ ∀i:I,ActualStockSelectedCenterPhase δ i) := by
  let κ := Equiv.refl I
  let Ψ := ContinuousLinearEquiv.refl ℝ W
  let ρ := actualFullStockCharacterRepresentation I H χ.toMonoidHom
  have hMark' (a:C) : (χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a := hMark a
  have hPhase (h:H) (w:W) (i:I) : Ψ (ρ h w) i=(χ h i:Complex)*Ψ w i := rfl
  obtain ⟨O,b,hO,hc,hS,hT,hEq,_hInv,hLast⟩ :=
    exists_actualStockMarkedSaturatedComparison ψ Ω μ hψ hμ ψ' Ω' μ' hψ' hμ'
      H χ ρ Ψ κ B R 1 one_ne_zero hR hMark' hPhase A A' hCenter hConn hConn'
  let x₀ : X := (1,0)
  let p₀ := A.nativeChart x₀
  let p₁ := A'.nativeChart x₀
  have hx₀ : x₀∈A.nativeChart.source := A.axis 1
  have hp₀ : p₀∈b.source := by rw [hS]; exact hc
  have hVal : μ' (b p₀)=μ' p₁ := ((hLast p₀ hp₀).1).trans hCenter
  have hY : b p₀∈ μ' ⁻¹' ({μ' p₁}:Set V★) := mem_singleton_iff.mpr hVal
  have hTrueFiber := actualStockAffineChart_wholeCenterFiber ψ' Ω' μ' hμ'
    H χ ρ Ψ κ B R hR hMark' 1 one_ne_zero hPhase A' hConn'
  have hFiber : μ' ⁻¹' ({μ' p₁}:Set V★)=range (fun l:L↦A'.nativeChart (l,0)) := hTrueFiber
  obtain ⟨l,hl⟩ := hFiber ▸ hY
  have hTar : b p₀∈A'.nativeChart.target := hl ▸ A'.nativeChart.map_source (A'.axis l)
  have hOverlap : x₀∈(actualNativeMarkedTransition A.nativeChart b A'.nativeChart).source :=
    (actualNativeMarkedTransition_source A.nativeChart b A'.nativeChart x₀).mpr ⟨hx₀,hp₀,hTar⟩
  refine ⟨O,b,hO,hc,hS,hT,hEq,hLast,hOverlap,?_⟩
  intro i
  exact exists_actualOriginalAffineChartOverlapSelectedPhase ψ μ ψ' μ' B R H χ hMark A A' b hEq
    (fun x hx↦(hLast x hx).1) i (congrArg (fun y:V★↦y (actualStockPeriodExponentialJet (R (Sum.inl i)))) hCenter)
    x₀ hOverlap rfl

#print axioms exists_actualSaturatedComparison_withSelectedCenterPhases
end CannasHarness.Chapter28ActualSaturatedComparisonCenterAxisPhase
