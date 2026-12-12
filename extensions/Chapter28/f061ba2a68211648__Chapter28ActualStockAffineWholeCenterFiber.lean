import CannasHarness.Chapter28ActualStockAffineChartCenterOrbit
import CannasHarness.Chapter28ConnectedMomentFiberFromOpenOrbit

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockAffineWholeCenterFiber
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualStockAffineChartOrbitFibers
open CannasHarness.Chapter28ActualStockAffineChartCenterOrbit
open CannasHarness.Chapter28ConnectedMomentFiberFromOpenOrbit

variable {J N I K E M S Y:Type} [Fintype J] [Fintype N] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "L" => (J→Circle)
local notation "X" => (L×(Y×S))
local instance nativeAmbientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance nativeAngularAtlas : ChartedSpace (CircleProductModel J) L := standardCircleProductChartedSpace J
local instance nativeMixedAtlas : ChartedSpace (CircleProductModel J×(Y×S)) X :=
  prodChartedSpace (CircleProductModel J) L (Y×S) (Y×S)

/-- The actual entire center level is the marked chart's zero orbit.
Global preconnectedness of this literal attained moment fiber is
the only global fiber hypothesis; no global orbit equivalence is
assumed. The nonlinear free moment tail is retained throughout. -/
theorem actualStockAffineChart_wholeCenterFiber
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (hμ:IsMomentMap ψ η μ)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (γ:ℝ) (hγ:γ≠0)
    (hPhase:∀(h:H)(w:S)(k:K),Ψ (ρ h w) k=(χ h k:ℂ)*Ψ w k)
    (C:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (hConn:IsPreconnected (μ ⁻¹' ({μ (C.nativeChart (1,0,0))}:Set (Dɢ→L[ℝ]ℝ)))) :
    μ ⁻¹' ({μ (C.nativeChart (1,0,0))}:Set (Dɢ→L[ℝ]ℝ))=
      range (fun l:L↦C.nativeChart (l,0)) := by
  let p := C.nativeChart (1,0,0)
  let orb : G→M := fun g↦ψ.action g p
  let Z₀ := range (fun l:L↦C.nativeChart (l,0))
  have hp : p∈C.nativeChart.target := C.nativeChart.map_source (C.axis 1)
  have hEq : Z₀=range orb :=
    actualStockAffineChart_center_eq_fullOrbit ψ μ H χ ρ Ψ κ B R hR hMark γ C
  have ho : ContMDiff 𝓘(ℝ,Dɢ) 𝓘(ℝ,E) ∞ orb := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hInv (g:G) : μ (orb g)=μ p := actualOriginalMoment_invariant_of_abelian ψ η μ hμ g p
  have hT : range orb⊆C.nativeChart.target := by
    rw [←hEq]
    rintro _ ⟨l,rfl⟩
    exact C.nativeChart.map_source (C.axis l)
  have hOpen (q:M) (hq:q∈C.nativeChart.target) (hμq:μ q=μ p) : q∈range orb :=
    (actualStockAffineChart_fiber_iff_fullOrbit ψ η μ hμ H χ ρ Ψ κ B R γ hγ hPhase C p q hp hq).mp hμq.symm
  exact (connectedMomentFiber_eq_actualOpenOrbit μ (μ p) orb ho.continuous hInv hConn
    C.nativeChart.target C.nativeChart.open_target hT hOpen).trans hEq.symm

#print axioms actualStockAffineChart_wholeCenterFiber
end CannasHarness.Chapter28ActualStockAffineWholeCenterFiber
