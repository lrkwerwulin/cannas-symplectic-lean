import CannasHarness.Chapter28ActualMomentGermControlsSupport

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockMomentGlobalSupport
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualStockSaturatedMomentCone
open CannasHarness.Chapter28ActualMomentGermControlsSupport

variable {N I J K E M S Y:Type} [Fintype N] [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "G" => (N→Circle)
local notation "D" => CircleProductModel N
local notation "L" => (J→Circle)
local notation "X" => L×(Y×S)
local notation "Bᵣ" => (D→L[ℝ]ℝ)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance freeAtlas : ChartedSpace (CircleProductModel J) L := standardCircleProductChartedSpace J
local instance mixedAtlas : ChartedSpace (CircleProductModel J×(Y×S)) X :=
  prodChartedSpace (CircleProductModel J) L (Y×S) (Y×S)

/-- The actual original Hamiltonian functions supporting the true
convex global moment image at the chosen center. This conclusion
uses the independently constructed precise signed moment germ.
The analytic support equivalence is a theorem, not an input. -/
theorem actualStockMomentGlobalSupport_iff_markedCoordinates
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M)
    (μ:M→Bᵣ) (hμ:IsMomentMap ψ η μ) (hCv:Convex ℝ (range μ))
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S))
    (Ψ:S≃L[ℝ](K→ℂ)) (κ:I≃K)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (γ:ℝ) (hγ:0<γ)
    (hPhase:∀(h:H)(w:S)(k:K),Ψ (ρ h w) k=(χ h k:ℂ)*Ψ w k)
    (C:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (hConn:IsPreconnected (μ ⁻¹' ({μ (C.nativeChart (1,0,0))}:Set Bᵣ)))
    (v:D) :
    (∀x:M,μ x v≤μ (C.nativeChart (1,0,0)) v) ↔
      (∀j:J,(actualBookMarkedNativeBasis R).repr v (Sum.inr j)=0) ∧
      ∀i:I,0≤(actualBookMarkedNativeBasis R).repr v (Sum.inl i) := by
  let c := μ (C.nativeChart (1,0,0))
  let b := actualBookMarkedNativeBasis R
  obtain ⟨O,hO,h0,hCone,_⟩ :=
    exists_actualStockSaturatedMomentCone ψ η μ hμ H χ ρ Ψ κ B R hR hMark γ hγ hPhase C hConn
  have hc : c∈range μ := mem_range_self _
  have hgerm (u:Bᵣ) (hu:u∈O) : c+u∈range μ ↔ ∀i:I,u (b (Sum.inl i))≤0 := by
    simpa only [b,actualBookMarkedNativeBasis_apply] using hCone u hu
  have h := actualMomentGlobalSupport_iff_signedGermCoordinates b (range μ) c hCv hc O hO h0 hgerm v
  constructor
  · intro hS
    apply h.mp
    rintro _ ⟨x,rfl⟩
    exact hS x
  · intro hS x
    exact (h.mpr hS) (μ x) (mem_range_self x)

#print axioms actualStockMomentGlobalSupport_iff_markedCoordinates
end CannasHarness.Chapter28ActualStockMomentGlobalSupport
