import CannasHarness.Chapter28ActualStockMarkedComparisonFlow

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
noncomputable section
open Set Module
open scoped Manifold ContDiff
namespace CannasHarness.RawActualStockMarkedComparisonFlow

open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualStockMarkedComparisonFlow

variable {I J N K M Q E F S Y Y':Type}
  [Fintype I] [Fintype J] [Fintype K] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace Q] [ChartedSpace F Q] [IsManifold 𝓘(ℝ,F) ∞ Q]

local notation "G" => (N→Circle)
local notation "L" => (J→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "D" => CircleProductModel J
local instance rawStockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance rawAxisAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance rawAxisLie : LieGroup 𝓘(ℝ,D) ∞ L := standardCircleProductLieGroup J
local instance rawAmbientLie : LieGroup 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductLieGroup N
local instance rawMixedAtlas : ChartedSpace (D×(Y×S)) (L×(Y×S)) :=
  prodChartedSpace D L (Y×S) (Y×S)
local instance rawMixedAtlas' : ChartedSpace (D×(Y'×S)) (L×(Y'×S)) :=
  prodChartedSpace D L (Y'×S) (Y'×S)

theorem actualOriginalMarkedPaths
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (hψ:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ)
    (ψq:SmoothAction Dɢ G F Q) (ηq:SymplecticForm F Q) (μq:Q→Dɢ→L[ℝ]ℝ)
    (hψq:ψq.IsSymplectic ηq) (hμq:IsMomentMap ψq ηq μq)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (C:Basis (I⊕J) ℝ (N→ℝ)) (c:ℝ)
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=C i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
        integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (hPhase:∀(h:H)(w:S)(i:K),Ψ (ρ h w) i=(χ h i:ℂ)*Ψ w i)
    (chart:ActualStockMixedAffineChart Y B C H ρ Ψ κ c ψ μ)
    (chartq:ActualStockMixedAffineChart Y' B C H ρ Ψ κ c ψq μq)
    (hCenter:μ (chart.nativeChart (1,0,0))=μq (chartq.nativeChart (1,0,0))) :
    ∃ F₀:PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M Q ∞,∃U:Set M,∃θ:Isotopy E M,
      IsOpen U ∧ (∀l:L,chart.nativeChart (l,0)∈U) ∧ (∀g:G,∀p∈U,ψ.action g p∈U) ∧
      (∀l:L,∀t:ℝ,θ.atTime t (chart.nativeChart (l,0))=chart.nativeChart (l,0)) ∧
      ∀p∈U,∀t∈Icc (0:ℝ) 1,
        θ.atTime t p∈F₀.source ∧ μq (F₀ (θ.atTime t p))=μ p ∧
          ∀g:G,F₀ (θ.atTime t (ψ.action g p))=ψq.action g (F₀ (θ.atTime t p)) := by
  obtain ⟨F₀,_,V,U,_,_,θ,_,_,_,hU,hZU,_,hVC,_,hUI,_,_,hC,_,_,_,_,hFix,hθ,hStay,hMom,_,_⟩ :=
    exists_actualStockMarkedComparisonFlow ψ η μ hψ hμ ψq ηq μq hψq hμq
      H χ ρ Ψ κ B C c hR hMark hPhase chart chartq hCenter
  refine ⟨F₀,U,θ,hU,(fun l↦hZU ⟨l,rfl⟩),hUI,(fun l↦hFix _ ⟨l,rfl⟩),?_⟩
  intro p hp t ht
  have hq : θ.atTime t p∈F₀.source := (hVC (hStay p hp t ht).1).2
  refine ⟨hq,(hMom p hp t ht).2,?_⟩
  intro g
  rw [hθ t ht g p]
  exact (hC g _ hq).2

#print axioms actualOriginalMarkedPaths
end CannasHarness.RawActualStockMarkedComparisonFlow
