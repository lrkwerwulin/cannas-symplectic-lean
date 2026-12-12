import CannasHarness.Chapter28ActualStockMarkedSaturatedComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
noncomputable section
open Set Module
open scoped Manifold ContDiff
namespace CannasHarness.RawActualStockMarkedSaturatedComparison

open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualStockMarkedSaturatedComparison
open CannasHarness.Chapter28ActualStockAffineWholeCenterFiber

variable {I J N K M Q E F S Y Y':Type}
  [Fintype I] [Fintype J] [Fintype K] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace Q] [T2Space Q] [CompactSpace M] [CompactSpace Q] [ChartedSpace F Q] [IsManifold 𝓘(ℝ,F) ∞ Q]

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

theorem actualOriginalMarked_saturated_comparison
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (hψ:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ)
    (ψq:SmoothAction Dɢ G F Q) (ηq:SymplecticForm F Q) (μq:Q→Dɢ→L[ℝ]ℝ)
    (hψq:ψq.IsSymplectic ηq) (hμq:IsMomentMap ψq ηq μq)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (C:Basis (I⊕J) ℝ (N→ℝ)) (c:ℝ) (hc:c≠0)
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=C i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
        integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (hPhase:∀(h:H)(w:S)(i:K),Ψ (ρ h w) i=(χ h i:ℂ)*Ψ w i)
    (chart:ActualStockMixedAffineChart Y B C H ρ Ψ κ c ψ μ)
    (chartq:ActualStockMixedAffineChart Y' B C H ρ Ψ κ c ψq μq)
    (hCenter:μ (chart.nativeChart (1,0,0))=μq (chartq.nativeChart (1,0,0)))
    (hp:IsPreconnected (μ ⁻¹' ({μ (chart.nativeChart (1,0,0))}:Set (Dɢ→L[ℝ]ℝ))))
    (hpq:IsPreconnected (μq ⁻¹' ({μq (chartq.nativeChart (1,0,0))}:Set (Dɢ→L[ℝ]ℝ)))) :
    ∃O:Set (Dɢ→L[ℝ]ℝ),∃F₀:PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M Q ∞,
      IsOpen O ∧ μ (chart.nativeChart (1,0,0))∈O ∧
      F₀.source=μ ⁻¹' O ∧ F₀.target=μq ⁻¹' O ∧
      (∀l:L,chart.nativeChart (l,0)∈F₀.source) ∧
      (∀l:L,chartq.nativeChart (l,0)∈F₀.target) ∧
      (∀p:M,μ p∈O→μq (F₀ p)=μ p ∧
        ∀vs:Fin 2→E,Form.pullback (E:=E) (F:=F) (F₀:M→Q) ηq.form p vs=η.form p vs) ∧
      ∀g:G,∀p:M,μ p∈O→F₀ (ψ.action g p)=ψq.action g (F₀ p) := by
  obtain ⟨O,F₀,hO,h0,hS,hT,hEq,_,hNI⟩ :=
    exists_actualStockMarkedSaturatedComparison ψ η μ hψ hμ ψq ηq μq hψq hμq
      H χ ρ Ψ κ B C c hc hR hMark hPhase chart chartq hCenter hp hpq
  have hBase : (range (fun l:L↦chart.nativeChart (l,0)))=
      μ ⁻¹' ({μ (chart.nativeChart (1,0,0))}:Set (Dɢ→L[ℝ]ℝ)) :=
    (actualStockAffineChart_wholeCenterFiber ψ η μ hμ H χ ρ Ψ κ B C hR hMark c hc hPhase chart hp).symm
  have hBaseq : (range (fun l:L↦chartq.nativeChart (l,0)))=
      μq ⁻¹' ({μq (chartq.nativeChart (1,0,0))}:Set (Dɢ→L[ℝ]ℝ)) :=
    (actualStockAffineChart_wholeCenterFiber ψq ηq μq hμq H χ ρ Ψ κ B C hR hMark c hc hPhase chartq hpq).symm
  refine ⟨O,F₀,hO,h0,hS,hT,?_,?_,?_,?_⟩
  · intro l
    have h : chart.nativeChart (l,0)∈μ ⁻¹' ({μ (chart.nativeChart (1,0,0))}:Set (Dɢ→L[ℝ]ℝ)) :=
      hBase ▸ mem_range_self l
    rw [hS]
    change μ (chart.nativeChart (l,0))∈O
    have he : μ (chart.nativeChart (l,0))=μ (chart.nativeChart (1,0,0)) := mem_singleton_iff.mp h
    rwa [he]
  · intro l
    have h : chartq.nativeChart (l,0)∈μq ⁻¹' ({μq (chartq.nativeChart (1,0,0))}:Set (Dɢ→L[ℝ]ℝ)) :=
      hBaseq ▸ mem_range_self l
    rw [hT]
    change μq (chartq.nativeChart (l,0))∈O
    have he : μq (chartq.nativeChart (l,0))=μq (chartq.nativeChart (1,0,0)) := mem_singleton_iff.mp h
    rwa [he,←hCenter]
  · intro p h
    have hpO : p∈μ ⁻¹' O := h
    have ht := hNI p (hS.symm ▸ hpO)
    exact ⟨ht.1,fun vs↦congrArg (fun b:E [⋀^Fin 2]→L[ℝ]ℝ↦b vs) ht.2⟩
  · intro g p h
    have hpO : p∈μ ⁻¹' O := h
    exact (hEq g p (hS.symm ▸ hpO)).2

#print axioms actualOriginalMarked_saturated_comparison
end CannasHarness.RawActualStockMarkedSaturatedComparison
