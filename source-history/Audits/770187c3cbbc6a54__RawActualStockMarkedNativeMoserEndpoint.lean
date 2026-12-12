import CannasHarness.Chapter28ActualStockMarkedNativeMoserEndpoint

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
noncomputable section
open Set Module
open scoped Manifold ContDiff
namespace CannasHarness.RawActualStockMarkedNativeMoserEndpoint

open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualStockMarkedNativeMoserEndpoint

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

theorem actualOriginalMarkedSymplecticTimeOne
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
    ∃F₀:PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M Q ∞,
      (∀l:L,chart.nativeChart (l,0)∈F₀.source) ∧
      (∀g:G,∀p∈F₀.source,ψ.action g p∈F₀.source ∧ F₀ (ψ.action g p)=ψq.action g (F₀ p)) ∧
      (∀g:G,∀q∈F₀.target,ψq.action g q∈F₀.target) ∧
      (∀q∈F₀.target,F₀ (F₀.symm q)=q) ∧
      (∀p∈F₀.source,μq (F₀ p)=μ p) ∧
      ∀p∈F₀.source,∀vs:Fin 2→E,
        Form.pullback (E:=E) (F:=F) (F₀:M→Q) ηq.form p vs=η.form p vs := by
  obtain ⟨_,F₀,hC,_,hEq,hT,hμ₀,hΩ⟩ :=
    exists_actualStockMarkedNativeMoserEndpoint ψ η μ hψ hμ ψq ηq μq hψq hμq
      H χ ρ Ψ κ B C c hR hMark hPhase chart chartq hCenter
  refine ⟨F₀,(fun l↦hC ⟨l,rfl⟩),hEq,hT,(fun _ hq↦F₀.right_inv hq),hμ₀,?_⟩
  intro p hp vs
  exact congrArg (fun w : E [⋀^Fin 2]→L[ℝ]ℝ↦w vs) (hΩ p hp)

#print axioms actualOriginalMarkedSymplecticTimeOne
end CannasHarness.RawActualStockMarkedNativeMoserEndpoint
