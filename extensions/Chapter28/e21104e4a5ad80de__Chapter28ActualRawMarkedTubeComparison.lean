import CannasHarness.Chapter28ActualOriginalAffineChartFromRawTube
import CannasHarness.Chapter28ActualStockMarkedSaturatedComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualRawMarkedTubeComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualOriginalAffineChartFromRawTube
open CannasHarness.Chapter28ActualStockMarkedSaturatedComparison

variable {N I J:Type} [Fintype N] [Fintype I] [Fintype J]
local notation "D" => CircleProductModel N
local notation "Dₗ" => CircleProductModel J
local notation "G" => (N→Circle)
local notation "L" => (J→Circle)
local notation "C" => (I→Circle)
local notation "Bf" => (J→ℝ)
local notation "W" => (I→ℂ)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance freeAtlas : ChartedSpace Dₗ L := standardCircleProductChartedSpace J
local instance rawMixedAtlas (Y:Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ChartedSpace (Dₗ×(Y×W)) (L×(Y×W)) := prodChartedSpace Dₗ L (Y×W) (Y×W)

section Raw
variable {Y E M:Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "V" => (Y×W)
local notation "X" => (L×V)
local notation "Iₓ" => 𝓘(ℝ,Dₗ×V)
local notation "Iₘ" => 𝓘(ℝ,E)

/-- What the purely geometric original marked Bochner tube must
supply: the actual raw native chart, whole angular center, unchanged
group law, and actual free/complex center pairing. There is no input
affine/Hamiltonian model, Moser datum, or normalized moment formula. -/
structure ActualRawMarkedStockTube [DecidableEq I]
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M) where
  chart : PartialDiffeomorph Iₓ Iₘ X M ∞
  freePairing : Y≃L[ℝ]Bf
  axis : ∀ l:L,(l,(0:V))∈chart.source
  equivariant : ∀(l:L)(c:C)(x:X),x∈chart.source→
    (l*x.1,actualStockTransverseRotation Y c x.2)∈chart.source ∧
    chart (l*x.1,actualStockTransverseRotation Y c x.2)=
      ψ.action (actualBookStockFreeMonomial B l*integerTorusHom (fun n i↦B (Sum.inl i) n) c) (chart x)
  signed_free : ∀y:Y,∀j:J,
    let d : (Dₗ×V)→L[ℝ]E := mfderiv Iₓ Iₘ (chart:X→M) (1,0)
    Form.eval₂ η.form (chart (1,0)) (ψ.fundamental (actualStockPeriodExponentialJet (R (Sum.inr j))) (chart (1,0)))
      (d (0,(y,0)))=freePairing y j
  positive_complex : ∀i:I,
    let d : (Dₗ×V)→L[ℝ]E := mfderiv Iₓ Iₘ (chart:X→M) (1,0)
    0<Form.eval₂ η.form (chart (1,0)) (d (0,actualStockMomentAxisInclude (Y:=Y) i 1))
      (d (0,actualStockMomentAxisInclude (Y:=Y) i Complex.I))
end Raw

section Comparison
variable {Y Y' E E' M M':Type} [DecidableEq I]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [FiniteDimensional ℝ Y']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ,E') ∞ M'] [T2Space M'] [CompactSpace M']

/-- Genuine saturated equivariant local symplectic equivalence starting
from the two actual unnormalized original marked tubes. Normalization,
identification of the whole center levels, and the actual native
time-one correction are constructed; no common affine native chart,
Moser comparison or already matching moment differential is input.
Shared original integral mark and actual connected center fibers are
still explicit hypotheses. -/
theorem exists_actualRawStockMarkedSaturatedComparison
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀t:C,(χ.symm t).val=integerTorusHom (fun n i↦B (Sum.inl i) n) t)
    (ψ₀:SmoothAction D G E M) (η₀:SymplecticForm E M) (hη₀:ψ₀.IsSymplectic η₀)
    (μ₀:M→D→L[ℝ]ℝ) (hμ₀:IsMomentMap ψ₀ η₀ μ₀)
    (ψ₁:SmoothAction D G E' M') (η₁:SymplecticForm E' M') (hη₁:ψ₁.IsSymplectic η₁)
    (μ₁:M'→D→L[ℝ]ℝ) (hμ₁:IsMomentMap ψ₁ η₁ μ₁)
    (A₀:ActualRawMarkedStockTube (Y:=Y) B R ψ₀ η₀)
    (A₁:ActualRawMarkedStockTube (Y:=Y') B R ψ₁ η₁)
    (hCenter:μ₀ (A₀.chart (1,0))=μ₁ (A₁.chart (1,0)))
    (hConn₀:IsPreconnected (μ₀ ⁻¹' ({μ₀ (A₀.chart (1,0))}:Set (D→L[ℝ]ℝ))))
    (hConn₁:IsPreconnected (μ₁ ⁻¹' ({μ₁ (A₁.chart (1,0))}:Set (D→L[ℝ]ℝ)))) :
    ∃ O:Set (D→L[ℝ]ℝ),∃ e:PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E') M M' ∞,
      IsOpen O ∧ μ₀ (A₀.chart (1,0))∈O ∧ e.source=μ₀ ⁻¹' O ∧ e.target=μ₁ ⁻¹' O ∧
      (∀g:G,∀x∈e.source,ψ₀.action g x∈e.source ∧ e (ψ₀.action g x)=ψ₁.action g (e x)) ∧
      (∀g:G,∀y∈e.target,ψ₁.action g y∈e.target) ∧
      ∀x∈e.source,μ₁ (e x)=μ₀ x ∧
        Form.pullback (E:=E) (F:=E') (e:M→M') η₁.form x=η₀.form x := by
  obtain ⟨_,_,_,C₀,_,_,hZ₀⟩ := exists_actualOriginalStockAffineChartFromRawTube ψ₀ η₀ hη₀ μ₀ hμ₀ B R hR H χ hMark
    A₀.chart A₀.axis A₀.equivariant A₀.freePairing A₀.signed_free A₀.positive_complex
  obtain ⟨_,_,_,C₁,_,_,hZ₁⟩ := exists_actualOriginalStockAffineChartFromRawTube ψ₁ η₁ hη₁ μ₁ hμ₁ B R hR H χ hMark
    A₁.chart A₁.axis A₁.equivariant A₁.freePairing A₁.signed_free A₁.positive_complex
  let ρ := actualFullStockCharacterRepresentation I H χ.toMonoidHom
  let Ψ := ContinuousLinearEquiv.refl ℝ W
  have hφ (h:H)(w:W)(i:I) : Ψ (ρ h w) i=(χ h i:ℂ)*Ψ w i := rfl
  have hMP (t:C) : (χ.symm (fun i↦t ((Equiv.refl I).symm i))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) t := hMark t
  have hZ₀' := hZ₀ (1:L)
  have hZ₁' := hZ₁ (1:L)
  change C₀.nativeChart ((1:L),(0:Bf),(0:W))=A₀.chart (1,0) at hZ₀'
  change C₁.nativeChart ((1:L),(0:Bf),(0:W))=A₁.chart (1,0) at hZ₁'
  have hCenter' : μ₀ (C₀.nativeChart (1,0,0))=μ₁ (C₁.nativeChart (1,0,0)) := by
    rw [hZ₀',hZ₁']
    exact hCenter
  have hC₀ : IsPreconnected (μ₀ ⁻¹' ({μ₀ (C₀.nativeChart (1,0,0))}:Set (D→L[ℝ]ℝ))) := by
    rw [hZ₀']
    exact hConn₀
  have hC₁ : IsPreconnected (μ₁ ⁻¹' ({μ₁ (C₁.nativeChart (1,0,0))}:Set (D→L[ℝ]ℝ))) := by
    rw [hZ₁']
    exact hConn₁
  obtain ⟨O,e,hO,hvalue,hS,hT,hEq,hTi,hRemainder⟩ :=
    exists_actualStockMarkedSaturatedComparison ψ₀ η₀ μ₀ hη₀ hμ₀ ψ₁ η₁ μ₁ hη₁ hμ₁
      H χ ρ Ψ (Equiv.refl I) B R 1 one_ne_zero hR hMP hφ C₀ C₁ hCenter' hC₀ hC₁
  refine ⟨O,e,hO,?_,hS,hT,hEq,hTi,hRemainder⟩
  have h := congrArg μ₀ (hZ₀ 1)
  exact h ▸ hvalue
end Comparison

#print axioms exists_actualRawStockMarkedSaturatedComparison
end CannasHarness.Chapter28ActualRawMarkedTubeComparison
