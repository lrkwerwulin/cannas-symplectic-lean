import CannasHarness.Chapter28ActualRawMarkedTubeComparison

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000
noncomputable section
open Set Function Module
open scoped Manifold ContDiff
namespace CannasHarness.RawActualRawMarkedTubeComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualRawMarkedTubeComparison

local notation "I" => Fin 1
local notation "N" => Fin 2
local notation "G" => N→Circle
local notation "L" => I→Circle
local notation "D" => CircleProductModel N
local instance rawStockAtlas : ChartedSpace D G := standardCircleProductChartedSpace N

variable {E E' M M':Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ,E') ∞ M'] [T2Space M'] [CompactSpace M']

/-- Concrete dimensions, with two different native raw free carriers:
real numbers versus genuine one-coordinate functions. The test requires
a true local diffeomorphism on the two whole original moment preimages,
exact pullback and whole group action, not an already affine witness. -/
theorem rawComparisonDifferentOriginalFreeCarriers
    (B:Basis (I⊕I) ℤ (N→ℤ)) (R:Basis (I⊕I) ℝ (N→ℝ))
    (hR:∀i:I⊕I,realIntegerLatticePoint (B i)=R i)
    (H:Subgroup G) (χ:H≃*L)
    (hMark:∀t:L,(χ.symm t).val=integerTorusHom (fun n i↦B (Sum.inl i) n) t)
    (ψ₀:SmoothAction D G E M) (η₀:SymplecticForm E M) (hη₀:ψ₀.IsSymplectic η₀)
    (μ₀:M→D→L[ℝ]ℝ) (hμ₀:IsMomentMap ψ₀ η₀ μ₀)
    (ψ₁:SmoothAction D G E' M') (η₁:SymplecticForm E' M') (hη₁:ψ₁.IsSymplectic η₁)
    (μ₁:M'→D→L[ℝ]ℝ) (hμ₁:IsMomentMap ψ₁ η₁ μ₁)
    (A₀:ActualRawMarkedStockTube (Y:=ℝ) B R ψ₀ η₀)
    (A₁:ActualRawMarkedStockTube (Y:=I→ℝ) B R ψ₁ η₁)
    (hCenter:μ₀ (A₀.chart (1,0))=μ₁ (A₁.chart (1,0)))
    (hC₀:IsPreconnected (μ₀ ⁻¹' ({μ₀ (A₀.chart (1,0))}:Set (D→L[ℝ]ℝ))))
    (hC₁:IsPreconnected (μ₁ ⁻¹' ({μ₁ (A₁.chart (1,0))}:Set (D→L[ℝ]ℝ)))) :
    ∃ O:Set (D→L[ℝ]ℝ),∃ e:PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E') M M' ∞,
      IsOpen O ∧ μ₀ (A₀.chart (1,0))∈O ∧ e.source=μ₀ ⁻¹' O ∧ e.target=μ₁ ⁻¹' O ∧
      (∀g:G,∀x∈e.source,ψ₀.action g x∈e.source ∧ e (ψ₀.action g x)=ψ₁.action g (e x)) ∧
      ∀x∈e.source, μ₁ (e x)=μ₀ x ∧ Form.pullback (E:=E) (F:=E') (e:M→M') η₁.form x=η₀.form x := by
  obtain ⟨O,e,hO,hq,hS,hT,hEquiv,_,hEq⟩ := exists_actualRawStockMarkedSaturatedComparison
    B R hR H χ hMark ψ₀ η₀ hη₀ μ₀ hμ₀ ψ₁ η₁ hη₁ μ₁ hμ₁ A₀ A₁ hCenter hC₀ hC₁
  exact ⟨O,e,hO,hq,hS,hT,hEquiv,hEq⟩

#print axioms rawComparisonDifferentOriginalFreeCarriers
end CannasHarness.RawActualRawMarkedTubeComparison
