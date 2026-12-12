import CannasHarness.Chapter28ActualHamiltonianComparisonInvariant

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualBookFullGroupBasicComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualBookFullMarkedAmbientFactor
open CannasHarness.Chapter28ActualHamiltonianComparisonHorizontal
open CannasHarness.Chapter28ActualHamiltonianComparisonInvariant

variable {J N I K M M' E F S Y Y' : Type} [Fintype J] [Fintype N] [Fintype I] [Fintype K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace M'] [ChartedSpace F M'] [IsManifold 𝓘(ℝ,F) ∞ M']
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "T" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local instance stockAmbient : ChartedSpace Dɢ G := standardCircleProductChartedSpace N

/-- Actual original full-group and moment preserving comparison
from the two genuine native affine charts. The exact difference
of the native forms is zero on the entire center orbit and is
horizontal and invariant everywhere on the actual open domain,
including singular orbits. This package does not assert a
form on the orbit-space or a Moser diffeomorphism off the center. -/
theorem exists_actualBookFullGroupBasicComparison
    (ψ₀:SmoothAction Dɢ G E M) (η₀:SymplecticForm E M) (μ₀:M→Dɢ→L[ℝ]ℝ)
    (hη₀:ψ₀.IsSymplectic η₀) (hμ₀:IsMomentMap ψ₀ η₀ μ₀)
    (ψ₁:SmoothAction Dɢ G F M') (η₁:SymplecticForm F M') (μ₁:M'→Dɢ→L[ℝ]ℝ)
    (hη₁:ψ₁.IsSymplectic η₁) (hμ₁:IsMomentMap ψ₁ η₁ μ₁)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ)) (γ:ℝ)
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (hPhase:∀(h:H)(w:S)(i:K),Ψ (ρ h w) i=(χ h i:ℂ)*Ψ w i)
    (C₀:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ₀ μ₀)
    (C₁:ActualStockMixedAffineChart Y' B R H ρ Ψ κ γ ψ₁ μ₁)
    (hCenter:μ₀ (C₀.nativeChart (1,0,0))=μ₁ (C₁.nativeChart (1,0,0))) :
    ∃ C:PartialDiffeomorph I₀ I₁ M M' ∞,
      let Δ := Form.pullback (C:M→M') η₁.form-η₀.form
      (∀x∈C.source,μ₁ (C x)=μ₀ x) ∧
      (∀g:G,∀x∈C.source,ψ₀.action g x∈C.source ∧ C (ψ₀.action g x)=ψ₁.action g (C x)) ∧
      (∀l:T,C₀.nativeChart (l,0,0)∈C.source ∧ C (C₀.nativeChart (l,0,0))=C₁.nativeChart (l,0,0) ∧
        Δ (C₀.nativeChart (l,0,0))=0) ∧
      (∀x∈C.source,∀u:Dɢ,∀v:E,Form.eval₂ Δ x (ψ₀.fundamental u x) v=0) ∧
      ∀g:G,∀x∈C.source,∀u v:E,
        let A : E→L[ℝ]E := mfderiv I₀ I₀ (ψ₀.action g) x
        Form.eval₂ Δ (ψ₀.action g x) (A u) (A v)=Form.eval₂ Δ x u v := by
  obtain ⟨C,hM,hE,hZ⟩ := exists_actualBookNativeComparison_from_originalAffineCharts
    ψ₀ η₀ μ₀ hη₀ hμ₀ ψ₁ η₁ μ₁ hη₁ hμ₁ H χ ρ Ψ κ B R γ hR hMark hPhase C₀ C₁ hCenter
  have hFull (g:G) (x:M) (hx:x∈C.source) :
      ψ₀.action g x∈C.source ∧ C (ψ₀.action g x)=ψ₁.action g (C x) := by
    obtain ⟨l,h,hg⟩ := actualBookFullAmbientFactorization B R hR H χ κ hMark g
    rw [←hg]
    exact hE l h x hx
  refine ⟨C,hM,hFull,?_,?_,actualHamiltonianComparisonDifference_invariant ψ₀ η₀ hη₀ ψ₁ η₁ hη₁ C hFull⟩
  · intro l
    obtain ⟨hs,he,h0⟩ := hZ l
    exact ⟨hs,he,sub_eq_zero.mpr h0⟩
  · intro x hx u v
    exact actualHamiltonianComparisonDifference_horizontal ψ₀ η₀ μ₀ hμ₀ ψ₁ η₁ μ₁ hμ₁ C
      (fun g y hy↦(hFull g y hy).2) hM x hx u v

end CannasHarness.Chapter28ActualBookFullGroupBasicComparison
