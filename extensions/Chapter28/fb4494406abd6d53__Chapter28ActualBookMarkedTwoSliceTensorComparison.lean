import CannasHarness.Chapter28ActualBookPeriodAndQuadraticMatch

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter28ActualBookMarkedTwoSliceTensorComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualUniformMarkedPeriodRotation
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualNativeSliceHamiltonianTensor
open CannasHarness.Chapter28ActualNativeStockMarkedSliceTensor
open CannasHarness.Chapter28ActualOrbitTensorFromCenter
open CannasHarness.Chapter28ActualBookPeriodAndQuadraticMatch

variable {N I K L M M' D E E' B S : Type} [Fintype N] [Fintype I] [Fintype K]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [TopologicalSpace L] [ChartedSpace D L]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E' M']
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ S]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,E') ∞ M']
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "X" => L×(B×S)
local notation "V" => D×(B×S)
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,E')
local instance stockCharts : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance markedCharts : ChartedSpace V X := prodChartedSpace D L (B×S) (B×S)

/-- Two actual native charts with the same marked moment germ have
the same entire center slice tensor. The calibration of both full
phase paths follows from their literal common integer columns;
quadratic polarization uses only the actual common open slice.
The native center tensors are derived separately from the two
Hamiltonian equations, not assumed to coincide. -/
theorem actualBookMarkedTwoSliceTensor_eq
    (ψ₀ : SmoothAction Dɢ G E M) (η₀:SymplecticForm E M) (μ₀:M→Dɢ→L[ℝ]ℝ)
    (hμ₀:IsMomentMap ψ₀ η₀ μ₀)
    (ψ₁ : SmoothAction Dɢ G E' M') (η₁:SymplecticForm E' M') (μ₁:M'→Dɢ→L[ℝ]ℝ)
    (hμ₁:IsMomentMap ψ₁ η₁ μ₁)
    (e₀ : PartialDiffeomorph Iₓ I₀ X M ∞) (e₁ : PartialDiffeomorph Iₓ I₁ X M' ∞)
    (t:L) (b:B) (h₀:(t,b,0)∈e₀.source) (h₁:(t,b,0)∈e₁.source)
    (H₀ H₁:Subgroup G) (χ₀:H₀≃*(K→Circle)) (χ₁:H₁≃*(K→Circle))
    (ρ₀:H₀→S→S) (ρ₁:H₁→S→S) (Ψ:S≃L[ℝ](K→ℂ))
    (r₀ r₁:I≃K) (normal:I→N→ℤ)
    (hExact₀ : ∀a:I→Circle,(χ₀.symm (fun k↦a (r₀.symm k))).val=
      integerTorusHom (fun n i↦normal i n) a)
    (hExact₁ : ∀a:I→Circle,(χ₁.symm (fun k↦a (r₁.symm k))).val=
      integerTorusHom (fun n i↦normal i n) a)
    (hPhase₀ : ∀ (h:H₀)(w:S)(i:K),Ψ (ρ₀ h w) i=(χ₀ h i:ℂ)*Ψ w i)
    (hPhase₁ : ∀ (h:H₁)(w:S)(i:K),Ψ (ρ₁ h w) i=(χ₁ h i:ℂ)*Ψ w i)
    (hAct₀ : ∀ (h:H₀)(w:S),(t,b,w)∈e₀.source→e₀ (t,b,ρ₀ h w)=ψ₀.action h.val (e₀ (t,b,w)))
    (hAct₁ : ∀ (h:H₁)(w:S),(t,b,w)∈e₁.source→e₁ (t,b,ρ₁ h w)=ψ₁.action h.val (e₁ (t,b,w)))
    (c₀ c₁:ℝ) (Q₀ Q₁:S→L[ℝ]S→L[ℝ]ℝ)
    (hRead₀ : ∀w:S,(t,b,w)∈e₀.source→
      μ₀ (e₀ (t,b,w)) (actualStockPeriodExponentialJet (actualBookMarkedDiagonalPeriod normal))=
      c₀+Q₀ w w)
    (hRead₁ : ∀w:S,(t,b,w)∈e₁.source→
      μ₁ (e₁ (t,b,w)) (actualStockPeriodExponentialJet (actualBookMarkedDiagonalPeriod normal))=
      c₁+Q₁ w w)
    (hMomEq : ∀w:S,(t,b,w)∈e₀.source→(t,b,w)∈e₁.source→μ₀ (e₀ (t,b,w))=μ₁ (e₁ (t,b,w))) :
    ∀u v:S,actualChartTensor e₀ η₀.form (t,b,0) (0,0,u) (0,0,v)=
        actualChartTensor e₁ η₁.form (t,b,0) (0,0,u) (0,0,v) := by
  let Γ := actualBookMarkedDiagonalPeriod normal
  let ξ := actualStockPeriodExponentialJet Γ
  let SChart : S→X := fun w↦(t,b,w)
  let U : Set S := SChart ⁻¹' (e₀.source∩e₁.source)
  have hU : IsOpen U := (e₀.open_source.inter e₁.open_source).preimage
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hU0 : (0:S)∈U := ⟨h₀,h₁⟩
  have hc := congrArg (fun f:Dɢ→L[ℝ]ℝ↦f ξ) (hMomEq 0 h₀ h₁)
  change μ₀ (e₀ (t,b,0)) ξ=μ₁ (e₁ (t,b,0)) ξ at hc
  have hc₀ : μ₀ (e₀ (t,b,0)) ξ=c₀ := (hRead₀ 0 h₀).trans (by simp)
  have hc₁ : μ₁ (e₁ (t,b,0)) ξ=c₁ := (hRead₁ 0 h₁).trans (by simp)
  rw [hc₀,hc₁] at hc
  have hQ := actualQuadraticSymmetricPair_eq_of_localDiagonal U hU hU0 Q₀ Q₁
    (fun w hw↦by
      have hw' : (t,b,w)∈e₀.source∩e₁.source := hw
      have h := congrArg (fun f:Dɢ→L[ℝ]ℝ↦f ξ) (hMomEq w hw'.1 hw'.2)
      change μ₀ (e₀ (t,b,w)) ξ=μ₁ (e₁ (t,b,w)) ξ at h
      rw [hRead₀ w hw'.1,hRead₁ w hw'.2,hc] at h
      exact add_left_cancel h)
  have hT₀ := actualNativeStockMarkedCenterSliceTensor ψ₀ η₀ μ₀ hμ₀ e₀ t b h₀
    H₀ χ₀ ρ₀ Ψ Γ hPhase₀ (actualBookMarkedDiagonalPeriod_eq H₀ χ₀ r₀ normal hExact₀)
    hAct₀ c₀ Q₀ hRead₀
  have hT₁ := actualNativeStockMarkedCenterSliceTensor ψ₁ η₁ μ₁ hμ₁ e₁ t b h₁
    H₁ χ₁ ρ₁ Ψ Γ hPhase₁ (actualBookMarkedDiagonalPeriod_eq H₁ χ₁ r₁ normal hExact₁)
    hAct₁ c₁ Q₁ hRead₁
  intro u v
  rw [hT₀,hT₁,hQ]

end CannasHarness.Chapter28ActualBookMarkedTwoSliceTensorComparison
