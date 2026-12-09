import CannasHarness.CodexAIGCUnnumbered24ProductReduction
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! Smooth descent of the literal second moment when the first-stage
projection is equipped with local smooth sections. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option Elab.async false
noncomputable section
open scoped ContDiff Manifold
open Set Function Filter

namespace CannasHarness.Smooth
variable {D₁ G₁ D₂ G₂ E M : Type*}
  [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [FiniteDimensional ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [FiniteDimensional ℝ D₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G₁] [TopologicalSpace G₁] [ChartedSpace D₁ G₁] [LieGroup 𝓘(ℝ, D₁) ∞ G₁]
  [Group G₂] [TopologicalSpace G₂] [ChartedSpace D₂ G₂] [LieGroup 𝓘(ℝ, D₂) ∞ G₂]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ψ₁ : SmoothAction D₁ G₁ E M} {ψ₂ : SmoothAction D₂ G₂ E M}
  {w : SymplecticForm E M} {μ₁ : M → D₁ →L[ℝ] ℝ} {μ₂ : M → D₂ →L[ℝ] ℝ}
  (h₁ : IsMomentMap ψ₁ w μ₁)

local notation "Z" => ProductReductionFirstLevel μ₁
local notation "Q" => ProductReductionFirstQuotient h₁
local notation "π" => productReductionFirstProjection h₁

variable {F₀ F₁ : Type*}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]

/-- The exact residual action is jointly smooth with smooth local right
inverses of the quotient map, smooth projection, and the actual smooth
restriction of the second action to the level. -/
theorem productReductionResidualAction_smooth_of_localSections
    (cZ : ChartedSpace F₀ Z) (cQ : ChartedSpace F₁ Q)
    (hInv₁ : ∀ (g : G₂) (x : M), μ₁ (ψ₂.action g x) = μ₁ x)
    (hcomm : ∀ (a : G₁) (g : G₂) (x : M),
      ψ₁.action a (ψ₂.action g x) = ψ₂.action g (ψ₁.action a x)) :
    letI : ChartedSpace F₀ Z := cZ
    letI : ChartedSpace F₁ Q := cQ
    ContMDiff 𝓘(ℝ,F₀) 𝓘(ℝ,F₁) ∞ π →
    ContMDiff (𝓘(ℝ,D₂).prod 𝓘(ℝ,F₀)) 𝓘(ℝ,F₀) ∞
      (fun gx : G₂ × Z => productReductionResidualOnLevel hInv₁ gx.1 gx.2) →
    (∀ q : Q, ∃ (U : Set Q) (s : Q → Z), IsOpen U ∧ q ∈ U ∧
      ContMDiffOn 𝓘(ℝ,F₁) 𝓘(ℝ,F₀) ∞ s U ∧ (∀ y ∈ U, π (s y) = y)) →
    ContMDiff (𝓘(ℝ,D₂).prod 𝓘(ℝ,F₁)) 𝓘(ℝ,F₁) ∞
      (fun gq : G₂ × Q => productReductionResidualAction h₁ hInv₁ hcomm gq.1 gq.2) := by
  letI : ChartedSpace F₀ Z := cZ
  letI : ChartedSpace F₁ Q := cQ
  intro hπ ha hsec gq
  obtain ⟨U,s,hU,hq,hs,hp⟩ := hsec gq.2
  have hfst : ContMDiffAt (𝓘(ℝ,D₂).prod 𝓘(ℝ,F₁)) 𝓘(ℝ,D₂) ∞
      (Prod.fst : G₂ × Q → G₂) gq := contMDiffAt_fst
  have hsnd : ContMDiffAt (𝓘(ℝ,D₂).prod 𝓘(ℝ,F₁)) 𝓘(ℝ,F₁) ∞
      (Prod.snd : G₂ × Q → Q) gq := contMDiffAt_snd
  have hs' := (hs.contMDiffAt (hU.mem_nhds hq)).comp gq hsnd
  have hpair := hfst.prodMk hs' 
  have smooth := ((hπ.comp ha) (gq.1,s gq.2)).comp gq hpair
  apply smooth.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hU.mem_nhds hq)] with x hx
  change x.2 ∈ U at hx
  rw [← hp x.2 hx, productReductionResidualAction_projection]
  rfl

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.productReductionResidualAction_smooth_of_localSections
