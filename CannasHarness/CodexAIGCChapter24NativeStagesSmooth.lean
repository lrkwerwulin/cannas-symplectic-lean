import CannasHarness.CodexAIGCChapter24NativeStagesTopology
import CannasHarness.CodexAIGCChapter23NativeResidualHamiltonian

/-! Cannas §24.3, printed p.149, PDF p.157:b009(b). The natural comparison of the literal staged and direct orbit quotients, first smooth comparison direction in native regular-level atlases. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff

namespace CannasHarness.Smooth
open Ch24ProductMoment

variable {D₁ G₁ D₂ G₂ E M : Type*}
  [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [FiniteDimensional ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [FiniteDimensional ℝ D₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G₁] [TopologicalSpace G₁] [ChartedSpace D₁ G₁] [LieGroup 𝓘(ℝ,D₁) ∞ G₁]
  [Group G₂] [TopologicalSpace G₂] [ChartedSpace D₂ G₂] [LieGroup 𝓘(ℝ,D₂) ∞ G₂]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local instance : ChartedSpace (D₁ × D₂) (G₁ × G₂) :=
  (inferInstance : ChartedSpace (ModelProd D₁ D₂) (G₁ × G₂))

section
variable {ψ : SmoothAction (D₁ × D₂) (G₁ × G₂) E M} {w : SymplecticForm E M}
    {μ : M → (D₁ × D₂) →L[ℝ] ℝ} (h : IsMomentMap ψ w μ)
    (h₁ : IsMomentMap (firstAction ψ) w (firstMoment μ))

local notation "B" => ProductReductionFirstQuotient h₁
local notation "ν" => productReductionSecondMoment h₁ (secondMoment_crossInvariant h)
local notation "Z" => {p : M // μ p = 0}
local notation "S" => {b : B // ν b = 0}
local notation "comm" => (fun a b p => (factorActions_commute ψ a b p).symm)
local notation "A" => productReductionResidualMulAction h₁ (firstMoment_crossInvariant h) comm

open Ch23MomentImage Ch23ProperSlice
open Set Topology Function

local notation "L" => ProductReductionFirstLevel (firstMoment μ)
local notation "π" => productReductionFirstProjection h₁
local notation "Q₀" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E -
  Module.finrank ℝ ((D₁ × D₂) →L[ℝ] ℝ)))
local notation "Q₁" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E -
  Module.finrank ℝ (D₁ →L[ℝ] ℝ)))
local notation "H₁" => EuclideanSpace ℝ (Fin (Module.finrank ℝ Q₁ - Module.finrank ℝ D₁))
local notation "Q₂" => EuclideanSpace ℝ (Fin (Module.finrank ℝ H₁ -
  Module.finrank ℝ (D₂ →L[ℝ] ℝ)))
local notation "R" => MulAction.orbitRel (G₁ × G₂) Z
local notation "T" => MulAction.orbitRel G₂ S

variable [CompactSpace G₁] [T2Space M]
/-- Projection between the actual regular direct and second levels is smooth
in the installed atlases, once the residual level is regular. -/
theorem stagedLevelProjection_contMDiff
    (hr₀ : ∀ z : Z, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,(D₁ × D₂) →L[ℝ] ℝ) μ z.val))
    (hr₁ : ∀ z : L, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D₁ →L[ℝ] ℝ) (firstMoment μ) z.val))
    (hf₁ : ∀ z : L, ∀ g : G₁, (firstAction ψ).action g z.val = z.val → g = 1) :
    letI : ChartedSpace Q₀ Z := regularFiberChartedSpace μ 0 h.smooth hr₀
    letI : ChartedSpace H₁ B := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    letI : IsManifold 𝓘(ℝ,H₁) ∞ B := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    ∀ (hn : ContMDiff 𝓘(ℝ,H₁) 𝓘(ℝ,D₂ →L[ℝ] ℝ) ∞ ν)
      (hr₂ : ∀ b : S, Surjective (mfderiv 𝓘(ℝ,H₁) 𝓘(ℝ,D₂ →L[ℝ] ℝ) ν b.val)),
    letI := regularFiberChartedSpace ν 0 hn hr₂
    ContMDiff 𝓘(ℝ,Q₀) 𝓘(ℝ,Q₂) ∞ (stagedLevelProjection h h₁) := by
  letI : ChartedSpace Q₀ Z := regularFiberChartedSpace μ 0 h.smooth hr₀
  letI : ChartedSpace H₁ B := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  letI : IsManifold 𝓘(ℝ,H₁) ∞ B := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  intro hn hr₂
  letI := regularFiberChartedSpace ν 0 hn hr₂
  apply regularFiber_contMDiff_of_val ν 0 hn hr₂
  letI := regularFiberChartedSpace (firstMoment μ) 0 h₁.smooth hr₁
  let j : Z → L := fun z => ⟨z.val, ((productMoment_eq_zero_iff μ z.val).1 z.property).1⟩
  have hj : ContMDiff 𝓘(ℝ,Q₀) 𝓘(ℝ,Q₁) ∞ j :=
    regularFiber_contMDiff_of_val (firstMoment μ) 0 h₁.smooth hr₁ j
      (regularFiberInclusion_contMDiff μ 0 h.smooth hr₀)
  have hp : ContMDiff 𝓘(ℝ,Q₁) 𝓘(ℝ,H₁) ∞ π :=
    regularZeroNativeQuotientProjection_contMDiff (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  exact hp.comp hj

#print axioms stagedLevelProjection_contMDiff
end
end CannasHarness.Smooth
