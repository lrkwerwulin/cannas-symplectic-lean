import CannasHarness.CodexAIGCChapter24NativeStagesTheorem

/-! Cannas §24.3, printed p.149, PDF p.157:b008–b009(a). The natural comparison of the literal staged and direct orbit quotients, product specialization of the Hamiltonian residual action after the first reduction. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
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

local instance stagesResidualProductCharts : ChartedSpace (D₁ × D₂) (G₁ × G₂) :=
  prodChartedSpace D₁ G₁ D₂ G₂

section
variable {ψ : SmoothAction (D₁ × D₂) (G₁ × G₂) E M} {w : SymplecticForm E M}
    {μ : M → (D₁ × D₂) →L[ℝ] ℝ} (h : IsMomentMap ψ w μ)
local notation "h₁" => (firstAction_moment h)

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

local notation "H₀" => EuclideanSpace ℝ (Fin (Module.finrank ℝ Q₀ - Module.finrank ℝ (D₁ × D₂)))
local notation "H₂" => EuclideanSpace ℝ (Fin (Module.finrank ℝ Q₂ - Module.finrank ℝ D₂))

variable [CompactSpace G₁] [T2Space M]


/-- The first quotient carries the actual residual Hamiltonian action and
the descended second component is its moment map. No freeness of the
product on the joint zero level is used for this first-stage result. -/
theorem productReduction_nativeResidualHamiltonian
    (hw : ψ.IsSymplectic w)
    (hf₁ : ∀ z : L, ∀ g : G₁, (firstAction ψ).action g z.val = z.val → g = 1) :
    let hr₁ := momentZero_regular_of_free (firstAction ψ) w (firstMoment μ) h₁ hf₁
    let hw₁ : (firstAction ψ).IsSymplectic w := fun g => hw (g,1)
    letI : ChartedSpace H₁ B := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    letI : IsManifold 𝓘(ℝ,H₁) ∞ B := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    let a := nativeResidualSmoothAction h₁ hf₁ (firstMoment_crossInvariant h) comm
    let w₁ := regularZeroNativeSymplecticForm (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁ hw₁
    a.IsSymplectic w₁ ∧ IsMomentMap a w₁ ν ∧
      ν ∘ π = secondMoment μ ∘ (Subtype.val : L → M) := by
  exact nativeResidualHamiltonian h₁ (secondAction_moment h)
    (fun g => hw (g,1)) (fun g => hw (1,g)) hf₁
    (firstMoment_crossInvariant h) (secondMoment_crossInvariant h) comm

#print axioms productReduction_nativeResidualHamiltonian
end
end CannasHarness.Smooth
