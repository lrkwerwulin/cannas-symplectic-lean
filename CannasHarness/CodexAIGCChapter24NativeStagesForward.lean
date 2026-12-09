import CannasHarness.CodexAIGCChapter24NativeStagesSmooth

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
  prodChartedSpace D₁ G₁ D₂ G₂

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

local notation "H₀" => EuclideanSpace ℝ (Fin (Module.finrank ℝ Q₀ - Module.finrank ℝ (D₁ × D₂)))
local notation "H₂" => EuclideanSpace ℝ (Fin (Module.finrank ℝ Q₂ - Module.finrank ℝ D₂))

variable [CompactSpace G₁] [CompactSpace G₂] [T2Space M]

/-- The canonical staged comparison is smooth forward for the installed
direct quotient and any genuine native saturated slice charts on the
second-stage level, using the exact residual action. -/
theorem stagedOrbitHomeomorph_contMDiff_of_nativeOrbitData
    (hr₀ : ∀ z : Z, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,(D₁ × D₂) →L[ℝ] ℝ) μ z.val))
    (hf₀ : ∀ z : Z, ∀ g : G₁ × G₂, ψ.action g z.val = z.val → g = 1)
    (hr₁ : ∀ z : L, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D₁ →L[ℝ] ℝ) (firstMoment μ) z.val))
    (hf₁ : ∀ z : L, ∀ g : G₁, (firstAction ψ).action g z.val = z.val → g = 1) :
    letI : LieGroup 𝓘(ℝ,D₁ × D₂) ∞ (G₁ × G₂) := by
      rw [modelWithCornersSelf_prod]
      exact Prod.instLieGroup
    letI : MulAction (G₁ × G₂) Z := zeroLevelAction h
    letI : MulAction G₂ S := stagedZeroLevelAction h h₁
    letI : ChartedSpace H₁ B := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    letI : IsManifold 𝓘(ℝ,H₁) ∞ B := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    ∀ (hn : ContMDiff 𝓘(ℝ,H₁) 𝓘(ℝ,D₂ →L[ℝ] ℝ) ∞ ν)
      (hr₂ : ∀ b : S, Surjective (mfderiv 𝓘(ℝ,H₁) 𝓘(ℝ,D₂ →L[ℝ] ℝ) ν b.val)),
    letI := regularFiberChartedSpace ν 0 hn hr₂
    ∀ (d : ∀ b : Quotient T, NativeOrbitChartData D₂ G₂ Q₂ S H₂ b),
    letI : ChartedSpace H₀ (Quotient R) := regularZeroNativeQuotientChartedSpace ψ w μ h hr₀ hf₀
    letI := nativeOrbitQuotientChartedSpace d
    ContMDiff 𝓘(ℝ,H₀) 𝓘(ℝ,H₂) ∞ (stagedOrbitHomeomorph h h₁ : Quotient R → Quotient T) := by
  letI : LieGroup 𝓘(ℝ,D₁ × D₂) ∞ (G₁ × G₂) := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup
  letI : MulAction (G₁ × G₂) Z := zeroLevelAction h
  letI : MulAction G₂ S := stagedZeroLevelAction h h₁
  letI : ChartedSpace H₁ B := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  letI : IsManifold 𝓘(ℝ,H₁) ∞ B := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  intro hn hr₂
  letI := regularFiberChartedSpace ν 0 hn hr₂
  intro d
  letI := regularFiberChartedSpace μ 0 h.smooth hr₀
  letI : ChartedSpace H₀ (Quotient R) := regularZeroNativeQuotientChartedSpace ψ w μ h hr₀ hf₀
  letI := nativeOrbitQuotientChartedSpace d
  apply productReduction_contMDiff_of_localSections (E := Q₀) (F := H₀) (E' := H₂) (Quotient.mk R)
  · change ContMDiff 𝓘(ℝ,Q₀) 𝓘(ℝ,H₂) ∞
      ((Quotient.mk T) ∘ stagedLevelProjection h h₁)
    exact (nativeOrbitQuotientProjection_contMDiff d).comp
      (stagedLevelProjection_contMDiff h h₁ hr₀ hr₁ hf₁ hn hr₂)
  · intro b
    obtain ⟨U,s,hU,hb,hs,hπ,_⟩ := exists_nativeOrbitQuotientSmoothSection
      (regularZeroNativeOrbitData ψ w μ h hr₀ hf₀) b
    exact ⟨U,s,hU,hb,hs,hπ⟩

#print axioms stagedOrbitHomeomorph_contMDiff_of_nativeOrbitData
end
end CannasHarness.Smooth
