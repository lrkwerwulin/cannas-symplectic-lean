import CannasHarness.CodexAIGCChapter24NativeStagesExistence
import CannasHarness.CodexAIGCChapter24NativeStagesInverse

/-! Cannas §24.3, printed p.149, PDF p.157:b009(b). The natural comparison of the literal staged and direct orbit quotients, canonical symplectomorphism for reduction in stages. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6000000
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

local instance stagesTheoremProductCharts : ChartedSpace (D₁ × D₂) (G₁ × G₂) :=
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

variable [CompactSpace G₁] [CompactSpace G₂] [T2Space M]

theorem stagedReduction_native
    (hw : ψ.IsSymplectic w)
    (hf₀ : ∀ z : Z, ∀ g : G₁ × G₂, ψ.action g z.val = z.val → g = 1)
    (hf₁ : ∀ z : L, ∀ g : G₁, (firstAction ψ).action g z.val = z.val → g = 1) :
    letI : LieGroup 𝓘(ℝ,D₁ × D₂) ∞ (G₁ × G₂) := by
      rw [modelWithCornersSelf_prod]
      exact Prod.instLieGroup
    let hr₀ := momentZero_regular_of_free ψ w μ h hf₀
    let hr₁ := momentZero_regular_of_free (firstAction ψ) w (firstMoment μ) h₁ hf₁
    let hw₁ : (firstAction ψ).IsSymplectic w := fun g => hw (g,1)
    letI : MulAction (G₁ × G₂) Z := zeroLevelAction h
    letI : MulAction G₁ L := zeroLevelAction h₁
    letI : MulAction G₂ S := stagedZeroLevelAction h h₁
    letI : ChartedSpace H₁ B := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    letI : ChartedSpace H₁ (Quotient (MulAction.orbitRel G₁ L)) := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    letI : IsManifold 𝓘(ℝ,H₁) ∞ B := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    letI : IsManifold 𝓘(ℝ,H₁) ∞ (Quotient (MulAction.orbitRel G₁ L)) := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    ∃ (hn : ContMDiff 𝓘(ℝ,H₁) 𝓘(ℝ,D₂ →L[ℝ] ℝ) ∞ ν)
      (hr₂ : ∀ b : S, Surjective (mfderiv 𝓘(ℝ,H₁) 𝓘(ℝ,D₂ →L[ℝ] ℝ) ν b.val)),
    letI := regularFiberChartedSpace ν 0 hn hr₂
    ∃ (d : ∀ b : Quotient T, NativeOrbitChartData D₂ G₂ Q₂ S H₂ b),
    letI : ChartedSpace H₀ (Quotient R) := regularZeroNativeQuotientChartedSpace ψ w μ h hr₀ hf₀
    letI : IsManifold 𝓘(ℝ,H₀) ∞ (Quotient R) := regularZeroNativeQuotientIsManifold ψ w μ h hr₀ hf₀
    letI := nativeOrbitQuotientChartedSpace d
    letI := nativeOrbitQuotientIsManifold d
    ∃ (ω₂ : SymplecticForm H₂ (Quotient T)),
      Form.pullback (E := Q₂) (Quotient.mk T) ω₂.form =
        Form.pullback (Subtype.val : S → B)
          (regularZeroNativeSymplecticForm (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁ hw₁).form ∧
      ContMDiff 𝓘(ℝ,H₀) 𝓘(ℝ,H₂) ∞ (stagedOrbitHomeomorph h h₁ : Quotient R → Quotient T) ∧
      ContMDiff 𝓘(ℝ,H₂) 𝓘(ℝ,H₀) ∞ ((stagedOrbitHomeomorph h h₁).symm : Quotient T → Quotient R) ∧
      Form.pullback (E := H₀) (stagedOrbitHomeomorph h h₁ : Quotient R → Quotient T) ω₂.form =
        (regularZeroNativeSymplecticForm ψ w μ h hr₀ hf₀ hw).form := by
  letI : LieGroup 𝓘(ℝ,D₁ × D₂) ∞ (G₁ × G₂) := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup
  let hr₀ := momentZero_regular_of_free ψ w μ h hf₀
  let hr₁ := momentZero_regular_of_free (firstAction ψ) w (firstMoment μ) h₁ hf₁
  let hw₁ : (firstAction ψ).IsSymplectic w := fun g => hw (g,1)
  letI : MulAction (G₁ × G₂) Z := zeroLevelAction h
  letI : MulAction G₁ L := zeroLevelAction h₁
  letI : MulAction G₂ S := stagedZeroLevelAction h h₁
  letI : ChartedSpace H₁ B := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  letI : ChartedSpace H₁ (Quotient (MulAction.orbitRel G₁ L)) := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  letI : IsManifold 𝓘(ℝ,H₁) ∞ B := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  letI : IsManifold 𝓘(ℝ,H₁) ∞ (Quotient (MulAction.orbitRel G₁ L)) := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  obtain ⟨hn,hr₂,d,ω₂,heq⟩ := stagedNativeSecondReduction_exists h h₁ hf₀ hr₁ hf₁ hw hw₁
  letI := regularFiberChartedSpace ν 0 hn hr₂
  letI : ChartedSpace H₂ (Quotient T) := nativeOrbitQuotientChartedSpace d
  letI : IsManifold 𝓘(ℝ,H₂) ∞ (Quotient T) := nativeOrbitQuotientIsManifold d
  exact ⟨hn,hr₂,d,ω₂,heq,
    stagedOrbitHomeomorph_contMDiff_of_nativeOrbitData h h₁ hr₀ hf₀ hr₁ hf₁ hn hr₂ d,
    stagedOrbitHomeomorph_symm_contMDiff_of_nativeOrbitData h h₁ hr₀ hf₀ hr₁ hf₁ hn hr₂ d,
    stagedOrbitHomeomorph_pullback_reducedForm_of_nativeOrbitData h h₁ hr₀ hf₀ hr₁ hf₁ hw hw₁ hn hr₂ d ω₂.form heq⟩

#print axioms stagedReduction_native
end
end CannasHarness.Smooth
