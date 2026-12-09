import CannasHarness.CodexAIGCChapter24NativeStagesForms

/-! Cannas §24.3, printed p.149, PDF p.157:b009(b). The natural comparison of the literal staged and direct orbit quotients, existence of the compatible second-stage orbit data and reduced form. -/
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

local instance stagesExistenceProductCharts : ChartedSpace (D₁ × D₂) (G₁ × G₂) :=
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

/-- The actual V198 staged residual action admits the native reduction
atlas and reduced form under the printed freeness assumptions. -/
theorem stagedNativeSecondReduction_exists
    (hf₀ : ∀ z : Z, ∀ g : G₁ × G₂, ψ.action g z.val = z.val → g = 1)
    (hr₁ : ∀ z : L, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D₁ →L[ℝ] ℝ) (firstMoment μ) z.val))
    (hf₁ : ∀ z : L, ∀ g : G₁, (firstAction ψ).action g z.val = z.val → g = 1)
    (hw : ψ.IsSymplectic w) :
    letI : MulAction G₁ L := zeroLevelAction h₁
    letI : MulAction G₂ S := stagedZeroLevelAction h h₁
    letI : ChartedSpace H₁ B := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    letI : ChartedSpace H₁ (Quotient (MulAction.orbitRel G₁ L)) := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    letI : IsManifold 𝓘(ℝ,H₁) ∞ B := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    letI : IsManifold 𝓘(ℝ,H₁) ∞ (Quotient (MulAction.orbitRel G₁ L)) := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    ∀ (hw₁ : (firstAction ψ).IsSymplectic w),
    ∃ (hn : ContMDiff 𝓘(ℝ,H₁) 𝓘(ℝ,D₂ →L[ℝ] ℝ) ∞ ν)
      (hr₂ : ∀ b : S, Surjective (mfderiv 𝓘(ℝ,H₁) 𝓘(ℝ,D₂ →L[ℝ] ℝ) ν b.val)),
    letI := regularFiberChartedSpace ν 0 hn hr₂
    ∃ (d : ∀ b : Quotient T, NativeOrbitChartData D₂ G₂ Q₂ S H₂ b),
    letI := nativeOrbitQuotientChartedSpace d
    letI := nativeOrbitQuotientIsManifold d
    ∃ (ω₂ : SymplecticForm H₂ (Quotient T)),
      Form.pullback (E := Q₂) (Quotient.mk T) ω₂.form =
      Form.pullback (Subtype.val : S → B)
        (regularZeroNativeSymplecticForm (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁ hw₁).form := by
  letI : MulAction G₁ L := zeroLevelAction h₁
  letI : MulAction G₂ S := stagedZeroLevelAction h h₁
  letI : ChartedSpace H₁ B := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  letI : ChartedSpace H₁ (Quotient (MulAction.orbitRel G₁ L)) := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  letI : IsManifold 𝓘(ℝ,H₁) ∞ B := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  letI : IsManifold 𝓘(ℝ,H₁) ∞ (Quotient (MulAction.orbitRel G₁ L)) := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  intro hw₁
  have hw₂ : (secondAction ψ).IsSymplectic w := fun g => hw (1,g)
  let a : SmoothAction D₂ G₂ H₁ B :=
    nativeResidualSmoothAction h₁ hf₁ (firstMoment_crossInvariant h) comm
  let w₁ : SymplecticForm H₁ B :=
    regularZeroNativeSymplecticForm (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁ hw₁
  have HH : a.IsSymplectic w₁ ∧ IsMomentMap a w₁ ν :=
    ⟨(nativeResidualHamiltonian h₁ (secondAction_moment h) hw₁ hw₂ hf₁
      (firstMoment_crossInvariant h) (secondMoment_crossInvariant h) comm).1,
      (nativeResidualHamiltonian h₁ (secondAction_moment h) hw₁ hw₂ hf₁
      (firstMoment_crossInvariant h) (secondMoment_crossInvariant h) comm).2.1⟩
  have hf₂ : ∀ p : S, ∀ g : G₂, a.action g p.val = p.val → g = 1 :=
    fun p g hg => productReduction_residual_free_at_zero h h₁ (fun z hz => hf₀ ⟨z,hz⟩)
      p.val p.property g hg
  have hr₂ := momentZero_regular_of_free a w₁ ν HH.2 hf₂
  letI := regularFiberChartedSpace (firstMoment μ) 0 h₁.smooth hr₁
  letI : ContinuousSMul G₁ L := ⟨(regularZeroSmoothAction (firstAction ψ) w
    (firstMoment μ) h₁ hr₁).smooth.continuous⟩
  letI : ProperSMul G₁ L := compactAction_proper
  letI : T2Space (Quotient (MulAction.orbitRel G₁ L)) := inferInstance
  letI : T2Space B := ‹T2Space (Quotient (MulAction.orbitRel G₁ L))›
  refine ⟨HH.2.smooth,hr₂,?_⟩
  refine ⟨regularZeroNativeOrbitData a w₁ ν HH.2 hr₂ hf₂,?_⟩
  exact ⟨regularZeroNativeSymplecticForm a w₁ ν HH.2 hr₂ hf₂ HH.1,
    regularZeroNativeSymplecticForm_pullback a w₁ ν HH.2 hr₂ hf₂ HH.1⟩

#print axioms stagedNativeSecondReduction_exists
end
end CannasHarness.Smooth
