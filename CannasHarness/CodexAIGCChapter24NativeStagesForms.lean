import CannasHarness.CodexAIGCChapter24NativeStagesForward

/-! Cannas §24.3, printed p.149, PDF p.157:b009(b). The natural comparison of the literal staged and direct orbit quotients, compatibility of native reduced forms. -/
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

local instance stagesFormsProductCharts : ChartedSpace (D₁ × D₂) (G₁ × G₂) :=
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

theorem stagedOrbitHomeomorph_pullback_reducedForm_of_nativeOrbitData
    (hr₀ : ∀ z : Z, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,(D₁ × D₂) →L[ℝ] ℝ) μ z.val))
    (hf₀ : ∀ z : Z, ∀ g : G₁ × G₂, ψ.action g z.val = z.val → g = 1)
    (hr₁ : ∀ z : L, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D₁ →L[ℝ] ℝ) (firstMoment μ) z.val))
    (hf₁ : ∀ z : L, ∀ g : G₁, (firstAction ψ).action g z.val = z.val → g = 1)
    (hw₀ : ψ.IsSymplectic w) (hw₁ : (firstAction ψ).IsSymplectic w) :
    letI : LieGroup 𝓘(ℝ,D₁ × D₂) ∞ (G₁ × G₂) := by
      rw [modelWithCornersSelf_prod]
      exact Prod.instLieGroup
    letI : MulAction (G₁ × G₂) Z := zeroLevelAction h
    letI : MulAction G₁ L := zeroLevelAction h₁
    letI : MulAction G₂ S := stagedZeroLevelAction h h₁
    letI : ChartedSpace H₁ B := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    letI : ChartedSpace H₁ (Quotient (MulAction.orbitRel G₁ L)) := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    letI : IsManifold 𝓘(ℝ,H₁) ∞ B := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    letI : IsManifold 𝓘(ℝ,H₁) ∞ (Quotient (MulAction.orbitRel G₁ L)) := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    ∀ (hn : ContMDiff 𝓘(ℝ,H₁) 𝓘(ℝ,D₂ →L[ℝ] ℝ) ∞ ν)
      (hr₂ : ∀ b : S, Surjective (mfderiv 𝓘(ℝ,H₁) 𝓘(ℝ,D₂ →L[ℝ] ℝ) ν b.val)),
    letI := regularFiberChartedSpace ν 0 hn hr₂
    ∀ (d : ∀ b : Quotient T, NativeOrbitChartData D₂ G₂ Q₂ S H₂ b),
    letI : ChartedSpace H₀ (Quotient R) := regularZeroNativeQuotientChartedSpace ψ w μ h hr₀ hf₀
    letI : IsManifold 𝓘(ℝ,H₀) ∞ (Quotient R) := regularZeroNativeQuotientIsManifold ψ w μ h hr₀ hf₀
    letI := nativeOrbitQuotientChartedSpace d
    ∀ (ω₂ : Form H₂ (Quotient T) 2),
    Form.pullback (E := Q₂) (Quotient.mk T) ω₂ =
      Form.pullback (Subtype.val : S → B)
        (regularZeroNativeSymplecticForm (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁ hw₁).form →
    Form.pullback (E := H₀) (stagedOrbitHomeomorph h h₁ : Quotient R → Quotient T) ω₂ =
      (regularZeroNativeSymplecticForm ψ w μ h hr₀ hf₀ hw₀).form := by
  letI : LieGroup 𝓘(ℝ,D₁ × D₂) ∞ (G₁ × G₂) := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup
  letI : MulAction (G₁ × G₂) Z := zeroLevelAction h
  letI : MulAction G₁ L := zeroLevelAction h₁
  letI : MulAction G₂ S := stagedZeroLevelAction h h₁
  letI : ChartedSpace H₁ B := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  letI : ChartedSpace H₁ (Quotient (MulAction.orbitRel G₁ L)) := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  letI : IsManifold 𝓘(ℝ,H₁) ∞ B := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  letI : IsManifold 𝓘(ℝ,H₁) ∞ (Quotient (MulAction.orbitRel G₁ L)) := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  intro hn hr₂
  letI := regularFiberChartedSpace ν 0 hn hr₂
  intro d
  letI := regularFiberChartedSpace μ 0 h.smooth hr₀
  letI : ChartedSpace H₀ (Quotient R) := regularZeroNativeQuotientChartedSpace ψ w μ h hr₀ hf₀
  letI : IsManifold 𝓘(ℝ,H₀) ∞ (Quotient R) := regularZeroNativeQuotientIsManifold ψ w μ h hr₀ hf₀
  letI := nativeOrbitQuotientChartedSpace d
  intro ω₂ hω₂
  letI := regularFiberChartedSpace (firstMoment μ) 0 h₁.smooth hr₁
  let j : Z → L := fun z => ⟨z.val, ((productMoment_eq_zero_iff μ z.val).1 z.property).1⟩
  let ι₀ : Z → M := Subtype.val
  let ι₁ : L → M := Subtype.val
  let ι₂ : S → B := Subtype.val
  let π₀ : Z → Quotient R := Quotient.mk R
  let π₂ : S → Quotient T := Quotient.mk T
  let k := stagedLevelProjection h h₁
  let C : Quotient R → Quotient T := stagedOrbitHomeomorph h h₁
  let ω₀ := (regularZeroNativeSymplecticForm ψ w μ h hr₀ hf₀ hw₀).form
  let ω₁ := (regularZeroNativeSymplecticForm (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁ hw₁).form
  have hi₀ := regularFiberInclusion_contMDiff μ 0 h.smooth hr₀
  have hi₁ := regularFiberInclusion_contMDiff (firstMoment μ) 0 h₁.smooth hr₁
  have hi₂ := regularFiberInclusion_contMDiff ν 0 hn hr₂
  have hj : ContMDiff 𝓘(ℝ,Q₀) 𝓘(ℝ,Q₁) ∞ j :=
    regularFiber_contMDiff_of_val (firstMoment μ) 0 h₁.smooth hr₁ j hi₀
  have hp₁ : ContMDiff 𝓘(ℝ,Q₁) 𝓘(ℝ,H₁) ∞ π :=
    regularZeroNativeQuotientProjection_contMDiff (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  have hg := stagedOrbitHomeomorph_contMDiff_of_nativeOrbitData h h₁ hr₀ hf₀ hr₁ hf₁ hn hr₂ d
  have hk := stagedLevelProjection_contMDiff h h₁ hr₀ hr₁ hf₁ hn hr₂
  have hp₀ := regularZeroNativeQuotientProjection_contMDiff ψ w μ h hr₀ hf₀
  have hp₂ := nativeOrbitQuotientProjection_contMDiff d
  have hd := nativeOrbitQuotientProjection_differential_surjective
    (regularZeroNativeOrbitData ψ w μ h hr₀ hf₀)
  have hω₁ : Form.pullback (E := Q₁) π ω₁ = Form.pullback ι₁ w.form :=
    regularZeroNativeSymplecticForm_pullback (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁ hw₁
  have hω₀ : Form.pullback π₀ ω₀ = Form.pullback ι₀ w.form :=
    regularZeroNativeSymplecticForm_pullback ψ w μ h hr₀ hf₀ hw₀
  apply ch24_formPullback_injective (f := π₀) Quotient.mk_surjective hd
  calc
    Form.pullback π₀ (Form.pullback C ω₂) =
        Form.pullback (C ∘ π₀) ω₂ := (ch24_formPullback_comp (hp₀.mdifferentiable (by simp)) (hg.mdifferentiable (by simp)) _).symm
    _ = Form.pullback (π₂ ∘ k) ω₂ := rfl
    _ = Form.pullback k (Form.pullback π₂ ω₂) :=
      ch24_formPullback_comp (hk.mdifferentiable (by simp)) (hp₂.mdifferentiable (by simp)) _
    _ = Form.pullback k (Form.pullback ι₂ ω₁) := by rw [hω₂]
    _ = Form.pullback (ι₂ ∘ k) ω₁ :=
      (ch24_formPullback_comp (hk.mdifferentiable (by simp)) (hi₂.mdifferentiable (by simp)) _).symm
    _ = Form.pullback (π ∘ j) ω₁ := rfl
    _ = Form.pullback j (Form.pullback π ω₁) :=
      ch24_formPullback_comp (hj.mdifferentiable (by simp)) (hp₁.mdifferentiable (by simp)) _
    _ = Form.pullback j (Form.pullback ι₁ w.form) := by rw [hω₁]
    _ = Form.pullback (ι₁ ∘ j) w.form :=
      (ch24_formPullback_comp (hj.mdifferentiable (by simp)) (hi₁.mdifferentiable (by simp)) _).symm
    _ = Form.pullback π₀ ω₀ := hω₀.symm

#print axioms stagedOrbitHomeomorph_pullback_reducedForm_of_nativeOrbitData
end
end CannasHarness.Smooth
