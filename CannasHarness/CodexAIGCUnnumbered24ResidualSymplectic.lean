import CannasHarness.CodexAIGCUnnumbered24BundleSections
import CannasHarness.CodexAIGCUnnumbered24ResidualSmooth
import CannasHarness.CodexAIGCUnnumbered24ResidualForm

/-! §24.3, printed page 149: the actual first-stage residual action
preserves the actual reduced form given the first-stage geometry. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open scoped ContDiff Manifold
open Set Function Filter Topology

namespace CannasHarness.Smooth

variable {D₁ G₁ D₂ G₂ E M : Type*}
  [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [FiniteDimensional ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [FiniteDimensional ℝ D₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G₁] [TopologicalSpace G₁] [ChartedSpace D₁ G₁] [LieGroup 𝓘(ℝ,D₁) ∞ G₁]
  [Group G₂] [TopologicalSpace G₂] [ChartedSpace D₂ G₂] [LieGroup 𝓘(ℝ,D₂) ∞ G₂]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {ψ₁ : SmoothAction D₁ G₁ E M} {ψ₂ : SmoothAction D₂ G₂ E M}
  {w : SymplecticForm E M} {μ₁ : M → D₁ →L[ℝ] ℝ}
  (h₁ : IsMomentMap ψ₁ w μ₁)
  (hInv₁ : ∀ (g : G₂) (x : M), μ₁ (ψ₂.action g x) = μ₁ x)
  (hcomm : ∀ (a : G₁) (g : G₂) (x : M),
    ψ₁.action a (ψ₂.action g x) = ψ₂.action g (ψ₁.action a x))

local notation "Z" => ProductReductionFirstLevel μ₁
local notation "Q" => ProductReductionFirstQuotient h₁
local notation "π" => productReductionFirstProjection h₁

variable {F₀ F₁ : Type*}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]

/-- The literal residual action preserves the reduced form. We use the
principal-bundle witness for the actual projection, the actual reduction
pullback identity, and smoothness of the inclusion and level restriction.
Neither existence of MWM geometry nor the residual moment identity is asserted. -/
theorem productReductionResidualAction_preserves_reducedForm
    (cZ : ChartedSpace F₀ Z) (cQ : ChartedSpace F₁ Q)
    (hψ₂ : ψ₂.IsSymplectic w) :
    letI : ChartedSpace F₀ Z := cZ
    letI : ChartedSpace F₁ Q := cQ
    ∀ (hZ : IsManifold 𝓘(ℝ,F₀) ∞ Z) (hQ : IsManifold 𝓘(ℝ,F₁) ∞ Q),
    letI := hZ
    letI := hQ
    (∃ ψZ : SmoothAction D₁ G₁ F₀ Z, IsPrincipalBundle (F := F₁) ψZ π) →
    ContMDiff 𝓘(ℝ,F₀) 𝓘(ℝ,E) ∞ (Subtype.val : Z → M) →
    ContMDiff (𝓘(ℝ,D₂).prod 𝓘(ℝ,F₀)) 𝓘(ℝ,F₀) ∞
      (fun p : G₂ × Z => productReductionResidualOnLevel hInv₁ p.1 p.2) →
    ∀ ωred : SymplecticForm F₁ Q,
      Form.pullback (E := F₀) (F := F₁) π ωred.form =
        Form.pullback (E := F₀) (F := E) (Subtype.val : Z → M) w.form →
      ∀ g : G₂, Form.pullback (E := F₁) (F := F₁) (productReductionResidualAction h₁ hInv₁ hcomm g) ωred.form =
        ωred.form := by
  letI : ChartedSpace F₀ Z := cZ
  letI : ChartedSpace F₁ Q := cQ
  intro hZ hQ
  letI := hZ
  letI := hQ
  intro hbundle hι hlevel ωred hred g
  obtain ⟨ψZ,hpb⟩ := hbundle
  let a : Z → Z := productReductionResidualOnLevel hInv₁ g
  let b : Q → Q := productReductionResidualAction h₁ hInv₁ hcomm g
  let ι : Z → M := Subtype.val
  let c : M → M := ψ₂.action g
  have hA : ContMDiff 𝓘(ℝ,F₀) 𝓘(ℝ,F₀) ∞ a :=
    hlevel.comp (contMDiff_const.prodMk contMDiff_id)
  have hB : ContMDiff 𝓘(ℝ,F₁) 𝓘(ℝ,F₁) ∞ b :=
    (productReductionResidualAction_smooth_of_localSections h₁ cZ cQ hInv₁ hcomm
      hpb.projection_smooth hlevel hpb.exists_localSmoothSection).comp
        (contMDiff_const.prodMk contMDiff_id)
  have hC : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c :=
    ψ₂.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hc : ι ∘ a = c ∘ ι := rfl
  have hb : b ∘ π = π ∘ a := funext (productReductionResidualAction_projection h₁ hInv₁ hcomm g)
  have hs : ∀ q : Q, ∃ s : Q → Z, MDifferentiableAt 𝓘(ℝ,F₁) 𝓘(ℝ,F₀) s q ∧
      (π ∘ s) =ᶠ[𝓝 q] id := by
    intro q
    obtain ⟨U,s,hU,hq,hsm,hr⟩ := hpb.exists_localSmoothSection q
    refine ⟨s,(hsm.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp),?_⟩
    filter_upwards [hU.mem_nhds hq] with y hy
    exact hr y hy
  have hdA := hA.mdifferentiable (by simp)
  have hdB := hB.mdifferentiable (by simp)
  have hdC := hC.mdifferentiable (by simp)
  have hdι := hι.mdifferentiable (by simp)
  have hw : Form.pullback (E := E) (F := E) c w.form = w.form := hψ₂ g
  have hpA : Form.pullback (E := F₀) (F := F₀) a
      (Form.pullback (E := F₀) (F := E) ι w.form) =
      Form.pullback (E := F₀) (F := E) ι w.form := by
    rw [← ch24_formPullback_comp hdA hdι, hc, ch24_formPullback_comp hdι hdC, hw]
  exact ch24_descendedMap_preserves_reducedForm_of_localSections
    (hpb.projection_smooth.mdifferentiable (by simp)) hdA hdB hs ωred
    (Form.pullback (E := F₀) (F := E) ι w.form) hred hb hpA

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.productReductionResidualAction_preserves_reducedForm
