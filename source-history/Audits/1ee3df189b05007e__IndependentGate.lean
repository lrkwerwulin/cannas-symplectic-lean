import CannasHarness.Chapter30ActualCoisotropicNativeMomentFirstJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open Function
open scoped ContDiff Manifold
namespace ActualCoisotropicMomentFirstJetRaw
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualNativeMomentFirstJet

abbrev P₀ := ℝ×ℝ
abbrev P₁ := Fin 2→ℝ

/-- Two genuinely different ambient model types. The original
smooth marked data and the original moment anchor are supplied,
but neither a first jet nor any infinitesimal relation is an input. -/
theorem original_two_distinct_native_hamiltonian_firstJets {D G : Type*}
    [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    (a : SmoothAction D G ℝ ℝ) (b₀ : SmoothAction D G P₀ P₀) (b₁ : SmoothAction D G P₁ P₁)
    (f : ℝ→P₀) (g : ℝ→P₁)
    (hf : CannasHarness.Smooth.IsSmoothEmbedding (E:=P₀) (F:=ℝ) f)
    (hg : CannasHarness.Smooth.IsSmoothEmbedding (E:=P₁) (F:=ℝ) g)
    (he₀ : ∀ h z, f (a.action h z) = b₀.action h (f z))
    (he₁ : ∀ h z, g (a.action h z) = b₁.action h (g z))
    (ω₀ : SymplecticForm P₀ P₀) (ω₁ : SymplecticForm P₁ P₁)
    (hs₀ : b₀.IsSymplectic ω₀) (hs₁ : b₁.IsSymplectic ω₁)
    (μ₀ : P₀→D→L[ℝ]ℝ) (μ₁ : P₁→D→L[ℝ]ℝ)
    (hm₀ : IsMomentMap b₀ ω₀ μ₀) (hm₁ : IsMomentMap b₁ ω₁ μ₁)
    (hForm : Form.pullback (E:=ℝ) (F:=P₀) f ω₀.form = Form.pullback (E:=ℝ) (F:=P₁) g ω₁.form)
    (hAnchor : ∀ z, μ₀ (f z) = μ₁ (g z))
    (z : ℝ)
    (hCo : ∀ v : P₀, (∀ t : ℝ, Form.eval₂ ω₀.form (f z) v (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,P₀) f z t) = 0) →
      ∃ t : ℝ, mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,P₀) f z t = v) :
    ∃ L : P₀≃L[ℝ]P₁,
      (mfderiv 𝓘(ℝ,P₁) 𝓘(ℝ,D→L[ℝ]ℝ) μ₁ (g z) : P₁→L[ℝ](D→L[ℝ]ℝ)).comp L.toContinuousLinearMap =
        (mfderiv 𝓘(ℝ,P₀) 𝓘(ℝ,D→L[ℝ]ℝ) μ₀ (f z) : P₀→L[ℝ](D→L[ℝ]ℝ)) ∧
      μ₀ (f z) = μ₁ (g z) ∧
      (∀ (X : TangentSpace 𝓘(ℝ,D) (1:G)) (v : P₀),
        (mfderiv 𝓘(ℝ,P₁) 𝓘(ℝ,ℝ) (fun y ↦ μ₁ y X) (g z) : P₁→L[ℝ]ℝ) (L v) =
        (mfderiv 𝓘(ℝ,P₀) 𝓘(ℝ,ℝ) (fun x ↦ μ₀ x X) (f z) : P₀→L[ℝ]ℝ) v) ∧
      (∀ X : TangentSpace 𝓘(ℝ,D) (1:G), L (b₀.fundamental X (f z)) = b₁.fundamental X (g z)) ∧
      (∀ t : ℝ, L (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,P₀) f z t) = mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,P₁) g z t) ∧
      (∀ v w : P₀, Form.eval₂ ω₁.form (g z) (L v) (L w) = Form.eval₂ ω₀.form (f z) v w) ∧
      ∀ (h : a.stabilizer z) (v : P₀),
        L (mfderiv 𝓘(ℝ,P₀) 𝓘(ℝ,P₀) (b₀.action h.val) (f z) v) =
          mfderiv 𝓘(ℝ,P₁) 𝓘(ℝ,P₁) (b₁.action h.val) (g z) (L v) := by
  have hr : Module.finrank ℝ P₀ = Module.finrank ℝ P₁ := by
    simp [P₀,P₁,Module.finrank_prod]
  obtain ⟨L,hmark,hform,hstab,horbit,hvalue,hd,hcomponent⟩ :=
    exists_actual_original_coisotropic_momentMatched_firstJet
      a b₀ b₁ f g hf hg he₀ he₁ ω₀ ω₁ hs₀ hs₁ hForm μ₀ μ₁ hm₀ hm₁ (funext hAnchor) z hCo hr
  exact ⟨L,hd,hvalue,hcomponent,horbit,hmark,hform,hstab⟩

def rawRealDualSlope : ℝ→L[ℝ](ℝ→L[ℝ]ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)

/-- Concrete nonzero slope with the actual native derivative and
actual parameter evaluation, not a schematic extensional test. -/
theorem real_actor_dual_component_slope (p X v : ℝ) :
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun x : ℝ ↦ rawRealDualSlope x X) p : ℝ→L[ℝ]ℝ) v = v*X := by
  have hD : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ→L[ℝ]ℝ)
      (fun x : ℝ ↦ rawRealDualSlope x) p rawRealDualSlope := rawRealDualSlope.hasMFDerivAt
  have h := actual_nativeLieDual_momentComponent_mfderiv
    (fun x : ℝ ↦ rawRealDualSlope x) p hD.mdifferentiableAt X v
  exact h.trans (congrArg (fun J : ℝ→L[ℝ](ℝ→L[ℝ]ℝ) ↦ J v X) hD.mfderiv)

#print axioms original_two_distinct_native_hamiltonian_firstJets
#print axioms real_actor_dual_component_slope
end ActualCoisotropicMomentFirstJetRaw
