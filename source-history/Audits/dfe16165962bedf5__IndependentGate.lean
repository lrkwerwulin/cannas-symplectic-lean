import CannasHarness.Chapter30ActualOriginalEquivariantSymplecticFirstJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Function Bundle Topology
open scoped ContDiff Manifold
namespace ActualOriginalCoisotropicFirstJetRAW
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualMarkedBundles

abbrev E₀ := ℝ×ℝ
abbrev E₁ := Fin 2→ℝ
local notation "IZ" => 𝓘(ℝ,ℝ)
local notation "I0" => 𝓘(ℝ,E₀)
local notation "I1" => 𝓘(ℝ,E₁)

/-- Actual noncompact common base and different ambient model
types. All g act on an actual moving marked point. No supplied
tangent comparison, tangent lift, or average is an input. -/
theorem literal_original_coisotropic_symplectic_firstJet
    {D G : Type} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G]
    [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G] [T2Space G]
    (a : SmoothAction D G ℝ ℝ) (b₀ : SmoothAction D G E₀ E₀) (b₁ : SmoothAction D G E₁ E₁)
    (i₀ : C^∞⟮IZ,ℝ;I0,E₀⟯) (i₁ : C^∞⟮IZ,ℝ;I1,E₁⟯)
    (hi₀ : IsSmoothEmbedding (E:=E₀) (F:=ℝ) (i₀ : ℝ→E₀))
    (hi₁ : IsSmoothEmbedding (E:=E₁) (F:=ℝ) (i₁ : ℝ→E₁))
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (ω₀ : SymplecticForm E₀ E₀) (ω₁ : SymplecticForm E₁ E₁)
    (hω₀ : b₀.IsSymplectic ω₀) (hω₁ : b₁.IsSymplectic ω₁)
    (hCommon : Form.pullback (E:=ℝ) (F:=E₀) i₀ ω₀.form = Form.pullback (E:=ℝ) (F:=E₁) i₁ ω₁.form)
    (hc : ∀ (z : ℝ) (v : E₀),
      (∀ w : ℝ, Form.eval₂ ω₀.form (i₀ z) v ((mfderiv IZ I0 i₀ z : ℝ→L[ℝ]E₀) w) = 0) →
        ∃ w : ℝ, (mfderiv IZ I0 i₀ z : ℝ→L[ℝ]E₀) w = v) :
    ∃ A : ℝ→E₀→L[ℝ]E₁,
      ContMDiff ((IZ).prod I0) ((IZ).prod I1) ∞ (actualMarkedLinearTotalMap i₀ i₁ A) ∧
      (∀ (g : G) (z : ℝ) (v : E₀),
        A (a.action g z) ((mfderiv I0 I0 (b₀.action g) (i₀ z) : E₀→L[ℝ]E₀) v) =
          (mfderiv I1 I1 (b₁.action g) (i₁ z) : E₁→L[ℝ]E₁) (A z v)) ∧
      ∀ z : ℝ, Bijective (A z) ∧
        (∀ w : ℝ, A z ((mfderiv IZ I0 i₀ z : ℝ→L[ℝ]E₀) w) = (mfderiv IZ I1 i₁ z : ℝ→L[ℝ]E₁) w) ∧
        ∀ v w : E₀, Form.eval₂ ω₁.form (i₁ z) (A z v) (A z w) = Form.eval₂ ω₀.form (i₀ z) v w := by
  have hDim : Module.finrank ℝ E₀ = Module.finrank ℝ E₁ := by
    simp [E₀,E₁,Module.finrank_prod]
  exact exists_actual_original_equivariant_symplectic_firstJet
    a b₀ b₁ i₀ i₁ hi₀ hi₁ he₀ he₁ ω₀ ω₁ hω₀ hω₁ hCommon hc hDim

#print axioms literal_original_coisotropic_symplectic_firstJet
end ActualOriginalCoisotropicFirstJetRAW
