import CannasHarness.Chapter30ActualOriginalEquivariantBundleDiffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
noncomputable section
open Set Function Bundle Topology
open scoped ContDiff Manifold
namespace ActualOriginalCoisotropicBundleRAW
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualMarkedBundles

abbrev E₀ := ℝ×ℝ
abbrev E₁ := Fin 2→ℝ
local notation "IZ" => 𝓘(ℝ,ℝ)
local notation "I0" => 𝓘(ℝ,E₀)
local notation "I1" => 𝓘(ℝ,E₁)

/-- Real faithful-to-the-book common base, true marked tangent
bundles of two different ambient types. The raw output exhibits
the literal inverse acting on both original derivative actions. -/
theorem literal_original_coisotropic_bundleDiffeomorph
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
    ∃ (A : ℝ→E₀→L[ℝ]E₁)
        (Φ : Diffeomorph ((IZ).prod I0) ((IZ).prod I1)
          (ActualMarkedTangentBundle i₀) (ActualMarkedTangentBundle i₁) ∞),
      (∀ t : ActualMarkedTangentBundle i₀, Φ t = ⟨t.proj,A t.proj t.2⟩) ∧
      (∀ t : ActualMarkedTangentBundle i₁, Φ.symm t = ⟨t.proj,(A t.proj).inverse t.2⟩) ∧
      (∀ t, (Φ t).proj = t.proj) ∧ (∀ t, (Φ.symm t).proj = t.proj) ∧
      (∀ (g : G) (t : ActualMarkedTangentBundle i₁),
        Φ.symm ⟨a.action g t.proj,
          (mfderiv I1 I1 (b₁.action g) (i₁ t.proj) : E₁→L[ℝ]E₁) t.2⟩ =
          ⟨a.action g t.proj,
            (mfderiv I0 I0 (b₀.action g) (i₀ t.proj) : E₀→L[ℝ]E₀) (Φ.symm t).2⟩) ∧
      (∀ (z w : ℝ),
        Φ.symm ⟨z,(mfderiv IZ I1 i₁ z : ℝ→L[ℝ]E₁) w⟩ =
          ⟨z,(mfderiv IZ I0 i₀ z : ℝ→L[ℝ]E₀) w⟩) ∧
      ∀ (z : ℝ) (v w : E₁),
        Form.eval₂ ω₀.form (i₀ z) ((A z).inverse v) ((A z).inverse w) =
          Form.eval₂ ω₁.form (i₁ z) v w := by
  have hDim : Module.finrank ℝ E₀ = Module.finrank ℝ E₁ := by
    simp [E₀,E₁,Module.finrank_prod]
  obtain ⟨A,Φ,hΦ,hΦi,_,_,_,hInvG,hMark,_,hForm⟩ :=
    exists_actual_original_equivariant_symplectic_bundleDiffeomorph a b₀ b₁ i₀ i₁ hi₀ hi₁ he₀ he₁
      ω₀ ω₁ hω₀ hω₁ hCommon hc hDim
  have hBase (t : ActualMarkedTangentBundle i₁) : (Φ.symm t).proj = t.proj :=
    congrArg Bundle.TotalSpace.proj (hΦi t)
  refine ⟨A,Φ,hΦ,hΦi,fun t ↦ congrArg Bundle.TotalSpace.proj (hΦ t),hBase,?_,?_,hForm⟩
  · intro g t
    exact (hInvG g t).trans (congrArg (fun z : ℝ ↦
      (⟨a.action g z, (mfderiv I0 I0 (b₀.action g) (i₀ z) : E₀→L[ℝ]E₀)
        (show E₀ from (Φ.symm t).2)⟩ : ActualMarkedTangentBundle i₀)) (hBase t))
  · intro z w
    exact (hΦi ⟨z,(mfderiv IZ I1 i₁ z : ℝ→L[ℝ]E₁) w⟩).trans
      (congrArg (fun v : E₀ ↦ (⟨z,v⟩ : ActualMarkedTangentBundle i₀)) (hMark z w).2)

#print axioms literal_original_coisotropic_bundleDiffeomorph
end ActualOriginalCoisotropicBundleRAW
