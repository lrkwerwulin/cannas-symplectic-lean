import CannasHarness.Chapter30ActualCoisotropicStabilizerFirstJet
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace ActualCoisotropicFixedFibreRaw
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualFixedFibreJet

abbrev P₀ := ℝ×ℝ
abbrev P₁ := Fin 2→ℝ

/-- Concrete different real chart models and only the original marked
smooth actions/embeddings, coisotropic tangent condition and symplectic
form pullbacks. No tangent equivalence or fibre representation supplied. -/
theorem original_marked_two_native_models {G D : Type*}
    [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G]
    [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G]
    (a : SmoothAction D G ℝ ℝ) (b : SmoothAction D G P₀ P₀) (c : SmoothAction D G P₁ P₁)
    (f : ℝ→P₀) (g : ℝ→P₁) (hf : CannasHarness.Smooth.IsSmoothEmbedding (E:=P₀) (F:=ℝ) f)
    (hg : CannasHarness.Smooth.IsSmoothEmbedding (E:=P₁) (F:=ℝ) g)
    (hef : ∀ s t, f (a.action s t) = b.action s (f t))
    (heg : ∀ s t, g (a.action s t) = c.action s (g t))
    (om : SymplecticForm P₀ P₀) (η : SymplecticForm P₁ P₁)
    (hω : b.IsSymplectic om) (hη : c.IsSymplectic η)
    (hPull : Form.pullback (E:=ℝ) (F:=P₀) f om.form = Form.pullback (E:=ℝ) (F:=P₁) g η.form)
    (z : ℝ)
    (hCo : ∀ v : P₀, (∀ t : ℝ, Form.eval₂ om.form (f z) v (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,P₀) f z t) = 0) →
      ∃ t : ℝ, mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,P₀) f z t = v) :
    (a.stabilizer z = b.stabilizer (f z) ∧ a.stabilizer z = c.stabilizer (g z)) ∧
    ∃ L : P₀≃L[ℝ]P₁,
      (∀ s : a.stabilizer z, ∀ v : P₀,
        L (mfderiv 𝓘(ℝ,P₀) 𝓘(ℝ,P₀) (b.action s.val) (f z) v) =
          mfderiv 𝓘(ℝ,P₁) 𝓘(ℝ,P₁) (c.action s.val) (g z) (L v)) ∧
      (∀ t : ℝ, L (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,P₀) f z t) = mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,P₁) g z t) ∧
      ∀ v w : P₀, Form.eval₂ η.form (g z) (L v) (L w) = Form.eval₂ om.form (f z) v w := by
  have hr : Module.finrank ℝ P₀ = Module.finrank ℝ P₁ := by
    simp [P₀,P₁,Module.finrank_prod]
  obtain ⟨L,hmark,hform,hstab⟩ :=
    exists_actual_original_coisotropic_stabilizer_firstJet a b c f g hf hg hef heg om η hω hη hPull z hCo hr
  exact ⟨⟨actual_bookInjectiveEquivariant_stabilizer_eq a b f hf.2.injective hef z,
    actual_bookInjectiveEquivariant_stabilizer_eq a c g hg.2.injective heg z⟩,⟨L,hstab,hmark,hform⟩⟩

/-- Purely topological actual fixing subtype; no manifold on the
subtype is part of this independent statement. -/
theorem literal_topological_stabilizer_eval_continuous {G D E M : Type*}
    [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G]
    [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]
    (a : SmoothAction D G E M) (p : M) :
    Continuous (fun q : a.stabilizer p × E ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (a.action q.1.val) p q.2) := by
  simpa only [actual_bookStabilizerFibreRep_apply] using actual_bookStabilizerFibreRep_continuous a p

/-- An actual varying jet: the smooth multiplication family fixes
the zero point and its genuine fixed-fibre extension is multiplication,
not a constant copy of one derivative. -/
theorem multiplication_family_fixed_zero_real_jet :
    ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (actualParametricFibreJetExtension (D:=ℝ) (E:=ℝ) (fun q : ℝ×ℝ ↦ q.1*q.2) 0)
      (actualParametricFibreJetWindow (E:=ℝ) (fun q : ℝ×ℝ ↦ q.1*q.2) 0) ∧
    ∀ g v : ℝ, actualParametricFibreJetExtension (D:=ℝ) (E:=ℝ) (fun q : ℝ×ℝ ↦ q.1*q.2) 0 (g,v) = g*v := by
  have hf : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (fun q : ℝ×ℝ ↦ q.1*q.2) := by
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact (contDiff_fst.mul contDiff_snd).contMDiff
  refine ⟨actual_parametricFibreJetExtension_contMDiffOn _ hf 0,?_⟩
  intro g v
  rw [actual_parametricFibreJetExtension_eq_fixed _ hf 0 g v (mul_zero g)]
  let f : ℝ→ℝ := fun x ↦ g*x
  have hd : fderiv ℝ f 0 = g • ContinuousLinearMap.id ℝ ℝ :=
    ((hasFDerivAt_id (0 : ℝ)).const_mul g).fderiv
  have hm : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) f 0 : ℝ→L[ℝ]ℝ) = fderiv ℝ f 0 :=
    mfderiv_eq_fderiv
  exact congrArg (fun A : ℝ→L[ℝ]ℝ ↦ A v) (hm.trans hd)

#print axioms original_marked_two_native_models
#print axioms literal_topological_stabilizer_eval_continuous
#print axioms multiplication_family_fixed_zero_real_jet
end ActualCoisotropicFixedFibreRaw
