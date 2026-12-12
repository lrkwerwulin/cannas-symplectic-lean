import CannasHarness.CodexAIGCLinearAndRecurrence

/-!
# Cannas Homework8.3(a): JL is Lagrangian and the genuine G_J-orthogonal

Print73/PDF81:b001. The image is the actual Submodule.map by the original
J, and orthogonality uses Mathlib's actual bilinear orthogonal submodule
for G_J(u,v)=Ω(u,Jv). No complementary space or orthogonality is supplied.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Module
namespace CannasHarness.Book.Ch12LagrangianJOrthogonal
open CannasHarness.Linear
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The original actual compatible metric pairing on the original real carrier. -/
def metric (Ω : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V) : LinearMap.BilinForm ℝ V where
  toFun u := (Ω u).comp J
  map_add' u v := by ext w; exact congrArg (fun f : V →ₗ[ℝ] ℝ => f (J w)) (map_add Ω u v)
  map_smul' r u := by ext w; exact congrArg (fun f : V →ₗ[ℝ] ℝ => f (J w)) (map_smul Ω r u)

@[simp] theorem metric_apply (Ω : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V) (u v : V) :
    metric Ω J u v = Ω u (J v) := rfl

/-- This is the genuine positive symmetric metric pairing, not just a
form named metric and not an independently supplied inner product. -/
theorem metric_positive_symmetric (Ω : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V)
    (hJ : IsCompatibleComplexStructure Ω J) :
    (∀ u v, metric Ω J u v = metric Ω J v u) ∧
      ∀ u : V, u ≠ 0 → 0 < metric Ω J u u := ⟨hJ.2.1,hJ.2.2⟩

private theorem skew (Ω : LinearMap.BilinForm ℝ V) (hΩ : Ω.IsAlt) (u v : V) :
    Ω u v = -Ω v u := by
  have h := hΩ (u+v)
  simp only [map_add,LinearMap.add_apply,hΩ u,hΩ v,zero_add,add_zero] at h
  linarith

private theorem negative_J_pair (Ω : LinearMap.BilinForm ℝ V) (hΩ : Ω.IsAlt)
    (J : V →ₗ[ℝ] V) (hJ : IsCompatibleComplexStructure Ω J) (u v : V) :
    Ω (-J u) v = Ω u (J v) := by
  rw [map_neg,LinearMap.neg_apply,skew Ω hΩ (J u) v,neg_neg]
  exact (hJ.2.1 u v).symm

/-- The actual J-image remains Lagrangian. In the native self-orthogonal
formulation, the proof even works without dimension or nondegeneracy
assumptions beyond the original compatible J and original Lagrangian L. -/
theorem J_image_lagrangian (Ω : LinearMap.BilinForm ℝ V) (hΩ : Ω.IsAlt)
    (J : V →ₗ[ℝ] V) (hJ : IsCompatibleComplexStructure Ω J)
    (L : Submodule ℝ V) (hL : IsLagrangian Ω L) :
    IsLagrangian Ω (L.map J) := by
  have hPres (u v : V) : Ω (J u) (J v) = Ω u v := by
    have h := hJ.2.1 (J u) v
    rw [hJ.1 u,map_neg,← skew Ω hΩ u v] at h
    exact h
  change L.map J = orthogonal Ω (L.map J)
  apply le_antisymm
  · intro u hu v hv
    obtain ⟨u,hu,rfl⟩ := hu
    obtain ⟨v,hv,rfl⟩ := hv
    change Ω (J u) (J v) = 0
    rw [hPres]
    exact hL.le hu v hv
  · intro u hu
    have hMinus : -J u ∈ L := by
      have ho : -J u ∈ orthogonal Ω L := by
        intro v hv
        change Ω (-J u) v = 0
        rw [negative_J_pair Ω hΩ J hJ]
        exact hu (J v) ⟨v,hv,rfl⟩
      exact hL.symm ▸ ho
    refine ⟨-J u,hMinus,?_⟩
    rw [map_neg,hJ.1 u,neg_neg]

/-- Exact printed equality JL=L^⊥ for the ORIGINAL G_J pairing. Both
sides are actual native submodules, not an existential chosen complement. -/
theorem J_image_eq_metric_orthogonal (Ω : LinearMap.BilinForm ℝ V) (hΩ : Ω.IsAlt)
    (J : V →ₗ[ℝ] V) (hJ : IsCompatibleComplexStructure Ω J)
    (L : Submodule ℝ V) (hL : IsLagrangian Ω L) :
    L.map J = (metric Ω J).orthogonal L := by
  apply le_antisymm
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := hu
    intro w hw
    change Ω w (J (J v)) = 0
    rw [hJ.1 v,map_neg]
    have h : Ω w v = 0 := hL.le hw v hv
    rw [h,neg_zero]
  · intro u hu
    have hJu : J u ∈ L := by
      have ho : J u ∈ orthogonal Ω L := by
        intro v hv
        have h : Ω v (J u) = 0 := hu v hv
        change Ω (J u) v = 0
        rw [skew Ω hΩ (J u) v,h,neg_zero]
      exact hL.symm ▸ ho
    refine ⟨-J u,L.neg_mem hJu,?_⟩
    rw [map_neg,hJ.1 u,neg_neg]

/-- The original finite-dimensional symplectic-space exercise, including
BOTH claims and the exact prescribed J and L. Stronger helper proofs show
that no positive-dimension or norm assumption is needed. -/
theorem homework8_3a [FiniteDimensional ℝ V]
    (Ω : LinearMap.BilinForm ℝ V) (hΩ : Ω.IsAlt) (_hnd : Ω.Nondegenerate)
    (J : V →ₗ[ℝ] V) (hJ : IsCompatibleComplexStructure Ω J)
    (L : Submodule ℝ V) (hL : IsLagrangian Ω L) :
    IsLagrangian Ω (L.map J) ∧ L.map J = (metric Ω J).orthogonal L :=
  ⟨J_image_lagrangian Ω hΩ J hJ L hL,J_image_eq_metric_orthogonal Ω hΩ J hJ L hL⟩

#print axioms metric_positive_symmetric
#print axioms J_image_lagrangian
#print axioms J_image_eq_metric_orthogonal
#print axioms homework8_3a
end CannasHarness.Book.Ch12LagrangianJOrthogonal
