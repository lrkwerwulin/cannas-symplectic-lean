import CannasHarness.Chapter13ActualHomework9ComplementGraph

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6700000
noncomputable section

open Set Function Module
namespace CannasHarness.Smooth.HW09ActualPsi

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

theorem bookCompl_isotropic_isLagrangian {Ω : LinearMap.BilinForm ℝ V}
    (hN : Ω.Nondegenerate) {L₀ L : Submodule ℝ V}
    (hL₀ : BookLagrangian Ω L₀) (hC : IsCompl L₀ L)
    (hI : ∀ x y : L, Ω x y=0) : BookLagrangian Ω L := by
  let E := L₀.prodEquivOfIsCompl L hC
  intro x
  constructor
  · intro hx y hy
    exact hI ⟨y,hy⟩ ⟨x,hx⟩
  · intro hx
    obtain ⟨p,rfl⟩ := E.surjective x
    have hV (y : L) : Ω y p.1=0 := by
      have h := hx y y.property
      change Ω y ((p.1 : V)+(p.2 : V))=0 at h
      rwa [map_add,hI y p.2,add_zero] at h
    have ha : (p.1 : V)=0 := by
      apply hN.2
      intro y
      obtain ⟨q,rfl⟩ := E.surjective y
      change Ω ((q.1 : V)+(q.2 : V)) p.1=0
      rw [map_add,LinearMap.add_apply,hL₀.isotropic q.1 p.1,hV q.2,add_zero]
    change ((p.1 : V)+(p.2 : V))∈L
    rw [ha,zero_add]
    exact p.2.property

theorem bookGraphOmegaPair (Ω : LinearMap.BilinForm ℝ V) (alt : Ω.IsAlt)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀)
    (R : BookComplements L₀) (hR : BookLagrangian Ω R.1)
    (S : R.1→ₗ[ℝ]L₀) (u v : R.1) :
    Ω (bookGraphVector L₀ R S u) (bookGraphVector L₀ R S v)=
      Ω (S u) v-Ω (S v) u := by
  change Ω ((S u : V) + (u : V)) ((S v : V) + (v : V)) = _
  calc
    _ = Ω (S u) ((S v : V)+(v : V)) + Ω u ((S v : V)+(v : V)) := by
      exact congrArg (fun f : V→ₗ[ℝ]ℝ => f ((S v : V)+(v : V))) (map_add Ω _ _)
    _ = Ω (S u) v + Ω u (S v) := by
      simp only [map_add,hL₀.isotropic (S u) (S v),hR.isotropic u v,zero_add,add_zero]
    _ = _ := by rw [←alt.neg_eq (S v : V) (u : V),sub_eq_add_neg]

def BookSymmetricGraphSlopes (Ω : LinearMap.BilinForm ℝ V)
    (L₀ : Submodule ℝ V) (R : BookComplements L₀) :=
  {S : R.1→ₗ[ℝ]L₀ // ∀ u v : R.1, Ω (S u) v=Ω (S v) u}

theorem bookGraph_isLagrangian_iff_symmetric (Ω : LinearMap.BilinForm ℝ V)
    (alt : Ω.IsAlt) (hN : Ω.Nondegenerate)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀)
    (R : BookComplements L₀) (hR : BookLagrangian Ω R.1) (S : R.1→ₗ[ℝ]L₀) :
    BookLagrangian Ω (bookGraphSubmodule L₀ R S) ↔ ∀ u v : R.1, Ω (S u) v=Ω (S v) u := by
  constructor
  · intro h u v
    apply sub_eq_zero.mp
    rw [←bookGraphOmegaPair Ω alt L₀ hL₀ R hR S u v]
    exact (h (bookGraphVector L₀ R S v)).mp (LinearMap.mem_range.mpr ⟨v,rfl⟩)
      (bookGraphVector L₀ R S u) (LinearMap.mem_range.mpr ⟨u,rfl⟩)
  · intro h
    apply bookCompl_isotropic_isLagrangian hN hL₀ (bookGraphSubmodule_isCompl L₀ R S)
    intro a b
    obtain ⟨u,hu⟩ := LinearMap.mem_range.mp a.property
    obtain ⟨v,hv⟩ := LinearMap.mem_range.mp b.property
    rw [←hu,←hv,bookGraphOmegaPair Ω alt L₀ hL₀ R hR S u v,h u v,sub_self]

/-- Every actual complementary lagrangian, with no dimension or smallness
restriction, has one actual symmetric slope in the fixed complementary chart. -/
def bookLagrangianGraphEquiv (Ω : LinearMap.BilinForm ℝ V)
    (alt : Ω.IsAlt) (hN : Ω.Nondegenerate)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀)
    (R : BookComplements L₀) (hR : BookLagrangian Ω R.1) :
    BookSymmetricGraphSlopes Ω L₀ R ≃ BookTransverseLagrangians Ω L₀ := by
  let f : BookSymmetricGraphSlopes Ω L₀ R→BookTransverseLagrangians Ω L₀ :=
    fun S => ⟨bookGraphSubmodule L₀ R S.1,
      (bookGraph_isLagrangian_iff_symmetric Ω alt hN L₀ hL₀ R hR S.1).mpr S.2,
      bookGraphSubmodule_isCompl L₀ R S.1⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro S T h
    apply Subtype.ext
    exact bookGraphSubmodule_injective L₀ R (congrArg Subtype.val h)
  · intro L
    let C : BookComplements L₀ := ⟨L.1,L.2.2⟩
    let S := bookComplementGraphSlope L₀ R C
    have hr : bookGraphSubmodule L₀ R S=L.1 := bookComplementGraphSlope_range L₀ R C
    have hs : BookLagrangian Ω (bookGraphSubmodule L₀ R S) := hr.symm ▸ L.2.1
    exact ⟨⟨S,(bookGraph_isLagrangian_iff_symmetric Ω alt hN L₀ hL₀ R hR S).mp hs⟩,
      Subtype.ext hr⟩

theorem bookLagrangianGraphEquiv_apply (Ω : LinearMap.BilinForm ℝ V)
    (alt : Ω.IsAlt) (hN : Ω.Nondegenerate)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀)
    (R : BookComplements L₀) (hR : BookLagrangian Ω R.1)
    (S : BookSymmetricGraphSlopes Ω L₀ R) :
    (bookLagrangianGraphEquiv Ω alt hN L₀ hL₀ R hR S).1=bookGraphSubmodule L₀ R S.1 := rfl

#print axioms bookCompl_isotropic_isLagrangian
#print axioms bookGraph_isLagrangian_iff_symmetric
#print axioms bookLagrangianGraphEquiv
end CannasHarness.Smooth.HW09ActualPsi
