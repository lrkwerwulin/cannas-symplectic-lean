import CannasHarness.Chapter13ActualHomework9Pairing

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
noncomputable section

open Set Function Module
namespace CannasHarness.Smooth.HW09ActualPsi

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- The actual compatible complex structures, using the book's metric Ω(·,J·). -/
def BookCompatibleStructures (Ω : LinearMap.BilinForm ℝ V) :=
  {J : Module.End ℝ V // J*J=(-1 : Module.End ℝ V) ∧
    (∀ x y : V, Ω x (J y)=Ω y (J x)) ∧ (∀ x : V, x≠0 → 0<Ω x (J x))}

theorem bookCompatible_sq {Ω : LinearMap.BilinForm ℝ V}
    (J : BookCompatibleStructures Ω) (x : V) :
    J.1 (J.1 x)= -x :=
  congrArg (fun F : Module.End ℝ V => F x) J.2.1

theorem bookCompatible_neg_apply {Ω : LinearMap.BilinForm ℝ V}
    (J : BookCompatibleStructures Ω) (x : V) :
    J.1 (-J.1 x)=x := by rw [map_neg,bookCompatible_sq,neg_neg]

theorem bookCompatible_preserves {Ω : LinearMap.BilinForm ℝ V}
    (alt : Ω.IsAlt) (J : BookCompatibleStructures Ω) (x y : V) :
    Ω (J.1 x) (J.1 y)=Ω x y := by
  calc
    Ω (J.1 x) (J.1 y)=Ω y (J.1 (J.1 x)) := J.2.2.1 (J.1 x) y
    _=Ω x y := by rw [bookCompatible_sq,map_neg,←alt.neg_eq x y,neg_neg]

def bookCompatibleMetricOn {Ω : LinearMap.BilinForm ℝ V} (J : BookCompatibleStructures Ω)
    (L₀ : Submodule ℝ V) : BookPositiveMetrics L₀ :=
  ⟨(Ω.comp LinearMap.id J.1).restrict L₀,
    ⟨fun a b => J.2.2.1 a b,fun a ha => J.2.2.2 a (fun e => ha (Subtype.ext e))⟩⟩

theorem bookCompatibleMetricOn_apply {Ω : LinearMap.BilinForm ℝ V}
    (J : BookCompatibleStructures Ω) (L₀ : Submodule ℝ V) (a b : L₀) :
    (bookCompatibleMetricOn J L₀).1 a b=Ω a (J.1 b) := rfl

theorem bookCompatible_image_lagrangian {Ω : LinearMap.BilinForm ℝ V}
    (alt : Ω.IsAlt) (J : BookCompatibleStructures Ω)
    {L₀ : Submodule ℝ V} (hL₀ : BookLagrangian Ω L₀) :
    BookLagrangian Ω (Submodule.map J.1 L₀) := by
  intro x
  constructor
  · intro hx y hy
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hy
    rw [bookCompatible_preserves alt J]
    exact (hL₀ u).mp hu v hv
  · intro hx
    let u := -(J.1 x)
    have he : J.1 u=x := bookCompatible_neg_apply J x
    have hU : u∈L₀ := (hL₀ u).mpr (fun w hw => by
      rw [←bookCompatible_preserves alt J w u,he]
      exact hx (J.1 w) (Submodule.mem_map_of_mem hw))
    exact Submodule.mem_map.mpr ⟨u,hU,he⟩

variable [FiniteDimensional ℝ V]

theorem bookCompatible_image_isCompl {Ω : LinearMap.BilinForm ℝ V}
    (J : BookCompatibleStructures Ω) {L₀ : Submodule ℝ V} (hL₀ : BookLagrangian Ω L₀) :
    IsCompl L₀ (Submodule.map J.1 L₀) := by
  refine ⟨Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr ?_⟩
  · intro x hx hJx
    obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hJx
    have hz : Ω a (J.1 a)=0 := (hL₀ (J.1 a)).mp hx a ha
    have ha0 : a=0 := by
      by_contra h
      exact (ne_of_gt (J.2.2.2 a h)) hz
    rw [ha0,map_zero]
  · apply top_unique
    intro x _
    let F : Module.Dual ℝ L₀ := (Ω.flip x).comp L₀.subtype
    let D := bookPositiveMetricDualEquiv (bookCompatibleMetricOn J L₀)
    obtain ⟨a,ha⟩ := D.surjective F
    have hA (y : L₀) : Ω y (J.1 a)=Ω y x :=
      congrArg (fun f : Module.Dual ℝ L₀ => f y) ha
    have hx : x-J.1 a∈L₀ := by
      apply (hL₀ _).mpr
      intro y hy
      rw [map_sub,hA ⟨y,hy⟩,sub_self]
    exact Submodule.mem_sup.mpr ⟨x-J.1 a,hx,J.1 a,
      Submodule.mem_map_of_mem a.property,sub_add_cancel x (J.1 a)⟩

/-- Homework 9.1: the actual map J↦(JL₀,G_J|L₀), with well-definedness. -/
def bookHomework9Psi (Ω : LinearMap.BilinForm ℝ V) (alt : Ω.IsAlt)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀)
    (J : BookCompatibleStructures Ω) :
    BookTransverseLagrangians Ω L₀ × BookPositiveMetrics L₀ :=
  ⟨⟨Submodule.map J.1 L₀,
    bookCompatible_image_lagrangian alt J hL₀,bookCompatible_image_isCompl J hL₀⟩,
    bookCompatibleMetricOn J L₀⟩

#print axioms bookCompatible_preserves
#print axioms bookCompatible_image_isCompl
#print axioms bookHomework9Psi
end CannasHarness.Smooth.HW09ActualPsi
