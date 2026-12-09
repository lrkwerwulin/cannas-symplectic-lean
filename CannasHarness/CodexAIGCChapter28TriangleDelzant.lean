import CannasHarness.CodexAIGCChapter28TriangleExtreme

/-! §28.1 PDF187:b002: the unit triangle satisfies the literal edge-based
Delzant definition, with primitive integral inward edge directions. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Matrix
open Set
namespace CannasHarness.Delzant.Ch28UnitTriangle
local notation "V" => Fin 2 → ℝ
local notation "Z" => Fin 2 → ℤ
local notation "T" => halfspacePolytope normals bounds

private theorem edge_iff_facet (e : Set V) : IsEdge T e ↔ IsFacet T e := by
  constructor
  · rintro ⟨hc,he,hd⟩
    exact ⟨hc,he,by omega⟩
  · rintro ⟨hc,he,hd⟩
    exact ⟨hc,he,by omega⟩

def incidentEdge (k : Fin 3) (i : Fin 2) : {e : Set V // IsEdge T e ∧ vertex k ∈ e} :=
  ⟨supportingFace (incidentNormals k i),
    (edge_iff_facet _).mpr (supportingFace_isFacet _),
    (vertex_mem_supportingFace _ _).mpr (mem_range_self i)⟩

def incidentEdges (k : Fin 3) : Fin 2 ≃ {e : Set V // IsEdge T e ∧ vertex k ∈ e} :=
  Equiv.ofBijective (incidentEdge k) (by
    constructor
    · intro i j h
      exact incidentNormals_injective k (supportingFace_injective (congrArg Subtype.val h))
    · rintro ⟨e,he,hk⟩
      obtain ⟨f,rfl⟩ := (isFacet_iff_supportingFace e).mp ((edge_iff_facet e).mp he)
      obtain ⟨i,rfl⟩ := (vertex_mem_supportingFace k f).mp hk
      exact ⟨i,Subtype.ext rfl⟩)

private def originEdges : Z ≃ₗ[ℤ] Z where
  toFun x := ![x 1,x 0]
  invFun x := ![x 1,x 0]
  left_inv x := by ext j; fin_cases j <;> rfl
  right_inv x := by ext j; fin_cases j <;> rfl
  map_add' x y := by ext j; fin_cases j <;> rfl
  map_smul' a x := by ext j; fin_cases j <;> rfl

private def rightEdges : Z ≃ₗ[ℤ] Z where
  toFun x := ![-x 0-x 1,x 1]
  invFun x := ![-x 0-x 1,x 1]
  left_inv x := by ext j; fin_cases j <;> simp
  right_inv x := by ext j; fin_cases j <;> simp
  map_add' x y := by ext j; fin_cases j <;> first | (simp; done) | (simp; omega)
  map_smul' a x := by ext j; fin_cases j <;> simp [mul_sub]

private def topEdges : Z ≃ₗ[ℤ] Z where
  toFun x := ![x 1,-x 0-x 1]
  invFun x := ![-x 1-x 0,x 0]
  left_inv x := by ext j; fin_cases j <;> simp
  right_inv x := by ext j; fin_cases j <;> simp
  map_add' x y := by ext j; fin_cases j <;> first | (simp; done) | (simp; omega)
  map_smul' a x := by ext j; fin_cases j <;> simp [mul_sub]

def incidentEdgeBasis (k : Fin 3) : Module.Basis (Fin 2) ℤ Z :=
  (Pi.basisFun ℤ _).map (![originEdges,rightEdges,topEdges] k)

theorem incidentEdgeBasis_primitive (k : Fin 3) (i : Fin 2) :
    IsPrimitive (incidentEdgeBasis k i) := by
  intro a u hu
  let b := incidentEdgeBasis k
  have he := congrArg (fun x ↦ b.repr x i) hu
  change b.repr (b i) i = b.repr (a • u) i at he
  rw [b.repr_self, map_smul, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul] at he
  have h : IsUnit (a * b.repr u i) := by rw [← he]; exact isUnit_one
  exact Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left h)

def otherEndpoint (k : Fin 3) : Fin 2 → Fin 3 := ![![2,1],![0,2],![0,1]] k

theorem otherEndpoint_mem_incidentEdge (k : Fin 3) (i : Fin 2) :
    vertex (otherEndpoint k i) ∈ (incidentEdges k i).1 := by
  change vertex (otherEndpoint k i) ∈ supportingFace (incidentNormals k i)
  rw [vertex_mem_supportingFace]
  fin_cases k <;> fin_cases i <;> simp [otherEndpoint,incidentNormals]

theorem basis_toward_otherEndpoint (k : Fin 3) (i : Fin 2) :
    vertex (otherEndpoint k i) = vertex k + (fun j ↦ (incidentEdgeBasis k i j : ℝ)) := by
  funext j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [otherEndpoint,incidentEdgeBasis,originEdges,rightEdges,topEdges,vertex,
      Pi.basisFun_apply,Pi.single_apply,Pi.add_apply] <;> rfl

theorem unitTriangle_isDelzant : IsDelzant T := by
  refine ⟨halfspace_isPolytope,?_⟩
  intro p hp
  rw [halfspace_extremePoints] at hp
  obtain ⟨k,rfl⟩ := hp
  refine ⟨incidentEdges k,incidentEdgeBasis k,fun i => ⟨vertex (otherEndpoint k i),1,
    otherEndpoint_mem_incidentEdge k i,zero_lt_one,?_⟩⟩
  rw [one_smul]
  exact basis_toward_otherEndpoint k i

#print axioms incidentEdgeBasis_primitive
#print axioms unitTriangle_isDelzant
end CannasHarness.Delzant.Ch28UnitTriangle
