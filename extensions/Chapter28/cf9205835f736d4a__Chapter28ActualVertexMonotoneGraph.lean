import CannasHarness.Chapter28ActualVertexMonotoneCoordinates
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Logic.Relation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section

open Set Function
namespace CannasHarness.Chapter28ActualVertexMonotoneGraph
open CannasHarness.Chapter28ActualVertexMonotoneCoordinates

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The edge must be the whole exposed segment on the same actual
range P, not merely a small feasible initial part of a ray. -/
def ActualExposedWholeEdge (P : Set E) (v w : E) : Prop :=
  v ≠ w ∧ ∃ ℓ : E →ₗ[ℝ] ℝ, (∀ x ∈ P, 0 ≤ ℓ (x-v)) ∧
    P ∩ {x | ℓ (x-v) = 0} = segment ℝ v w

def ActualIncreasingWholeEdge (P : Set E) {V : Set E} (θ : E →ₗ[ℝ] ℝ) (v w : V) : Prop :=
  ActualExposedWholeEdge P v.val w.val ∧ θ v.val < θ w.val

/-- On a prescribed finite set of actual vertices, each furnished
with its own original inward edge coordinates and its actual whole
edge endpoints, there is an increasing route from any start vertex
to any target vertex. The strict exposing covector is constructed
from the target's coordinates, not supplied. Both the graph and
the exposing inequality use the same original moment image. -/
theorem actual_original_moment_mono_edge_route [Fintype ι]
    (μ : M → E) (hP : Convex ℝ (range μ)) (V : Set E) (hV : V.Finite)
    (hVP : V ⊆ range μ)
    (B : V → Module.Basis ι ℝ E)
    (hG : ∀ v : V, ActualInwardVertexGerm (range μ) v.val (B v))
    (hWhole : ∀ (v : V) (i : ι), ∃ (w : V) (s : ℝ), 0 < s ∧
      w.val = v.val + s • B v i ∧ ActualExposedWholeEdge (range μ) v.val w.val)
    (p q : V) :
    ∃ θ : E →ₗ[ℝ] ℝ, (∀ v ∈ range μ, v ≠ q.val → θ v < θ q.val) ∧
      Relation.ReflTransGen (ActualIncreasingWholeEdge (range μ) θ) p q := by
  classical
  letI : Finite V := finite_coe_iff.mpr hV
  obtain ⟨θ,hθ⟩ := actualVertex_exists_unique_exposing_covector hP (hVP q.property) (B q) (hG q)
  let r : V → V → Prop := ActualIncreasingWholeEdge (range μ) θ
  let S : Set V := {v | Relation.ReflTransGen r p v}
  have hS : S.Nonempty := ⟨p,Relation.ReflTransGen.refl⟩
  obtain ⟨v,hv,hmax⟩ := Set.exists_max_image S (fun z : V => θ z.val) (Set.toFinite S) hS
  refine ⟨θ,hθ,?_⟩
  by_contra hNot
  have hneq : v.val ≠ q.val := by
    intro he
    have he' : v = q := Subtype.ext he
    exact hNot (he' ▸ hv)
  obtain ⟨i,hi⟩ := actualVertex_exists_improving_basis_direction hP
    (hVP v.property) (hVP q.property) (B v) (hG v) θ (hθ v.val (hVP v.property) hneq)
  obtain ⟨w,s,hs,hw,he⟩ := hWhole v i
  have hStep : θ v.val < θ w.val := by
    rw [hw,map_add,map_smul,smul_eq_mul]
    linarith [mul_pos hs hi]
  have hwS : w ∈ S := Relation.ReflTransGen.tail hv ⟨he,hStep⟩
  exact (hmax w hwS).not_gt hStep

#print axioms actual_original_moment_mono_edge_route
end CannasHarness.Chapter28ActualVertexMonotoneGraph
