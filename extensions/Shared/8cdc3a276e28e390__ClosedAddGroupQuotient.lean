import CannasHarness.ClosedAddGroupLine
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false
open Set

namespace CannasHarness.ClosedAddGroupQuotient
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The maximal real vector subspace contained in an additive subgroup. -/
def linePart (G : AddSubgroup E) : Submodule ℝ E where
  carrier := {v | ∀ t : ℝ, t • v ∈ G}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb t
    rw [smul_add]
    exact G.add_mem (ha t) (hb t)
  smul_mem' := by
    intro t a ha s
    exact mul_smul s t a ▸ ha (s * t)

omit [FiniteDimensional ℝ E] in
theorem linePart_le (G : AddSubgroup E) : (linePart G).toAddSubgroup ≤ G := by
  intro x hx
  have h : (1 : ℝ) • x ∈ G := hx 1
  rwa [one_smul] at h

/-- The image of a closed additive subgroup in the quotient by its maximal
vector subspace is discrete. It need not be a full lattice. -/
theorem discrete_quotient_linePart (G : AddSubgroup E) (hG : IsClosed (G : Set E)) :
    DiscreteTopology (G.map (linePart G).mkQ.toAddMonoidHom) := by
  let V := linePart G
  let p := V.mkQ
  let A := G.map p.toAddMonoidHom
  have hmem (x : E) : p x ∈ A ↔ x ∈ G := by
    constructor
    · rintro ⟨y, hy, he⟩
      have hxy : p (x - y) = 0 := by
        rw [map_sub, show p y = p x from he, sub_self]
      have hd : x - y ∈ V := by rwa [← V.ker_mkQ]
      simpa only [sub_add_cancel] using G.add_mem (linePart_le G hd) hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hA : IsClosed (A : Set (E ⧸ V)) := by
    apply (V.isQuotientMap_mkQ.isCoinducing.isClosed_preimage).1
    have he : p ⁻¹' (A : Set (E ⧸ V)) = (G : Set E) := Set.ext hmem
    exact he ▸ hG
  letI : IsClosed (V : Set E) := V.closed_of_finiteDimensional
  apply ClosedAddGroupLine.discrete_of_no_real_line A hA
  intro v hv
  obtain ⟨x,rfl⟩ := V.mkQ_surjective v
  have hx : x ∈ V := by
    intro t
    apply (hmem (t • x)).mp
    rw [map_smul]
    exact hv t
  have hxk : x ∈ p.ker := by rwa [V.ker_mkQ]
  exact hxk

end CannasHarness.ClosedAddGroupQuotient
