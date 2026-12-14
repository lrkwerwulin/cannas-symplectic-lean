import CannasHarness.HW23ExteriorTupleAlternating
import CannasHarness.HW23FiniteManifoldOneExterior
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Literal pure top degree: insertion by a nonzero model vector
is injective at zero. Use a genuine basis containing that vector,
not a supplied horizontal-dimension or quotient-space result. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 80000
noncomputable section
open Set Function Module Submodule ExteriorAlgebra
open scoped BigOperators
namespace CannasHarness.HW23

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_finBasis_containing {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (x : E) (hx : x ≠ 0) :
    ∃ (b : Basis (Fin n) ℝ E) (i : Fin n), b i = x := by
  classical
  let s : Set E := {x}
  have hi : LinearIndepOn ℝ id s := (linearIndepOn_singleton_iff ℝ).mpr hx
  let J := hi.extend (Set.subset_univ s)
  let b : Basis J ℝ E := Basis.extend hi
  let j : J := ⟨x, hi.subset_extend (Set.subset_univ s) (mem_singleton x)⟩
  letI : Finite J := b.linearIndependent.finite
  letI : Fintype J := Fintype.ofFinite J
  have hc : Fintype.card J = n := (Module.finrank_eq_card_basis b).symm.trans hdim
  let e : J ≃ Fin n := Fintype.equivFinOfCardEq hc
  refine ⟨b.reindex e, e j, ?_⟩
  rw [Basis.reindex_apply,e.symm_apply_apply]
  exact Basis.extend_apply_self hi j

theorem hw23ExteriorTop_zero_of_insert_nonzero {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (x : E) (hx : x ≠ 0) (a : EA (Module.Dual ℝ E))
    (ha : a ∈ ⋀[ℝ]^n (Module.Dual ℝ E))
    (hi : fibreInsert (evalVector x) a = 0) :
    a = 0 := by
  classical
  letI : Nontrivial E := ⟨⟨x,0,hx⟩⟩
  have hrank : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hn : 0 < n := hdim ▸ hrank
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨e,i,he⟩ := exists_finBasis_containing hdim x hx
  let b : Basis (Fin (k+1)) ℝ E := e.reindex (Equiv.swap i 0)
  have hb : b 0 = x := by
    dsimp only [b]
    rw [Basis.reindex_apply]
    simpa using he
  let A := exteriorTupleAlternating (E:=E) (k+1) a
  have hA : A b = 0 := by
    change evaluateExteriorTuple k (Fin.tail b) (fibreInsert (evalVector (b 0)) a) = 0
    rw [hb,hi,← evaluateExteriorTupleLinear_apply,map_zero]
  have hZ : A = 0 := (AlternatingMap.map_basis_eq_zero_iff b A).mp hA
  apply evaluateExteriorTuple_separates modelFrame modelCoframe modelCoframe_resolution
    ha (Submodule.zero_mem _)
  intro v
  change A v = evaluateExteriorTuple (k+1) v 0
  rw [hZ,AlternatingMap.zero_apply,← evaluateExteriorTupleLinear_apply,map_zero]

#print axioms hw23ExteriorTop_zero_of_insert_nonzero
end CannasHarness.HW23
