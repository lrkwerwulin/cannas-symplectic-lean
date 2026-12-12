import CannasHarness.Chapter28ActualSameMomentGermPrimitiveNormals
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
noncomputable section
open Set Filter Function Topology LinearMap Module
open CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Chapter28PositiveIntegralBasisTransition
open CannasHarness.Chapter28ActualMarkedPeriodDualTests
open CannasHarness.Chapter28ActualMarkedMomentConeDetectsStabilizer
open CannasHarness.Chapter28ActualSameMomentGermPrimitiveNormals

namespace RawMarkedPrimitiveNormalRigidity

example (c : Basis (Fin 2) ℤ (Fin 2→ℤ))
    (h : ∀ i j, 0≤(Pi.basisFun ℤ (Fin 2)).repr (c j) i)
    (h' : ∀ i j,0≤c.repr (Pi.basisFun ℤ (Fin 2) j) i) :
    ∃ e : Fin 2≃Fin 2,∀ j,c j=Pi.basisFun ℤ (Fin 2) (e j) :=
  positiveIntegralBasis_exact_reindex _ c h h'

example (P : Submodule ℝ (Fin 2→ℝ)) (b : Basis (Fin 1) ℤ (stockProperPeriodSubmodule P)) :
    ∃ ℓ : (Fin 2→ℝ)→L[ℝ]ℝ,∀ z : stockProperPeriodSubmodule P,
      ℓ (stockIntegralPeriodCast z)=(b.repr z 0:ℝ) :=
  actualStockPeriodBasis_exists_dual_test P b 0

example (P : Submodule ℝ (Fin 3→ℝ))
    (b d : Basis (Fin 2) ℤ (stockProperPeriodSubmodule P))
    (h : actualMarkedMomentCone (fun i=>stockIntegralPeriodCast (b i : Fin 3→ℤ)) =
      actualMarkedMomentCone (fun i=>stockIntegralPeriodCast (d i : Fin 3→ℤ))) :
    ∃ e : Fin 2≃Fin 2,∀ j,(d j : Fin 3→ℤ)=(b (e j) : Fin 3→ℤ) := by
  obtain ⟨e,he⟩ := actualSameMarkedCone_reindex_integral_normals P b d h
  exact ⟨e,fun j=>congrArg Subtype.val (he j)⟩

/-- Nonzero original primitive normal cannot be silently replaced by
the opposite sign even though it spans the same line. -/
theorem reverse_one_normal_changes_cone {n : ℕ} {I : Type} [DecidableEq I]
    (P : Submodule ℝ (Fin n→ℝ)) (b : Basis I ℤ (stockProperPeriodSubmodule P)) (i : I) :
    actualMarkedMomentCone (fun j => stockIntegralPeriodCast (b j : Fin n→ℤ)) ≠
      actualMarkedMomentCone (fun j => if j=i then -stockIntegralPeriodCast (b j : Fin n→ℤ)
        else stockIntegralPeriodCast (b j : Fin n→ℤ)) := by
  intro h
  obtain ⟨ℓ,hℓ⟩ := actualStockPeriodBasis_exists_dual_test P b i
  have hneg : -ℓ∈actualMarkedMomentCone (fun j => stockIntegralPeriodCast (b j : Fin n→ℤ)) := by
    intro j
    change -ℓ (stockIntegralPeriodCast (b j : Fin n→ℤ))≤0
    rw [hℓ (b j),b.repr_self_apply]
    exact neg_nonpos.mpr (by split <;> norm_num)
  rw [h] at hneg
  have hb := hneg i
  change (-ℓ) (if i=i then -stockIntegralPeriodCast (b i : Fin n→ℤ)
    else stockIntegralPeriodCast (b i : Fin n→ℤ))≤0 at hb
  rw [if_pos rfl] at hb
  change -ℓ (-stockIntegralPeriodCast (b i : Fin n→ℤ))≤0 at hb
  rw [map_neg,neg_neg,hℓ (b i),b.repr_self_apply,if_pos rfl] at hb
  norm_num at hb

end RawMarkedPrimitiveNormalRigidity

#print axioms CannasHarness.Chapter28ActualMarkedPeriodDualTests.actualStockPeriodBasis_exists_dual_test
#print axioms CannasHarness.Chapter28ActualMarkedPeriodDualTests.actualPeriodCone_mem_iff_nonneg_integer_coordinates
#print axioms CannasHarness.Chapter28ActualSameMomentGermPrimitiveNormals.actualSameMarkedCone_reindex_integral_normals
#print axioms CannasHarness.Chapter28ActualSameMomentGermPrimitiveNormals.actualSameMarkedMomentGerm_matches_primitive_normals
#print axioms CannasHarness.Chapter28PositiveIntegralBasisTransition.positiveIntegralBasis_each_vector_matches
#print axioms CannasHarness.Chapter28PositiveIntegralBasisTransition.positiveIntegralBasis_exact_reindex
#print axioms RawMarkedPrimitiveNormalRigidity.reverse_one_normal_changes_cone
