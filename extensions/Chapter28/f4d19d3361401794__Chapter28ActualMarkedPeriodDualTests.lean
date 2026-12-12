import CannasHarness.Chapter28ActualStockIntegerBasisRealification
import CannasHarness.Chapter28ActualMarkedMomentConeDetectsStabilizer

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function LinearMap Module
namespace CannasHarness.Chapter28ActualMarkedPeriodDualTests
open CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Chapter28ActualStockIntegerBasisRealification
open CannasHarness.Chapter28ActualMarkedMomentConeDetectsStabilizer
variable {n : ℕ} {I J : Type}

/-- Construct an actual ambient real continuous covector testing the
EXACT j-th integral coordinate on the whole proper period lattice,
not just on its generators and not assuming a dual extension. -/
theorem actualStockPeriodBasis_exists_dual_test
    (P : Submodule ℝ (Fin n→ℝ)) (b : Basis I ℤ (stockProperPeriodSubmodule P)) (i : I) :
    ∃ ℓ : (Fin n→ℝ)→L[ℝ]ℝ,∀ z : stockProperPeriodSubmodule P,
      ℓ (stockIntegralPeriodCast z)=(b.repr z i:ℝ) := by
  classical
  obtain ⟨J,B,hB⟩ := stockProperPeriod_prescribed_basis_extends P b
  letI : Finite (I⊕J) := Module.Finite.finite_basis B
  letI : Fintype (I⊕J) := Fintype.ofFinite _
  let E := actualStockBasisRealCoordinates B
  let D : (Fin n→ℝ)→ₗ[ℝ]ℝ := (LinearMap.proj (Sum.inl i)).comp E.symm.toLinearMap
  let ℓ := D.toContinuousLinearMap
  have hb (j:I) : E (Pi.single (Sum.inl j) 1)=stockIntegralPeriodCast (b j : Fin n→ℤ) := by
    change actualStockBasisRealCoordinates B (Pi.single (Sum.inl j) 1)=_
    rw [←Pi.basisFun_apply,←Basis.map_apply]
    change actualStockBasisRealification B (Sum.inl j)=_
    rw [actualStockBasisRealification_apply,hB]
  let N := stockProperPeriodSubmodule P
  let F : N→ₗ[ℤ]ℝ := (D.restrictScalars ℤ).comp (stockIntegralPeriodCast.comp N.subtype)
  let Z : ℤ→ₗ[ℤ]ℝ := (Int.castAddHom ℝ).toIntLinearMap
  have hF : F=Z.comp (b.coord i) := by
    apply b.ext
    intro j
    change (E.symm (stockIntegralPeriodCast (b j : Fin n→ℤ))) (Sum.inl i)=(b.repr (b j) i:ℝ)
    rw [←hb j,E.symm_apply_apply,b.repr_self_apply]
    by_cases h : j=i
    · subst j
      rw [Pi.single_eq_same,if_pos rfl]
      norm_num
    · rw [Pi.single_eq_of_ne (fun he => h (Sum.inl_injective he.symm)),if_neg h]
      norm_num
  refine ⟨ℓ,?_⟩
  intro z
  exact congrArg (fun f : N→ₗ[ℤ]ℝ => f z) hF

/-- Equality of the actual real outward-moment cones forces nonnegative
true integer coordinates of every other candidate normal vector. -/
theorem actualPeriodCone_mem_iff_nonneg_integer_coordinates
    (P : Submodule ℝ (Fin n→ℝ)) (b : Basis I ℤ (stockProperPeriodSubmodule P))
    (z : stockProperPeriodSubmodule P) (hz : ∀ ξ∈actualMarkedMomentCone
      (fun i : I=>stockIntegralPeriodCast (b i : Fin n→ℤ)),ξ (stockIntegralPeriodCast z)≤0) :
    ∀ i,0≤ b.repr z i := by
  classical
  intro i
  obtain ⟨ℓ,hℓ⟩ := actualStockPeriodBasis_exists_dual_test P b i
  have hneg : -ℓ∈actualMarkedMomentCone (fun j:I=>stockIntegralPeriodCast (b j : Fin n→ℤ)) := by
    intro j
    change -ℓ (stockIntegralPeriodCast (b j : Fin n→ℤ))≤0
    rw [hℓ (b j),b.repr_self_apply]
    exact neg_nonpos.mpr (by split <;> norm_num)
  have hz' : -ℓ (stockIntegralPeriodCast z)≤0 := hz (-ℓ) hneg
  rw [hℓ z] at hz'
  have h0 : (0:ℝ)≤(b.repr z i:ℝ) := neg_nonpos.mp hz'
  exact_mod_cast h0

end CannasHarness.Chapter28ActualMarkedPeriodDualTests
