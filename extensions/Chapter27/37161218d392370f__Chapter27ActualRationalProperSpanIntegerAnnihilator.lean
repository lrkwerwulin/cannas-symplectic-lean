import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Rat.Cast.CharZero

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section
open Set Function
open scoped BigOperators
namespace CannasHarness.Smooth.Ch27HigherRank

variable {I J : Type*} [Fintype I] [DecidableEq I]

/-- Genuine expansion of an actual finite real or rational coordinate
vector in its literal single-coordinate vectors. -/
theorem actual_finite_coordinate_unit_sum {K : Type*} [Semiring K] (v : I → K) :
    ∑ i : I, v i • Pi.single i (1 : K) = v := by
  funext j
  simp [Finset.sum_apply,Pi.single_apply]

/-- Exact common positive denominator for an actual finite rational
row. Returned integers are normalized against the same scalar on all
coordinates. -/
theorem actual_finite_rational_row_clear_denominators (a : I → ℚ) :
    ∃ (N : ℕ) (z : I → ℤ), 0<N ∧ ∀ i, (z i : ℚ)=(N : ℚ)*a i := by
  let N := ∏ i : I, (a i).den
  let E (i : I) := ∏ j ∈ (Finset.univ : Finset I).erase i, (a j).den
  let z (i : I) : ℤ := (a i).num * (E i : ℤ)
  have hN : 0<N := Finset.prod_pos (fun j _ => (a j).den_pos)
  refine ⟨N,z,hN,?_⟩
  intro i
  have hDen : ((a i).den : ℚ) ≠ 0 := by exact_mod_cast (a i).den_nz
  have hNum : ((a i).num : ℚ)=a i*((a i).den : ℚ) :=
    (div_eq_iff hDen).mp (a i).num_div_den
  have hProd : (a i).den * E i=N :=
    Finset.mul_prod_erase (Finset.univ : Finset I) (fun j => (a j).den) (Finset.mem_univ i)
  change (((a i).num * (E i : ℤ) : ℤ) : ℚ)=(N : ℚ)*a i
  rw [Int.cast_mul,Int.cast_natCast,← hProd,Nat.cast_mul,hNum]
  ring

/-- The proper REAL span of actual integer columns admits a nonzero
INTEGER row annihilator. Propriety first descends to their rational
span by the literal coordinate-unit basis. The actual rational dual
row is then cleared by one genuine common positive denominator. -/
theorem actual_integer_columns_proper_span_has_integer_annihilator
    (k : J → I → ℤ)
    (hR : Submodule.span ℝ (range (fun j i => (k j i : ℝ))) ≠ ⊤) :
    ∃ z : I → ℤ, z≠0 ∧ ∀ j : J, ∑ i : I, (z i : ℝ)*(k j i : ℝ)=0 := by
  let R : Submodule ℝ (I → ℝ) := Submodule.span ℝ (range (fun j i => (k j i : ℝ)))
  let P : Submodule ℚ (I → ℚ) := Submodule.span ℚ (range (fun j i => (k j i : ℚ)))
  have hCast (v : I → ℚ) (hv : v∈P) : (fun i => (v i : ℝ))∈R := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j,rfl⟩ := hv
      exact Submodule.subset_span ⟨j,funext fun i => (Rat.cast_intCast (k j i)).symm⟩
    | zero =>
      have hz : (fun i : I => (((0 : I → ℚ) i : ℚ) : ℝ)) = (0 : I → ℝ) := by
        funext i
        simp
      rw [hz]
      exact R.zero_mem
    | add x y _ _ hx hy =>
      have he : (fun i => (((x+y) i : ℚ) : ℝ)) =
          (fun i => (x i : ℝ)) + (fun i => (y i : ℝ)) := by
        funext i
        exact Rat.cast_add (x i) (y i)
      rw [he]
      exact R.add_mem hx hy
    | smul a x _ hx =>
      have he : (fun i => (((a•x) i : ℚ) : ℝ)) = (a : ℝ) • (fun i => (x i : ℝ)) := by
        funext i
        exact Rat.cast_mul a (x i)
      rw [he]
      exact R.smul_mem (a : ℝ) hx
  have hP : P<⊤ := lt_top_iff_ne_top.mpr (by
    intro hp
    apply hR
    apply top_unique
    intro v _
    have hBasis (i : I) : Pi.single i (1 : ℝ)∈R := by
      have hQ : Pi.single i (1 : ℚ)∈P := hp.symm ▸ Submodule.mem_top
      have hh := hCast (Pi.single i (1 : ℚ)) hQ
      have he : (fun j => (((Pi.single i (1 : ℚ) : I → ℚ) j : ℚ) : ℝ)) = Pi.single i (1 : ℝ) := by
        funext j
        by_cases hji : j=i <;> simp [hji]
      rwa [he] at hh
    rw [← actual_finite_coordinate_unit_sum v]
    exact R.sum_mem (fun i _ => R.smul_mem (v i) (hBasis i)))
  obtain ⟨ell,hell,hLP⟩ := P.exists_le_ker_of_lt_top hP
  let a (i : I) := ell (Pi.single i (1 : ℚ))
  have hEval (v : I → ℚ) : ell v=∑ i : I, a i*v i := by
    calc
      ell v = ell (∑ i : I, v i • Pi.single i (1 : ℚ)) :=
        congrArg ell (actual_finite_coordinate_unit_sum v).symm
      _ = ∑ i : I, a i*v i := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,smul_eq_mul]
        exact mul_comm _ _
  obtain ⟨N,z,hN,hZa⟩ := actual_finite_rational_row_clear_denominators a
  have hN' : (N : ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  refine ⟨z,?_,?_⟩
  · intro hz
    apply hell
    have hA (i : I) : a i=0 := (mul_eq_zero.mp ((hZa i).symm.trans (by rw [hz,Pi.zero_apply,Int.cast_zero]))).resolve_left hN'
    apply LinearMap.ext
    intro v
    rw [hEval]
    change (∑ i : I, a i*v i)=0
    simp [hA]
  · intro j
    have hEll : ell (fun i => (k j i : ℚ))=0 :=
      hLP (Submodule.subset_span ⟨j,rfl⟩)
    have hRat : ∑ i : I, (z i : ℚ)*(k j i : ℚ)=0 := by
      simp_rw [hZa,mul_assoc]
      rw [← Finset.mul_sum,← hEval,hEll,mul_zero]
    exact_mod_cast hRat

#print axioms actual_finite_coordinate_unit_sum
#print axioms actual_finite_rational_row_clear_denominators
#print axioms actual_integer_columns_proper_span_has_integer_annihilator
end CannasHarness.Smooth.Ch27HigherRank
