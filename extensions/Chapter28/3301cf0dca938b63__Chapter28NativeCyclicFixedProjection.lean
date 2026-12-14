import CannasHarness.Chapter28NativeCyclicWeightedAverage
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology
open scoped BigOperators
namespace CannasHarness.Chapter28NativeCyclicFixedProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The true closed subspace of vectors fixed by the given native
linear action, with its ordinary normed subtype topology. -/
def nativeCyclicFixedSubspace (A : E →L[ℝ] E) : Submodule ℝ E := (A-1).ker

theorem mem_nativeCyclicFixedSubspace (A : E →L[ℝ] E) (v : E) :
    v ∈ nativeCyclicFixedSubspace A ↔ A v = v := by
  change A v - v = 0 ↔ A v = v
  exact sub_eq_zero

theorem nativeCyclicFixedSubspace_closed (A : E →L[ℝ] E) :
    IsClosed (nativeCyclicFixedSubspace A : Set E) := (A-1).isClosed_ker

/-- The actual unweighted linear Reynolds average for the powers of
A; this is a projection, unlike the inverse-weighted chart average. -/
def nativeCyclicFixedAverage (A : E →L[ℝ] E) (m : ℕ) : E →L[ℝ] E :=
  (m:ℝ)⁻¹ • ∑ j ∈ Finset.range m, A^j

theorem nativeCyclicFixedAverage_mem (A : E →L[ℝ] E) (m : ℕ) (hA : A^m=1) (v : E) :
    nativeCyclicFixedAverage A m v ∈ nativeCyclicFixedSubspace A := by
  apply (mem_nativeCyclicFixedSubspace _ _).mpr
  let g (j : ℕ) := (A^j) v
  have hend : g m = g 0 := by change (A^m) v = (A^0) v; rw [hA,pow_zero]
  have hShift : (∑ j ∈ Finset.range m, g (j+1)) = ∑ j ∈ Finset.range m, g j := by
    apply add_right_cancel (b:=g 0)
    rw [← Finset.sum_range_succ' g m,Finset.sum_range_succ g m,hend]
  simp only [nativeCyclicFixedAverage,smul_apply,sum_apply,map_smul,map_sum]
  apply congrArg (fun w : E ↦ (m:ℝ)⁻¹ • w)
  calc
    (∑ j ∈ Finset.range m, A ((A^j) v)) = (∑ j ∈ Finset.range m, g (j+1)) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold g
      rw [pow_succ',mul_apply_eq_comp]
    _ = ∑ j ∈ Finset.range m, g j := hShift

theorem nativeCyclicFixedAverage_on_fixed (A : E →L[ℝ] E) (m : ℕ) (hm : 0<m)
    (v : nativeCyclicFixedSubspace A) : nativeCyclicFixedAverage A m (v:E) = v := by
  have hA : A (v:E) = v := (mem_nativeCyclicFixedSubspace A _).mp v.property
  have hP (j : ℕ) : (A^j) (v:E) = v := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ',mul_apply_eq_comp,ih,hA]
  have hM : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [nativeCyclicFixedAverage,smul_apply,sum_apply,hP,Finset.sum_const,Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hM,one_smul]

/-- Genuine continuous linear retraction of the fixed model; no
choice of a complementary chart is assumed. -/
def nativeCyclicFixedProjection (A : E →L[ℝ] E) (m : ℕ) (hA : A^m=1) :
    E →L[ℝ] nativeCyclicFixedSubspace A :=
  (nativeCyclicFixedAverage A m).codRestrict _ (nativeCyclicFixedAverage_mem A m hA)

theorem nativeCyclicFixedProjection_on_fixed (A : E →L[ℝ] E) (m : ℕ) (hm : 0<m)
    (hA : A^m=1) (v : nativeCyclicFixedSubspace A) :
    nativeCyclicFixedProjection A m hA (v:E) = v := by
  apply Subtype.ext
  exact nativeCyclicFixedAverage_on_fixed A m hm v

theorem nativeCyclicFixedProjection_comp_inclusion (A : E →L[ℝ] E) (m : ℕ) (hm : 0<m) (hA : A^m=1) :
    (nativeCyclicFixedProjection A m hA).comp (nativeCyclicFixedSubspace A).subtypeL =
      ContinuousLinearMap.id ℝ (nativeCyclicFixedSubspace A) := by
  apply ContinuousLinearMap.ext
  exact nativeCyclicFixedProjection_on_fixed A m hm hA

#print axioms mem_nativeCyclicFixedSubspace
#print axioms nativeCyclicFixedSubspace_closed
#print axioms nativeCyclicFixedAverage_mem
#print axioms nativeCyclicFixedAverage_on_fixed
#print axioms nativeCyclicFixedProjection_comp_inclusion
end CannasHarness.Chapter28NativeCyclicFixedProjection
