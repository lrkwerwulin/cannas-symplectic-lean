import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section

open Set Function BigOperators
namespace CannasHarness.Chapter28ActualCommonLatticeOppositeEdge

variable {E Z ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup Z]

private theorem coordinate_of_given_lattice_realification [Fintype ι]
    (A : Z →ₗ[ℤ] E) (B : Module.Basis ι ℤ Z) (R : Module.Basis ι ℝ E)
    (hR : ∀ i, A (B i) = R i) (z : Z) (i : ι) :
    R.coord i (A z) = (B.repr z i : ℝ) := by
  classical
  have hZ : A z = ∑ j, (B.repr z j : ℝ) • R j := by
    calc
      A z = A (∑ j, B.repr z j • B j) := congrArg A (B.sum_repr z).symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul,hR,Int.cast_smul_eq_zsmul ℝ]
  rw [hZ,map_sum]
  simp only [map_smul,smul_eq_mul,Module.Basis.coord_apply,Module.Basis.repr_self_apply]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl,mul_one]
  · intro j _ hj
    rw [if_neg hj,mul_zero]
  · intro h
    exact (h (Finset.mem_univ i)).elim

/-- In one actual common integral lattice, opposite inward primitive
basis columns along the same physical edge force equal positive edge
lengths and literal negation of the two lattice vectors. The real
frames are the actual specified extensions of the integral frames. -/
theorem opposite_actual_integral_edge_axes_equal_length_and_negated [Fintype ι] [Fintype κ]
    (A : Z →ₗ[ℤ] E) (hA : Injective A)
    (B : Module.Basis ι ℤ Z) (C : Module.Basis κ ℤ Z)
    (R : Module.Basis ι ℝ E) (S : Module.Basis κ ℝ E)
    (hR : ∀ i, A (B i) = R i) (hS : ∀ j, A (C j) = S j)
    (i : ι) (j : κ) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hOpp : s • R i = -(t • S j)) :
    s = t ∧ C j = -B i := by
  classical
  let a : ℤ := -B.repr (C j) i
  let b : ℤ := -C.repr (B i) j
  have hARead : R.coord i (S j) = (B.repr (C j) i : ℝ) := by
    rw [← hS j]
    exact coordinate_of_given_lattice_realification A B R hR (C j) i
  have hBRead : S.coord j (R i) = (C.repr (B i) j : ℝ) := by
    rw [← hR i]
    exact coordinate_of_given_lattice_realification A C S hS (B i) j
  have hsOwn : R.coord i (R i) = 1 := by simp [Module.Basis.coord_apply]
  have htOwn : S.coord j (S j) = 1 := by simp [Module.Basis.coord_apply]
  have hsa : s = t * (a:ℝ) := by
    have h := congrArg (R.coord i) hOpp
    simp only [map_neg,map_smul,smul_eq_mul,hsOwn,mul_one,hARead] at h
    simpa only [a,Int.cast_neg,mul_neg] using h
  have htb : t = s * (b:ℝ) := by
    have h := congrArg (S.coord j) hOpp
    simp only [map_neg,map_smul,smul_eq_mul,htOwn,mul_one,hBRead] at h
    have hh : t = -(s * (C.repr (B i) j : ℝ)) := by linarith
    simpa only [b,Int.cast_neg,mul_neg] using hh
  have haR : 0 < (a:ℝ) := by
    by_contra hn
    have hz := mul_nonpos_of_nonneg_of_nonpos ht.le (not_lt.mp hn)
    rw [← hsa] at hz
    exact hs.not_ge hz
  have hbR : 0 < (b:ℝ) := by
    by_contra hn
    have hz := mul_nonpos_of_nonneg_of_nonpos hs.le (not_lt.mp hn)
    rw [← htb] at hz
    exact ht.not_ge hz
  have haZ : 0 < a := by exact_mod_cast haR
  have hbZ : 0 < b := by exact_mod_cast hbR
  have hM : s * 1 = s * ((a:ℝ)*(b:ℝ)) := by
    calc
      s * 1 = s := mul_one _
      _ = t*(a:ℝ) := hsa
      _ = s*((a:ℝ)*(b:ℝ)) := by rw [htb]; ring
  have hABR : (a:ℝ)*(b:ℝ)=1 := (mul_left_cancel₀ hs.ne' hM).symm
  have hAB : a*b=1 := by exact_mod_cast hABR
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have haLe : a ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hb1 haZ.le
    rwa [mul_one,hAB] at hh
  have haOne : a = 1 := le_antisymm haLe ha1
  have hLen : s = t := by simpa only [haOne,Int.cast_one,mul_one] using hsa
  refine ⟨hLen,hA ?_⟩
  rw [map_neg,hR,hS]
  have hPhysical : R i = -S j := by
    rw [hLen,← smul_neg] at hOpp
    exact (smul_right_injective E ht.ne') hOpp
  rw [hPhysical,neg_neg]

#print axioms opposite_actual_integral_edge_axes_equal_length_and_negated
end CannasHarness.Chapter28ActualCommonLatticeOppositeEdge
