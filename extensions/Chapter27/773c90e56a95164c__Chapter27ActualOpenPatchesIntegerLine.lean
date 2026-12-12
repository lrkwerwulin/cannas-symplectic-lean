import CannasHarness.Chapter27ActualIntegerPivotLine
import Mathlib.Algebra.Order.Floor.Ring

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

noncomputable section
open Set Function Metric Topology

namespace CannasHarness.Smooth.Ch27ActualIntegerLine
variable {I : Type*} [Fintype I]

/-- Actual uniform coordinate approximation by one positive rescaling
of a true integer vector. The integer entries are floors at one common
resolution. This is stronger than a postulated density of line choices. -/
theorem actual_scaled_integer_vector_approx (d : I → ℝ) (ε : ℝ) (hε : 0<ε) :
    ∃ (k : I → ℤ) (s : ℝ), 0<s ∧ ‖s • integerRealDirection k-d‖<ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (ε⁻¹)
  have hNp : 0<(N : ℝ) := (inv_pos.mpr hε).trans hN
  have hMul : 1<(N : ℝ)*ε :=
    (div_lt_iff₀ hε).mp (by simpa only [one_div] using hN)
  let s : ℝ := 1/(N : ℝ)
  have hs : s<ε := (div_lt_iff₀ hNp).mpr (by simpa only [mul_comm] using hMul)
  let k (i : I) : ℤ := ⌊(N : ℝ)*d i⌋
  refine ⟨k,s,div_pos zero_lt_one hNp,(pi_norm_lt_iff hε).mpr ?_⟩
  intro i
  have hU : (k i : ℝ) ≤ (N : ℝ)*d i := Int.floor_le _
  have hL : (N : ℝ)*d i < (k i : ℝ)+1 := Int.lt_floor_add_one _
  have hsEq : s*(k i : ℝ) = (k i : ℝ)/(N : ℝ) := by
    simp only [s,div_eq_mul_inv,one_mul]
    ring
  have hD1 : s*(k i : ℝ)≤d i := by
    rw [hsEq]
    apply (div_le_iff₀ hNp).mpr
    simpa only [mul_comm] using hU
  have hD2 : d i < s*(k i : ℝ)+s := by
    rw [hsEq, show s = 1/(N : ℝ) by rfl, ← add_div]
    apply (lt_div_iff₀ hNp).mpr
    simpa only [mul_comm] using hL
  change ‖s*(k i : ℝ)-d i‖<ε
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hD1)]
  linarith

section Patches
variable [DecidableEq I] [Nonempty I]

/-- TWO actual nonempty open image patches have one nonzero integer
line direction whose actual transpose images meet in a nonempty open
set. Each common projected value has genuine endpoints in both patches
on one REAL affine line. No genericity, regularity or fiber-connectivity
is asserted as a consequence of density. -/
theorem actual_open_patches_share_integer_line_projection
    (U V : Set (I → ℝ)) (hU : IsOpen U) (hV : IsOpen V)
    (hneU : U.Nonempty) (hneV : V.Nonempty) :
    ∃ (k : I → ℤ) (j : I), k j≠0 ∧
      IsOpen (integerPivotProjection k j '' U ∩ integerPivotProjection k j '' V) ∧
      (integerPivotProjection k j '' U ∩ integerPivotProjection k j '' V).Nonempty ∧
      ∀ q ∈ integerPivotProjection k j '' U ∩ integerPivotProjection k j '' V,
        ∃ (a b : I → ℝ) (t : ℝ), a∈U ∧ b∈V ∧
          integerPivotProjection k j a=q ∧ integerPivotProjection k j b=q ∧
          b=a+t • integerRealDirection k := by
  obtain ⟨a,ha⟩ := hneU
  obtain ⟨b,hb⟩ := hneV
  have hStep (k : I → ℤ) (j : I) (hj : k j≠0) (x y : I → ℝ) (hx : x∈U) (hy : y∈V)
      (he : integerPivotProjection k j y=integerPivotProjection k j x) :
      IsOpen (integerPivotProjection k j '' U ∩ integerPivotProjection k j '' V) ∧
      (integerPivotProjection k j '' U ∩ integerPivotProjection k j '' V).Nonempty ∧
      ∀ q ∈ integerPivotProjection k j '' U ∩ integerPivotProjection k j '' V,
        ∃ (a b : I → ℝ) (t : ℝ), a∈U ∧ b∈V ∧
          integerPivotProjection k j a=q ∧ integerPivotProjection k j b=q ∧
          b=a+t • integerRealDirection k := by
    have hopen := (integerPivotProjection_surjective_open k j hj).2
    refine ⟨(hopen U hU).inter (hopen V hV),⟨_,⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩,?_⟩
    rintro q ⟨⟨p,hp,hpq⟩,⟨r,hr,hrq⟩⟩
    obtain ⟨t,ht⟩ := (integerPivotProjection_eq_iff k j hj p r).mp (hrq.trans hpq.symm)
    exact ⟨p,r,t,hp,hr,hpq,hrq,ht⟩
  by_cases hab : a=b
  · obtain ⟨j⟩ : Nonempty I := inferInstance
    let k : I → ℤ := Pi.single j 1
    have hj : k j≠0 := by simp [k]
    exact ⟨k,j,hj,hStep k j hj a a ha (hab.symm ▸ hb) rfl⟩
  · obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hV b hb
    let d := b-a
    have hd : d≠0 := sub_ne_zero.mpr (fun h => hab h.symm)
    let ε := min r (‖d‖/2)
    have hε : 0<ε := lt_min hr (half_pos (norm_pos_iff.mpr hd))
    obtain ⟨k,s,_hs,hk⟩ := actual_scaled_integer_vector_approx d ε hε
    have hk0 : k≠0 := by
      intro hkz
      have hv : integerRealDirection k=0 := by
        subst k
        funext i
        simp [integerRealDirection]
      rw [hv,smul_zero,zero_sub,norm_neg] at hk
      have hlt : ‖d‖<‖d‖/2 := hk.trans_le (min_le_right _ _)
      linarith [norm_nonneg d]
    have hpivot : ∃ j, k j≠0 := by
      by_contra! hn
      exact hk0 (funext hn)
    obtain ⟨j,hj⟩ := hpivot
    let b' := a+s • integerRealDirection k
    have hb' : b'∈V := by
      apply hB
      rw [mem_ball,dist_eq_norm]
      have hbr : b'-b=s • integerRealDirection k-d := by dsimp [b',d]; abel
      rw [hbr]
      exact hk.trans_le (min_le_left _ _)
    have he : integerPivotProjection k j b'=integerPivotProjection k j a :=
      (integerPivotProjection_eq_iff k j hj a b').mpr ⟨s,rfl⟩
    exact ⟨k,j,hj,hStep k j hj a b' ha hb' he⟩

#print axioms actual_scaled_integer_vector_approx
#print axioms actual_open_patches_share_integer_line_projection
end Patches
end CannasHarness.Smooth.Ch27ActualIntegerLine
