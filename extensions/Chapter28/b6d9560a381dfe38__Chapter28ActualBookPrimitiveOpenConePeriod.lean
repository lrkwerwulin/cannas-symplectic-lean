import CannasHarness.Chapter28ActualPrimitiveIntegerRayReadout
import CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section

open Set BigOperators
namespace CannasHarness.Chapter28ActualBookPrimitiveOpenConePeriod
open CannasHarness.Chapter28ActualPrimitiveIntegerRayReadout
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice

variable {n : ℕ}
local notation "Z" => (Fin n → ℤ)
local notation "D" => (Fin n → ℝ)
local notation "ιℤ" => actualBookIntegralLieEmbedding n

private theorem open_lie_cone_has_nonzero_point (hn : 0 < n) (U : Set D)
    (ho : IsOpen U) (he : U.Nonempty) : ∃ x ∈ U, x ≠ 0 := by
  obtain ⟨x,hx⟩ := he
  by_cases hz : x = 0
  · subst x
    obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp ho (0:D) hx
    let i : Fin n := ⟨0,hn⟩
    let y : D := Pi.single i (r/2)
    have hy : y ∈ Metric.ball (0:D) r := by
      rw [Metric.mem_ball,dist_zero_right]
      apply (pi_norm_lt_iff hr).mpr
      intro j
      change ‖(Pi.single i (r/2 : ℝ) : D) j‖ < r
      rw [Pi.single_apply]
      split_ifs
      · rw [Real.norm_eq_abs,abs_of_pos (half_pos hr)]
        linarith
      · simpa only [norm_zero] using hr
    refine ⟨y,hB hy,?_⟩
    intro h
    have hi := congrFun h i
    change (Pi.single i (r/2 : ℝ) : D) i = 0 at hi
    rw [Pi.single_eq_same] at hi
    exact (ne_of_gt (half_pos hr)) hi
  · exact ⟨x,hx,hz⟩

private theorem integer_point_of_open_positive_cone (hn : 0 < n) (U : Set D)
    (ho : IsOpen U) (hne : U.Nonempty)
    (hPos : ∀ (s : ℝ), 0 < s → ∀ x ∈ U, s • x ∈ U) :
    ∃ a : Z, a ≠ 0 ∧ ιℤ a ∈ U := by
  obtain ⟨x,hx,hx0⟩ := open_lie_cone_has_nonzero_point hn U ho hne
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp ho x hx
  let δ : ℝ := min r ‖x‖
  have hδ : 0 < δ := lt_min hr (norm_pos_iff.mpr hx0)
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hδ
  let m : ℝ := (k : ℝ) + 1
  have hm : 0 < m := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one
  have hSmall : 1/m < δ := hk
  let a : Z := fun i ↦ ⌊m * x i⌋
  let y : D := (1/m) • ιℤ a
  have hN : ‖y-x‖ < δ := by
    apply (pi_norm_lt_iff hδ).mpr
    intro i
    have hle : (a i : ℝ) ≤ x i*m := by
      rw [mul_comm (x i) m]
      exact Int.floor_le _
    have hlt : x i*m < (a i : ℝ)+1 := by
      rw [mul_comm (x i) m]
      exact Int.lt_floor_add_one _
    have hdiff : (y-x) i = (a i : ℝ)/m - x i := by
      change (1/m) * (a i : ℝ) - x i = (a i : ℝ)/m - x i
      simp only [div_eq_mul_inv]
      ring
    have hBack : x i - (a i : ℝ)/m < 1/m := by
      calc
        x i - (a i : ℝ)/m = (x i*m-(a i : ℝ))/m := by field_simp
        _ < 1/m := div_lt_div_of_pos_right (by linarith only [hlt]) hm
    rw [hdiff,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hm).mpr hle)),neg_sub]
    exact hBack.trans hSmall
  have hy : y ∈ U := hB (by
    rw [Metric.mem_ball,dist_eq_norm]
    exact hN.trans_le (min_le_left _ _))
  have ha : a ≠ 0 := by
    intro h
    have hy0 : y = 0 := by simp only [y,h,map_zero,smul_zero]
    have hl : ‖y-x‖ < ‖x‖ := hN.trans_le (min_le_right _ _)
    rw [hy0,zero_sub,norm_neg] at hl
    exact (lt_irrefl _) hl
  have hmy : m • y = ιℤ a := by
    rw [show y = (1/m) • ιℤ a from rfl,smul_smul,one_div,mul_inv_cancel₀ hm.ne',one_smul]
  exact ⟨a,ha,hmy ▸ hPos m hm y hy⟩

private theorem actualIntegerLie_cast_dot (c a : Z) :
    ((c ⬝ᵥ a : ℤ) : ℝ) = ιℤ c ⬝ᵥ ιℤ a := by
  simp only [dotProduct,Int.cast_sum,Int.cast_mul,actualBookIntegralLieEmbedding_apply]

/-- The real time parameter is the original period-one torus map, not
a newly chosen abstract one-dimensional period group. -/
theorem actualBookPrimitiveIntegerDirection_literal_return (z c : Z) (hc : c ⬝ᵥ z = 1) (t : ℝ) :
    actualBookUnitTimeParameter n (t • ιℤ z) = 1 ↔ ∃ k : ℤ, (k : ℝ) = t := by
  rw [actualBookUnitTimeParameter_eq_one_iff]
  constructor
  · rintro ⟨a,ha⟩
    have he : ιℤ c ⬝ᵥ ιℤ z = 1 := by rw [← actualIntegerLie_cast_dot,hc,Int.cast_one]
    refine ⟨c ⬝ᵥ a,?_⟩
    rw [actualIntegerLie_cast_dot,ha,dotProduct_smul,he,smul_eq_mul,mul_one]
  · rintro ⟨k,rfl⟩
    refine ⟨k • z,?_⟩
    ext i
    change (((k • z) i : ℤ) : ℝ) = (k : ℝ) * (z i : ℝ)
    rw [Pi.smul_apply]
    exact Int.cast_mul k (z i)

/-- A nonempty open positive cone in the whole original positive-rank
Lie space contains a primitive integral direction with exactly the
original period-one return times. No integral frame of the cone is
supplied. -/
theorem actualBookPrimitiveDirection_in_open_positive_cone (hn : 0 < n) (U : Set D)
    (ho : IsOpen U) (hne : U.Nonempty)
    (hPos : ∀ (s : ℝ), 0 < s → ∀ x ∈ U, s • x ∈ U) :
    ∃ z c : Z, ιℤ z ∈ U ∧ c ⬝ᵥ z = 1 ∧ z ≠ 0 ∧
      (∀ (m : ℤ) (u : Z), m • u = z → IsUnit m) ∧
      ∀ t : ℝ, actualBookUnitTimeParameter n (t • ιℤ z) = 1 ↔ ∃ k : ℤ, (k : ℝ) = t := by
  obtain ⟨a,ha0,ha⟩ := integer_point_of_open_positive_cone hn U ho hne hPos
  obtain ⟨d,z,c,hd,hm,hc⟩ := actualIntegerRay_primitive_with_readout a ha0
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hzScale : ιℤ z = (1 / (d : ℝ)) • ιℤ a := by
    ext i
    have h : d * z i = a i := congrFun hm i
    have hR : (d : ℝ) * (z i : ℝ) = (a i : ℝ) := by exact_mod_cast h
    change (z i : ℝ) = (1/(d:ℝ)) * (a i:ℝ)
    rw [← hR,one_div,← mul_assoc,inv_mul_cancel₀ hdR.ne',one_mul]
  obtain ⟨hz0,hprim⟩ := actualIntegerRay_primitive_of_readout z c hc
  refine ⟨z,c,?_,hc,hz0,hprim,actualBookPrimitiveIntegerDirection_literal_return z c hc⟩
  rw [hzScale]
  exact hPos _ (one_div_pos.mpr hdR) _ ha

#print axioms actualBookPrimitiveIntegerDirection_literal_return
#print axioms actualBookPrimitiveDirection_in_open_positive_cone
end CannasHarness.Chapter28ActualBookPrimitiveOpenConePeriod
