import CannasHarness.CodexAIGCChapter05BilliardNormal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace Topology
open Set Filter

namespace CannasHarness.Smooth.Ch05Billiard

def leftQuarterTurn (a : Plane) : Plane := WithLp.toLp 2 ![-a 1,a 0]

@[simp] theorem leftQuarterTurn_apply_zero (a : Plane) : leftQuarterTurn a 0 = -a 1 := rfl

@[simp] theorem leftQuarterTurn_apply_one (a : Plane) : leftQuarterTurn a 1 = a 0 := rfl

/-- For a counterclockwise unit tangent and a strict tangential speed, this is
the particular inward unit vector, not the outward vector with the same speed. -/
def inwardUnitVelocity (a : Plane) (v : ℝ) : Plane :=
  v • a + Real.sqrt (1 - v^2) • leftQuarterTurn a

theorem plane_inner_coords (u v : Plane) : ⟪u,v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two,Pi.star_apply,
    star_trivial]
  ring

theorem inwardUnitVelocity_spec (a : Plane) (v : ℝ) (ha : ‖a‖ = 1) (hv : |v| < 1) :
    ‖inwardUnitVelocity a v‖ = 1 ∧ ⟪inwardUnitVelocity a v,a⟫_ℝ = v ∧
      chordDet (inwardUnitVelocity a v) a < 0 := by
  let s := Real.sqrt (1-v^2)
  have hsq : v^2 < 1 := by
    have h := (sq_lt_sq₀ (abs_nonneg v) (by norm_num : (0 : ℝ) ≤ 1)).mpr hv
    simpa only [sq_abs,one_pow] using h
  have hsarg : 0 < 1-v^2 := sub_pos.mpr hsq
  have hs : 0 < s := Real.sqrt_pos.mpr hsarg
  have hsS : v^2+s^2 = 1 := by
    change v^2 + (Real.sqrt (1-v^2))^2 = 1
    rw [Real.sq_sqrt hsarg.le]
    ring
  have haa : (a 0)^2+(a 1)^2 = 1 := by
    have h := real_inner_self_eq_norm_sq a
    rw [ha,one_pow,plane_inner_coords] at h
    convert h using 1; ring
  let u := inwardUnitVelocity a v
  change ‖u‖ = 1 ∧ ⟪u,a⟫_ℝ = v ∧ chordDet u a < 0
  have hU0 : u 0 = v * a 0 + s * (-a 1) := rfl
  have hU1 : u 1 = v * a 1 + s * a 0 := rfl
  have hnorm : ⟪u,u⟫_ℝ = (v^2+s^2)*((a 0)^2+(a 1)^2) := by
    rw [plane_inner_coords,hU0,hU1]
    ring
  rw [hsS,haa,mul_one] at hnorm
  have hn : ‖u‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hnorm
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hnorm)
  have hi : ⟪u,a⟫_ℝ = v * ((a 0)^2+(a 1)^2) := by
    rw [plane_inner_coords,hU0,hU1]
    ring
  rw [haa,mul_one] at hi
  have hd : chordDet u a = -s*((a 0)^2+(a 1)^2) := by
    rw [chordDet,hU0,hU1]
    ring
  rw [haa,mul_one] at hd
  exact ⟨hn,hi,hd ▸ neg_lt_zero.mpr hs⟩

/-- The natural tangential and signed normal components determine a plane
vector, using the actual Euclidean norm. -/
theorem eq_of_tangential_normal_eq (a u w : Plane) (ha : ‖a‖ = 1)
    (hinner : ⟪u,a⟫_ℝ = ⟪w,a⟫_ℝ) (hdet : chordDet u a = chordDet w a) : u = w := by
  have hi : ⟪u-w,a⟫_ℝ = 0 := by rw [inner_sub_left,hinner,sub_self]
  have hd : chordDet (u-w) a = 0 := by
    rw [← outwardDetNormal_apply,map_sub,outwardDetNormal_apply,outwardDetNormal_apply,hdet,sub_self]
  have h := det_product_eq_gram (u-w) a a
  rw [hi,hd,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,ha,one_pow] at h
  have hz : ‖u-w‖ = 0 := by nlinarith only [h,norm_nonneg (u-w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- The strict inward branch is unique among unit vectors. -/
theorem inwardUnitVelocity_unique (a u : Plane) (v : ℝ)
    (ha : ‖a‖ = 1) (hv : |v| < 1) (hu : ‖u‖ = 1)
    (hinner : ⟪u,a⟫_ℝ = v) (hdet : chordDet u a < 0) :
    u = inwardUnitVelocity a v := by
  let w := inwardUnitVelocity a v
  obtain ⟨hw,hwi,hwd⟩ := inwardUnitVelocity_spec a v ha hv
  apply eq_of_tangential_normal_eq a u w ha (hinner.trans hwi.symm)
  have hU := det_product_eq_gram u a a
  have hW := det_product_eq_gram w a a
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,ha,hu,hinner] at hU
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,ha,hw,hwi] at hW
  have hEq : (-chordDet u a)^2 = (-chordDet w a)^2 := by nlinarith only [hU,hW]
  exact neg_injective ((sq_eq_sq₀ (neg_nonneg.mpr hdet.le) (neg_nonneg.mpr hwd.le)).mp hEq)

end CannasHarness.Smooth.Ch05Billiard
