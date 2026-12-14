import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The exact complex disk inverse of w ↦ w/(1+‖w‖²), with its continuous
closed formula and precise open disk domain and range. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
noncomputable section
open Set Function
namespace CannasHarness.Smooth.Ch25SU2

def radialUnitDisk : Set ℂ := {w | Complex.normSq w < 1}
def radialHalfDisk : Set ℂ := {s | Complex.normSq s < 1/4}

theorem radialUnitDisk_norm (w : ℂ) : w ∈ radialUnitDisk ↔ ‖w‖ < 1 := by
  change Complex.normSq w < 1 ↔ _
  rw [Complex.normSq_eq_norm_sq]
  constructor <;> intro h <;> nlinarith [norm_nonneg w]

theorem radialHalfDisk_norm (s : ℂ) : s ∈ radialHalfDisk ↔ ‖s‖ < 1/2 := by
  change Complex.normSq s < 1/4 ↔ _
  rw [Complex.normSq_eq_norm_sq]
  constructor <;> intro h <;> nlinarith [norm_nonneg s]

theorem radialUnitDisk_eq_ball : radialUnitDisk = Metric.ball 0 1 := by
  ext w
  rw [radialUnitDisk_norm,Metric.mem_ball,dist_zero_right]

theorem radialHalfDisk_eq_ball : radialHalfDisk = Metric.ball 0 (1/2) := by
  ext w
  rw [radialHalfDisk_norm,Metric.mem_ball,dist_zero_right]

def complexRadialResponse (w : ℂ) : ℂ := ((1+Complex.normSq w)⁻¹ : ℝ) • w

def radialInverseFactor (s : ℂ) : ℝ := 2/(1+Real.sqrt (1-4*Complex.normSq s))
def complexRadialResponseInverse (s : ℂ) : ℂ := radialInverseFactor s • s

private theorem realScale_normSq (a : ℝ) (w : ℂ) :
    Complex.normSq (a • w) = a^2*Complex.normSq w := by
  rw [Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal,pow_two]

private theorem one_add_normSq_pos (w : ℂ) : 0 < 1+Complex.normSq w :=
  add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg w)

theorem complexRadialResponse_normSq (w : ℂ) :
    Complex.normSq (complexRadialResponse w) = Complex.normSq w/(1+Complex.normSq w)^2 := by
  rw [complexRadialResponse,realScale_normSq,inv_pow,div_eq_mul_inv,mul_comm]

theorem complexRadialResponse_mapsTo : MapsTo complexRadialResponse radialUnitDisk radialHalfDisk := by
  intro w hw
  have hu : Complex.normSq w < 1 := hw
  change Complex.normSq (complexRadialResponse w) < 1/4
  rw [complexRadialResponse_normSq]
  apply (div_lt_iff₀ (pow_pos (one_add_normSq_pos w) _)).mpr
  have hs : 0 < (1-Complex.normSq w)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt hu))
  nlinarith

theorem complexRadialResponse_injOn : InjOn complexRadialResponse radialUnitDisk := by
  intro a ha b hb h
  have hnorm := congrArg Complex.normSq h
  rw [complexRadialResponse_normSq,complexRadialResponse_normSq] at hnorm
  let x := Complex.normSq a
  let y := Complex.normSq b
  have hx : x < 1 := ha
  have hy : y < 1 := hb
  have hp : x*(1+y)^2 = y*(1+x)^2 := (div_eq_div_iff
    (pow_ne_zero _ (ne_of_gt (one_add_normSq_pos a)))
    (pow_ne_zero _ (ne_of_gt (one_add_normSq_pos b)))).mp hnorm
  have he : x*y < 1 := calc
    x*y ≤ 1*y := mul_le_mul_of_nonneg_right hx.le (Complex.normSq_nonneg b)
    _ = y := one_mul _
    _ < 1 := hy
  have hxy : x = y := by
    have hh : (x-y)*(1-x*y)=0 := by linear_combination hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (ne_of_gt he)))
  change ((1+x)⁻¹ : ℝ) • a = ((1+y)⁻¹ : ℝ) • b at h
  rw [← hxy] at h
  have hk := congrArg (fun w : ℂ => (1+x) • w) h
  rw [smul_smul,smul_smul,mul_inv_cancel₀ (ne_of_gt (one_add_normSq_pos a)),one_smul,one_smul] at hk
  exact hk

private theorem radialInverse_square_and_scale {s : ℂ} (hs : s ∈ radialHalfDisk) :
    Complex.normSq (complexRadialResponseInverse s) < 1 ∧
      1+Complex.normSq (complexRadialResponseInverse s) = radialInverseFactor s := by
  let y := Complex.normSq s
  have hy : y < 1/4 := hs
  let d := Real.sqrt (1-4*y)
  have hd : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hd₂ : d^2 = 1-4*y := Real.sq_sqrt (by linarith)
  have hn : 0 < 1+d := by linarith
  let q : ℝ := 2/(1+d)
  have hsquare : Complex.normSq (complexRadialResponseInverse s) = q^2*y :=
    realScale_normSq q s
  have hm : q^2*y = (1-d)/(1+d) := by
    unfold q
    field_simp [ne_of_gt hn]
    nlinarith [hd₂]
  rw [hsquare,hm]
  constructor
  · apply (div_lt_iff₀ hn).mpr
    linarith
  · change 1+(1-d)/(1+d) = 2/(1+d)
    field_simp [ne_of_gt hn]
    ring

theorem complexRadialResponseInverse_mapsTo :
    MapsTo complexRadialResponseInverse radialHalfDisk radialUnitDisk :=
  fun _ hs => (radialInverse_square_and_scale hs).1

theorem complexRadialResponse_right_inverse {s : ℂ} (hs : s ∈ radialHalfDisk) :
    complexRadialResponse (complexRadialResponseInverse s) = s := by
  rw [complexRadialResponse,(radialInverse_square_and_scale hs).2]
  change (radialInverseFactor s)⁻¹ • (radialInverseFactor s • s) = s
  have hq : 0 < radialInverseFactor s :=
    div_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _))
  rw [smul_smul,inv_mul_cancel₀ (ne_of_gt hq),one_smul]

theorem complexRadialResponse_left_inverse {w : ℂ} (hw : w ∈ radialUnitDisk) :
    complexRadialResponseInverse (complexRadialResponse w) = w :=
  complexRadialResponse_injOn
    (complexRadialResponseInverse_mapsTo (complexRadialResponse_mapsTo hw)) hw
    (complexRadialResponse_right_inverse (complexRadialResponse_mapsTo hw))

theorem complexRadialResponse_continuous : Continuous complexRadialResponse :=
  ((continuous_const.add Complex.continuous_normSq).inv₀ (fun w =>
    ne_of_gt (one_add_normSq_pos w))).smul continuous_id

theorem complexRadialResponseInverse_continuous : Continuous complexRadialResponseInverse := by
  have hs : Continuous (fun s : ℂ => Real.sqrt (1-4*Complex.normSq s)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul Complex.continuous_normSq))
  exact (continuous_const.div (continuous_const.add hs) (fun s =>
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg (1-4*Complex.normSq s))))).smul
    continuous_id

def complexRadialDiskHomeomorph : ↥radialUnitDisk ≃ₜ ↥radialHalfDisk where
  toFun w := ⟨complexRadialResponse w.val,complexRadialResponse_mapsTo w.property⟩
  invFun s := ⟨complexRadialResponseInverse s.val,complexRadialResponseInverse_mapsTo s.property⟩
  left_inv w := Subtype.ext (complexRadialResponse_left_inverse w.property)
  right_inv s := Subtype.ext (complexRadialResponse_right_inverse s.property)
  continuous_toFun := (complexRadialResponse_continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (complexRadialResponseInverse_continuous.comp continuous_subtype_val).subtype_mk _

#print axioms radialUnitDisk_eq_ball
#print axioms radialHalfDisk_eq_ball
#print axioms complexRadialResponse_injOn
#print axioms complexRadialResponse_right_inverse
#print axioms complexRadialDiskHomeomorph
end CannasHarness.Smooth.Ch25SU2
