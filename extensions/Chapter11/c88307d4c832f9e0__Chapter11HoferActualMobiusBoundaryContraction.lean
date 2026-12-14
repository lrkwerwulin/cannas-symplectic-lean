import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual conformal fraction from the Bishop source disk. The
new estimate is quantitative collapse of its boundary away from
the concentrating pole, with varying complex center and phase. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
namespace CannasHarness.Smooth.Ch11HoferActualSeparatedMarks

def actualHoferSourceCircle : Set ℂ := {z | ‖z‖ = 1}

def actualHoferMobiusDenominator (ρ : ℝ) (u z : ℂ) : ℂ := 1 - (ρ : ℂ) * star u * z

def actualHoferBoundaryFraction (ρ : ℝ) (u η z : ℂ) : ℂ :=
  η * ((z - (ρ : ℂ) * u) / actualHoferMobiusDenominator ρ u z)

theorem actual_hofer_unit_mul_star (u : ℂ) (hu : u ∈ actualHoferSourceCircle) :
    u * star u = 1 := by
  have hu' : ‖u‖ = 1 := hu
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu']
  norm_num

theorem actual_hofer_fraction_true_denominator_margin {ρ : ℝ} (h0 : 0 ≤ ρ)
    {u z : ℂ} (hu : u ∈ actualHoferSourceCircle) (hz : z ∈ actualHoferSourceCircle) :
    1 - ρ ≤ ‖actualHoferMobiusDenominator ρ u z‖ := by
  have hU : ‖u‖ = 1 := hu
  have hZ : ‖z‖ = 1 := hz
  have hN : ‖(ρ : ℂ) * star u * z‖ = ρ := by
    rw [norm_mul,norm_mul,norm_star,hU,hZ,mul_one,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
  have hM := norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) * star u * z)
  rw [norm_one,hN] at hM
  exact hM

theorem actual_hofer_fraction_denominator_ne_zero {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    {u z : ℂ} (hu : u ∈ actualHoferSourceCircle) (hz : z ∈ actualHoferSourceCircle) :
    actualHoferMobiusDenominator ρ u z ≠ 0 := by
  apply norm_pos_iff.1
  exact (sub_pos.2 h1).trans_le (actual_hofer_fraction_true_denominator_margin h0 hu hz)

theorem actual_hofer_boundary_fraction_maps_true_circle {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) {u η z : ℂ}
    (hu : u ∈ actualHoferSourceCircle) (hη : η ∈ actualHoferSourceCircle) (hz : z ∈ actualHoferSourceCircle) :
    actualHoferBoundaryFraction ρ u η z ∈ actualHoferSourceCircle := by
  have hZ : ‖z‖ = 1 := hz
  have hE : ‖η‖ = 1 := hη
  have hDen : actualHoferMobiusDenominator ρ u z = z * star (z - (ρ : ℂ) * u) := by
    unfold actualHoferMobiusDenominator
    rw [star_sub,star_mul,Complex.star_def,Complex.conj_ofReal]
    change 1 - (ρ : ℂ) * star u * z = z * (star z - star u * (ρ : ℂ))
    rw [mul_sub,actual_hofer_unit_mul_star z hz]
    ring
  have hN : ‖actualHoferMobiusDenominator ρ u z‖ = ‖z - (ρ : ℂ) * u‖ := by
    rw [hDen,norm_mul,norm_star,hZ,one_mul]
  change ‖actualHoferBoundaryFraction ρ u η z‖ = 1
  rw [actualHoferBoundaryFraction,norm_mul,hE,one_mul,norm_div,← hN,
    div_self (norm_ne_zero_iff.2 (actual_hofer_fraction_denominator_ne_zero h0 h1 hu hz))]

theorem actual_hofer_source_circle_denominator_at_unit_radius {u z : ℂ}
    (hu : u ∈ actualHoferSourceCircle) :
    ‖1 - star u * z‖ = ‖z-u‖ := by
  have h : u * (1 - star u * z) = u-z := by
    calc
      _ = u - (u * star u) * z := by ring
      _ = _ := by rw [actual_hofer_unit_mul_star u hu,one_mul]
  have hN := congrArg norm h
  rw [norm_mul,show ‖u‖ = 1 from hu,one_mul,norm_sub_rev u z] at hN
  exact hN

theorem actual_hofer_fraction_far_denominator {ρ δ : ℝ} (h1 : ρ < 1)
    {u z : ℂ} (hu : u ∈ actualHoferSourceCircle) (hz : z ∈ actualHoferSourceCircle)
    (hδ : δ ≤ ‖z-u‖) (hε : 1-ρ ≤ δ/2) :
    δ/2 ≤ ‖actualHoferMobiusDenominator ρ u z‖ := by
  let w := (1 - (ρ : ℂ)) * star u * z
  have hN : ‖w‖ = 1-ρ := by
    change ‖(1 - (ρ : ℂ)) * star u * z‖ = 1-ρ
    rw [norm_mul,norm_mul,norm_star,show ‖u‖=1 from hu,show ‖z‖=1 from hz,
      mul_one,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1.le)]
  have hS : 1 - star u * z = actualHoferMobiusDenominator ρ u z - w := by
    unfold actualHoferMobiusDenominator w
    ring
  have hT := norm_sub_le (actualHoferMobiusDenominator ρ u z) w
  rw [hN,← hS,actual_hofer_source_circle_denominator_at_unit_radius hu] at hT
  linarith only [hT,hδ,hε]

theorem actual_hofer_fraction_exact_far_displacement {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    {u η z : ℂ} (hu : u ∈ actualHoferSourceCircle) (hz : z ∈ actualHoferSourceCircle) :
    actualHoferBoundaryFraction ρ u η z + η*u =
      (η * ((1 - (ρ : ℂ)) * (z+u))) / actualHoferMobiusDenominator ρ u z := by
  have hd := actual_hofer_fraction_denominator_ne_zero h0 h1 hu hz
  have hE : (z - (ρ : ℂ)*u) + u * actualHoferMobiusDenominator ρ u z =
      (1 - (ρ : ℂ)) * (z+u) := by
    calc
      _ = (z - (ρ : ℂ)*u) + u - (ρ : ℂ)*(u*star u)*z := by
        unfold actualHoferMobiusDenominator
        ring
      _ = _ := by rw [actual_hofer_unit_mul_star u hu]; ring
  rw [← hE,actualHoferBoundaryFraction]
  field_simp [hd]

theorem actual_hofer_fraction_collapses_far_from_pole {ρ δ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    {u η z : ℂ} (hu : u ∈ actualHoferSourceCircle) (hη : η ∈ actualHoferSourceCircle)
    (hz : z ∈ actualHoferSourceCircle) (hδ : 0 < δ) (hzδ : δ ≤ ‖z-u‖)
    (hε : 1-ρ ≤ δ/2) :
    ‖actualHoferBoundaryFraction ρ u η z + η*u‖ ≤ 4*(1-ρ)/δ := by
  have hDen := actual_hofer_fraction_far_denominator h1 hu hz hzδ hε
  have hZ := norm_add_le z u
  rw [show ‖u‖=1 from hu,show ‖z‖=1 from hz] at hZ
  have hR : ‖1 - (ρ : ℂ)‖ = 1-ρ := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h1.le)]
  rw [actual_hofer_fraction_exact_far_displacement h0 h1 hu hz,norm_div,norm_mul,norm_mul,
    show ‖η‖=1 from hη,one_mul,hR]
  calc
    _ ≤ ((1-ρ)*2) / ‖actualHoferMobiusDenominator ρ u z‖ := by
      gcongr
      exact hZ.trans_eq (by norm_num)
    _ ≤ ((1-ρ)*2) / (δ/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
    _ = _ := by ring

#print axioms actual_hofer_fraction_denominator_ne_zero
#print axioms actual_hofer_boundary_fraction_maps_true_circle
#print axioms actual_hofer_fraction_far_denominator
#print axioms actual_hofer_fraction_exact_far_displacement
#print axioms actual_hofer_fraction_collapses_far_from_pole

end CannasHarness.Smooth.Ch11HoferActualSeparatedMarks
