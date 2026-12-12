import CannasHarness.Chapter24ActualHW18TurningCubic

/-! Normalize the actual reduced energy equation to the unit circle,
including the two endpoints, without differentiating a square root
that vanishes at a turning point. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Metric
namespace CannasHarness.Smooth.Ch24HW18

def actualUnitCirclePoint (x y : ℝ) (h : x^2+y^2=1) : Circle :=
  ⟨⟨x,y⟩,by
    change (⟨x,y⟩ : ℂ) ∈ sphere 0 1
    rw [mem_sphere_zero_iff_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [←Complex.normSq_eq_norm_sq]
    simpa only [Complex.normSq_apply,pow_two,one_mul] using h⟩

theorem actualUnitCircle_coordinates (g : Circle) :
    (g : ℂ).re^2+(g : ℂ).im^2=1 := by
  have h := Complex.normSq_eq_norm_sq (g : ℂ)
  rw [Circle.norm_coe,one_pow] at h
  simpa only [Complex.normSq_apply,pow_two] using h

theorem actualUnitCircle_real_bounds (g : Circle) : (g : ℂ).re ∈ Icc (-1) 1 := by
  apply abs_le.mp
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs,one_pow]
  nlinarith [actualUnitCircle_coordinates g,sq_nonneg (g : ℂ).im]

theorem actualUnitCircle_real_surj {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    ∃ g : Circle, (g : ℂ).re = x := by
  have hx2 : x^2 ≤ 1 := by
    have hh := (sq_le_sq₀ (abs_nonneg x) (by norm_num)).mpr (abs_le.mpr hx)
    simpa using hh
  exact ⟨actualUnitCirclePoint x (Real.sqrt (1-x^2)) (by
    rw [Real.sq_sqrt (sub_nonneg.2 hx2)]
    ring),rfl⟩

abbrev ActualReducedHeightEnergyLevel (j h : ℝ) :=
  {p : AxialHeightDomain × ℝ // sphericalReducedHeightEnergy j p.1.val p.2 = h}

namespace ActualSphericalTurningBand

variable {j h : ℝ} (D : ActualSphericalTurningBand j h)

def positiveFactor (z : ℝ) : ℝ := Real.sqrt (2*(D.extraRoot-z))

theorem positiveFactor_pos (z : AxialHeightDomain) : 0 < D.positiveFactor z.val :=
  Real.sqrt_pos.2 (mul_pos (by norm_num) (D.third_minus_pos z))

theorem positiveFactor_sq (z : AxialHeightDomain) :
    D.positiveFactor z.val ^ 2 = 2*(D.extraRoot-z.val) :=
  Real.sq_sqrt (mul_pos (by norm_num) (D.third_minus_pos z)).le

def circleHeight (g : Circle) : ℝ := D.center+D.radius*(g : ℂ).re

theorem circleHeight_mem (g : Circle) : D.circleHeight g ∈ Icc D.lower D.upper := by
  have hx := actualUnitCircle_real_bounds g
  have hr := D.radius_pos
  have ha : D.center-D.radius = D.lower := by unfold center radius; ring
  have hb : D.center+D.radius = D.upper := by unfold center radius; ring
  have h₁ := mul_le_mul_of_nonneg_left hx.1 hr.le
  have h₂ := mul_le_mul_of_nonneg_left hx.2 hr.le
  unfold circleHeight
  exact ⟨by linarith,by linarith⟩

def circleHeightPoint (g : Circle) : AxialHeightDomain :=
  ⟨D.circleHeight g,D.interval_mem_height (D.circleHeight_mem g)⟩

def circleMomentum (g : Circle) : ℝ :=
  D.radius*D.positiveFactor (D.circleHeight g)*(g : ℂ).im/(1-D.circleHeight g^2)

def circlePlane (g : Circle) : AxialHeightDomain × ℝ :=
  (D.circleHeightPoint g,D.circleMomentum g)

def normalRe (z : ℝ) : ℝ := (z-D.center)/D.radius

def normalIm (z k : ℝ) : ℝ := ((1-z^2)*k)/(D.radius*D.positiveFactor z)

def normal (p : AxialHeightDomain × ℝ) : ℂ := ⟨D.normalRe p.1.val,D.normalIm p.1.val p.2⟩

theorem energy_iff_normal_circle (z : AxialHeightDomain) (k : ℝ) :
    sphericalReducedHeightEnergy j z.val k = h ↔
    D.normalRe z.val ^ 2 + D.normalIm z.val k ^ 2 = 1 := by
  rw [sphericalEnergy_eq_iff_turningCubic]
  let L := D.positiveFactor z.val
  have hL : L ≠ 0 := (D.positiveFactor_pos z).ne'
  have hr := D.radius_pos.ne'
  have hp : (D.normalRe z.val ^ 2 + D.normalIm z.val k ^ 2 - 1)*(D.radius*L)^2 =
      ((1-z.val^2)*k)^2-sphericalTurningCubic j h z.val := by
    calc
      _ = ((z.val-D.center)*L)^2+((1-z.val^2)*k)^2-(D.radius*L)^2 := by
        unfold normalRe normalIm
        change (((z.val-D.center)/D.radius)^2+
          (((1-z.val^2)*k)/(D.radius*L))^2-1)*(D.radius*L)^2 = _
        field_simp [hr,hL]
      _ = _ := by
        rw [D.factor]
        simp only [mul_pow,show L^2=2*(D.extraRoot-z.val) from D.positiveFactor_sq z]
        unfold center radius extraRoot
        ring
  constructor
  · intro he
    rw [he,sub_self] at hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (pow_ne_zero _ (mul_ne_zero hr hL)))
  · intro he
    rw [he,sub_self,zero_mul] at hp
    exact sub_eq_zero.mp hp.symm

theorem normalRe_circleHeight (g : Circle) : D.normalRe (D.circleHeight g) = (g : ℂ).re := by
  unfold normalRe circleHeight
  rw [add_sub_cancel_left]
  exact mul_div_cancel_left₀ _ D.radius_pos.ne'

theorem normalIm_circle (g : Circle) :
    D.normalIm (D.circleHeight g) (D.circleMomentum g) = (g : ℂ).im := by
  have hz : (1-D.circleHeight g^2) ≠ 0 := (axialRadicand_positive (D.circleHeightPoint g)).ne'
  have hL : D.positiveFactor (D.circleHeight g) ≠ 0 :=
    (D.positiveFactor_pos (D.circleHeightPoint g)).ne'
  unfold normalIm circleMomentum
  rw [mul_comm (1-D.circleHeight g^2),div_mul_cancel₀ _ hz,mul_div_cancel_left₀ _ (mul_ne_zero D.radius_pos.ne' hL)]

theorem normal_circlePlane (g : Circle) : D.normal (D.circlePlane g) = (g : ℂ) := by
  apply Complex.ext
  · exact D.normalRe_circleHeight g
  · exact D.normalIm_circle g

theorem circlePlane_energy (g : Circle) :
    sphericalReducedHeightEnergy j (D.circlePlane g).1.val (D.circlePlane g).2 = h := by
  apply (D.energy_iff_normal_circle _ _).mpr
  change D.normalRe (D.circleHeight g)^2+D.normalIm (D.circleHeight g) (D.circleMomentum g)^2=1
  rw [D.normalRe_circleHeight,D.normalIm_circle]
  exact actualUnitCircle_coordinates g

def circleToEnergy (g : Circle) : ActualReducedHeightEnergyLevel j h :=
  ⟨D.circlePlane g,D.circlePlane_energy g⟩

def energyToCircle (p : ActualReducedHeightEnergyLevel j h) : Circle :=
  actualUnitCirclePoint (D.normalRe p.val.1.val) (D.normalIm p.val.1.val p.val.2)
    ((D.energy_iff_normal_circle p.val.1 p.val.2).mp p.property)

theorem circleToEnergy_left (g : Circle) : D.energyToCircle (D.circleToEnergy g) = g :=
  Circle.ext (D.normal_circlePlane g)

theorem energyToCircle_height (p : ActualReducedHeightEnergyLevel j h) :
    D.circleHeight (D.energyToCircle p) = p.val.1.val := by
  change D.center+D.radius*((p.val.1.val-D.center)/D.radius) = p.val.1.val
  rw [mul_comm D.radius,div_mul_cancel₀ _ D.radius_pos.ne']
  ring

theorem circleToEnergy_right (p : ActualReducedHeightEnergyLevel j h) :
    D.circleToEnergy (D.energyToCircle p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext (D.energyToCircle_height p)
  · change D.radius*D.positiveFactor (D.circleHeight (D.energyToCircle p))*
      (D.normalIm p.val.1.val p.val.2)/(1-D.circleHeight (D.energyToCircle p)^2) = p.val.2
    rw [D.energyToCircle_height]
    have hr := D.radius_pos.ne'
    have hL := (D.positiveFactor_pos p.val.1).ne'
    have hz := (axialRadicand_positive p.val.1).ne'
    unfold normalIm
    rw [mul_comm (D.radius*D.positiveFactor p.val.1.val),div_mul_cancel₀ _ (mul_ne_zero hr hL),
      mul_div_cancel_left₀ _ hz]

theorem circleHeight_surjOn :
    SurjOn D.circleHeight univ (Icc D.lower D.upper) := by
  intro z hz
  have hr := D.radius_pos
  have ha : D.center-D.radius = D.lower := by unfold center radius; ring
  have hb : D.center+D.radius = D.upper := by unfold center radius; ring
  have hn : D.normalRe z ∈ Icc (-1) 1 := by
    unfold normalRe
    exact ⟨(le_div_iff₀ hr).2 (by linarith [hz.1]),(div_le_iff₀ hr).2 (by linarith [hz.2])⟩
  obtain ⟨g,hg⟩ := actualUnitCircle_real_surj hn
  refine ⟨g,mem_univ _,?_⟩
  unfold circleHeight
  rw [hg]
  unfold normalRe
  rw [mul_comm D.radius,div_mul_cancel₀ _ hr.ne']
  ring

end ActualSphericalTurningBand

#print axioms actualUnitCircle_real_surj
#print axioms ActualSphericalTurningBand.energy_iff_normal_circle
#print axioms ActualSphericalTurningBand.normal_circlePlane
#print axioms ActualSphericalTurningBand.circleToEnergy_left
#print axioms ActualSphericalTurningBand.circleToEnergy_right
#print axioms ActualSphericalTurningBand.circleHeight_surjOn
end CannasHarness.Smooth.Ch24HW18
