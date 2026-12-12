import CannasHarness.Chapter24ActualHW18HeightTurningInterval

/-! The exact energy equation as a cubic on the nonpolar strip. Above
the minimum the ordered turning roots are supplemented by a third root
outside the strip. The factor remaining after the two endpoint zeros is
strictly positive throughout the actual strip. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
namespace CannasHarness.Smooth.Ch24HW18

def sphericalTurningCubic (j h z : ℝ) : ℝ := 2*(h-z)*(1-z^2)-j^2

theorem sphericalEnergy_eq_iff_turningCubic (j h : ℝ) (z : AxialHeightDomain) (k : ℝ) :
    sphericalReducedHeightEnergy j z.val k = h ↔
      ((1-z.val^2)*k)^2 = sphericalTurningCubic j h z.val := by
  have hz := (axialRadicand_positive z).ne'
  have hh : 2*(1-z.val^2)*(sphericalReducedHeightEnergy j z.val k-h) =
      ((1-z.val^2)*k)^2-sphericalTurningCubic j h z.val := by
    unfold sphericalReducedHeightEnergy sphericalTurningCubic
    field_simp [hz]
    ring
  constructor
  · intro he
    rw [he,sub_self,mul_zero] at hh
    exact sub_eq_zero.mp hh.symm
  · intro he
    rw [he,sub_self] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
      (mul_ne_zero (by norm_num) hz))

theorem sphericalTurningCubic_factor (j h a b : ℝ) (hab : a < b)
    (ha : sphericalTurningCubic j h a = 0) (hb : sphericalTurningCubic j h b = 0) :
    ∀ z : ℝ, sphericalTurningCubic j h z = 2*(z-a)*(z-b)*(z-(h-a-b)) := by
  unfold sphericalTurningCubic at *
  have hd : a^2+a*b+b^2-h*(a+b)-1 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hab.ne)
    linear_combination (ha-hb)/2
  have he : a*b+(a+b)*(h-a-b) = -1 := by
    linear_combination -hd
  intro z
  linear_combination ha+2*(a-z)*he

structure ActualSphericalTurningBand (j h : ℝ) where
  lower : ℝ
  upper : ℝ
  lower_mem : lower ∈ Ioo (-1) 1
  upper_mem : upper ∈ Ioo (-1) 1
  lower_lt_upper : lower < upper
  sublevel : sphericalHeightSublevel j h = Icc lower upper
  third_gt_one : 1 < h-lower-upper
  factor : ∀ z : ℝ, sphericalTurningCubic j h z = 2*(z-lower)*(upper-z)*((h-lower-upper)-z)

theorem actualSphericalTurningBand_exists (j h c : ℝ) (hj : j ≠ 0)
    (hc : c ∈ Ioo (-1) 1) (hh : sphericalEffectiveHeightPotential j c < h) :
    ∃ D : ActualSphericalTurningBand j h, c ∈ Ioo D.lower D.upper := by
  obtain ⟨a,b,hac,hcb,ha,hb,hs,haE,hbE,_⟩ :=
    sphericalHeightEnergy_turning_interval j hj h c hc hh
  have hr : ∀ z : AxialHeightDomain, sphericalEffectiveHeightPotential j z.val = h →
      sphericalTurningCubic j h z.val = 0 := by
    intro z hz
    have he : sphericalReducedHeightEnergy j z.val 0 = h := by
      rw [sphericalReducedHeightEnergy_split]
      simpa using hz
    have hp := (sphericalEnergy_eq_iff_turningCubic j h z 0).mp he
    simpa using hp.symm
  have hf := sphericalTurningCubic_factor j h a b (hac.trans hcb)
    (hr ⟨a,ha⟩ haE) (hr ⟨b,hb⟩ hbE)
  have hd : 1 < h-a-b := by
    by_contra! hn
    have he : 0 ≤ 2*(1-a)*(1-b)*(1-(h-a-b)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 ha.2.le))
        (sub_nonneg.2 hb.2.le)) (sub_nonneg.2 hn)
    rw [←hf 1] at he
    unfold sphericalTurningCubic at he
    nlinarith [sq_pos_of_ne_zero hj]
  refine ⟨⟨a,b,ha,hb,hac.trans hcb,hs,hd,fun z => (hf z).trans ?_⟩,hac,hcb⟩
  ring

namespace ActualSphericalTurningBand

variable {j h : ℝ} (D : ActualSphericalTurningBand j h)

def center : ℝ := (D.lower+D.upper)/2

def radius : ℝ := (D.upper-D.lower)/2

def extraRoot : ℝ := h-D.lower-D.upper

theorem radius_pos : 0 < D.radius := by
  unfold radius
  linarith [D.lower_lt_upper]

theorem interval_mem_height {z : ℝ} (hz : z ∈ Icc D.lower D.upper) : z ∈ AxialHeightDomain :=
  ⟨D.lower_mem.1.trans_le hz.1,hz.2.trans_lt D.upper_mem.2⟩

theorem third_minus_pos (z : AxialHeightDomain) : 0 < D.extraRoot-z.val := by
  have hz : z.val < 1 := z.property.2
  unfold extraRoot
  linarith [D.third_gt_one]

theorem energy_height_in_interval {z : AxialHeightDomain} {k : ℝ}
    (he : sphericalReducedHeightEnergy j z.val k = h) : z.val ∈ Icc D.lower D.upper := by
  rw [←D.sublevel]
  refine ⟨z.property,?_⟩
  rw [sphericalReducedHeightEnergy_split] at he
  have hk := mul_nonneg (axialRadicand_positive z).le (sq_nonneg k)
  linarith

end ActualSphericalTurningBand

#print axioms sphericalEnergy_eq_iff_turningCubic
#print axioms sphericalTurningCubic_factor
#print axioms actualSphericalTurningBand_exists
#print axioms ActualSphericalTurningBand.energy_height_in_interval
end CannasHarness.Smooth.Ch24HW18
