import CannasHarness.CodexAIGCChapter30SphereCylinderForm
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! §30.1, PDF physical 200 / printed 192 b006: actual angle-height
smooth chart for the source's cylindrical area calculation. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold Real Matrix ENNReal
namespace CannasHarness.Smooth.Ch21SphereRotation
open Ch18Pendulum Ch27CP1Moment
local notation "IP" => 𝓘(ℝ,ℝ × ℝ)
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨by simp⟩

def sphereHorizontalComplex (x : Sphere) : ℂ := ⟨x.val 0,x.val 1⟩

def sphereAngleHeightRectangle : Set (ℝ × ℝ) := Ioo (-π) π ×ˢ Ioo (-1) 1

/-- Literal complement of the closed negative meridian, including its
pole endpoints: the horizontal complex coordinate is on the slit plane. -/
def sphereAngleHeightOpen : Set Sphere := sphereHorizontalComplex ⁻¹' Complex.slitPlane

def sphereAngleHeightInv (x : Sphere) : ℝ × ℝ := ((sphereHorizontalComplex x).arg,height x)

private theorem horizontal_complex_smooth :
    ContMDiff (𝓡 2) 𝓘(ℝ,ℂ) ∞ sphereHorizontalComplex := by
  let L : Ambient →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj 0) +
    Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj 1)
  have h : sphereHorizontalComplex = L ∘ (fun x : Sphere => x.val) := by
    funext x
    apply Complex.ext <;> simp [sphereHorizontalComplex,L,Complex.mul_re,Complex.mul_im]
  rw [h]
  exact L.contDiff.contMDiff.comp contMDiff_coe_sphere

theorem sphereAngleHeightOpen_isOpen : IsOpen sphereAngleHeightOpen :=
  Complex.isOpen_slitPlane.preimage horizontal_complex_smooth.continuous

theorem sphereAngleHeightOpen_iff (x : Sphere) :
    x ∈ sphereAngleHeightOpen ↔ 0 < x.val 0 ∨ x.val 1 ≠ 0 :=
  Complex.mem_slitPlane_iff

theorem sphereAngleHeightInv_contMDiffAt (x : Sphere) (hx : x ∈ sphereAngleHeightOpen) :
    ContMDiffAt (𝓡 2) IP ∞ sphereAngleHeightInv x := by
  have hlog : ContDiffAt ℝ ∞ Complex.log (sphereHorizontalComplex x) :=
    ((analyticAt_clog hx).restrictScalars (𝕜 := ℝ)).contDiffAt.of_le le_top
  have him := Complex.imCLM.contDiff.contDiffAt.comp _ hlog
  have harg : ContDiffAt ℝ ∞ Complex.arg (sphereHorizontalComplex x) := by
    convert him using 1
    funext z
    exact (Complex.log_im z).symm
  apply (contMDiffAt_prod_module_iff sphereAngleHeightInv).mpr
  exact ⟨harg.contMDiffAt.comp x horizontal_complex_smooth.contMDiffAt,height_contMDiff.contMDiffAt⟩

private theorem sphereCylinder_xy (p : ℝ × ℝ) (hp : p.2 ∈ Ioo (-1:ℝ) 1) :
    sphereHorizontalComplex (sphereCylinder p) =
      (Real.sqrt (1-p.2^2) : ℂ) * Complex.exp ((p.1 : ℂ)*Complex.I) := by
  unfold sphereCylinder
  rw [dif_pos ⟨hp.1.le,hp.2.le⟩]
  change sphereHorizontalComplex (rotate (Circle.exp p.1) (heightMeridian ⟨p.2,_⟩)) = _
  rw [rotate_exp,Complex.exp_mul_I]
  apply Complex.ext
  · rw [← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp [sphereHorizontalComplex,rotationOrbit,heightMeridian,Complex.mul_re,Complex.mul_im,mul_comm]
    have H := congrArg Complex.re (Complex.ofReal_cos p.1)
    exact Or.inl H
  · rw [← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp [sphereHorizontalComplex,rotationOrbit,heightMeridian,Complex.mul_re,Complex.mul_im,mul_comm]
    have H := congrArg Complex.re (Complex.ofReal_sin p.1)
    exact Or.inl H

private theorem sphereCylinder_arg (p : ℝ × ℝ) (hp : p ∈ sphereAngleHeightRectangle) :
    (sphereHorizontalComplex (sphereCylinder p)).arg = p.1 := by
  have hd : 0 < 1-p.2^2 := by
    have e := mul_pos (by linarith [hp.2.1] : 0 < 1+p.2) (by linarith [hp.2.2] : 0 < 1-p.2)
    nlinarith
  rw [sphereCylinder_xy p hp.2,Complex.arg_real_mul _ (Real.sqrt_pos.mpr hd),
    Complex.arg_exp_mul_I]
  apply (toIocMod_eq_self Real.two_pi_pos).mpr
  exact ⟨hp.1.1, by linarith [hp.1.2]⟩

private theorem sphereCylinder_maps : MapsTo sphereCylinder sphereAngleHeightRectangle sphereAngleHeightOpen := by
  intro p hp
  apply Complex.mem_slitPlane_iff_arg.mpr
  refine ⟨sphereCylinder_arg p hp ▸ hp.1.2.ne,?_⟩
  rw [sphereCylinder_xy p hp.2]
  have hd : 0 < 1-p.2^2 := by
    have e := mul_pos (by linarith [hp.2.1] : 0 < 1+p.2) (by linarith [hp.2.2] : 0 < 1-p.2)
    nlinarith
  exact mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr hd).ne') (Complex.exp_ne_zero _)

private theorem sphere_xy_normSq (x : Sphere) :
    ‖sphereHorizontalComplex x‖^2 + (height x)^2 = 1 := by
  have H := congrArg (fun t : ℝ => t^2) (mem_sphere_zero_iff_norm.mp x.property)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three] at H
  rw [Complex.sq_norm]
  simpa [sphereHorizontalComplex,height,Complex.normSq_apply,pow_two,Real.norm_eq_abs,sq_abs] using H

private theorem sphereHeight_regular (x : Sphere) (hx : x ∈ sphereAngleHeightOpen) :
    height x ∈ Ioo (-1:ℝ) 1 := by
  have hn : 0 < ‖sphereHorizontalComplex x‖ := norm_pos_iff.mpr (Complex.mem_slitPlane_iff_arg.mp hx).2
  have H := sphere_xy_normSq x
  constructor
  · by_contra! hz
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ -height x + 1 by linarith)]
  · by_contra! hz
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ height x + 1 by linarith)]

private theorem sphereAngleHeightInv_maps : MapsTo sphereAngleHeightInv sphereAngleHeightOpen sphereAngleHeightRectangle := by
  intro x hx
  exact ⟨⟨Complex.neg_pi_lt_arg _,lt_of_le_of_ne (Complex.arg_le_pi _)
    (Complex.slitPlane_arg_ne_pi hx)⟩,sphereHeight_regular x hx⟩

private theorem sphereCylinder_left (p : ℝ × ℝ) (hp : p ∈ sphereAngleHeightRectangle) :
    sphereAngleHeightInv (sphereCylinder p) = p := by
  apply Prod.ext (sphereCylinder_arg p hp)
  have h := sphereCylinder_moment p hp.2
  rwa [sphereMomentMap_apply_generator] at h

private theorem sphereCylinder_right (x : Sphere) (hx : x ∈ sphereAngleHeightOpen) :
    sphereCylinder (sphereAngleHeightInv x) = x := by
  let p := sphereAngleHeightInv x
  have hp := sphereAngleHeightInv_maps hx
  have hnorm : Real.sqrt (1-p.2^2) = ‖sphereHorizontalComplex x‖ := by
    have he : 1-p.2^2 = ‖sphereHorizontalComplex x‖^2 := by
      change 1-(height x)^2 = _
      linarith [sphere_xy_normSq x]
    rw [he,Real.sqrt_sq (norm_nonneg _)]
  have H := sphereCylinder_xy p hp.2
  rw [hnorm] at H
  change sphereHorizontalComplex (sphereCylinder p) =
    (‖sphereHorizontalComplex x‖ : ℂ) * Complex.exp (((sphereHorizontalComplex x).arg : ℂ)*Complex.I) at H
  rw [Complex.norm_mul_exp_arg_mul_I] at H
  have HH := sphereCylinder_moment p hp.2
  rw [sphereMomentMap_apply_generator] at HH
  apply Subtype.ext
  ext i
  fin_cases i
  · exact congrArg Complex.re H
  · exact congrArg Complex.im H
  · exact HH

/-- Genuine open partial homeomorphism with the actual forward cylinder
and explicit complex-argument inverse. -/
def sphereAngleHeightChart : OpenPartialHomeomorph (ℝ × ℝ) Sphere where
  toFun := sphereCylinder
  invFun := sphereAngleHeightInv
  source := sphereAngleHeightRectangle
  target := sphereAngleHeightOpen
  map_source' := sphereCylinder_maps
  map_target' := sphereAngleHeightInv_maps
  left_inv' := sphereCylinder_left
  right_inv' := sphereCylinder_right
  open_source := isOpen_Ioo.prod isOpen_Ioo
  open_target := sphereAngleHeightOpen_isOpen
  continuousOn_toFun p hp := (sphereCylinder_contMDiffAt p hp.2).continuousAt.continuousWithinAt
  continuousOn_invFun x hx := (sphereAngleHeightInv_contMDiffAt x hx).continuousAt.continuousWithinAt

theorem sphereAngleHeightChart_smooth :
    ContMDiffOn IP (𝓡 2) ∞ sphereAngleHeightChart sphereAngleHeightChart.source ∧
      ContMDiffOn (𝓡 2) IP ∞ sphereAngleHeightChart.symm sphereAngleHeightChart.target :=
  ⟨fun p hp => (sphereCylinder_contMDiffAt p hp.2).contMDiffWithinAt,
    fun x hx => (sphereAngleHeightInv_contMDiffAt x hx).contMDiffWithinAt⟩

/-- The absolute coefficient of the actual pulled-back symplectic form
in the angle-height chart. This is the local dimension-two Liouville density,
not a chosen constant independent of that form. -/
def sphereAngleHeightDensity (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |sphereRoundSymplectic.form.eval₂ (sphereCylinder p)
    (mfderiv IP (𝓡 2) sphereCylinder p ((1,0):ℝ × ℝ))
    (mfderiv IP (𝓡 2) sphereCylinder p ((0,1):ℝ × ℝ))|

theorem sphereAngleHeightDensity_eq_one (p : ℝ × ℝ) (hp : p ∈ sphereAngleHeightRectangle) :
    sphereAngleHeightDensity p = 1 := by
  unfold sphereAngleHeightDensity
  rw [sphereCylinder_roundArea_angle_height p hp.2,abs_one,ENNReal.ofReal_one]

/-- The chart-local measure on the actual sphere, using the actual form's
computed density, and extended by zero off this open chart. -/
def sphereAngleHeightLocalArea : Measure Sphere :=
  Measure.map sphereAngleHeightChart
    (((volume : Measure (ℝ × ℝ)).restrict sphereAngleHeightRectangle).withDensity
      sphereAngleHeightDensity)

theorem sphereAngleHeightLocalArea_eq_map :
    sphereAngleHeightLocalArea =
      Measure.map sphereAngleHeightChart
        ((volume : Measure (ℝ × ℝ)).restrict sphereAngleHeightRectangle) := by
  unfold sphereAngleHeightLocalArea
  have hd : sphereAngleHeightDensity =ᵐ[(volume : Measure (ℝ × ℝ)).restrict sphereAngleHeightRectangle] 1 :=
    (ae_restrict_iff' sphereAngleHeightChart.open_source.measurableSet).mpr
      (ae_of_all _ (fun p hp => sphereAngleHeightDensity_eq_one p hp))
  rw [withDensity_congr_ae hd,withDensity_one]

theorem sphereAngleHeightLocalArea_map_height :
    sphereAngleHeightLocalArea.map height =
      ENNReal.ofReal (2 * π) • (volume : Measure ℝ).restrict (Ioo (-1) 1) := by
  let μ := (volume : Measure (ℝ × ℝ)).restrict sphereAngleHeightRectangle
  rw [sphereAngleHeightLocalArea_eq_map]
  change (Measure.map sphereAngleHeightChart μ).map height = _
  have hm : AEMeasurable sphereAngleHeightChart μ :=
    sphereAngleHeightChart.continuousOn.aemeasurable sphereAngleHeightChart.open_source.measurableSet
  have hh : Measurable height := height_contMDiff.continuous.measurable
  rw [AEMeasurable.map_map_of_aemeasurable hh.aemeasurable hm]
  have he : height ∘ sphereAngleHeightChart =ᵐ[μ] Prod.snd :=
    (ae_restrict_iff' sphereAngleHeightChart.open_source.measurableSet).mpr
      (ae_of_all _ (fun p hp => by
        have H := sphereCylinder_moment p hp.2
        rwa [sphereMomentMap_apply_generator] at H))
  rw [Measure.map_congr he]
  change Measure.map Prod.snd (((volume : Measure ℝ).prod volume).restrict
    (Ioo (-π) π ×ˢ Ioo (-1) 1)) = _
  rw [← Measure.prod_restrict,Measure.map_snd_prod,Measure.restrict_apply_univ,Real.volume_Ioo]
  congr 2
  ring

#print axioms sphereAngleHeightOpen_iff
#print axioms sphereAngleHeightInv_contMDiffAt
#print axioms sphereAngleHeightChart
#print axioms sphereAngleHeightChart_smooth
#print axioms sphereAngleHeightDensity_eq_one
#print axioms sphereAngleHeightLocalArea_eq_map
#print axioms sphereAngleHeightLocalArea_map_height
end CannasHarness.Smooth.Ch21SphereRotation
