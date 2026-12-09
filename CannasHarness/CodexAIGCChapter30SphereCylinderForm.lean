import CannasHarness.CodexAIGCChapter29SphereCollapse
import CannasHarness.CodexAIGCChapter30SphereLiouville

/-! §30.1, PDF physical 200 / printed 192, b006 and the preceding
angle-height calculation. This is a native form pullback, not a measure. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold Matrix
namespace CannasHarness.Smooth.Ch21SphereRotation
open Ch18Pendulum Ch27CP1Moment

local notation "IP" => 𝓘(ℝ,ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨by simp⟩

/-- Extension of the exact cylinder parametrization to model space.
The extension is never used at the two excluded height endpoints. -/
def sphereCylinder (p : ℝ × ℝ) : Sphere :=
  if h : p.2 ∈ Set.Icc (-1:ℝ) 1 then cylinderMap (Circle.exp p.1,⟨p.2,h⟩)
  else heightMeridian ⟨0,by norm_num⟩

private def smoothMeridianAmbient (t : ℝ) : Ambient :=
  WithLp.toLp 2 ![(Real.sqrt (1+t^2))⁻¹,0,t / Real.sqrt (1+t^2)]

private theorem meridian_den_pos (t : ℝ) : 0 < Real.sqrt (1+t^2) :=
  Real.sqrt_pos.mpr (by positivity)

private theorem smoothMeridianAmbient_contDiff : ContDiff ℝ ∞ smoothMeridianAmbient := by
  have hs : ContDiff ℝ ∞ (fun t : ℝ => Real.sqrt (1+t^2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun t => by positivity)
  apply ContDiff.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact hs.inv (fun t => (meridian_den_pos t).ne')
  · exact contDiff_const
  · exact contDiff_id.div hs (fun t => (meridian_den_pos t).ne')

private theorem smoothMeridianAmbient_mem (t : ℝ) :
    smoothMeridianAmbient t ∈ sphere (0 : Ambient) 1 := by
  rw [mem_sphere_zero_iff_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs,one_pow]
  change ((Real.sqrt (1+t^2))⁻¹)^2 + (0:ℝ)^2 + (t/Real.sqrt (1+t^2))^2 = 1
  rw [div_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 1+t^2)]
  field_simp
  ring

private def smoothMeridian (t : ℝ) : Sphere :=
  ⟨smoothMeridianAmbient t,smoothMeridianAmbient_mem t⟩

private theorem smoothMeridian_contMDiff : ContMDiff IR (𝓡 2) ∞ smoothMeridian :=
  smoothMeridianAmbient_contDiff.contMDiff.codRestrict_sphere smoothMeridianAmbient_mem

private theorem heightMeridian_eq_smooth (h : HeightInterval)
    (hi : h.val ∈ Set.Ioo (-1:ℝ) 1) :
    heightMeridian h = smoothMeridian (h.val / Real.sqrt (1-h.val^2)) := by
  let s := Real.sqrt (1-h.val^2)
  have hb : 0 < 1-h.val^2 := by
    have e := mul_pos (by linarith [hi.1] : 0 < 1+h.val) (by linarith [hi.2] : 0 < 1-h.val)
    nlinarith
  have hs2 : s^2 = 1-h.val^2 := Real.sq_sqrt hb.le
  have hsp : 0 < s := Real.sqrt_pos.mpr hb
  have hden : Real.sqrt (1+(h.val/s)^2) = s⁻¹ := by
    have he : 1+(h.val/s)^2 = (s⁻¹)^2 := by
      field_simp [hsp.ne']
      nlinarith
    rw [he,Real.sqrt_sq (inv_nonneg.mpr hsp.le)]
  apply Subtype.ext
  ext i
  fin_cases i
  · change s = (Real.sqrt (1+(h.val/s)^2))⁻¹
    rw [hden,inv_inv]
  · rfl
  · change h.val = h.val/s / Real.sqrt (1+(h.val/s)^2)
    rw [hden,div_inv_eq_mul,div_mul_cancel₀ _ hsp.ne']

theorem sphereCylinder_contMDiffAt (p : ℝ × ℝ) (hp : p.2 ∈ Ioo (-1:ℝ) 1) :
    ContMDiffAt IP (𝓡 2) ∞ sphereCylinder p := by
  let f : ℝ × ℝ → ℝ := fun q => q.2 / Real.sqrt (1-q.2^2)
  have hs : 0 < 1-p.2^2 := by
    have e := mul_pos (by linarith [hp.1] : 0 < 1+p.2) (by linarith [hp.2] : 0 < 1-p.2)
    nlinarith
  have hS : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.sqrt (1-q.2^2)) p :=
    (contDiffAt_const.sub (contDiff_snd.contDiffAt.pow 2)).sqrt hs.ne'
  have hf : ContDiffAt ℝ ∞ f p := contDiff_snd.contDiffAt.div hS (Real.sqrt_pos.mpr hs).ne'
  have hM := smoothMeridian_contMDiff.contMDiffAt.comp p hf.contMDiffAt
  have hθ : ContMDiffAt IP (𝓡 1) ∞ (fun q : ℝ × ℝ => Circle.exp q.1) p := by
    exact (contMDiff_circleExp (m := ∞)).contMDiffAt.comp p contDiff_fst.contDiffAt.contMDiffAt
  apply (rotate_contMDiff.contMDiffAt.comp p (hθ.prodMk hM)).congr_of_eventuallyEq
  filter_upwards [(continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp))] with q hq
  unfold sphereCylinder
  rw [dif_pos ⟨hq.1.le,hq.2.le⟩]
  change rotate (Circle.exp q.1) (heightMeridian ⟨q.2,_⟩) = _
  rw [heightMeridian_eq_smooth ⟨q.2,⟨hq.1.le,hq.2.le⟩⟩ hq]
  rfl

theorem sphereCylinder_moment (p : ℝ × ℝ) (hp : p.2 ∈ Ioo (-1:ℝ) 1) :
    sphereMomentMap (sphereCylinder p) cp1CircleGenerator = p.2 := by
  rw [sphereMomentMap_apply_generator]
  unfold sphereCylinder
  rw [dif_pos ⟨hp.1.le,hp.2.le⟩]
  exact rfl

private theorem sphereCylinder_height (p : ℝ × ℝ) (hp : p.2 ∈ Ioo (-1:ℝ) 1) :
    height (sphereCylinder p) = p.2 := by
  unfold sphereCylinder
  rw [dif_pos ⟨hp.1.le,hp.2.le⟩]
  rfl

private theorem add_first_deriv (p : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => (p.1+t,p.2)) (1,0) 0 := by
  have h := (((hasDerivAt_const (0:ℝ) p.1).add (hasDerivAt_id (0:ℝ))).prodMk
    (hasDerivAt_const (0:ℝ) p.2))
  rw [zero_add] at h
  exact h

theorem sphereCylinder_angle_derivative (p : ℝ × ℝ) (hp : p.2 ∈ Ioo (-1:ℝ) 1) :
    let v : ℝ × ℝ := (1,0)
    mfderiv IP (𝓡 2) sphereCylinder p v = axialGenerator (sphereCylinder p) := by
  let f : ℝ → ℝ × ℝ := fun t => (p.1+t,p.2)
  have hf : f 0 = p := Prod.ext (add_zero _) rfl
  have hD := (add_first_deriv p).differentiableAt.mdifferentiableAt
  have hφ : MDifferentiableAt IP (𝓡 2) sphereCylinder (f 0) :=
    hf.symm ▸ (sphereCylinder_contMDiffAt p hp).mdifferentiableAt (by simp)
  have C := mfderiv_comp (0:ℝ) hφ hD
  rw [mfderiv_eq_fderiv, (add_first_deriv p).hasFDerivAt.fderiv] at C
  have hEq : sphereCylinder ∘ f = rotationOrbit (sphereCylinder p) := by
    funext t
    rw [← rotate_exp]
    change sphereCylinder (p.1+t,p.2) = rotate (Circle.exp t) (sphereCylinder p)
    unfold sphereCylinder
    rw [dif_pos ⟨hp.1.le,hp.2.le⟩, dif_pos ⟨hp.1.le,hp.2.le⟩]
    change rotate (Circle.exp (p.1+t)) _ = rotate (Circle.exp t) (rotate (Circle.exp p.1) _)
    rw [add_comm p.1 t,Circle.exp_add]
    exact circleAction.mul_smul _ _ _
  rw [hEq] at C
  let D : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] Ch18Pendulum.Model := fun x => mfderiv IP (𝓡 2) sphereCylinder x
  have hC := DFunLike.congr_fun C (1:ℝ)
  change axialGenerator (sphereCylinder p) =
    D (f 0) ((ContinuousLinearMap.toSpanSingleton ℝ ((1,0):ℝ × ℝ)) 1) at hC
  rw [hf] at hC
  rw [ContinuousLinearMap.toSpanSingleton_apply,one_smul] at hC
  exact hC.symm

theorem sphereCylinder_height_derivative (p : ℝ × ℝ) (hp : p.2 ∈ Ioo (-1:ℝ) 1) :
    let v : ℝ × ℝ := (0,1)
    mfderiv (𝓡 2) IR height (sphereCylinder p) (mfderiv IP (𝓡 2) sphereCylinder p v) = (1:ℝ) := by
  let g : ℝ × ℝ → ℝ := height ∘ sphereCylinder
  have hF : HasFDerivAt g (ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    apply (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)] with q hq
    exact sphereCylinder_height q hq
  have hφ := (sphereCylinder_contMDiffAt p hp).mdifferentiableAt (by simp)
  have hH := height_contMDiff.mdifferentiableAt (by simp) (x := sphereCylinder p)
  have C := mfderiv_comp p hH hφ
  rw [mfderiv_eq_fderiv,hF.fderiv] at C
  exact (DFunLike.congr_fun C ((0,1):ℝ × ℝ)).symm

/-- Native cylinder pullback coefficient in the ordered angle-height
directions; the unit outward symplectic form has coefficient +1. -/
theorem sphereCylinder_roundArea_angle_height (p : ℝ × ℝ) (hp : p.2 ∈ Ioo (-1:ℝ) 1) :
    let a : ℝ × ℝ := (1,0)
    let b : ℝ × ℝ := (0,1)
    sphereRoundSymplectic.form.eval₂ (sphereCylinder p)
      (mfderiv IP (𝓡 2) sphereCylinder p a) (mfderiv IP (𝓡 2) sphereCylinder p b) = 1 := by
  dsimp only
  rw [sphereCylinder_angle_derivative p hp,sphereRoundSymplectic_height]
  exact sphereCylinder_height_derivative p hp

/-- Exact native pullback by the cylinder coordinates on arbitrary
tangent inputs, i.e. the alternating form dθ ∧ dh. -/
theorem sphereCylinder_roundArea_pullback (p : ℝ × ℝ) (hp : p.2 ∈ Ioo (-1:ℝ) 1)
    (u v : ℝ × ℝ) :
    sphereRoundSymplectic.form.eval₂ (sphereCylinder p)
      (mfderiv IP (𝓡 2) sphereCylinder p u) (mfderiv IP (𝓡 2) sphereCylinder p v) =
      u.1*v.2-u.2*v.1 := by
  let x := sphereCylinder p
  let D : (ℝ × ℝ) →L[ℝ] Ch18Pendulum.Model := mfderiv IP (𝓡 2) sphereCylinder p
  let L : (ℝ × ℝ) →L[ℝ] Ambient := (spherePush x).comp D
  let a := L (1,0)
  let b := L (0,1)
  have hlin (y : ℝ × ℝ) : L y = y.1 • a + y.2 • b := by
    have hy : y = y.1 • ((1,0):ℝ × ℝ) + y.2 • ((0,1):ℝ × ℝ) := by
      ext <;> simp
    have hh := congrArg L hy
    simpa only [map_add,map_smul] using hh
  have H := sphereCylinder_roundArea_angle_height p hp
  change Form.eval₂ sphereRoundForm x (D (1,0)) (D (0,1)) = 1 at H
  rw [sphereRoundForm_eval] at H
  change x.val 0 * (a 1*b 2-a 2*b 1) + x.val 1 * (a 2*b 0-a 0*b 2) +
    x.val 2 * (a 0*b 1-a 1*b 0) = (1:ℝ) at H
  change Form.eval₂ sphereRoundForm x (D u) (D v) = _
  rw [sphereRoundForm_eval]
  change x.val 0 * (L u 1*L v 2-L u 2*L v 1) + x.val 1 * (L u 2*L v 0-L u 0*L v 2) +
    x.val 2 * (L u 0*L v 1-L u 1*L v 0) = _
  rw [hlin u,hlin v]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  linear_combination (u.1*v.2-u.2*v.1)*H

#print axioms sphereCylinder_contMDiffAt
#print axioms sphereCylinder_moment
#print axioms sphereCylinder_angle_derivative
#print axioms sphereCylinder_height_derivative
#print axioms sphereCylinder_roundArea_angle_height
#print axioms sphereCylinder_roundArea_pullback
end CannasHarness.Smooth.Ch21SphereRotation
