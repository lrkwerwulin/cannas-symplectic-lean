import CannasHarness.Chapter24ActualHW18MeridianTangentFrame

/-! The global axial generator in the ambient Euclidean sphere is the
linear horizontal quarter-turn. At a pole it remains an invertible
infinitesimal rotation on the horizontal tangent plane. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open Set Function Metric Bundle ContinuousLinearMap
namespace CannasHarness.Smooth.Ch24HW18

local instance ambientAxialGeneratorFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "IS" => 𝓡 2
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JA" => 𝓘(ℝ,Ambient)

def ambientAxialGenerator : Ambient →L[ℝ] Ambient :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 ![-w 1,w 0,0]
      map_add' := by
        intro v w
        apply ambient_ext
        · apply Complex.ext
          · change -(v 1+w 1)= -v 1 + -w 1
            ring
          · rfl
        · change (0 : ℝ) = 0+0
          ring
      map_smul' := by
        intro a v
        apply ambient_ext
        · apply Complex.ext
          · change -(a*v 1)=a*(-v 1)
            ring
          · rfl
        · change (0 : ℝ) = a*0
          ring }

@[simp] theorem ambientAxialGenerator_first (w : Ambient) : ambientAxialGenerator w 0 = -w 1 := rfl
@[simp] theorem ambientAxialGenerator_second (w : Ambient) : ambientAxialGenerator w 1 = w 0 := rfl
@[simp] theorem ambientAxialGenerator_vertical (w : Ambient) : ambientAxialGenerator w 2 = 0 := rfl

theorem ambientAxialGenerator_sq_on_horizontal (w : Ambient) (hw : w 2 = 0) :
    ambientAxialGenerator (ambientAxialGenerator w) = -w := by
  apply ambient_ext
  · apply Complex.ext
    · change -w 0 = -w 0
      rfl
    · change -w 1 = -w 1
      rfl
  · change (0 : ℝ) = -w 2
    rw [hw,neg_zero]

theorem sphereRealOrbit_actual_ambient_generator (q : Sphere) :
    sphereInclusionDerivative q (nativeAxialVelocity q) = ambientAxialGenerator q.val := by
  let F : ℝ → Ambient := Subtype.val ∘ sphereRealOrbit q
  have hS : MDifferentiableAt JR IS (sphereRealOrbit q) (0 : ℝ) :=
    (sphereRealOrbit_smooth q).contMDiffAt.mdifferentiableAt (by simp)
  have hV : MDifferentiableAt IS JA (Subtype.val : Sphere → Ambient) (sphereRealOrbit q 0) :=
    (contMDiff_coe_sphere : ContMDiff IS JA ∞ (Subtype.val : Sphere → Ambient)).contMDiffAt.mdifferentiableAt (by simp)
  have hC := mfderiv_comp (0 : ℝ) hV hS
  rw [mfderiv_eq_fderiv,sphereRealOrbit_zero] at hC
  have hd : DifferentiableAt ℝ F 0 := (hV.comp (0 : ℝ) hS).differentiableAt
  have hv : fderiv ℝ F 0 1 = sphereInclusionDerivative q (nativeAxialVelocity q) :=
    congrArg (fun L : ℝ →L[ℝ] Ambient => L 1) hC
  have H (i : Fin 3) : HasDerivAt (fun t => F t i)
      ((sphereInclusionDerivative q (nativeAxialVelocity q)) i) 0 := by
    have h := ((ambientCoord i).hasFDerivAt.comp (0 : ℝ) hd.hasFDerivAt).hasDerivAt
    change HasDerivAt (fun t => F t i) ((fderiv ℝ F 0 1) i) 0 at h
    rwa [hv] at h
  ext i
  fin_cases i
  · have hF : (fun t : ℝ => F t 0) = (fun t : ℝ => Real.cos t*q.val 0-Real.sin t*q.val 1) := by
      funext t
      change ((Circle.exp t : ℂ)*horizontal q.val).re = _
      rw [Circle.coe_exp,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
      rfl
    have hD : HasDerivAt (fun t : ℝ => Real.cos t*q.val 0-Real.sin t*q.val 1) (-q.val 1) 0 := by
      have hc : HasDerivAt Real.cos (0 : ℝ) 0 := by
        convert Real.hasDerivAt_cos (0 : ℝ) using 1
        simp
      have hs : HasDerivAt Real.sin (1 : ℝ) 0 := by
        convert Real.hasDerivAt_sin (0 : ℝ) using 1
        simp
      have hd' := (hc.mul_const (q.val 0)).sub (hs.mul_const (q.val 1))
      change HasDerivAt (fun t : ℝ => Real.cos t*q.val 0-Real.sin t*q.val 1)
        (0*q.val 0-1*q.val 1) 0 at hd'
      rwa [zero_mul,one_mul,zero_sub] at hd' 
    have h := H 0
    rw [hF] at h
    exact h.unique hD
  · have hF : (fun t : ℝ => F t 1) = (fun t : ℝ => Real.cos t*q.val 1+Real.sin t*q.val 0) := by
      funext t
      change ((Circle.exp t : ℂ)*horizontal q.val).im = _
      rw [Circle.coe_exp,Complex.mul_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
      rfl
    have hD : HasDerivAt (fun t : ℝ => Real.cos t*q.val 1+Real.sin t*q.val 0) (q.val 0) 0 := by
      have hc : HasDerivAt Real.cos (0 : ℝ) 0 := by
        convert Real.hasDerivAt_cos (0 : ℝ) using 1
        simp
      have hs : HasDerivAt Real.sin (1 : ℝ) 0 := by
        convert Real.hasDerivAt_sin (0 : ℝ) using 1
        simp
      have hd' := (hc.mul_const (q.val 1)).add (hs.mul_const (q.val 0))
      change HasDerivAt (fun t : ℝ => Real.cos t*q.val 1+Real.sin t*q.val 0)
        (0*q.val 1+1*q.val 0) 0 at hd'
      rwa [zero_mul,one_mul,zero_add] at hd' 
    have h := H 1
    rw [hF] at h
    exact h.unique hD
  · have hF : (fun t : ℝ => F t 2) = (fun _ : ℝ => q.val 2) := rfl
    have h := H 2
    rw [hF] at h
    exact h.unique (hasDerivAt_const (0 : ℝ) (q.val 2))

theorem actualAxialPole_ambientHorizontal_is_tangent (q : Sphere) (hq : horizontal q.val = 0)
    (w : Ambient) (hw : w 2 = 0) :
    ∃ v : Model, sphereInclusionDerivative q v = w := by
  change w ∈ (sphereInclusionDerivative q).range
  unfold sphereInclusionDerivative
  rw [range_mfderiv_coe_sphere (n := 2)]
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  have hq₀ : q.val 0 = 0 := congrArg Complex.re hq
  have hq₁ : q.val 1 = 0 := congrArg Complex.im hq
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp only [Real.inner_apply,hq₀,hq₁,hw]
  ring

#print axioms ambientAxialGenerator_sq_on_horizontal
#print axioms sphereRealOrbit_actual_ambient_generator
#print axioms actualAxialPole_ambientHorizontal_is_tangent
end CannasHarness.Smooth.Ch24HW18
