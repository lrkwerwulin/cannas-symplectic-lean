import CannasHarness.Chapter24ActualHW18AxisCoordinates
import CannasHarness.Chapter24ActualHW18CotangentPoleFibres

/-! Actual fibre coordinates on the meridian, obtained from the ambient
Cartesian y,z differentials restricted to the genuine sphere tangent. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff RealInnerProductSpace
open Bundle Metric Function Module
namespace CannasHarness.Smooth.Ch24HW18

local instance meridianSphereFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "I" => 𝓡 2
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JA" => 𝓘(ℝ,Ambient)
local notation "JY" => 𝓘(ℝ,ℝ × ℝ)

def ambientYZ : Ambient →L[ℝ] ℝ × ℝ := (ambientCoord 1).prod (ambientCoord 2)

def sphereYZ (q : Sphere) : ℝ × ℝ := ambientYZ q.val

theorem sphereYZ_smooth : ContMDiff I JY ∞ sphereYZ :=
  ambientYZ.contDiff.contMDiff.comp
    (contMDiff_coe_sphere : ContMDiff I JA ∞ (Subtype.val : Sphere → Ambient))

theorem sphereYZ_mfderiv (q : Sphere) :
    mfderiv I JY sphereYZ q = ambientYZ.comp (sphereInclusionDerivative q) := by
  have hInc : ContMDiff I JA ∞ (Subtype.val : Sphere → Ambient) := contMDiff_coe_sphere
  have h₁ : MDifferentiableAt I JA (Subtype.val : Sphere → Ambient) q :=
    (hInc.contMDiffAt (x := q)).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt JA JY ambientYZ q.val :=
    ambientYZ.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have h := mfderiv_comp q h₂ h₁
  rw [mfderiv_eq_fderiv,ambientYZ.hasFDerivAt.fderiv] at h
  exact h

def meridianFibreCoordinates (t : AxialHeightDomain) : Model →L[ℝ] ℝ × ℝ :=
  ambientYZ.comp (sphereInclusionDerivative (bandMeridian t))

theorem meridianFibreCoordinates_inj (t : AxialHeightDomain) :
    Function.Injective (meridianFibreCoordinates t) := by
  have hzero (v : Model) (h : meridianFibreCoordinates t v = 0) : v = 0 := by
    let q := bandMeridian t
    let w := sphereInclusionDerivative q v
    have h1 : w 1 = 0 := congrArg Prod.fst h
    have h2 : w 2 = 0 := congrArg Prod.snd h
    have hw : w ∈ (ℝ ∙ (q : Ambient))ᗮ := by
      rw [← range_mfderiv_coe_sphere (n := 2) q]
      exact ⟨v,rfl⟩
    have hh := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
    rw [PiLp.inner_apply] at hh
    simp only [Real.inner_apply,Fin.sum_univ_three] at hh
    change axialRadius t.val * w 0 + 0 * w 1 + t.val * w 2 = 0 at hh
    have h0' : axialRadius t.val * w 0 = 0 := by
      simpa only [h2,mul_zero,zero_mul,add_zero] using hh
    have h0 : w 0 = 0 := (mul_eq_zero.mp h0').resolve_left (axialRadius_positive t).ne'
    apply (sphereInclusionDerivative_injective q)
    rw [map_zero]
    apply PiLp.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  intro v w hv
  apply sub_eq_zero.mp
  exact hzero (v-w) (by rw [map_sub,hv,sub_self])

def meridianFibreCLE (t : AxialHeightDomain) : Model ≃L[ℝ] ℝ × ℝ :=
  ((meridianFibreCoordinates t).toLinearMap.linearEquivOfInjective
    (meridianFibreCoordinates_inj t) (by simp [Module.finrank_prod])).toContinuousLinearEquiv

@[simp] theorem meridianFibreCLE_apply (t : AxialHeightDomain) (v : Model) :
    meridianFibreCLE t v = meridianFibreCoordinates t v := rfl

theorem meridianAxialOrbit_yz (t : AxialHeightDomain) :
    sphereYZ ∘ sphereRealOrbit (bandMeridian t) =
      (fun u : ℝ => (axialRadius t.val * Real.sin u,t.val)) := by
  funext u
  apply Prod.ext
  · change (((Circle.exp u : ℂ) * horizontal (meridianAmbient t)).im) =
      axialRadius t.val * Real.sin u
    rw [meridianAmbient_horizontal,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      mul_zero,zero_add,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,mul_comm]
  · rfl

theorem meridianFibreCoordinates_axial_generator (t : AxialHeightDomain) :
    meridianFibreCoordinates t (nativeAxialVelocity (bandMeridian t)) =
      (axialRadius t.val,0) := by
  let q := bandMeridian t
  have hg : MDifferentiableAt I JY sphereYZ (sphereRealOrbit q 0) :=
    sphereYZ_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt JR I (sphereRealOrbit q) (0 : ℝ) :=
    (sphereRealOrbit_smooth q).contMDiffAt.mdifferentiableAt (by simp)
  have hm : HasDerivAt (fun u : ℝ => axialRadius t.val * Real.sin u) (axialRadius t.val) 0 := by
    simpa only [Real.cos_zero,mul_one] using (Real.hasDerivAt_sin (0 : ℝ)).const_mul (axialRadius t.val)
  have hD := (hm.hasFDerivAt.prodMk (hasFDerivAt_const t.val (0 : ℝ))).fderiv
  have h := mfderiv_comp (0 : ℝ) hg hf
  rw [meridianAxialOrbit_yz t,mfderiv_eq_fderiv,hD,sphereRealOrbit_zero,sphereYZ_mfderiv] at h
  have hh := congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ => L (1 : ℝ)) h
  change ((1 : ℝ) • axialRadius t.val,(0 : ℝ)) =
    meridianFibreCoordinates t (nativeAxialVelocity (bandMeridian t)) at hh
  simpa only [one_smul] using hh.symm

def meridianCotangentPoint (t : AxialHeightDomain) (j momentumZ : ℝ) : Phase :=
  Bundle.TotalSpace.mk' DualModel (bandMeridian t)
    (((j / axialRadius t.val) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      momentumZ • ContinuousLinearMap.snd ℝ ℝ ℝ).comp (meridianFibreCoordinates t))

theorem meridianCotangentPoint_J (t : AxialHeightDomain) (j momentumZ : ℝ) :
    nativeAngularMomentum (meridianCotangentPoint t j momentumZ) = j := by
  change (((j / axialRadius t.val) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    momentumZ • ContinuousLinearMap.snd ℝ ℝ ℝ).comp (meridianFibreCoordinates t))
      (nativeAxialVelocity (bandMeridian t)) = j
  rw [ContinuousLinearMap.comp_apply,meridianFibreCoordinates_axial_generator]
  change (j / axialRadius t.val) * axialRadius t.val + momentumZ * 0 = j
  rw [mul_zero,add_zero,div_mul_cancel₀ _ (axialRadius_positive t).ne']

#print axioms meridianFibreCLE
#print axioms meridianFibreCoordinates_axial_generator
#print axioms meridianCotangentPoint_J
end CannasHarness.Smooth.Ch24HW18
