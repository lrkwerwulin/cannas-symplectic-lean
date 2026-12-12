import CannasHarness.Chapter24ActualHW18MeridianTautological
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Original spherical angles: colatitude from the North Pole and the
positive azimuth. The conversion is an actual smooth map to the native
round sphere, not a choice of formal energy variables. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function Bundle ContinuousLinearMap TopologicalSpace
namespace CannasHarness.Smooth.Ch24HW18

attribute [local instance] finrank_real_complex_fact'
local instance printedPolarFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "IS" => 𝓡 2
local notation "JR" => 𝓘(ℝ,ℝ)

def PendulumInclinationDomain : Opens ℝ := ⟨Ioo 0 Real.pi,isOpen_Ioo⟩

theorem pendulumInclination_sin_pos (φ : PendulumInclinationDomain) : 0 < Real.sin φ.val :=
  Real.sin_pos_of_pos_of_lt_pi φ.property.1 φ.property.2

def pendulumInclinationHeight (φ : PendulumInclinationDomain) : AxialHeightDomain :=
  ⟨Real.cos φ.val,by
    have h₁ := Real.strictAntiOn_cos
      (show φ.val ∈ Icc (0 : ℝ) Real.pi from ⟨φ.property.1.le,φ.property.2.le⟩)
      (show Real.pi ∈ Icc (0 : ℝ) Real.pi from ⟨Real.pi_pos.le,le_rfl⟩) φ.property.2
    have h₂ := Real.strictAntiOn_cos
      (show (0 : ℝ) ∈ Icc (0 : ℝ) Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
      (show φ.val ∈ Icc (0 : ℝ) Real.pi from ⟨φ.property.1.le,φ.property.2.le⟩) φ.property.1
    rw [Real.cos_pi] at h₁
    rw [Real.cos_zero] at h₂
    exact ⟨h₁,h₂⟩⟩

theorem pendulumInclination_radicand (φ : PendulumInclinationDomain) :
    1-(pendulumInclinationHeight φ).val^2 = Real.sin φ.val ^ 2 := by
  change 1-Real.cos φ.val^2 = Real.sin φ.val^2
  nlinarith only [Real.sin_sq_add_cos_sq φ.val]

theorem pendulumInclination_radius (φ : PendulumInclinationDomain) :
    axialRadius (pendulumInclinationHeight φ).val = Real.sin φ.val := by
  unfold axialRadius
  rw [pendulumInclination_radicand,Real.sqrt_sq (pendulumInclination_sin_pos φ).le]

theorem pendulumInclinationHeight_smooth :
    ContMDiff JR JR ∞ pendulumInclinationHeight := by
  apply (ContMDiff.subtypeVal_comp_iff AxialHeightDomain _).1
  exact Real.contDiff_cos.contMDiff.comp contMDiff_subtype_val

theorem pendulumInclinationSubtype_hasMFDeriv (φ : PendulumInclinationDomain) :
    HasMFDerivAt JR JR (Subtype.val : PendulumInclinationDomain → ℝ) φ (ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  change HasFDerivWithinAt ((Subtype.val : PendulumInclinationDomain → ℝ) ∘ (chartAt ℝ φ).symm)
      (ContinuousLinearMap.id ℝ ℝ) (range JR) φ.val
  have he := (PendulumInclinationDomain.chartAt_subtype_val_symm_eventuallyEq (H := ℝ) (x := φ)).symm
  change ((Subtype.val : PendulumInclinationDomain → ℝ) ∘ (chartAt ℝ φ).symm)
    =ᶠ[𝓝 φ.val] (id : ℝ → ℝ) at he
  exact ((hasFDerivAt_id φ.val).congr_of_eventuallyEq he).hasFDerivWithinAt

theorem pendulumInclinationHeight_mfderiv (φ : PendulumInclinationDomain) :
    mfderiv JR JR pendulumInclinationHeight φ = ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin φ.val) := by
  have hφ := pendulumInclinationSubtype_hasMFDeriv φ
  have hZ := axialHeightSubtype_hasMFDeriv (pendulumInclinationHeight φ)
  have hC := (Real.hasDerivAt_cos φ.val).hasFDerivAt.hasMFDerivAt.comp φ hφ
  have hA := hZ.comp φ (pendulumInclinationHeight_smooth.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  change HasMFDerivAt JR JR (fun x : PendulumInclinationDomain => Real.cos x.val) φ _ at hA hC
  have he := hA.mfderiv.symm.trans hC.mfderiv
  change (ContinuousLinearMap.id ℝ ℝ).comp (mfderiv JR JR pendulumInclinationHeight φ) =
    (ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin φ.val)).comp (ContinuousLinearMap.id ℝ ℝ) at he
  rwa [ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id] at he

theorem pendulumInclinationHeight_injective : Injective pendulumInclinationHeight := by
  intro x y h
  apply Subtype.ext
  exact Real.strictAntiOn_cos.injOn
    (show x.val ∈ Icc (0 : ℝ) Real.pi from ⟨x.property.1.le,x.property.2.le⟩)
    (show y.val ∈ Icc (0 : ℝ) Real.pi from ⟨y.property.1.le,y.property.2.le⟩)
    (congrArg Subtype.val h)

def actualPolarSphereBase (φ : PendulumInclinationDomain) (θ : ℝ) : Sphere :=
  sphereTurn (Circle.exp θ) (bandMeridian (pendulumInclinationHeight φ))

theorem actualPolarSphereBase_ambient (φ : PendulumInclinationDomain) (θ : ℝ) :
    (actualPolarSphereBase φ θ).val =
      WithLp.toLp 2 ![Real.sin φ.val*Real.cos θ,Real.sin φ.val*Real.sin θ,Real.cos φ.val] := by
  ext i
  fin_cases i
  · change ((Circle.exp θ : ℂ)*horizontal (meridianAmbient (pendulumInclinationHeight φ))).re =
      Real.sin φ.val*Real.cos θ
    rw [meridianAmbient_horizontal,pendulumInclination_radius,Circle.coe_exp,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re]
    ring
  · change ((Circle.exp θ : ℂ)*horizontal (meridianAmbient (pendulumInclinationHeight φ))).im =
      Real.sin φ.val*Real.sin θ
    rw [meridianAmbient_horizontal,pendulumInclination_radius,Circle.coe_exp,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_im]
    ring
  · rfl

theorem actualPolarSphereBase_slit_injective :
    InjOn (fun x : PendulumInclinationDomain × ℝ => actualPolarSphereBase x.1 x.2)
      {x | x.2 ∈ Ioo 0 (2*Real.pi)} := by
  intro x hx y hy h
  have hg : fromAxialCoordinates (Circle.exp x.2,pendulumInclinationHeight x.1) =
    fromAxialCoordinates (Circle.exp y.2,pendulumInclinationHeight y.1) := Subtype.ext h
  have he := congrArg toAxialCoordinates hg
  rw [axialCoordinates_right,axialCoordinates_right] at he
  have hI : InjOn Circle.exp (Ico (0 : ℝ) (2*Real.pi)) :=
    Circle.exp_injOn_Ico (by linarith)
  exact Prod.ext (pendulumInclinationHeight_injective (congrArg Prod.snd he))
    (hI ⟨hx.1.le,hx.2⟩ ⟨hy.1.le,hy.2⟩ (congrArg Prod.fst he))

#print axioms pendulumInclinationHeight_mfderiv
#print axioms pendulumInclination_radius
#print axioms actualPolarSphereBase_ambient
#print axioms actualPolarSphereBase_slit_injective
end CannasHarness.Smooth.Ch24HW18
