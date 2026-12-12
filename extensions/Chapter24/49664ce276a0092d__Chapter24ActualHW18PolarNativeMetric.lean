import CannasHarness.Chapter24ActualHW18PrintedPolarBase
import CannasHarness.Chapter24ActualHW18AngularTautological
import CannasHarness.Chapter24ActualHW18ReducedRoundHamiltonian

/-! The original angular coordinate differential and the actual pulled
back round metric, including the sin-squared azimuth coefficient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open Set Function Bundle ContinuousLinearMap
namespace CannasHarness.Smooth.Ch24HW18

local instance polarNativeMetricFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "IS" => 𝓡 2
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))

abbrev PendulumPrintedAngles := PendulumInclinationDomain × ℝ

def actualPrintedPolarAngularBase (x : PendulumPrintedAngles) : PendulumAngularCoordinates :=
  (x.2,(pendulumInclinationHeight x.1,0))

theorem polarAngularBase_smooth : ContMDiff JP JT ∞ actualPrintedPolarAngularBase :=
  contMDiff_snd.prodMk ((pendulumInclinationHeight_smooth.comp contMDiff_fst).prodMk contMDiff_const)

theorem polarAngularBase_mfderiv (x : PendulumPrintedAngles) (v : ℝ × ℝ) :
    mfderiv JP JT actualPrintedPolarAngularBase x v =
      (v.2,(-Real.sin x.1.val*v.1,0)) := by
  let φ := x.1
  let Q : PendulumPrintedAngles → AxialHeightDomain := pendulumInclinationHeight ∘ Prod.fst
  have hφ : MDifferentiableAt JR JR pendulumInclinationHeight φ :=
    pendulumInclinationHeight_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have h1 : MDifferentiableAt JP JR (Prod.fst : PendulumPrintedAngles → PendulumInclinationDomain) x :=
    mdifferentiableAt_fst
  have h2 : MDifferentiableAt JP JR (Prod.snd : PendulumPrintedAngles → ℝ) x :=
    mdifferentiableAt_snd
  have hz : MDifferentiableAt JP JR Q x := hφ.comp x h1
  have hc : MDifferentiableAt JP JR (fun _ : PendulumPrintedAngles => (0 : ℝ)) x :=
    mdifferentiableAt_const
  have he := mfderiv_prodMk h2 (hz.prodMk hc)
  have hf := mfderiv_prodMk hz hc
  have hg := mfderiv_comp x hφ h1
  change mfderiv JP JR Q x =
    (mfderiv JR JR pendulumInclinationHeight φ).comp (mfderiv JP JR (Prod.fst : PendulumPrintedAngles → PendulumInclinationDomain) x) at hg
  rw [pendulumInclinationHeight_mfderiv,mfderiv_fst] at hg
  change mfderiv JP JT actualPrintedPolarAngularBase x =
    (mfderiv JP JR (Prod.snd : PendulumPrintedAngles → ℝ) x).prod
      (mfderiv JP JP (fun p : PendulumPrintedAngles => (Q p,0)) x) at he
  rw [hf,hg,mfderiv_snd,mfderiv_const] at he
  have hV := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × (ℝ × ℝ)) => L v) he
  change mfderiv JP JT actualPrintedPolarAngularBase x v =
    (v.2,v.1*(-Real.sin φ.val),0) at hV
  rw [mul_comm (-Real.sin x.1.val) v.1]
  exact hV

def actualMeridianPolarVelocity (φ : PendulumInclinationDomain) (v : ℝ × ℝ) : Model :=
  let z := pendulumInclinationHeight φ
  v.2 • nativeAxialVelocity (bandMeridian z) +
    mfderiv JR IS bandMeridian z (-Real.sin φ.val*v.1)

def actualPolarVelocity (φ : PendulumInclinationDomain) (g : Circle) (v : ℝ × ℝ) : Model :=
  sphereTurnDerivative g (bandMeridian (pendulumInclinationHeight φ)) (actualMeridianPolarVelocity φ v)

theorem actualPolarSphereBase_smooth :
    ContMDiff JP IS ∞ (fun x : PendulumPrintedAngles => actualPolarSphereBase x.1 x.2) := by
  have h : (fun x : PendulumPrintedAngles => actualPolarSphereBase x.1 x.2) =
    angularMeridianBase 1 ∘ actualPrintedPolarAngularBase := by
    funext x
    simp [actualPolarSphereBase,angularMeridianBase,actualPrintedPolarAngularBase]
  rw [h]
  exact (angularMeridianBase_smooth 1).comp polarAngularBase_smooth

theorem actualPolarSphereBase_mfderiv (x : PendulumPrintedAngles) (v : ℝ × ℝ) :
    mfderiv JP IS (fun y : PendulumPrintedAngles => actualPolarSphereBase y.1 y.2) x v =
      actualPolarVelocity x.1 (Circle.exp x.2) v := by
  let Q := actualPrintedPolarAngularBase
  let F := angularMeridianBase 1
  let z := pendulumInclinationHeight x.1
  let g := Circle.exp x.2
  have he : (fun y : PendulumPrintedAngles => actualPolarSphereBase y.1 y.2) = F ∘ Q := by
    funext y
    simp [F,Q,actualPolarSphereBase,angularMeridianBase,actualPrintedPolarAngularBase]
  rw [he]
  have hQ : MDifferentiableAt JP JT Q x := polarAngularBase_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hF : MDifferentiableAt JT IS F (Q x) :=
    (angularMeridianBase_smooth 1).contMDiffAt.mdifferentiableAt (by simp)
  have hc := congrArg (fun L : (ℝ × ℝ) →L[ℝ] Model => L v) (mfderiv_comp x hF hQ)
  change mfderiv JP IS (F ∘ Q) x v =
    mfderiv JT IS F (Q x) (mfderiv JP JT Q x v) at hc
  refine hc.trans ?_
  change mfderiv JT IS (angularMeridianBase 1) (actualPrintedPolarAngularBase x)
    (mfderiv JP JT actualPrintedPolarAngularBase x v) = (actualPolarVelocity x.1 g v : Model)
  have hq := polarAngularBase_mfderiv x v
  change (mfderiv JP JT actualPrintedPolarAngularBase x v : ℝ × (ℝ × ℝ)) =
    (v.2,(-Real.sin x.1.val*v.1,0)) at hq
  rw [hq,angularMeridianBase_derivative]
  change v.2 • (show Model from nativeAxialVelocity (sphereTurn (g*1) (bandMeridian z))) +
    sphereTurnDerivative (g*1) (bandMeridian z) (mfderiv JR IS bandMeridian z (-Real.sin x.1.val*v.1)) =
    sphereTurnDerivative g (bandMeridian z) (v.2 • nativeAxialVelocity (bandMeridian z)+
      mfderiv JR IS bandMeridian z (-Real.sin x.1.val*v.1))
  rw [mul_one,map_add,map_smul,sphereTurnDerivative_axial]

theorem meridianPolarVelocity_components (φ : PendulumInclinationDomain) (v : ℝ × ℝ) :
    meridianFibreCoordinates (pendulumInclinationHeight φ) (actualMeridianPolarVelocity φ v) =
      (Real.sin φ.val*v.2,-Real.sin φ.val*v.1) := by
  unfold actualMeridianPolarVelocity
  rw [map_add,map_smul,meridianFibreCoordinates_axial_generator,meridianHeightTangent,pendulumInclination_radius]
  exact Prod.ext (by change v.2*Real.sin φ.val+0=Real.sin φ.val*v.2; ring)
    (by change v.2*0+(-Real.sin φ.val*v.1)=_; ring)

theorem meridianPolarVelocity_surjective (φ : PendulumInclinationDomain) :
    Surjective (actualMeridianPolarVelocity φ) := by
  intro w
  let b := meridianFibreCoordinates (pendulumInclinationHeight φ) w
  let s := Real.sin φ.val
  have hs : s ≠ 0 := (pendulumInclination_sin_pos φ).ne'
  refine ⟨(-b.2/s,b.1/s),?_⟩
  apply meridianFibreCoordinates_inj
  rw [meridianPolarVelocity_components]
  change (s*(b.1/s),-s*(-b.2/s)) = b
  exact Prod.ext (by field_simp [hs]) (by field_simp [hs])

theorem actualPolarVelocity_surjective (φ : PendulumInclinationDomain) (g : Circle) :
    Surjective (actualPolarVelocity φ g) := by
  intro w
  let m := bandMeridian (pendulumInclinationHeight φ)
  obtain ⟨v,hv⟩ := meridianPolarVelocity_surjective φ (sphereTurnDerivative g⁻¹ (sphereTurn g m) w)
  refine ⟨v,?_⟩
  change sphereTurnDerivative g m (actualMeridianPolarVelocity φ v) = w
  rw [hv,sphereTurnDerivative_cancel_inv]

theorem nativePolarRoundMetric (φ : PendulumInclinationDomain) (g : Circle) (v w : ℝ × ℝ) :
    let q := sphereTurn g (bandMeridian (pendulumInclinationHeight φ))
    ⟪sphereInclusionDerivative q (actualPolarVelocity φ g v),
      sphereInclusionDerivative q (actualPolarVelocity φ g w)⟫_ℝ =
      v.1*w.1+Real.sin φ.val^2*v.2*w.2 := by
  let z := pendulumInclinationHeight φ
  let m := bandMeridian z
  let V := actualMeridianPolarVelocity φ
  have h (y : ℝ × ℝ) :
      sphereInclusionDerivative (sphereTurn g m) (actualPolarVelocity φ g y) =
        ambientAxialLinearIsometry g (sphereInclusionDerivative m (V y)) :=
    congrArg (fun L : Model →L[ℝ] Ambient => L (V y)) (sphereInclusionDerivative_turn g m)
  change ⟪sphereInclusionDerivative (sphereTurn g m) (actualPolarVelocity φ g v),
    sphereInclusionDerivative (sphereTurn g m) (actualPolarVelocity φ g w)⟫_ℝ = _
  rw [h v,h w,(ambientAxialLinearIsometry g).inner_map_map,actualMeridianRoundMetric,
    meridianPolarVelocity_components,meridianPolarVelocity_components,pendulumInclination_radicand]
  change (Real.sin φ.val*v.2)*(Real.sin φ.val*w.2) +
    (-Real.sin φ.val*v.1)*(-Real.sin φ.val*w.1)/(Real.sin φ.val^2) = _
  field_simp [(pendulumInclination_sin_pos φ).ne']
  ring

#print axioms polarAngularBase_mfderiv
#print axioms actualPolarSphereBase_mfderiv
#print axioms meridianPolarVelocity_components
#print axioms actualPolarVelocity_surjective
#print axioms nativePolarRoundMetric
end CannasHarness.Smooth.Ch24HW18
