import CannasHarness.Chapter24ActualHW18MeridianTautological

/-! The tautological form pulled back to the genuine angular parameter
cover of each momentum level. The two coordinate directions are checked
using actual manifold derivatives and the genuine raw cotangent lift. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Bundle Function
namespace CannasHarness.Smooth.Ch24HW18

attribute [local instance] finrank_real_complex_fact'
local instance angularLiouvilleFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "I" => 𝓡 2
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓡 1
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))

abbrev PendulumAngularCoordinates := ℝ × (AxialHeightDomain × ℝ)

def angularMeridianPhase (g : Circle) (j : ℝ) (p : PendulumAngularCoordinates) : Phase :=
  cotangentTurn (Circle.exp p.1 * g) (meridianCotangentPoint p.2.1 j p.2.2)

theorem angularMeridianPhase_smooth (g : Circle) (j : ℝ) :
    ContMDiff JT PhaseI ∞ (angularMeridianPhase g j) := by
  have he : ContMDiff JT IC ∞ (fun p : PendulumAngularCoordinates => Circle.exp p.1) :=
    contMDiff_circleExp.comp contMDiff_fst
  have hg : ContMDiff JT IC ∞ (fun _ : PendulumAngularCoordinates => g) := contMDiff_const
  have hG : ContMDiff JT IC ∞ (fun p : PendulumAngularCoordinates => Circle.exp p.1 * g) :=
    he.mul hg
  have hQ : ContMDiff JT PhaseI ∞ (fun p : PendulumAngularCoordinates =>
      meridianCotangentPoint p.2.1 j p.2.2) :=
    (meridianCotangentPoint_smooth j).comp contMDiff_snd
  exact cotangentTurn_joint_smooth.comp (hG.prodMk hQ)

theorem angularMeridianPhase_momentum (g : Circle) (j : ℝ) (p : PendulumAngularCoordinates) :
    nativeAngularMomentum (angularMeridianPhase g j p) = j :=
  (nativeAngularMomentum_turn _ _).trans (meridianCotangentPoint_J _ _ _)

def angularMeridianBase (g : Circle) (p : PendulumAngularCoordinates) : Sphere :=
  sphereTurn (Circle.exp p.1*g) (bandMeridian p.2.1)

theorem angularMeridianBase_smooth (g : Circle) :
    ContMDiff JT I ∞ (angularMeridianBase g) :=
  actualPhaseProjection_smooth.comp (angularMeridianPhase_smooth g 0)

theorem sphereOrbit_mfderiv_at_time_one (q : Sphere) (t : ℝ) :
    mfderiv JR I (sphereRealOrbit q) t (1 : ℝ) = nativeAxialVelocity (sphereRealOrbit q t) := by
  let s : ℝ → ℝ := fun v => v+t
  have hS : HasMFDerivAt JR JR s 0 (ContinuousLinearMap.id ℝ ℝ) :=
    (((hasFDerivAt_id (0 : ℝ)).add_const t).hasMFDerivAt)
  have e : sphereRealOrbit q ∘ s = sphereRealOrbit (sphereRealOrbit q t) := by
    funext v
    exact (congrArg (fun a => sphereTurn a q) (Circle.exp_add v t)).trans
      (sphereTurn_mul (Circle.exp v) (Circle.exp t) q)
  have hF : MDifferentiableAt JR I (sphereRealOrbit q) (s 0) :=
    (sphereRealOrbit_smooth q).contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp 0 hF hS.mdifferentiableAt
  rw [e,hS.mfderiv,show s (0 : ℝ)=t from zero_add t] at h
  have h1 := congrArg (fun L : ℝ →L[ℝ] Model => L (1 : ℝ)) h
  exact h1.symm

theorem angularMeridianBase_first_direction (g : Circle) (p : PendulumAngularCoordinates) (a : ℝ) :
    mfderiv JT I (angularMeridianBase g) p (a,0) =
      a • nativeAxialVelocity (angularMeridianBase g p) := by
  let F := angularMeridianBase g
  let u : ℝ → PendulumAngularCoordinates := fun t => (t,p.2)
  let q := sphereTurn g (bandMeridian p.2.1)
  have hF : MDifferentiableAt JT I F (u p.1) :=
    (angularMeridianBase_smooth g).contMDiffAt.mdifferentiableAt (by simp)
  have hu : MDifferentiableAt JR JT u p.1 := mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have he : F ∘ u = sphereRealOrbit q := by
    funext t
    exact sphereTurn_mul (Circle.exp t) g (bandMeridian p.2.1)
  have h := mfderiv_comp p.1 hF hu
  rw [he,show mfderiv JR JT u p.1 = ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ) from mfderiv_prod_left] at h
  have ht := congrArg (fun L : ℝ →L[ℝ] Model => L (1 : ℝ)) h
  have hd : mfderiv JT I F p (1,0) = nativeAxialVelocity (F p) := by
    change mfderiv JR I (sphereRealOrbit q) p.1 (1 : ℝ) = mfderiv JT I F p (1,0) at ht
    rw [sphereOrbit_mfderiv_at_time_one,show sphereRealOrbit q p.1 = F p from (congrFun he p.1).symm] at ht
    exact ht.symm
  have hScale : (a,(0 : ℝ × ℝ)) = a • ((1,0) : ℝ × (ℝ × ℝ)) := by
    simp [smul_eq_mul]
  rw [hScale,map_smul,hd]

theorem angularMeridianBase_second_direction (g : Circle) (p : PendulumAngularCoordinates)
    (v : ℝ × ℝ) :
    mfderiv JT I (angularMeridianBase g) p (0,v) =
      sphereTurnDerivative (Circle.exp p.1*g) (bandMeridian p.2.1)
        (mfderiv JR I bandMeridian p.2.1 v.1) := by
  let F := angularMeridianBase g
  let u : AxialHeightDomain × ℝ → PendulumAngularCoordinates := fun r => (p.1,r)
  let m := Circle.exp p.1*g
  let d : AxialHeightDomain × ℝ → Sphere := bandMeridian ∘ Prod.fst
  let Rm := sphereTurn m
  have hF : MDifferentiableAt JT I F (u p.2) :=
    (angularMeridianBase_smooth g).contMDiffAt.mdifferentiableAt (by simp)
  have hu : MDifferentiableAt JP JT u p.2 := mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have he : F ∘ u = Rm ∘ d := rfl
  have h := mfderiv_comp p.2 hF hu
  rw [he,show mfderiv JP JT u p.2 = ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) from mfderiv_prod_right] at h
  have hm : MDifferentiableAt I I Rm (d p.2) :=
    (sphereTurn_smooth m).contMDiffAt.mdifferentiableAt (by simp)
  have hd : MDifferentiableAt JP I d p.2 :=
    (bandMeridian_smooth.comp contMDiff_fst).contMDiffAt.mdifferentiableAt (by simp)
  have hh := mfderiv_comp p.2 hm hd
  rw [hh] at h
  have hb : MDifferentiableAt JR I bandMeridian p.2.1 :=
    bandMeridian_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hd' : mfderiv JP I d p.2 =
      (mfderiv JR I bandMeridian p.2.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    have h := mfderiv_comp p.2 hb
      (show MDifferentiableAt JP JR (Prod.fst : AxialHeightDomain × ℝ → AxialHeightDomain) p.2 from
        mdifferentiableAt_fst)
    rw [mfderiv_fst] at h
    exact h
  rw [hd'] at h
  exact (congrArg (fun L : ℝ × ℝ →L[ℝ] Model => L v) h).symm

theorem angularMeridianBase_derivative (g : Circle) (p : PendulumAngularCoordinates)
    (v : ℝ × (ℝ × ℝ)) :
    mfderiv JT I (angularMeridianBase g) p v =
      v.1 • (show Model from nativeAxialVelocity (angularMeridianBase g p)) +
      sphereTurnDerivative (Circle.exp p.1*g) (bandMeridian p.2.1)
        (mfderiv JR I bandMeridian p.2.1 v.2.1) := by
  have he : v = (v.1,0) + (0,v.2) := by
    apply Prod.ext <;> simp
  conv_lhs => rw [he]
  rw [map_add,angularMeridianBase_first_direction,angularMeridianBase_second_direction]

theorem cotangentTurn_evaluates_actual_pushforward (g : Circle) (p : Phase) (v : Model) :
    (cotangentTurn g p).snd (sphereTurnDerivative g p.proj v) = p.snd v := by
  have h := sphereTurnDerivative_mul g⁻¹ g p.proj
  rw [inv_mul_cancel,sphereTurnDerivative_one] at h
  have hv := congrArg (fun L : Model →L[ℝ] Model => L v) h
  change v = sphereTurnDerivative g⁻¹ (sphereTurn g p.proj) (sphereTurnDerivative g p.proj v) at hv
  change p.snd (sphereTurnDerivative g⁻¹ (sphereTurn g p.proj) (sphereTurnDerivative g p.proj v)) = p.snd v
  rw [← hv]

theorem actualAngularMeridianPullbackTautological (g : Circle) (j : ℝ) (p : PendulumAngularCoordinates)
    (v : ℝ × (ℝ × ℝ)) :
    nativePendulumTautological (angularMeridianPhase g j p)
      (mfderiv JT PhaseI (angularMeridianPhase g j) p v) =
        j * v.1 + p.2.2 * v.2.1 := by
  let F := angularMeridianPhase g j
  let P : Phase → Sphere := fun x => x.proj
  let x := meridianCotangentPoint p.2.1 j p.2.2
  let a := Circle.exp p.1*g
  have hP : MDifferentiableAt PhaseI I P (F p) :=
    actualPhaseProjection_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hF : MDifferentiableAt JT PhaseI F p :=
    (angularMeridianPhase_smooth g j).contMDiffAt.mdifferentiableAt (by simp)
  have hh := mfderiv_comp p hP hF
  change mfderiv JT I (angularMeridianBase g) p =
    (mfderiv PhaseI I P (F p)).comp (mfderiv JT PhaseI F p) at hh
  have hv := congrArg (fun L : (ℝ × (ℝ × ℝ)) →L[ℝ] Model => L v) hh
  change mfderiv JT I (angularMeridianBase g) p v =
    mfderiv PhaseI I P (F p) (mfderiv JT PhaseI F p v) at hv
  change (F p).snd (mfderiv PhaseI I P (F p) (mfderiv JT PhaseI F p v)) = _
  rw [← hv,angularMeridianBase_derivative,map_add,map_smul]
  change v.1 * nativeAngularMomentum (F p) +
    (cotangentTurn a x).snd (sphereTurnDerivative a x.proj (mfderiv JR I bandMeridian p.2.1 v.2.1)) = _
  rw [angularMeridianPhase_momentum,cotangentTurn_evaluates_actual_pushforward]
  change v.1*j + (((j / axialRadius p.2.1.val) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    p.2.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).comp (meridianFibreCoordinates p.2.1))
      (mfderiv JR I bandMeridian p.2.1 v.2.1) = _
  rw [ContinuousLinearMap.comp_apply,meridianHeightTangent]
  change v.1*j + ((j/axialRadius p.2.1.val)*0+p.2.2*v.2.1) = _
  ring

#print axioms angularMeridianPhase_smooth
#print axioms sphereOrbit_mfderiv_at_time_one
#print axioms angularMeridianBase_derivative
#print axioms actualAngularMeridianPullbackTautological
end CannasHarness.Smooth.Ch24HW18
