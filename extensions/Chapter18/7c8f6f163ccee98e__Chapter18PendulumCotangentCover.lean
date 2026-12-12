import CannasHarness.Chapter18PendulumAngularSmooth
import CannasHarness.Chapter18HarmonicOscillator
import CannasHarness.CodexAIGCUnnumbered02CotangentNaturality

/-! The genuine angular covering of the original T*S¹, including the actual
tautological and canonical forms. No symplectic-cover hypothesis is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PendulumCotangentCover
open Ch26TorusTranslation Ch18PendulumAngularFiber Ch18PendulumAngularSmooth
open Ch18OscillatorComplete

def angularBase (x : Plane) : Circle := Circle.exp x.1
def angularCover (x : Plane) : P := fromCylinder (angularBase x,x.2)

theorem angularBase_smooth :
    ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,C) ∞ angularBase :=
  (contMDiff_circleExp (m := ∞)).comp (contDiff_id.fst.contMDiff)

theorem angularCover_smooth :
    ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,CotangentModel C) ∞ angularCover := by
  apply fromCylinder_smooth.comp
  rw [modelWithCornersSelf_prod (𝕜 := ℝ) (E := C) (F := ℝ)]
  exact angularBase_smooth.prodMk contDiff_id.snd.contMDiff

theorem angularCover_surjective : Function.Surjective angularCover := by
  intro p
  obtain ⟨θ,hθ⟩ := Circle.exp_surjective p.proj
  refine ⟨(θ,Ch18Simple.angularCovectorValue p),?_⟩
  change fromCylinder (Circle.exp θ,Ch18Simple.angularCovectorValue p) = p
  rw [hθ]
  exact fromCylinder_toCylinder p

theorem angleForm_exp_mfderiv (θ r : ℝ) :
    angularCovector (Circle.exp θ)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,C) Circle.exp θ r) = r := by
  let d := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,C) Circle.exp θ
  have h1 : angularCovector (Circle.exp θ) (d (1 : ℝ)) = 1 := by
    rw [angularCovector_eval]
    exact angleForm_exp_velocity θ
  calc
    angularCovector (Circle.exp θ) (d r) =
        angularCovector (Circle.exp θ) (d (r • (1 : ℝ))) := by
      rw [smul_eq_mul,mul_one]
    _ = r * angularCovector (Circle.exp θ) (d (1 : ℝ)) := by
      rw [map_smul,map_smul]; rfl
    _ = r := by rw [h1,mul_one]

theorem angularBase_deriv (x v : Plane) :
    mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,C) angularBase x v =
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,C) Circle.exp x.1 v.1 := by
  have he : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,C) Circle.exp x.1 :=
    (contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) (@Prod.fst ℝ ℝ) x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.mdifferentiableAt
  have hd : mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) (@Prod.fst ℝ ℝ) x v = v.1 := by
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L v)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).fderiv
  calc
    _ = mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,C) Circle.exp x.1
        (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) (@Prod.fst ℝ ℝ) x v) :=
      mfderiv_comp_apply x he hp v
    _ = _ := by rw [hd]

/-- Exact coordinate expression p dq of the actual tautological form. -/
def coordinateTheta : Form Plane Plane 1 :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
    (ContinuousAlternatingMap.ofSubsingleton ℝ Plane ℝ (0 : Fin 1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ))

theorem coordinateTheta_eval (x v : Plane) :
    coordinateTheta x ![v] = x.2*v.1 := rfl

theorem angularCover_pullback_tautological :
    Form.pullback (E := Plane) angularCover
      (tautologicalForm (E := C) (M := Circle)) = coordinateTheta := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  let pr : P → Circle := fun p => p.proj
  have hg : MDifferentiableAt 𝓘(ℝ,Plane) 𝓘(ℝ,CotangentModel C) angularCover x :=
    angularCover_smooth.mdifferentiableAt (by simp)
  have hpr : MDifferentiableAt 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,C) pr (angularCover x) := by
    rw [modelWithCornersSelf_prod]
    exact (contMDiff_proj (CotangentFiber C Circle)
      (n := (∞ : WithTop ℕ∞))).mdifferentiable (by simp) (angularCover x)
  have hc := mfderiv_comp_apply x hpr hg (v 0)
  change mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,C) angularBase x (v 0) =
    mfderiv 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,C) pr (angularCover x)
      (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,CotangentModel C) angularCover x (v 0)) at hc
  change x.2 * angularCovector (angularBase x)
    (mfderiv 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,C) pr (angularCover x)
      (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,CotangentModel C) angularCover x (v 0))) =
    x.2 * (v 0).1
  rw [←hc,angularBase_deriv]
  exact congrArg (fun r : ℝ => x.2*r) (angleForm_exp_mfderiv x.1 (v 0).1)

/-- Direct ordinary exterior differentiation of p dq. -/
theorem negative_extTheta_eq (x : Plane) :
    -extDeriv coordinateTheta x = planeTensor := by
  unfold extDeriv
  have hD : fderiv ℝ coordinateTheta x =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ContinuousAlternatingMap.ofSubsingleton ℝ Plane ℝ (0 : Fin 1)
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℝ Plane ℝ (0 : Fin 1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ))).fderiv
  rw [hD]
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  simp only [ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rw [Fin.sum_univ_two]
  have h0 : Fin.removeNth (0 : Fin 2) ![v 0,v 1] = ![v 1] := by
    funext i;fin_cases i;rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![v 0,v 1] = ![v 0] := by
    funext i;fin_cases i;rfl
  rw [h0,h1,planeTensor_pair]
  change -((1:ℤ) • ((v 0).2*(v 1).1) + (-1:ℤ) • ((v 1).2*(v 0).1)) =
    (v 0).1*(v 1).2-(v 1).1*(v 0).2
  simp only [one_smul,neg_smul]
  ring

/-- Native manifold exterior differentiation agrees with the preceding actual
ordinary calculation. -/
theorem negative_exteriorTheta : -Form.exteriorDerivative coordinateTheta = planeTwoForm := by
  funext x
  have hself : Form.exteriorDerivative coordinateTheta x = extDeriv coordinateTheta x := by
    unfold Form.exteriorDerivative
    rw [inChart_self]
    simp only [chartAt_self_eq,OpenPartialHomeomorph.refl_target,
      OpenPartialHomeomorph.refl_apply,extDerivWithin_univ]
    change (extDeriv coordinateTheta x).compContinuousLinearMap
      (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) (id : Plane → Plane) x) = extDeriv coordinateTheta x
    rw [mfderiv_id]
    rfl
  exact (congrArg Neg.neg hself).trans (negative_extTheta_eq x)

/-- This is the original canonical cotangent form, not a postulated
coordinate symplectic form. -/
theorem angularCover_pullback_canonical :
    Form.pullback (E := Plane) angularCover
      (canonicalCotangentForm (E := C) (M := Circle)) = planeTwoForm := by
  funext x
  have he := Ch02Cotangent.exteriorDerivative_pullback_real
    angularCover angularCover_smooth (tautologicalForm (E := C) (M := Circle))
    Ch02Cotangent.tautologicalForm_isSmooth x
  rw [angularCover_pullback_tautological] at he
  have hn := congrArg (fun A : Plane [⋀^Fin 2]→L[ℝ] ℝ => -A) he
  calc
    _ = -Form.exteriorDerivative coordinateTheta x := hn.symm
    _ = planeTwoForm x := congrArg (fun A : Form Plane Plane 2 => A x) negative_exteriorTheta

theorem angularCover_canonical_pair (x u v : Plane) :
    Form.eval₂ Ch18Simple.pendulumForm.form (angularCover x)
      (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,CotangentModel C) angularCover x u)
      (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,CotangentModel C) angularCover x v) =
      u.1*v.2-v.1*u.2 := by
  have he := congrArg (fun A : Form Plane Plane 2 => A x ![u,v])
    angularCover_pullback_canonical
  have hv : (fun i : Fin 2 => mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,CotangentModel C)
      angularCover x (![u,v] i)) =
      ![mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,CotangentModel C) angularCover x u,
        mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,CotangentModel C) angularCover x v] := by
    funext i; fin_cases i <;> rfl
  change canonicalCotangentForm (angularCover x)
    (fun i => mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,CotangentModel C) angularCover x (![u,v] i)) = _ at he
  rw [hv] at he
  exact he.trans (planeTensor_pair u v)

theorem original_energy_angularCover (mass length : ℝ) (x : Plane) :
    Ch18Simple.pendulumEnergy mass length (angularCover x) =
      x.2^2/(2*mass*length^2)+mass*length*(1-Real.cos x.1) := by
  rw [angularCover,original_energy_fromCylinder]
  change _ + _*(1-(Circle.exp x.1:ℂ).re) = _
  rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re]

#print axioms angularCover_smooth
#print axioms angularCover_surjective
#print axioms angularCover_pullback_tautological
#print axioms negative_exteriorTheta
#print axioms angularCover_pullback_canonical
#print axioms angularCover_canonical_pair
#print axioms original_energy_angularCover
end CannasHarness.Smooth.Ch18PendulumCotangentCover
