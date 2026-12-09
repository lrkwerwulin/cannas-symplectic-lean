import CannasHarness.CodexAIGCUnnumbered26TorusTranslation
import CannasHarness.CodexAIGCUnnumbered26PeriodObstruction

/-! §26.4, p.175 b012: normalization of the global angular one-form on
the parametrization of the actual unit circle. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch26TorusTranslation

private theorem ambient_coe_smooth :
    ContMDiff 𝓘(ℝ,CircleModel) 𝓘(ℝ,ℂ) ∞ (fun z : Circle => (z : ℂ)) := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  exact contMDiff_coe_sphere

private theorem circle_exp_ambient_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Circle.exp s : ℂ)) ((Circle.exp t : ℂ) * Complex.I) t := by
  simp only [Circle.coe_exp]
  have hi : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.mul_const Complex.I)
  have hh := ((Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hi
  simpa [ContinuousLinearMap.toSpanSingleton_apply, mul_comm, Function.comp_def] using hh

/-- In the true exponential angle parameter, the global angular form is dθ. -/
theorem angleForm_exp_velocity (t : ℝ) :
    Form.eval₁ angleForm (Circle.exp t)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,CircleModel) Circle.exp t (1 : ℝ)) = 1 := by
  let ι : Circle → ℂ := fun z => (z : ℂ)
  let J : ℝ →L[ℝ] CircleModel := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,CircleModel) Circle.exp t
  let A : CircleModel →L[ℝ] ℂ := mfderiv 𝓘(ℝ,CircleModel) 𝓘(ℝ,ℂ) ι (Circle.exp t)
  have hchain := mfderiv_comp t
    (ambient_coe_smooth.mdifferentiableAt (by simp) :
      MDifferentiableAt 𝓘(ℝ,CircleModel) 𝓘(ℝ,ℂ) ι (Circle.exp t))
    ((contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hchain
  have hv : A (J 1) = (Circle.exp t : ℂ) * Complex.I := by
    have hb := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) hchain
    change fderiv ℝ (fun s => (Circle.exp s : ℂ)) t 1 = A (J 1) at hb
    have hd := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) (circle_exp_ambient_hasDerivAt t).hasFDerivAt.fderiv
    exact hb.symm.trans (by simpa using hd)
  change (star (Circle.exp t : ℂ) * A (J 1)).im = 1
  rw [hv, ← mul_assoc]
  simpa [pow_two, add_comm] using Real.sin_sq_add_cos_sq t

local instance : ChartedSpace TorusModel Torus :=
  prodChartedSpace CircleModel Circle CircleModel Circle

local instance : IsManifold 𝓘(ℝ,TorusModel) ∞ Torus := by
  rw [modelWithCornersSelf_prod (𝕜 := ℝ) (E := CircleModel) (F := CircleModel)]
  exact IsManifold.prod Circle Circle

/-- Unit angular generator of first-factor rotation. -/
def firstGenerator : CircleModel :=
  mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,CircleModel) Circle.exp 0 (1 : ℝ)

theorem angleArea_transverse_contraction (t : ℝ) :
    Form.eval₂ angleArea (transverseCurve t) (firstRotation.fundamental firstGenerator (transverseCurve t))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,TorusModel) transverseCurve t (1 : ℝ)) = 1 := by
  let J : ℝ →L[ℝ] CircleModel := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,CircleModel) Circle.exp t
  let I := 𝓘(ℝ,CircleModel)
  have hI : 𝓘(ℝ,TorusModel) = I.prod I :=
    modelWithCornersSelf_prod (𝕜 := ℝ) (E := CircleModel) (F := CircleModel)
  have hsecondCLM :
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,TorusModel) transverseCurve t : ℝ →L[ℝ] TorusModel) =
        (0 : ℝ →L[ℝ] CircleModel).prod J := by
    unfold transverseCurve
    rw [hI]
    erw [mfderiv_prodMk (mdifferentiableAt_const (c := (1 : Circle)))
      ((contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp)), mfderiv_const]
    rfl
  have hsecond :
      ((mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,TorusModel) transverseCurve t (1 : ℝ)) : TorusModel) =
        (0, J 1) :=
    congrArg (fun L : ℝ →L[ℝ] TorusModel => L 1) hsecondCLM
  have hfirstCLM :
      (mfderiv I 𝓘(ℝ,TorusModel) (fun g : Circle => firstRotation.action g (transverseCurve t)) 1 :
        CircleModel →L[ℝ] TorusModel) =
        (ContinuousLinearMap.id ℝ CircleModel).prod 0 := by
    have he : (fun g : Circle => firstRotation.action g (transverseCurve t)) =
        fun g => (g, Circle.exp t) := by
      funext g
      change (g * 1, Circle.exp t) = (g, Circle.exp t)
      simp
    rw [he,hI]
    erw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const, mfderiv_id, mfderiv_const]
    rfl
  have hfirst : ((firstRotation.fundamental firstGenerator (transverseCurve t)) : TorusModel) =
      (firstGenerator, (0 : CircleModel)) :=
    congrArg (fun L : CircleModel →L[ℝ] TorusModel => L firstGenerator) hfirstCLM
  let p := transverseCurve t
  have hf : (mfderiv 𝓘(ℝ,TorusModel) I (@Prod.fst Circle Circle) p :
      TorusModel →L[ℝ] CircleModel) = ContinuousLinearMap.fst ℝ CircleModel CircleModel := by
    rw [hI]
    exact mfderiv_fst
  have hg : (mfderiv 𝓘(ℝ,TorusModel) I (@Prod.snd Circle Circle) p :
      TorusModel →L[ℝ] CircleModel) = ContinuousLinearMap.snd ℝ CircleModel CircleModel := by
    rw [hI]
    exact mfderiv_snd
  let Q : TorusModel → TorusModel → ℝ := fun u v => Form.eval₂ angleArea p u v
  change Q _ _ = 1
  rw [hfirst,hsecond]
  change Form.eval₂ angleArea p (firstGenerator, 0) (0, J 1) = 1
  unfold angleArea
  rw [ch25WedgeOne_eval]
  let pf : TorusModel →L[ℝ] CircleModel := mfderiv 𝓘(ℝ,TorusModel) I (@Prod.fst Circle Circle) p
  let pg : TorusModel →L[ℝ] CircleModel := mfderiv 𝓘(ℝ,TorusModel) I (@Prod.snd Circle Circle) p
  change Form.eval₁ angleForm p.1 (pf (firstGenerator, 0)) *
    Form.eval₁ angleForm p.2 (pg (0, J 1)) -
    Form.eval₁ angleForm p.1 (pf (0, J 1)) *
    Form.eval₁ angleForm p.2 (pg (firstGenerator, 0)) = 1
  change pf = _ at hf
  change pg = _ at hg
  rw [hf,hg]
  have h0 := angleForm_exp_velocity 0
  rw [Circle.exp_zero] at h0
  have h1 := angleForm_exp_velocity t
  change Form.eval₁ angleForm 1 firstGenerator * Form.eval₁ angleForm (Circle.exp t) (J 1) -
    Form.eval₁ angleForm 1 (0 : CircleModel) * Form.eval₁ angleForm (Circle.exp t) (0 : CircleModel) = 1
  rw [show Form.eval₁ angleForm 1 firstGenerator = 1 from h0, show Form.eval₁ angleForm (Circle.exp t) (J 1) = 1 from h1]
  have hz : Form.eval₁ angleForm 1 (0 : CircleModel) = 0 :=
    (angleForm 1).map_coord_zero 0 rfl
  simp [hz]

/-- The literal first rotation has no moment map for the specified area
tensor once its symplectic structure is supplied. -/
theorem firstRotation_notHamiltonian_of_angleArea
    (w : SymplecticForm TorusModel Torus) (hw : w.form = angleArea) :
    ¬ firstRotation.IsHamiltonian w := by
  rintro ⟨_, hμ⟩
  apply Ch26PeriodObstruction.no_momentMap_of_nonzero_constant_contraction_on_loop
    firstRotation w firstGenerator transverseCurve transverseCurve_smooth
    (T := 2 * Real.pi) (c := 1) (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    transverseCurve_closed one_ne_zero _ hμ
  intro t
  rw [hw]
  exact angleArea_transverse_contraction t

end CannasHarness.Smooth.Ch26TorusTranslation

#print axioms CannasHarness.Smooth.Ch26TorusTranslation.angleForm_exp_velocity

#print axioms CannasHarness.Smooth.Ch26TorusTranslation.angleArea_transverse_contraction

#print axioms CannasHarness.Smooth.Ch26TorusTranslation.firstRotation_notHamiltonian_of_angleArea
