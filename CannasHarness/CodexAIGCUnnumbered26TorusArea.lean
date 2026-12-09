import CannasHarness.CodexAIGCUnnumbered26TorusSlice
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! §26.4, physical p.175 b012: geometric properties of the literal
two-torus angular area. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch26TorusTranslation

local instance torusAreaCharts : ChartedSpace TorusModel Torus :=
  prodChartedSpace CircleModel Circle CircleModel Circle

local instance torusAreaManifold : IsManifold 𝓘(ℝ,TorusModel) ∞ Torus := by
  rw [modelWithCornersSelf_prod (𝕜 := ℝ) (E := CircleModel) (F := CircleModel)]
  exact IsManifold.prod Circle Circle

/-- The angular area is closed: alternating 3-tensors vanish in the 2D model. -/
theorem angleArea_closed : angleArea.IsClosed := by
  intro p y _
  apply ContinuousAlternatingMap.ext
  intro v
  have hdim : Module.finrank ℝ TorusModel = 2 := by
    change Module.finrank ℝ (CircleModel × CircleModel) = 2
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
  have hv : ¬ LinearIndependent ℝ v := by
    intro hi
    have h := hi.fintype_card_le_finrank
    rw [Fintype.card_fin, hdim] at h
    omega
  change (extDerivWithin (angleArea.inChart p) (chartAt TorusModel p).target y).toAlternatingMap v = (0 : ℝ)
  exact
    (AlternatingMap.map_linearDependent (extDerivWithin (angleArea.inChart p) (chartAt TorusModel p).target y).toAlternatingMap v hv)

private def angular (z : Circle) : CircleModel →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := CircleModel) (F := ℝ) (0 : Fin 1)).symm (angleForm z)

private theorem angular_eval (z : Circle) (v : CircleModel) :
    angular z v = Form.eval₁ angleForm z v := by
  have h := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := CircleModel) (F := ℝ) (0 : Fin 1)).apply_symm_apply (angleForm z)
  exact congrArg (fun f : CircleModel [⋀^Fin 1]→L[ℝ] ℝ => f ![v]) h

private theorem angular_surj (z : Circle) : Function.Surjective (angular z) := by
  obtain ⟨t,rfl⟩ := Circle.exp_surjective z
  let X : CircleModel := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,CircleModel) Circle.exp t (1 : ℝ)
  have hX : angular (Circle.exp t) X = 1 :=
    (angular_eval _ _).trans (angleForm_exp_velocity t)
  intro r
  refine ⟨r • X, ?_⟩
  rw [map_smul, hX, smul_eq_mul, mul_one]

private theorem angular_inj (z : Circle) : Function.Injective (angular z) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [finrank_euclideanSpace_fin, Module.finrank_self])).2 (angular_surj z)

private theorem angleArea_eval (p : Torus) (u v : TorusModel) :
    Form.eval₂ angleArea p u v =
      angular p.1 u.1 * angular p.2 v.2 - angular p.1 v.1 * angular p.2 u.2 := by
  let I := 𝓘(ℝ,CircleModel)
  have hI : 𝓘(ℝ,TorusModel) = I.prod I :=
    modelWithCornersSelf_prod (𝕜 := ℝ) (E := CircleModel) (F := CircleModel)
  let pf : TorusModel →L[ℝ] CircleModel := mfderiv 𝓘(ℝ,TorusModel) I (@Prod.fst Circle Circle) p
  let pg : TorusModel →L[ℝ] CircleModel := mfderiv 𝓘(ℝ,TorusModel) I (@Prod.snd Circle Circle) p
  have hf : pf = ContinuousLinearMap.fst ℝ CircleModel CircleModel := by
    unfold pf
    rw [hI]
    exact mfderiv_fst
  have hg : pg = ContinuousLinearMap.snd ℝ CircleModel CircleModel := by
    unfold pg
    rw [hI]
    exact mfderiv_snd
  unfold angleArea
  rw [ch25WedgeOne_eval]
  change Form.eval₁ angleForm p.1 (pf u) * Form.eval₁ angleForm p.2 (pg v) -
    Form.eval₁ angleForm p.1 (pf v) * Form.eval₁ angleForm p.2 (pg u) = _
  rw [hf,hg]
  change Form.eval₁ angleForm p.1 u.1 * Form.eval₁ angleForm p.2 v.2 -
    Form.eval₁ angleForm p.1 v.1 * Form.eval₁ angleForm p.2 u.2 = _
  simp only [angular_eval]

/-- The actual angular area has trivial radical, since each circle's
angular covector is a linear isomorphism. -/
theorem angleArea_nondegenerate : angleArea.IsNondegenerate := by
  intro p u hu
  let u' : TorusModel := u
  obtain ⟨x,hx⟩ := angular_surj p.1 1
  obtain ⟨y,hy⟩ := angular_surj p.2 1
  have h₁ := hu ((0 : CircleModel), y)
  have h₂ := hu (x, (0 : CircleModel))
  change Form.eval₂ angleArea p u' ((0 : CircleModel), y) = 0 at h₁
  change Form.eval₂ angleArea p u' (x, (0 : CircleModel)) = 0 at h₂
  rw [angleArea_eval] at h₁ h₂
  change angular p.1 u'.1 * angular p.2 y - angular p.1 0 * angular p.2 u'.2 = 0 at h₁
  change angular p.1 u'.1 * angular p.2 0 - angular p.1 x * angular p.2 u'.2 = 0 at h₂
  simp [hx,hy] at h₁ h₂
  exact Prod.ext ((angular_inj p.1) (h₁.trans (map_zero _).symm))
    ((angular_inj p.2) (h₂.trans (map_zero _).symm))

end CannasHarness.Smooth.Ch26TorusTranslation

#print axioms CannasHarness.Smooth.Ch26TorusTranslation.angleArea_closed
#print axioms CannasHarness.Smooth.Ch26TorusTranslation.angleArea_nondegenerate
