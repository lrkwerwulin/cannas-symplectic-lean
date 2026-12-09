import CannasHarness.CodexAIGCFlow
import CannasHarness.CodexAIGCHamiltonian
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Cannas da Silva §21.3, physical p.137:b002–003: complete fields and smooth real actions. -/
set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Each initial point admits a global integral curve, with no assumption of
joint smoothness in the initial point. -/
def Ch21IsComplete (X : SmoothVectorField E M) : Prop :=
  ∀ p : M, ∃ γ : ℝ → M, γ 0 = p ∧ IsMIntegralCurve (I := 𝓘(ℝ,E)) γ X.atPoint

/-- The additive real action, reusing the project's bundled smooth
isotopy and its diffeomorphisms. -/
structure Ch21SmoothRealAction (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] where
  isotopy : Isotopy E M
  add_time : ∀ (s t : ℝ) (p : M), isotopy.atTime (s + t) p = isotopy.atTime s (isotopy.atTime t p)

/-- The infinitesimal generator at a point of a real action. -/
def Ch21SmoothRealAction.generatorAt (a : Ch21SmoothRealAction E M) (p : M) :
    TangentSpace 𝓘(ℝ,E) p :=
  mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t : ℝ => a.isotopy.atTime t p) 0 (1 : ℝ)

/-- A jointly smooth flow supplies global trajectories, independently of its
group law or any ODE existence theorem. -/
theorem ch21_complete_of_flow {ρ : Isotopy E M} {X : SmoothVectorField E M}
    (h : IsFlowOf ρ X) : Ch21IsComplete X :=
  fun p => ⟨fun t => ρ.atTime t p, ρ.starts p, h p⟩

/-- A global flow's action derivative recovers its generating field. -/
theorem ch21_generator_of_flow {a : Ch21SmoothRealAction E M} {X : SmoothVectorField E M}
    (h : IsFlowOf a.isotopy X) (p : M) : a.generatorAt p = X.atPoint p := by
  have hd := congrArg (fun L : ℝ →L[ℝ] E => L 1) ((h p 0).mfderiv)
  have hs := a.isotopy.starts p
  have h₁ : (a.generatorAt p : E) = (X.atPoint (a.isotopy.atTime 0 p) : E) := by
    exact hd.trans (one_smul ℝ (show E from X.atPoint (a.isotopy.atTime 0 p)))
  have h₂ : (X.atPoint (a.isotopy.atTime 0 p) : E) = (X.atPoint p : E) :=
    congrArg (fun q : M => show E from X.atPoint q) hs
  exact Eq.trans h₁ h₂

/-- Translating the time origin of an action trajectory differentiates the
same curve at any prescribed time. -/
theorem ch21_action_orbit_isIntegralCurve
    (a : Ch21SmoothRealAction E M) (p : M) :
    IsMIntegralCurve (I := 𝓘(ℝ,E)) (fun t => a.isotopy.atTime t p) a.generatorAt := by
  intro t
  let γ : ℝ → M := fun s => a.isotopy.atTime s p
  let δ : ℝ → M := fun s => a.isotopy.atTime s (γ t)
  have hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ γ :=
    a.isotopy.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  let T : ℝ → ℝ := fun s => s + t
  have hT : HasFDerivAt T (ContinuousLinearMap.id ℝ ℝ) 0 := by
    simpa [T] using (hasFDerivAt_id (0 : ℝ)).add_const t
  have he : δ = γ ∘ T := by
    funext s
    exact (a.add_time s t p).symm
  have hD : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) δ 0 : ℝ →L[ℝ] E) =
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t := by
    rw [he, mfderiv_comp 0 (hγ.mdifferentiableAt (by simp)) hT.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hT.fderiv]
    change (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ (T 0) : ℝ →L[ℝ] E).comp (ContinuousLinearMap.id ℝ ℝ) =
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t
    have hz : T 0 = t := zero_add t
    exact (ContinuousLinearMap.comp_id _).trans
      (congrArg (fun q : ℝ => show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ q) hz)
  have h := (hγ.mdifferentiableAt (x := t) (by simp)).hasMFDerivAt
  refine h.congr_mfderiv ?_
  apply ContinuousLinearMap.ext_ring
  change (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t) (1 : ℝ) =
    ((1 : ℝ →L[ℝ] ℝ).smulRight (a.generatorAt (γ t))) (1 : ℝ)
  have hh := congrArg (fun L : ℝ →L[ℝ] E => L 1) hD.symm
  exact hh.trans (by rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_smul]; rfl)


/-- The generator is smooth: apply the tangent map of the joint action to
the fixed time direction at time zero and zero in the spatial direction. -/
def Ch21SmoothRealAction.generator (a : Ch21SmoothRealAction E M) :
    SmoothVectorField E M where
  atPoint := a.generatorAt
  smooth := by
    let f : M × ℝ → M := fun pt => a.isotopy.atTime pt.2 pt.1
    let B₀ : TangentBundle 𝓘(ℝ,ℝ) ℝ := ⟨0, (1 : ℝ)⟩
    let J : M → TangentBundle (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) (M × ℝ) :=
      fun p => ⟨(p,0), (0,(1 : ℝ))⟩
    have hzero : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).tangent) ∞
        (Bundle.zeroSection E (TangentSpace 𝓘(ℝ,E) : M → Type _)) :=
      Bundle.contMDiff_zeroSection ℝ _
    have hJ : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)).tangent ∞ J :=
      contMDiff_equivTangentBundleProd_symm.comp (hzero.prodMk (contMDiff_const (c := B₀)))
    have hf : ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E) ∞ f := a.isotopy.smooth
    have h := (hf.contMDiff_tangentMap (m := ∞) (by simp)).comp hJ
    refine h.congr ?_
    intro p
    have hinj : ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) ∞
        (fun t : ℝ => (p,t)) := contMDiff_const.prodMk contMDiff_id
    have hc := mfderiv_comp (0 : ℝ) (hf.mdifferentiableAt (x := (p,0)) (by simp))
      (hinj.mdifferentiableAt (by simp))
    have hd : (mfderiv 𝓘(ℝ,ℝ) (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) (fun t : ℝ => (p,t)) 0
        (1 : ℝ) : E × ℝ) = (0,1) := by
      rw [mfderiv_prod_right]
      rfl
    have hcoord : (mfderiv (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E) f (p,0) (0,(1 : ℝ)) : E) =
        a.generatorAt p := by
      have H := congrArg (fun L : ℝ →L[ℝ] E => L 1) hc
      exact (congrArg (fun v : E × ℝ => show E from
        mfderiv (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E) f (p,0) v) hd).symm.trans H.symm
    symm
    apply Bundle.TotalSpace.ext (a.isotopy.starts p)
    exact heq_of_eq hcoord

/-- Every smooth real action has an actual complete smooth vector field. -/
theorem ch21_action_hasCompleteGenerator (a : Ch21SmoothRealAction E M) :
    Ch21IsComplete a.generator ∧ IsFlowOf a.isotopy a.generator :=
  ⟨ch21_complete_of_flow (ch21_action_orbit_isIntegralCurve a), ch21_action_orbit_isIntegralCurve a⟩


/-- The existing autonomous flow group-law statement follows from uniqueness
of the actual manifold integral curves. -/
theorem ch21_flowGroupLaw [T2Space M] [FiniteDimensional ℝ E]
    (ρ : Isotopy E M) (X : SmoothVectorField E M) : flowGroupLawStatement ρ X := by
  intro h s t p
  have h₁ := (h p).comp_add t
  have h₂ := h (ρ.atTime t p)
  have hs : ((fun u => ρ.atTime u p) ∘ (· + t)) 0 = ρ.atTime 0 (ρ.atTime t p) := by
    simp only [Function.comp_apply, zero_add, ρ.starts]
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    (t₀ := 0) (X.smooth.of_le (by simp)) h₁ h₂ hs) s

/-- Passage from a global jointly smooth flow to the real action does not
require a separate group-law assumption. -/
def ch21ActionOfFlow [T2Space M] [FiniteDimensional ℝ E]
    (ρ : Isotopy E M) {X : SmoothVectorField E M} (h : IsFlowOf ρ X) :
    Ch21SmoothRealAction E M :=
  ⟨ρ, ch21_flowGroupLaw ρ X h⟩

/-- The complete-field/action correspondence. Only the field-to-action
direction needs to upgrade individual trajectory existence to joint smoothness.
The action-to-field direction is proved above. -/
def ch21CompleteActionCorrespondence [T2Space M] [FiniteDimensional ℝ E] : Prop :=
  (∀ X : SmoothVectorField E M, Ch21IsComplete X →
    ∃! a : Ch21SmoothRealAction E M, IsFlowOf a.isotopy X ∧
      ∀ p, a.generatorAt p = X.atPoint p) ∧
  (∀ a : Ch21SmoothRealAction E M, ∃! X : SmoothVectorField E M, Ch21IsComplete X ∧
    IsFlowOf a.isotopy X ∧ ∀ p, a.generatorAt p = X.atPoint p)

/-- §21.4, physical p.137:b007: the same genuine flow/generator relation
restricted to symplectic vector fields and form-preserving actions. -/
def ch21SymplecticCompleteActionCorrespondence [T2Space M] [FiniteDimensional ℝ E]
    (w : SymplecticForm E M) : Prop :=
  (∀ X : SmoothVectorField E M, Ch21IsComplete X → IsSymplecticVectorField w X →
    ∃! a : Ch21SmoothRealAction E M, IsFlowOf a.isotopy X ∧
      (∀ p, a.generatorAt p = X.atPoint p) ∧
      (∀ t : ℝ, Form.pullback (E := E) (a.isotopy.atTime t) w.form = w.form)) ∧
  (∀ a : Ch21SmoothRealAction E M,
    (∀ t : ℝ, Form.pullback (E := E) (a.isotopy.atTime t) w.form = w.form) →
    ∃! X : SmoothVectorField E M, Ch21IsComplete X ∧ IsSymplecticVectorField w X ∧
      IsFlowOf a.isotopy X ∧ ∀ p, a.generatorAt p = X.atPoint p)

#print axioms ch21_complete_of_flow
#print axioms ch21_generator_of_flow
#print axioms ch21_action_orbit_isIntegralCurve
#print axioms Ch21SmoothRealAction.generator
#print axioms ch21_action_hasCompleteGenerator
#print axioms ch21_flowGroupLaw
#print axioms ch21CompleteActionCorrespondence
#print axioms ch21SymplecticCompleteActionCorrespondence

end CannasHarness.Smooth
