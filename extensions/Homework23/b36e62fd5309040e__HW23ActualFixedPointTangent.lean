import CannasHarness.Chapter23ActualAddCircleAtlas
import CannasHarness.HW23ActualOrthogonalSurfaceWeight
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! The differentiated action at a true fixed point, with the original
radian circle atlas and constant tangent bases. No tangent freeness
or fixed-point linearization is presumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Complex Set Function Topology ChartedSpace IsManifold Bundle
open scoped Manifold ContDiff Bundle

namespace CannasHarness.Smooth.HW23ActualFixedPointTangent

open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

abbrev RadianCircle := AddCircle (2 * Real.pi)

local notation "IR" => 𝓘(ℝ,ℝ)

local instance : ChartedSpace ℝ RadianCircle :=
  actualAddCircleChartedSpace _ Real.two_pi_pos

local instance : IsManifold IR ∞ RadianCircle :=
  actualAddCircle_isManifold _ Real.two_pi_pos

/-- The true real quotient map is smooth in the verified interval-window
atlas, with real time unscaled. -/
theorem actualRadianCircle_coe_smooth :
    ContMDiff IR IR ∞ (fun t : ℝ => (t : RadianCircle)) := by
  intro t
  let W := actualCircleWindow (2 * Real.pi) Real.two_pi_pos (t - Real.pi)
  have ht : t ∈ W.source := by
    change t ∈ (actualCircleWindow (2 * Real.pi) Real.two_pi_pos (t - Real.pi)).source
    rw [actualCircleWindow_source]
    exact ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hW : W.symm ∈ atlas ℝ RadianCircle :=
    actualAddCircleWindow_mem_atlas (2 * Real.pi) Real.two_pi_pos (t - Real.pi)
  have hmax : W.symm ∈ maximalAtlas IR ∞ RadianCircle := subset_maximalAtlas hW
  exact (contMDiffOn_symm_of_mem_maximalAtlas hmax).contMDiffAt (W.open_source.mem_nhds ht)

section Action
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [AddAction RadianCircle M]
  (p : M)
  (smoothAction : ContMDiff ((IR).prod I) I ∞ (fun gp : RadianCircle × M => gp.1 +ᵥ gp.2))
  (fixedPoint : ∀ g : RadianCircle, g +ᵥ p = p)

/-- At the fixed point this is the actual manifold derivative acting on
the same tangent fiber, here written in Mathlib's model of the fiber. -/
def actualFixedTangent (g : RadianCircle) : E →L[ℝ] E :=
  mfderiv I I (fun q : M => g +ᵥ q) p

omit [IsManifold I ∞ M] in
include smoothAction in
theorem actualFixedActionSlice_smooth (g : RadianCircle) :
    ContMDiff I I ∞ (fun q : M => g +ᵥ q) :=
  smoothAction.comp (contMDiff_const.prodMk contMDiff_id)

omit [IsManifold I ∞ M] in
theorem actualFixedTangent_zero :
    actualFixedTangent I p 0 = ContinuousLinearMap.id ℝ E := by
  unfold actualFixedTangent
  have h : (fun q : M => (0 : RadianCircle) +ᵥ q) = id := funext (zero_vadd RadianCircle)
  rw [h]
  exact mfderiv_id

omit [IsManifold I ∞ M] in
include smoothAction fixedPoint in
/-- The representation law is the actual native chain rule at the fixed
point, not an assumed linear group action. -/
theorem actualFixedTangent_add (g h : RadianCircle) :
    actualFixedTangent I p (g + h) =
      (actualFixedTangent I p g).comp (actualFixedTangent I p h) := by
  have hh : MDifferentiableAt I I (fun q : M => h +ᵥ q) p :=
    ((actualFixedActionSlice_smooth I smoothAction h).contMDiffAt).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I I (fun q : M => g +ᵥ q) p :=
    ((actualFixedActionSlice_smooth I smoothAction g).contMDiffAt).mdifferentiableAt (by simp)
  unfold actualFixedTangent
  have hc : (fun q : M => (g + h) +ᵥ q) = (fun q : M => g +ᵥ q) ∘ (fun q : M => h +ᵥ q) :=
    funext (add_vadd g h)
  rw [hc]
  let d : M → E →L[ℝ] E := fun y => mfderiv I I (fun q : M => g +ᵥ q) y
  let L : E →L[ℝ] E := mfderiv I I (fun q : M => h +ᵥ q) p
  change (show E →L[ℝ] E from mfderiv I I
    ((fun q : M => g +ᵥ q) ∘ (fun q : M => h +ᵥ q)) p) = (d p).comp L
  have hChain : (show E →L[ℝ] E from mfderiv I I
      ((fun q : M => g +ᵥ q) ∘ (fun q : M => h +ᵥ q)) p) =
        (d (h +ᵥ p)).comp L :=
    mfderiv_comp_of_eq (y := p) hg hh (fixedPoint h)
  exact hChain.trans (congrArg (fun y : M => (d y).comp L) (fixedPoint h))

/-- The derivative of the inverse group element is the true continuous
linear inverse on the fixed-point tangent fiber. -/
def actualFixedTangentEquiv (g : RadianCircle) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse' (actualFixedTangent I p g) (actualFixedTangent I p (-g))
    (by rw [← actualFixedTangent_add I p smoothAction fixedPoint,add_neg_cancel,actualFixedTangent_zero])
    (by rw [← actualFixedTangent_add I p smoothAction fixedPoint,neg_add_cancel,actualFixedTangent_zero])

omit [IsManifold I ∞ M] in
theorem actualFixedTangentEquiv_apply (g : RadianCircle) (v : E) :
    actualFixedTangentEquiv I p smoothAction fixedPoint g v =
      mfderiv I I (fun q : M => g +ᵥ q) p v :=
  rfl

omit [AddAction RadianCircle M] in
private theorem fixedTangent_inCoordinates_const
    (D : ℝ → E →L[ℝ] E) (t : ℝ) :
    inTangentCoordinates I I (fun _ : ℝ => p) (fun _ : ℝ => p) D t = D := by
  funext u
  have hp : p ∈ (chartAt H p).source := mem_chart_source H p
  have hp' : p ∈ (tangentBundleCore I M).baseSet (achart H p) := hp
  rw [inTangentCoordinates_eq (I := I) (I' := I)
    (fun _ : ℝ => p) (fun _ : ℝ => p) D (x₀ := t) (x := u) hp hp]
  ext v
  simp only [ContinuousLinearMap.comp_apply]
  rw [(tangentBundleCore I M).coordChange_self _ _ hp',
    (tangentBundleCore I M).coordChange_self _ _ hp']

include smoothAction fixedPoint in
/-- Smoothness of the genuine real-time derivative: the ordinary stock
tangent coordinate corrections are identities because both bases are
literally the constant fixed point. -/
theorem actualFixedTangent_radian_smoothAt (t : ℝ) :
    ContDiffAt ℝ ∞ (fun u : ℝ => actualFixedTangent I p (u : RadianCircle)) t := by
  let F := fun u : ℝ => fun q : M => (u : RadianCircle) +ᵥ q
  have hArg : ContMDiff ((IR).prod I) ((IR).prod I) ∞
      (fun uq : ℝ × M => ((uq.1 : RadianCircle),uq.2)) :=
    (actualRadianCircle_coe_smooth.comp contMDiff_fst).prodMk contMDiff_snd
  have hf : ContMDiff ((IR).prod I) I ∞ (Function.uncurry F) := smoothAction.comp hArg
  have hAt := (ContMDiffAt.mfderiv (x₀ := t) F (fun _ : ℝ => p)
    hf.contMDiffAt (contMDiffAt_const (c := p)) (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞))
  have hconst : (fun u : ℝ => F u p) = fun _ : ℝ => p := funext fun u => fixedPoint (u : RadianCircle)
  rw [hconst,fixedTangent_inCoordinates_const I p] at hAt
  exact hAt.contDiffAt

#print axioms actualRadianCircle_coe_smooth
#print axioms actualFixedTangent_add
#print axioms actualFixedTangentEquiv_apply
#print axioms actualFixedTangent_radian_smoothAt

section OrthogonalPlane

open CannasHarness.Smooth.HW23ActualOrthogonalSurfaceWeight

variable (e : E ≃ₗᵢ[ℝ] ℂ)

/-- This is the genuine differentiated action conjugated by an
orthonormal real frame. Its law was proved by the native chain rule. -/
@[implicit_reducible]
def actualFixedTangentPlaneAction : AddAction RadianCircle ℂ where
  vadd g z := e (actualFixedTangent I p g (e.symm z))
  zero_vadd z := by
    change e (actualFixedTangent I p 0 (e.symm z)) = z
    rw [actualFixedTangent_zero,ContinuousLinearMap.id_apply,e.apply_symm_apply]
  add_vadd g h z := by
    change e (actualFixedTangent I p (g + h) (e.symm z)) =
      e (actualFixedTangent I p g (e.symm (e (actualFixedTangent I p h (e.symm z)))))
    rw [actualFixedTangent_add I p smoothAction fixedPoint,ContinuousLinearMap.comp_apply,
      e.symm_apply_apply]

variable (invariantNorm : ∀ (g : RadianCircle) (v : E),
    ‖actualFixedTangent I p g v‖ = ‖v‖)

/-- Isometricity here is the invariant norm on the actual tangent fiber,
not an assertion that freeness survives differentiation. -/
def actualFixedTangentPlaneIsometry (g : RadianCircle) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  let L : E ≃ₗᵢ[ℝ] E :=
    { toLinearEquiv := (actualFixedTangentEquiv I p smoothAction fixedPoint g).toLinearEquiv
      norm_map' := invariantNorm g }
  (e.symm.trans L).trans e

include invariantNorm smoothAction fixedPoint in
/-- The signed integer is measured in the given actual orthonormal plane
frame. Nothing here infers a nonzero or primitive tangent weight from
set-theoretic freeness on the manifold. -/
theorem actualFixedTangentPlane_signedIntegerWeight :
    ∃ n : ℤ,
      (∀ (t : ℝ) (v : E),
        e (actualFixedTangent I p (t : RadianCircle) v) =
          Complex.exp ((n : ℂ) * Complex.I * (t : ℂ)) * e v) ∧
      (∀ v : E, HasDerivAt (fun t : ℝ => e (actualFixedTangent I p (t : RadianCircle) v))
        ((n : ℂ) * Complex.I * e v) 0) := by
  letI := actualFixedTangentPlaneAction I p smoothAction fixedPoint e
  let A := actualFixedTangentPlaneIsometry I p smoothAction fixedPoint e invariantNorm
  have hA (g : RadianCircle) (z : ℂ) : A g z = g +ᵥ z := rfl
  have hsf : ContDiffAt ℝ ∞
      (fun t : ℝ => e (actualFixedTangent I p (t : RadianCircle) (e.symm 1))) 0 := by
    exact e.toContinuousLinearEquiv.contDiff.contDiffAt.comp 0
      ((actualFixedTangent_radian_smoothAt I p smoothAction fixedPoint 0).clm_apply contDiffAt_const)
  have hd : DifferentiableAt ℝ radianPlaneTimeCoefficient 0 :=
    hsf.differentiableAt (by simp)
  obtain ⟨n,hc,hh⟩ := actualOrthogonalCirclePlane_integerWeight A hA hd.hasDerivAt
  refine ⟨n,?_,?_⟩
  · intro t v
    have hv := hh t (e v)
    change e (actualFixedTangent I p (t : RadianCircle) (e.symm (e v))) = _ at hv
    rw [e.symm_apply_apply] at hv
    exact hv
  · intro v
    have he : (fun t : ℝ => e (actualFixedTangent I p (t : RadianCircle) v)) =
        fun t => radianPlaneTimeCoefficient t * e v := by
      funext t
      have hp := actualOrthogonalCirclePlane_complexLinear A hA (t : RadianCircle) (e v)
      change e (actualFixedTangent I p (t : RadianCircle) (e.symm (e v))) = _ at hp
      rw [e.symm_apply_apply] at hp
      exact hp
    rw [he,← hc]
    exact hd.hasDerivAt.mul_const (e v)

#print axioms actualFixedTangentPlane_signedIntegerWeight

end OrthogonalPlane

end Action
end CannasHarness.Smooth.HW23ActualFixedPointTangent
