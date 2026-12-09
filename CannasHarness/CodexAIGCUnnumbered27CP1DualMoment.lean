import CannasHarness.CodexAIGCUnnumbered27CP1Intrinsic
import CannasHarness.CodexAIGCUnnumbered26TorusSlice

/-! §27.3 p.180 b003: the actual real-dual moment map for the
smooth diagonal circle action, normalized by the unit angular generator. -/
set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27CP1Moment
open Ch15ProjectiveCharts Ch16ProjectiveFSDescent
local notation "X" => Ch15Chart 1
local notation "P" => CP 1
local notation "C" => EuclideanSpace ℝ (Fin 1)
local notation "I" => 𝓘(ℝ,X)
local notation "J" => 𝓘(ℝ,C)
local notation "R" => 𝓘(ℝ,ℝ)

/-- The actual angular covector at the identity of the circle. -/
def unitAngularCovector : C →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := C) (F := ℝ) (0 : Fin 1)).symm
    (Ch26TorusTranslation.angleForm 1)

theorem unitAngularCovector_apply_generator : unitAngularCovector cp1CircleGenerator = 1 := by
  have h := Ch26TorusTranslation.angleForm_exp_velocity 0
  rw [Circle.exp_zero] at h
  have hh := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := C) (F := ℝ) (0 : Fin 1)).apply_symm_apply (Ch26TorusTranslation.angleForm 1)
  exact (congrArg (fun H : C [⋀^Fin 1]→L[ℝ] ℝ => H ![cp1CircleGenerator]) hh).trans h

private theorem unitAngularCovector_inj : Function.Injective unitAngularCovector := by
  have hsurj : Function.Surjective unitAngularCovector := by
    intro t
    refine ⟨t • cp1CircleGenerator, ?_⟩
    rw [map_smul, unitAngularCovector_apply_generator, smul_eq_mul, mul_one]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [finrank_euclideanSpace_fin, Module.finrank_self])).2 hsurj

private theorem angularExpansion (Y : C) :
    (unitAngularCovector Y) • cp1CircleGenerator = Y := by
  apply unitAngularCovector_inj
  rw [map_smul, unitAngularCovector_apply_generator, smul_eq_mul, mul_one]

/-- The dual-valued map, with no scaled or surrogate infinitesimal action. -/
def diagonalMomentMap (p : P) : C →L[ℝ] ℝ :=
  scalarMomentComponent p • unitAngularCovector

theorem diagonalMomentMap_apply_generator (p : P) :
    diagonalMomentMap p cp1CircleGenerator = scalarMomentComponent p := by
  change scalarMomentComponent p * unitAngularCovector cp1CircleGenerator = _
  rw [unitAngularCovector_apply_generator, mul_one]

private theorem circle_adjoint_id (g : Circle) (Y : C) :
    adjointAtOne (D := C) g Y = Y := by
  have h : (fun q : Circle => g * q * g⁻¹) = id := by
    funext q
    change g * q * g⁻¹ = q
    rw [mul_comm g q, mul_assoc, mul_inv_cancel, mul_one]
  unfold adjointAtOne
  rw [h, mfderiv_id]
  rfl

private theorem first_eval_smul (p : P) (t : ℝ) (a v : X) :
    Form.eval₂ projectiveFSForm p (t • a) v = t * Form.eval₂ projectiveFSForm p a v := by
  let w : X [⋀^Fin 2]→L[ℝ] ℝ := projectiveFSForm p
  have h : Function.update (![a,v] : Fin 2 → X) 0 (t • a) = ![t • a,v] := by
    funext j
    fin_cases j <;> simp [Function.update]
  have hh := w.toAlternatingMap.map_update_smul (![a,v] : Fin 2 → X) 0 t a
  change w (Function.update (![a,v] : Fin 2 → X) 0 (t • a)) =
    t * w (Function.update (![a,v] : Fin 2 → X) 0 a) at hh
  rw [h] at hh
  have hsame : Function.update (![a,v] : Fin 2 → X) 0 a = ![a,v] := by
    funext j
    fin_cases j <;> simp [Function.update]
  rw [hsame] at hh
  exact hh

/-- Intrinsic Hamiltonian equation for an arbitrary actual Lie algebra input. -/
theorem diagonalMomentMap_differential (Y : TangentSpace J (1 : Circle)) (p : P)
    (v : TangentSpace I p) :
    mfderiv I R (fun q : P => diagonalMomentMap q Y) p v =
      Form.eval₂ projectiveFSForm p (diagonalSmoothAction.fundamental Y p) v := by
  let Y' : C := Y
  let t := unitAngularCovector Y'
  let K : ℝ →L[ℝ] ℝ := t • ContinuousLinearMap.id ℝ ℝ
  have hf : (fun q : P => diagonalMomentMap q Y) = K ∘ scalarMomentComponent := by
    funext q
    change scalarMomentComponent q * t = t * scalarMomentComponent q
    exact mul_comm _ _
  let L : C →L[ℝ] X := mfderiv J I (fun g : Circle => diagonalSmoothAction.action g p) 1
  have he : (diagonalSmoothAction.fundamental Y p : X) =
      t • (diagonalSmoothAction.fundamental cp1CircleGenerator p : X) := by
    change L Y' = t • L cp1CircleGenerator
    rw [← map_smul, angularExpansion]
  let dm : X →L[ℝ] ℝ := mfderiv I R scalarMomentComponent p
  have hderiv : (mfderiv I R (fun q : P => diagonalMomentMap q Y) p : X →L[ℝ] ℝ) =
      K.comp dm := by
    rw [hf, mfderiv_comp p (K.contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
      (scalarMomentComponent_contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, K.fderiv]
    rfl
  let F : X := diagonalSmoothAction.fundamental Y p
  change (mfderiv I R (fun q : P => diagonalMomentMap q Y) p : X →L[ℝ] ℝ) v =
    Form.eval₂ projectiveFSForm p F v
  change F = _ at he
  erw [hderiv, he, first_eval_smul]
  change t * dm v = t * Form.eval₂ projectiveFSForm p
    (diagonalSmoothAction.fundamental cp1CircleGenerator p) v
  exact congrArg (fun s : ℝ => t*s) (scalarMomentComponent_intrinsic_differential p v)

/-- Vetted actual circle-dual moment map, including smoothness, the
Hamiltonian equation for all Lie elements, and coadjoint equivariance. -/
theorem diagonalMomentMap_isMomentMap :
    IsMomentMap diagonalSmoothAction projectiveFSSymplecticForm diagonalMomentMap := by
  constructor
  · let L : ℝ →L[ℝ] (C →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight unitAngularCovector
    exact L.contMDiff.comp scalarMomentComponent_contMDiff
  · exact diagonalMomentMap_differential
  · intro g p Y
    have h := scalarMomentComponent_rotation_invariant g p
    change scalarMomentComponent (diagonalRotation g p) * unitAngularCovector Y =
      scalarMomentComponent p * unitAngularCovector (adjointAtOne (D := C) g⁻¹ Y)
    rw [h, circle_adjoint_id]

end CannasHarness.Smooth.Ch27CP1Moment

#print axioms CannasHarness.Smooth.Ch27CP1Moment.unitAngularCovector_apply_generator
#print axioms CannasHarness.Smooth.Ch27CP1Moment.diagonalMomentMap_apply_generator
#print axioms CannasHarness.Smooth.Ch27CP1Moment.diagonalMomentMap_differential
#print axioms CannasHarness.Smooth.Ch27CP1Moment.diagonalMomentMap_isMomentMap
