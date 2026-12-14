import CannasHarness.Chapter24ActualSO3AxialKks
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-! The actual ambient continuous alternating representative of the
verified pointwise axial SO(3) KKS formula. The real denominator is
the true squared radius. No orbit atlas or closedness in this file. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Function Matrix
open scoped Matrix ContDiff

namespace CannasHarness.Chapter24ActualSO3AmbientKks
open Chapter22ActualSO3CotangentLift Chapter24ActualSO3AxialKks

def axialPositionToEntries : Position →L[ℝ] (Fin 3 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap.toContinuousLinearMap

def axialPositionEntry (i : Fin 3) : Position →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp axialPositionToEntries

theorem axialPositionEntry_apply (i : Fin 3) (x : Position) :
    axialPositionEntry i x = x i := rfl

private theorem axial_inner_entries (x y : Position) :
    inner ℝ x y = x 0*y 0+x 1*y 1+x 2*y 2 := by
  simp only [PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real,Fin.sum_univ_three]

theorem actualAxialRadiusSquare_smooth :
    ContDiff ℝ ∞ (fun x : Position => inner ℝ x x) := by
  simp_rw [axial_inner_entries,← axialPositionEntry_apply]
  exact (((axialPositionEntry 0).contDiff.mul (axialPositionEntry 0).contDiff).add
    ((axialPositionEntry 1).contDiff.mul (axialPositionEntry 1).contDiff)).add
    ((axialPositionEntry 2).contDiff.mul (axialPositionEntry 2).contDiff)

/-- The actual positive Euclidean orientation of the source's axial
coordinates, as a literal continuous alternating volume form. -/
def actualAxialVolume : Position [⋀^Fin 3]→L[ℝ] ℝ where
  toAlternatingMap := Matrix.detRowAlternating.compLinearMap axialPositionToEntries.toLinearMap
  cont := by
    change Continuous (fun v : Fin 3 → Position =>
      Matrix.det (fun i j => axialPositionEntry j (v i)))
    simp_rw [Matrix.det_fin_three]
    have h (i j : Fin 3) : Continuous (fun v : Fin 3 → Position => axialPositionEntry j (v i)) :=
      (axialPositionEntry j).continuous.comp (continuous_apply i)
    exact ((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
      (((h 0 1).mul (h 1 0)).mul (h 2 2))).add (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
      (((h 0 2).mul (h 1 0)).mul (h 2 1)) |>.sub (((h 0 2).mul (h 1 1)).mul (h 2 0))

theorem actualAxialVolume_curryLeft_apply (x : Position) (u : Fin 2 → Position) :
    actualAxialVolume.curryLeft x u = inner ℝ x (bookCross (u 0) (u 1)) := by
  rw [ContinuousAlternatingMap.curryLeft_apply_apply]
  change Matrix.det (fun i j : Fin 3 => (Matrix.vecCons x u i) j) = _
  rw [Matrix.det_fin_three,axial_inner_entries]
  simp [bookCross]
  ring

/-- Real KKS alternating two-form on the ambient punctured axial
space. Its pullback, not its values outside the tangent plane,
is the orbit form. -/
def actualAmbientKksForm (x : Position) : Position [⋀^Fin 2]→L[ℝ] ℝ :=
  (inner ℝ x x)⁻¹ • actualAxialVolume.curryLeft x

theorem actualAmbientKksForm_eval (x : Position) (u : Fin 2 → Position) :
    actualAmbientKksForm x u = actualAxialKksArea x (u 0) (u 1) := by
  change (inner ℝ x x)⁻¹ * actualAxialVolume.curryLeft x u = _
  rw [actualAxialVolume_curryLeft_apply,actualAxialKksArea,div_eq_mul_inv,mul_comm]

theorem actualAmbientKksForm_contDiffOn :
    ContDiffOn ℝ ∞ actualAmbientKksForm {x : Position | x ≠ 0} := by
  have hs := actualAxialRadiusSquare_smooth.contDiffOn (s := {x : Position | x ≠ 0})
  exact (hs.inv (fun x hx => inner_self_ne_zero.mpr hx)).smul actualAxialVolume.curryLeft.contDiff.contDiffOn

#print axioms actualAxialRadiusSquare_smooth
#print axioms actualAxialVolume
#print axioms actualAxialVolume_curryLeft_apply
#print axioms actualAmbientKksForm_eval
#print axioms actualAmbientKksForm_contDiffOn
end CannasHarness.Chapter24ActualSO3AmbientKks
