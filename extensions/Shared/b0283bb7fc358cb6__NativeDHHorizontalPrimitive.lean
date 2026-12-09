import NativeRelativeFormNaturality
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Cannas Lemma 30.6 p.193 / PDF leaf 201 b005, actual real product
collar. The relative integral is horizontal for a common moment
generator tangent to the base. This local result uses only continuity
along the gluing segment; it does not need an ambient extension. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
noncomputable section
open Set MeasureTheory ContinuousLinearMap NativeRelativeFormHomotopy
open scoped Interval
namespace NativeDHHorizontalPrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  BilinearForm (E × ℝ)

private theorem integrable_actual_segment (B : (E × ℝ) → Form E) (x : E) (r : ℝ)
    (hB : ContinuousOn (fun t : ℝ ↦ B (x,t*r)) (Icc (0 : ℝ) 1)) :
    IntervalIntegrable (integrand B collarZero (x,r)) volume 0 1 := by
  have hp : Continuous (fun t : ℝ ↦ pathMap (collarZero (E := E)) t) := by
    unfold pathMap
    exact continuous_const.add (continuous_id.smul continuous_const)
  have he : integrand B collarZero (x,r) =
      fun t ↦ (B (x,t*r) (0,r)).comp (pathMap collarZero t) := by
    funext t
    simp only [integrand,pathMap_collarZero,move_collarZero]
  rw [he]
  exact (hB.clm_apply continuous_const.continuousOn).clm_comp hp.continuousOn |>.intervalIntegrable_of_Icc zero_le_one

/-- The genuine integral of the actual form difference kills the given
base generator. Equality of contractions is only needed at points on
the segment, so the result is valid for an arbitrary product chart. -/
theorem actual_difference_primitive_horizontal
    (A B : (E × ℝ) → Form E) (x : E) (r : ℝ) (X : E)
    (hA : ContinuousOn (fun t : ℝ ↦ A (x,t*r)) (Icc (0 : ℝ) 1))
    (hB : ContinuousOn (fun t : ℝ ↦ B (x,t*r)) (Icc (0 : ℝ) 1))
    (hAalt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b, A (x,t*r) a b = -A (x,t*r) b a)
    (hBalt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b, B (x,t*r) a b = -B (x,t*r) b a)
    (hMoment : ∀ t ∈ Icc (0 : ℝ) 1, A (x,t*r) (X,0) = B (x,t*r) (X,0)) :
    oneForm (fun z ↦ B z - A z) collarZero (x,r) (X,0) = 0 := by
  let D (z : E × ℝ) := B z - A z
  let F := integrand D collarZero (x,r)
  letI : SeminormedAddCommGroup (Form E) := ContinuousLinearMap.toSeminormedAddCommGroup
  letI : IsTopologicalAddGroup (Form E) := SeminormedAddCommGroup.toIsTopologicalAddGroup
  have hF := integrable_actual_segment D x r (hB.sub hA)
  unfold oneForm
  rw [ContinuousLinearMap.intervalIntegral_apply hF]
  calc
    (∫ t in (0 : ℝ)..1, F t (X,0)) = ∫ _t in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      simp only [F,integrand,pathMap_collarZero,move_collarZero,comp_apply,mul_zero,D,sub_apply]
      rw [hBalt t ht _ (X,0),hAalt t ht _ (X,0),hMoment t ht,sub_self]
    _ = 0 := by simp

/-- Any actual solution of the Moser equation from this primitive has
zero derivative of the moment coordinate, with the book's dμ=ι_Xω sign. -/
theorem actual_cylinder_field_horizontal
    (Ω : Form E) (α : (E × ℝ) →L[ℝ] ℝ) (X : E) (Y : E × ℝ)
    (hAlt : ∀ a b, Ω a b = -Ω b a)
    (hMoment : Ω (X,0) = ContinuousLinearMap.snd ℝ E ℝ)
    (hMoser : Ω Y = -α) (hHorizontal : α (X,0) = 0) : Y.2 = 0 := by
  calc
    Y.2 = (ContinuousLinearMap.snd ℝ E ℝ) Y := rfl
    _ = Ω (X,0) Y := (congrArg (fun L : (E × ℝ) →L[ℝ] ℝ ↦ L Y) hMoment).symm
    _ = -Ω Y (X,0) := hAlt _ _
    _ = 0 := by simp [hMoser,hHorizontal]

end NativeDHHorizontalPrimitive
