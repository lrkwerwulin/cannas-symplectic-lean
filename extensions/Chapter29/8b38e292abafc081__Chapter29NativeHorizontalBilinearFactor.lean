import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.Alternating.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Function
namespace CannasHarness.Chapter29NativeHorizontalBilinearFactor

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem realContinuousBilinear_skew
    (β : E →L[ℝ] E →L[ℝ] ℝ) (hβ : ∀ u, β u u = 0) (u v : E) :
    β u v = -β v u := by
  have h := hβ (u + v)
  simp only [map_add,add_apply,hβ,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

/-- An alternating real bilinear tensor with zero left contraction on
ker p is unchanged when either argument is replaced by any other lift. -/
theorem realContinuousBilinear_eq_of_projection_lifts
    (β : E →L[ℝ] E →L[ℝ] ℝ) (hβ : ∀ u, β u u = 0) (p : E →L[ℝ] F)
    (hV : ∀ u, p u = 0 → β u = 0)
    (u u' v v' : E) (hu : p u = p u') (hv : p v = p v') :
    β u v = β u' v' := by
  have hU : β (u - u') = 0 := hV _ (by rw [map_sub,hu,sub_self])
  have hW : β (v - v') = 0 := hV _ (by rw [map_sub,hv,sub_self])
  have hL : β u = β u' := sub_eq_zero.mp (by rw [← map_sub]; exact hU)
  have hR : β u' v = β u' v' := sub_eq_zero.mp (by
    rw [← map_sub,realContinuousBilinear_skew β hβ u' (v-v'),hW,zero_apply,neg_zero])
  exact (DFunLike.congr_fun hL v).trans hR

/-- The actual lifted bilinear form pulls back on all tangent pairs,
using the right inverse only as a choice of lift, not as data of descent. -/
theorem realContinuousBilinear_factor_pullback
    (β : E →L[ℝ] E →L[ℝ] ℝ) (hβ : ∀ u, β u u = 0)
    (p : E →L[ℝ] F) (s : F →L[ℝ] E)
    (hSec : p.comp s = ContinuousLinearMap.id ℝ F)
    (hV : ∀ u, p u = 0 → β u = 0) :
    (β.bilinearComp s s).bilinearComp p p = β := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hr (w : F) : p (s w) = w := DFunLike.congr_fun hSec w
  exact realContinuousBilinear_eq_of_projection_lifts β hβ p hV
    (s (p u)) u (s (p v)) v (hr (p u)) (hr (p v))

theorem realContinuousBilinear_pullback_injective (p : E →L[ℝ] F) (hp : Surjective p) :
    Injective (fun β : F →L[ℝ] F →L[ℝ] ℝ ↦ β.bilinearComp p p) := by
  intro β γ h
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨a,rfl⟩ := hp u
  obtain ⟨b,rfl⟩ := hp v
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

/-- Literal degree-two tuple representation of a continuous alternating
bilinear form, with no alternatizing factor or order change. -/
def realContinuousBilinear_toTwoForm (β : E →L[ℝ] E →L[ℝ] ℝ) (hβ : ∀ u, β u u = 0) :
    E [⋀^Fin 2]→L[ℝ] ℝ where
  toFun := fun u ↦ β (u 0) (u 1)
  cont := by
    have h0 : Continuous (fun u : Fin 2 → E ↦ u 0) := continuous_apply (0 : Fin 2)
    have h1 : Continuous (fun u : Fin 2 → E ↦ u 1) := continuous_apply (1 : Fin 2)
    exact (β.continuous.comp h0).clm_apply h1
  map_update_add' := by
    intro d u i a b
    fin_cases i <;> simp [Function.update,add_apply]
  map_update_smul' := by
    intro d u i r a
    fin_cases i <;> simp [Function.update,smul_apply]
  map_eq_zero_of_eq' := by
    intro u i j h hne
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · change u 0 = u 1 at h
      rw [← h]
      exact hβ _
    · change u 1 = u 0 at h
      rw [h]
      exact hβ _
    · exact (hne rfl).elim

theorem realContinuousBilinear_toTwoForm_eval
    (β : E →L[ℝ] E →L[ℝ] ℝ) (hβ : ∀ u, β u u = 0) (v : Fin 2 → E) :
    realContinuousBilinear_toTwoForm β hβ v = β (v 0) (v 1) := rfl

#print axioms realContinuousBilinear_skew
#print axioms realContinuousBilinear_eq_of_projection_lifts
#print axioms realContinuousBilinear_factor_pullback
#print axioms realContinuousBilinear_pullback_injective
#print axioms realContinuousBilinear_toTwoForm
#print axioms realContinuousBilinear_toTwoForm_eval
end CannasHarness.Chapter29NativeHorizontalBilinearFactor
