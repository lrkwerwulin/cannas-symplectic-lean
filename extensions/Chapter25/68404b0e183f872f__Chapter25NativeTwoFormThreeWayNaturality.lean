import CannasHarness.Chapter25NativeTwoFormThreeWayDirectSum

/-! Genuine coordinate compatibility and geometric characterization of
the three two-form blocks for the actual complementary tangent maps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
noncomputable section
open Function
namespace CannasHarness.Smooth.Ch25NativeDirectSum
variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "TwoE" => E [⋀^Fin 2]→L[ℝ] W
local notation "TwoF" => F [⋀^Fin 2]→L[ℝ] W
local notation "EndE" => E →L[ℝ] E
local notation "EndF" => F →L[ℝ] F

theorem vertTwoProjection_pullback (T : E →L[ℝ] F) (P : EndE) (Q : EndF)
    (h : T.comp P = Q.comp T) (a : TwoF) :
    vertTwoProjection P (a.compContinuousLinearMap T) =
      (vertTwoProjection Q a).compContinuousLinearMap T := by
  apply ContinuousAlternatingMap.ext
  intro v
  change a (fun i => T (P (v i))) = a (fun i => Q (T (v i)))
  exact congrArg a (funext fun i => DFunLike.congr_fun h (v i))

theorem horizTwoProjection_pullback (T : E →L[ℝ] F) (P : EndE) (Q : EndF)
    (h : T.comp P = Q.comp T) (a : TwoF) :
    horizTwoProjection P (a.compContinuousLinearMap T) =
      (horizTwoProjection Q a).compContinuousLinearMap T := by
  have e : T.comp (horizontalComplement P) = (horizontalComplement Q).comp T := by
    ext v
    change T (v-P v) = T v-Q (T v)
    have hv : T (P v) = Q (T v) := DFunLike.congr_fun h v
    rw [map_sub,hv]
  exact vertTwoProjection_pullback T (horizontalComplement P) (horizontalComplement Q) e a

theorem mixedTwoProjection_pullback (T : E →L[ℝ] F) (P : EndE) (Q : EndF)
    (h : T.comp P = Q.comp T) (a : TwoF) :
    mixedTwoProjection P (a.compContinuousLinearMap T) =
      (mixedTwoProjection Q a).compContinuousLinearMap T := by
  let pb : TwoF →ₗ[ℝ] TwoE := ContinuousAlternatingMap.compContinuousLinearMapₗ T
  change pb a - vertTwoProjection P (pb a) - horizTwoProjection P (pb a) =
    pb (a - vertTwoProjection Q a - horizTwoProjection Q a)
  have hv : vertTwoProjection P (pb a) = pb (vertTwoProjection Q a) :=
    vertTwoProjection_pullback T P Q h a
  have hh : horizTwoProjection P (pb a) = pb (horizTwoProjection Q a) :=
    horizTwoProjection_pullback T P Q h a
  rw [hv,hh,map_sub,map_sub]

private theorem verticalDoubleVanish_iff_projection_zero (P : EndE) (hp : P.comp P = P)
    (a : TwoE) :
    (∀ v : Fin 2 → E, (∀ i, P (v i) = v i) → a v = 0) ↔ vertTwoProjection P a = 0 := by
  constructor
  · intro he
    apply ContinuousAlternatingMap.ext
    intro v
    exact he (fun i => P (v i)) (fun i => DFunLike.congr_fun hp (v i))
  · intro hn v he
    have hh := congrArg (fun b : TwoE => b v) hn
    change a (fun i => P (v i)) = 0 at hh
    simpa only [he] using hh

theorem mixedTwoProjection_geometry (P : EndE) (hp : P.comp P = P) (a : TwoE) :
    mixedTwoProjection P a = a ↔
      (∀ v : Fin 2 → E, (∀ i, P (v i) = v i) → a v = 0) ∧
      (∀ v : Fin 2 → E, (∀ i, horizontalComplement P (v i) = v i) → a v = 0) := by
  have hh : (horizontalComplement P).comp (horizontalComplement P) = horizontalComplement P := by
    ext v
    have hv : P (P v) = P v := DFunLike.congr_fun hp v
    have hz : P (v-P v) = 0 := by rw [map_sub,hv,sub_self]
    change (v-P v)-P (v-P v) = v-P v
    rw [hz,sub_zero]
  rw [mixedTwoProjection_eq_self_iff P hp a,
    verticalDoubleVanish_iff_projection_zero P hp a,
    verticalDoubleVanish_iff_projection_zero (horizontalComplement P) hh a]
  rfl

#print axioms vertTwoProjection_pullback
#print axioms horizTwoProjection_pullback
#print axioms mixedTwoProjection_pullback
#print axioms mixedTwoProjection_geometry
end CannasHarness.Smooth.Ch25NativeDirectSum
