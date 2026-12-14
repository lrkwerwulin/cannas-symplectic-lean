import CannasHarness.Chapter25NativeTwoFormThreeWayNaturality

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3300000
noncomputable section
open Set
namespace CannasHarness.Smooth.Ch25NativeDirectSum
variable {E F W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "TwoE" => E [⋀^Fin 2]→L[ℝ] W
local notation "TwoF" => F [⋀^Fin 2]→L[ℝ] W
local notation "EndE" => E →L[ℝ] E
local notation "EndF" => F →L[ℝ] F

theorem raw_ch25_real_degree_two_literal_range_inverse (P : EndE) (hp : P.comp P = P) :
    ∃ e : TwoE ≃ₗ[ℝ] (LinearMap.range (vertTwoProjection (W:=W) P) ×
      LinearMap.range (mixedTwoProjection (W:=W) P) × LinearMap.range (horizTwoProjection (W:=W) P)),
      (∀ a, (e a).1.val = vertTwoProjection P a ∧
       (e a).2.1.val = mixedTwoProjection P a ∧ (e a).2.2.val = horizTwoProjection P a) ∧
      (∀ t, e.symm t = t.1.val + t.2.1.val + t.2.2.val) :=
  ⟨nativeTwoFormThreeWayEquiv P hp,fun _ => ⟨rfl,rfl,rfl⟩,fun _ => rfl⟩

theorem raw_ch25_actual_intertwining_transition (T : E →L[ℝ] F) (P : EndE) (Q : EndF)
    (h : T.comp P = Q.comp T) (a : TwoF) :
    vertTwoProjection P (a.compContinuousLinearMap T) =
      (vertTwoProjection Q a).compContinuousLinearMap T ∧
    mixedTwoProjection P (a.compContinuousLinearMap T) =
      (mixedTwoProjection Q a).compContinuousLinearMap T ∧
    horizTwoProjection P (a.compContinuousLinearMap T) =
      (horizTwoProjection Q a).compContinuousLinearMap T :=
  ⟨vertTwoProjection_pullback T P Q h a,mixedTwoProjection_pullback T P Q h a,
    horizTwoProjection_pullback T P Q h a⟩

#print axioms raw_ch25_real_degree_two_literal_range_inverse
#print axioms raw_ch25_actual_intertwining_transition
end CannasHarness.Smooth.Ch25NativeDirectSum
