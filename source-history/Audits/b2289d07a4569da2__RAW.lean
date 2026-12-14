import CannasHarness.Chapter25NativeMixedSlotEquivalence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
noncomputable section
namespace CannasHarness.Smooth.Ch25NativeDirectSum
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "Two" => E [⋀^Fin 2]→L[ℝ] W

theorem raw_ch25_literal_mixed_slot_pair_and_signed_inverse (P : E →L[ℝ] E)
    (hp : P.comp P = P) :
    ∃ e : LinearMap.range (mixedTwoProjection (W:=W) P) ≃ₗ[ℝ]
       (nativeVertical P →L[ℝ] nativeHorizontal P →L[ℝ] W),
      (∀ a u v, e a u v = (a.val : Two) (Fin.cons u.val (fun _ => v.val))) ∧
      ∀ b (t : Fin 2 → E), (e.symm b).val t =
        b (nativeVertArg P (t 0)) (nativeHorizArg P (t 1)) -
        b (nativeVertArg P (t 1)) (nativeHorizArg P (t 0)) := by
  refine ⟨nativeMixedSlotEquiv P hp,⟨?_,?_⟩⟩
  · intro a u v
    exact (nativeMixedSlotEquiv_literal P hp a 0 u v (fun _ => 0)).1
  · intro b t
    exact (nativeMixedSlotEquiv_literal P hp 0 b 0 0 t).2

#print axioms raw_ch25_literal_mixed_slot_pair_and_signed_inverse
end CannasHarness.Smooth.Ch25NativeDirectSum
