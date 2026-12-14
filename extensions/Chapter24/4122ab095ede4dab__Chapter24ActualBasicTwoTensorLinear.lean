import CannasHarness.Chapter24ActualFirstOrbitVerticalKernel

/-! The local algebraic identity for horizontal alternating tensors:
changing either input by a true left-radical vector preserves value. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function
namespace CannasHarness.Smooth.Ch24ActualBasicTwoTensorLinear

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
  (B : K [⋀^Fin 2]→L[ℝ] ℝ)

theorem native_twoTensor_left_sub (u u' v : K) :
    B ![u-u',v] = B ![u,v] - B ![u',v] := by
  have hadd (z : K) : Function.update (![u,v] : Fin 2 → K) 0 z = ![z,v] := by
    funext i
    fin_cases i <;> simp
  have h := B.toAlternatingMap.map_update_sub (![u,v]) (0 : Fin 2) u u'
  simpa only [hadd,ContinuousAlternatingMap.coe_toAlternatingMap] using h

theorem native_twoTensor_swap (u v : K) : B ![v,u] = -B ![u,v] := by
  have h := B.toAlternatingMap.map_swap (![u,v]) (by decide : (0 : Fin 2) ≠ 1)
  have e : (![u,v] : Fin 2 → K) ∘ Equiv.swap 0 1 = ![v,u] := by
    funext i
    fin_cases i <;> rfl
  rw [e] at h
  exact h

/-- The two left-radical conditions suffice, since the original
tensor is alternating, and the changes are the actual differences. -/
theorem native_twoTensor_eq_of_radicalDifferences (u u' v v' : K)
    (hu : ∀ x : K, B ![u-u',x] = 0) (hv : ∀ x : K, B ![v-v',x] = 0) :
    B ![u,v] = B ![u',v'] := by
  have h₁ : B ![u,v] = B ![u',v] :=
    sub_eq_zero.mp ((native_twoTensor_left_sub B u u' v).symm.trans (hu v))
  have h₂ : B ![v,u'] = B ![v',u'] :=
    sub_eq_zero.mp ((native_twoTensor_left_sub B v v' u').symm.trans (hv u'))
  calc
    B ![u,v] = B ![u',v] := h₁
    _ = -B ![v,u'] := native_twoTensor_swap B v u'
    _ = -B ![v',u'] := congrArg Neg.neg h₂
    _ = B ![u',v'] := (native_twoTensor_swap B v' u').symm

omit [NormedAddCommGroup K] [NormedSpace ℝ K] in
theorem native_twoVector_pair_eta (v : Fin 2 → K) : ![v 0,v 1] = v := by
  funext i
  fin_cases i <;> rfl

#print axioms native_twoTensor_left_sub
#print axioms native_twoTensor_swap
#print axioms native_twoTensor_eq_of_radicalDifferences
end CannasHarness.Smooth.Ch24ActualBasicTwoTensorLinear

