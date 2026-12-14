import CannasHarness.Chapter16ActualKahlerTopOrientation

/-! The labeled top tensor gives the ordinary real exterior power
of the same chartwise real two-form, with the literal standard
permutation expression on every real tuple. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1450000

noncomputable section
open Set Function Matrix Equiv
open scoped Manifold ContDiff BigOperators Matrix ComplexConjugate

namespace CannasHarness.Ch16KahlerTop
open Chapter14ActualComplexification Ch17ActualKahlerChart Ch17ActualKahlerProduct

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (KahlerCoord n) M]
local notation "V" => KahlerCoord n
local notation "Slots" => KahlerPairSlots n

def kahlerRealLiteralTopWedgeValue (K : NativeKahlerTensor V M) (a : M) (z : V) (v : Slots → V) : ℝ :=
  ((2:ℝ)^n)⁻¹ * ∑ σ : Equiv.Perm Slots, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∏ j, nativeChartPairing K.omega a z (v (σ (j,false))) (v (σ (j,true)))

theorem nativeKahlerTrueTopExterior_actual_real_tuple (K : NativeKahlerTensor V M) (a : M) (z : V)
    (hz : z ∈ (chartAt V a).target) (v : Slots → V) :
    nativeKahlerTrueTopExterior K a z (realLift V ∘ v) =
      (kahlerRealLiteralTopWedgeValue K a z v : ℂ) := by
  simp only [nativeKahlerTrueTopExterior,kahlerPairedWedgePower,AlternatingMap.smul_apply,
    smul_eq_mul,MultilinearMap.alternatization_apply,MultilinearMap.domDomCongr_apply,
    kahlerPairedTensor_apply,altTwoPair_apply,Function.comp_apply,
    nativeBookKahlerComplexification_actualForm K a z hz,Units.smul_def,zsmul_eq_mul,
    kahlerRealLiteralTopWedgeValue,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,
    Complex.ofReal_ofNat,Complex.ofReal_sum,Complex.ofReal_prod,Complex.ofReal_intCast]

theorem nativeKahlerRealTopExterior_eq_actual_wedge (K : NativeKahlerTensor V M) (a : M) (z : V)
    (hz : z ∈ (chartAt V a).target) (v : Slots → V) :
    nativeKahlerRealTopExterior K a z v = kahlerRealLiteralTopWedgeValue K a z v := by
  change (nativeKahlerTrueTopExterior K a z (realLift V ∘ v)).re = _
  rw [nativeKahlerTrueTopExterior_actual_real_tuple K a z hz,Complex.ofReal_re]

#print axioms nativeKahlerTrueTopExterior_actual_real_tuple
#print axioms nativeKahlerRealTopExterior_eq_actual_wedge

end CannasHarness.Ch16KahlerTop
