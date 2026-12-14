import CannasHarness.Chapter17ActualEuclideanGlobalPotential
import CannasHarness.Chapter17ActualFlatTorusEuclideanKahlerPairing

/-! The already checked Euclidean coefficient pairing is placed on the
genuine self manifold, not on a quotient or a replacement atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section
open Set Function ChartedSpace
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Chapter17ActualEuclideanPotential
open Ch17ActualFlatComplexTorus Ch17ActualKahlerProduct

variable {n : ℕ}
local notation "V" => Model n
local notation "IR" => 𝓘(ℝ,V)

def euclideanNativePairing (n : ℕ) : NativePairing (Model n) (Model n) :=
  fun _ => flatEuclideanOmega n

theorem euclidean_self_chart_target (a : V) : (chartAt V a).target = Set.univ := rfl

theorem euclidean_native_chart_pairing (a z : V) :
    nativeChartPairing (euclideanNativePairing n) a z = flatEuclideanOmega n := by
  have hi : ((chartAt V a).symm : V → V) = id := rfl
  have hD : (mfderiv IR IR (chartAt V a).symm z : V →L[ℝ] V) =
      ContinuousLinearMap.id ℝ V := by
    rw [hi]
    exact mfderiv_id
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change flatEuclideanOmega n (mfderiv IR IR (chartAt V a).symm z u)
    (mfderiv IR IR (chartAt V a).symm z v) = _
  rw [hD]
  rfl

def euclideanNativeKahler (n : ℕ) : NativeKahlerTensor (Model n) (Model n) := by
  refine ⟨inferInstance,euclideanNativePairing n,?_,?_,?_,?_,?_⟩
  · intro a
    have h := funext (euclidean_native_chart_pairing a)
    rw [h]
    exact contDiffOn_const
  · intro a z hz u v w
    have h := funext (euclidean_native_chart_pairing a)
    rw [h]
    simp [chartCyclicExterior]
  · intro z u v
    exact flatEuclideanOmega_skew u v
  · intro z u v
    exact flatEuclideanOmega_J_compatible u v
  · intro z u hu
    exact flatEuclideanOmega_J_positive u hu

theorem euclidean_native_kahler_real_slots (z u v : V) :
    (euclideanNativeKahler n).omega z u v =
      ∑ j : Fin n, ((u j).re*(v j).im - (u j).im*(v j).re) :=
  flatEuclideanOmega_slots u v

#print axioms euclidean_native_chart_pairing
#print axioms euclideanNativeKahler
#print axioms euclidean_native_kahler_real_slots

end CannasHarness.Chapter17ActualEuclideanPotential
