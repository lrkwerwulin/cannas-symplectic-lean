import CannasHarness.Chapter16ActualFSAffineStrictPositivity
import CannasHarness.Chapter16ActualProjectiveFSSmoothChart

/-! Strict positivity, compatibility and nondegeneracy of the same
global alternating field, on the genuine all-one projective tangent.
The compatible endomorphism is the already actual native complex J. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1480000
noncomputable section

open Set Function ChartedSpace ContinuousAlternatingMap
open scoped Manifold ContDiff
namespace CannasHarness.Ch16HW12Log

open Chapter24ActualOrdinaryProjectivePivots Chapter24ActualOrdinaryProjectiveAtlas
open Ch17ActualKahlerProduct

variable {n : ℕ}
local notation "H" => Fin (n+1+1)
local notation "V" => HW12ChartCoord n
local notation "Q" => ActualOrdinaryProjective (n+1)
local notation "IR" => 𝓘(ℝ,V)
local notation "IC" => 𝓘(ℂ,V)
local notation "Fs" => (hw12ActualProjectiveGlobalPointwiseFS n)

local instance (n : ℕ) : ChartedSpace (HW12ChartCoord n) (ActualOrdinaryProjective (n+1)) :=
  actualOrdinaryProjectiveChartedSpace (n+1)

local instance (n : ℕ) :
    IsManifold (𝓘(ℂ,HW12ChartCoord n)) ω (ActualOrdinaryProjective (n+1)) :=
  actualOrdinaryProjective_isManifold (n+1)

theorem hw12ActualProjectiveTangentJ_pivot (i : H) (q : Q)
    (hq : q ∈ (ordinaryStdChart i).source) (v : TangentSpace IR q) :
    mfderiv IR IR (ordinaryStdChart i : Q → V) q (tangentJ q v) =
      modelJ V (mfderiv IR IR (ordinaryStdChart i : Q → V) q v) := by
  have hc : ordinaryStdChart i ∈ atlas V Q := mem_range_self i
  exact tangentJ_actual_chart hc hq v

theorem hw12ActualProjectiveForwardDerivative_injective (i : H) (q : Q)
    (hq : q ∈ (ordinaryStdChart i).source) :
    Injective (mfderiv IR IR (ordinaryStdChart i : Q → V) q) := by
  let D := mfderiv IR IR (ordinaryStdChart i : Q → V) q
  let B := mfderiv IR IR ((ordinaryStdChart i).symm : V → Q) (ordinaryStdChart i q)
  have hL : LeftInverse B D := fun v => DFunLike.congr_fun
    (hw12ActualProjectivePivot_inverse_comp_forward_mfderiv i q hq) v
  exact hL.injective

theorem hw12ActualProjective_global_FS_pivot_pair (i : H) (q : Q)
    (hq : q ∈ (ordinaryStdChart i).source) (u v : TangentSpace IR q) :
    Fs q ![u,v] =
      hw12ActualAmbientFS (ordinaryStdChart i q)
        ![mfderiv IR IR (ordinaryStdChart i : Q → V) q u,
          mfderiv IR IR (ordinaryStdChart i : Q → V) q v] := by
  rw [hw12ActualProjectiveGlobalPointwiseFS_eq_in_pivot i q hq, hw12ProjectiveFSPivotPairing,
    compContinuousLinearMap_apply]
  congr 1
  funext k
  fin_cases k
  · rfl
  · rfl

theorem hw12ActualProjective_global_FS_positive_in_pivot (i : H) (q : Q)
    (hq : q ∈ (ordinaryStdChart i).source) (v : TangentSpace IR q) (hv : v ≠ 0) :
    0 < Fs q ![v,tangentJ q v] := by
  let D := mfderiv IR IR (ordinaryStdChart i : Q → V) q
  have hD : D v ≠ 0 := fun hz =>
    hv ((hw12ActualProjectiveForwardDerivative_injective i q hq) (hz.trans (map_zero D).symm))
  rw [hw12ActualProjective_global_FS_pivot_pair i q hq, hw12ActualProjectiveTangentJ_pivot i q hq]
  exact hw12ActualAmbientFS_diagonal_pos (ordinaryStdChart i q) (D v) hD

theorem hw12ActualProjective_global_FS_positive (q : Q) (v : TangentSpace IR q)
    (hv : v ≠ 0) :
    0 < Fs q ![v,tangentJ q v] := by
  obtain ⟨i,hi⟩ := ordinaryStdChart_covers q
  exact hw12ActualProjective_global_FS_positive_in_pivot i q hi v hv

theorem hw12ActualProjective_global_FS_nativeJ_invariant (q : Q) (u v : TangentSpace IR q) :
    Fs q ![tangentJ q u,tangentJ q v] = Fs q ![u,v] := by
  obtain ⟨i,hi⟩ := ordinaryStdChart_covers q
  rw [hw12ActualProjective_global_FS_pivot_pair i q hi,
    hw12ActualProjective_global_FS_pivot_pair i q hi,
    hw12ActualProjectiveTangentJ_pivot i q hi u, hw12ActualProjectiveTangentJ_pivot i q hi v]
  exact hw12ActualAmbientFS_modelJ_invariant (ordinaryStdChart i q) _ _

theorem hw12ActualProjective_global_FS_nondegenerate (q : Q) (u : TangentSpace IR q)
    (hu : ∀ v : TangentSpace IR q, Fs q ![u,v] = 0) : u = 0 := by
  by_contra h
  exact (hw12ActualProjective_global_FS_positive q u h).ne' (hu (tangentJ q u))

#print axioms hw12ActualProjectiveTangentJ_pivot
#print axioms hw12ActualProjectiveForwardDerivative_injective
#print axioms hw12ActualProjective_global_FS_pivot_pair
#print axioms hw12ActualProjective_global_FS_positive_in_pivot
#print axioms hw12ActualProjective_global_FS_positive
#print axioms hw12ActualProjective_global_FS_nativeJ_invariant
#print axioms hw12ActualProjective_global_FS_nondegenerate

end CannasHarness.Ch16HW12Log
