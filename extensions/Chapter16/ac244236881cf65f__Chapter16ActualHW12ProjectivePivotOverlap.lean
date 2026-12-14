import CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas
import CannasHarness.Chapter16ActualHW12AmbientFSForm
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! The printed affine transition is literally the 0-to-1 transition
of the actual all-one projective quotient atlas. The open source
and the entire differential germ are matched before transporting
the normalized Fubini--Study form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
noncomputable section

open Set Function Filter
open scoped ContDiff Topology Manifold
namespace CannasHarness.Ch16HW12Log

open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart Chapter24ActualOrdinaryProjectivePivots
  Chapter24ActualOrdinaryProjectiveAtlas

variable {n : ℕ}
local notation "V" => HW12ChartCoord n
local notation "Q" => ActualOrdinaryProjective (n+1)
local notation "i₀" => (0 : Fin (n+1+1))
local notation "i₁" => (Fin.succ (0 : Fin (n+1)))
local notation "C₀" => ordinaryStdChart i₀
local notation "C₁" => ordinaryStdChart i₁

def hw12ProjectiveZeroToOne (n : ℕ) :
    OpenPartialHomeomorph (HW12ChartCoord n) (HW12ChartCoord n) :=
  (((ordinaryStdChart (0 : Fin (n+1+1))).symm).trans
    (ordinaryStdChart ((0 : Fin (n+1)).succ)))

def hw12FirstHomogeneousSlice (z : V) : NonzeroVector (n+1+1) :=
  sliceVector i₀ ((ordinaryModelEquiv i₀).symm z)

theorem hw12FirstHomogeneousSlice_pivot (z : V) :
    (hw12FirstHomogeneousSlice z).val i₀ = 1 :=
  sliceVector_pivot _ _

theorem hw12FirstHomogeneousSlice_tail (z : V) (k : Fin (n+1)) :
    (hw12FirstHomogeneousSlice z).val k.succ = z k := by
  have h : ordinarySkipPivot i₀ k = ⟨k.succ, Fin.succ_ne_zero k⟩ := by
    apply Subtype.ext
    change (i₀).succAbove k = k.succ
    exact Fin.zero_succAbove k
  rw [hw12FirstHomogeneousSlice, sliceVector_transverse i₀ _ _ (Fin.succ_ne_zero k)]
  change z ((ordinarySkipPivot i₀).symm ⟨k.succ, Fin.succ_ne_zero k⟩) = z k
  rw [← h,Equiv.symm_apply_apply]

theorem hw12ProjectiveZeroChart_inverse_rep (z : V) :
    (C₀).symm z = complexQuotientMk (ordinaryWeights (n+1+1)) (hw12FirstHomogeneousSlice z) :=
  rfl

variable (n) in
theorem hw12ProjectiveZeroToOne_source :
    (hw12ProjectiveZeroToOne n).source = hw12NonzeroFirst n := by
  unfold hw12ProjectiveZeroToOne
  rw [ordinaryStdTransition_source]
  ext z
  change (hw12FirstHomogeneousSlice z).val i₁ ≠ 0 ↔ z 0 ≠ 0
  rw [hw12FirstHomogeneousSlice_tail]

variable (n) in
theorem hw12ProjectiveZeroToOne_eqOn_printed :
    EqOn (hw12ProjectiveZeroToOne n : HW12ChartCoord n → HW12ChartCoord n)
      hw12OriginalAffineTransition (hw12NonzeroFirst n) := by
  intro z hz
  have h : (hw12FirstHomogeneousSlice z).val i₁ ≠ 0 := by
    rw [hw12FirstHomogeneousSlice_tail]
    exact hz
  funext k
  change C₁ ((C₀).symm z) k = hw12OriginalAffineTransition z k
  rw [hw12ProjectiveZeroChart_inverse_rep,ordinaryStdChart_mk i₁ _ h]
  rw [hw12FirstHomogeneousSlice_tail]
  cases k using Fin.cases with
  | zero =>
    rw [Fin.succAbove_succ_self, Fin.castSucc_zero, hw12FirstHomogeneousSlice_pivot,
      hw12OriginalAffineTransition_first, one_div]
  | succ k =>
    rw [Fin.succAbove_succ_of_lt _ _ (Fin.succ_pos k), hw12FirstHomogeneousSlice_tail,
      hw12OriginalAffineTransition_tail]

theorem hw12ProjectiveZeroToOne_fderiv (z : V) (hz : z ∈ (hw12ProjectiveZeroToOne n).source) :
    fderiv ℝ (hw12ProjectiveZeroToOne n : V → V) z =
      fderiv ℝ hw12OriginalAffineTransition z := by
  have hU : z ∈ hw12NonzeroFirst n := by rwa [← hw12ProjectiveZeroToOne_source]
  exact ((hw12ProjectiveZeroToOne_eqOn_printed n).eventuallyEq_of_mem
    (hw12NonzeroFirst_open.mem_nhds hU)).fderiv_eq

theorem hw12ProjectiveZeroToOne_normalized_FS (z : V)
    (hz : z ∈ (hw12ProjectiveZeroToOne n).source) :
    (hw12ActualAmbientFS (hw12ProjectiveZeroToOne n z)).compContinuousLinearMap
        (fderiv ℝ (hw12ProjectiveZeroToOne n : V → V) z) =
      hw12ActualAmbientFS z := by
  have hU : z ∈ hw12NonzeroFirst n := by rwa [← hw12ProjectiveZeroToOne_source]
  rw [hw12ProjectiveZeroToOne_eqOn_printed n hU, hw12ProjectiveZeroToOne_fderiv z hz]
  exact hw12ActualAmbientFS_is_preserved_on_original_domain z hU

#print axioms hw12FirstHomogeneousSlice_pivot
#print axioms hw12FirstHomogeneousSlice_tail
#print axioms hw12ProjectiveZeroChart_inverse_rep
#print axioms hw12ProjectiveZeroToOne_source
#print axioms hw12ProjectiveZeroToOne_eqOn_printed
#print axioms hw12ProjectiveZeroToOne_fderiv
#print axioms hw12ProjectiveZeroToOne_normalized_FS

end CannasHarness.Ch16HW12Log
