import CannasHarness.Chapter16ActualAmbientFSPermutation

/-! Differentiate the actual open overlap conjugacy. The two
literal affine permutations are exact FS isometries, so the
verified original comparison implies every distinct pivot pair. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1740000
noncomputable section

open Set Function Filter
open scoped ContDiff Topology
namespace CannasHarness.Ch16HW12Log

open Chapter24ActualOrdinaryProjectiveAtlas

variable {n : ℕ}
local notation "H" => Fin (n+1+1)
local notation "V" => HW12ChartCoord n
local notation "i₁" => (Fin.succ (0 : Fin (n+1)))

theorem hw12ActualProjectiveTransition_real_smooth (i j : H) :
    ContDiffOn ℝ ∞ (hw12ActualProjectiveTransition i j : V → V)
      (hw12ActualProjectiveTransition i j).source :=
  ((ordinaryStdTransition_contDiff i j).restrict_scalars ℝ).of_le (by simp)

theorem hw12ActualProjectiveTransition_relabel_derivative (e : Equiv.Perm H) (i j : H) (z : V)
    (hz : z ∈ (hw12ActualProjectiveTransition (e i) (e j)).source) :
    let R := (hw12ProjectivePivotRelabel e i).restrictScalars ℝ
    let S := (hw12ProjectivePivotRelabel e j).restrictScalars ℝ
    S.comp (fderiv ℝ (hw12ActualProjectiveTransition (e i) (e j) : V → V) z) =
      (fderiv ℝ (hw12ActualProjectiveTransition i j : V → V) (R z)).comp R := by
  intro R S
  let A := hw12ActualProjectiveTransition (e i) (e j)
  let B := hw12ActualProjectiveTransition i j
  have hz' : R z ∈ B.source := (hw12ActualProjectiveTransition_source_relabel e i j z).mpr hz
  have hA : DifferentiableAt ℝ (A : V → V) z :=
    ((hw12ActualProjectiveTransition_real_smooth (e i) (e j)).contDiffAt
      (A.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hB : DifferentiableAt ℝ (B : V → V) (R z) :=
    ((hw12ActualProjectiveTransition_real_smooth i j).contDiffAt
      (B.open_source.mem_nhds hz')).differentiableAt (by simp)
  have he : ((S : V → V) ∘ (A : V → V)) =ᶠ[𝓝 z] ((B : V → V) ∘ (R : V → V)) :=
    (hw12ActualProjectiveTransition_relabel_eqOn e i j).eventuallyEq_of_mem
      (A.open_source.mem_nhds hz)
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z S.differentiableAt hA, S.fderiv,
    fderiv_comp z hB R.differentiableAt, R.fderiv] at h
  exact h

theorem hw12ActualProjectiveFS_relabel_transport (e : Equiv.Perm H) (i j : H) (z : V)
    (hz : z ∈ (hw12ActualProjectiveTransition (e i) (e j)).source)
    (h₀ : (hw12ActualAmbientFS (hw12ActualProjectiveTransition i j
          (hw12ProjectivePivotRelabel e i z))).compContinuousLinearMap
        (fderiv ℝ (hw12ActualProjectiveTransition i j : V → V) (hw12ProjectivePivotRelabel e i z)) =
      hw12ActualAmbientFS (hw12ProjectivePivotRelabel e i z)) :
    (hw12ActualAmbientFS (hw12ActualProjectiveTransition (e i) (e j) z)).compContinuousLinearMap
      (fderiv ℝ (hw12ActualProjectiveTransition (e i) (e j) : V → V) z) =
    hw12ActualAmbientFS z := by
  let R := (hw12ProjectivePivotRelabel e i).restrictScalars ℝ
  let S := (hw12ProjectivePivotRelabel e j).restrictScalars ℝ
  let A := hw12ActualProjectiveTransition (e i) (e j)
  let B := hw12ActualProjectiveTransition i j
  let D := fderiv ℝ (A : V → V) z
  let D' := fderiv ℝ (B : V → V) (R z)
  have hD : S.comp D = D'.comp R := hw12ActualProjectiveTransition_relabel_derivative e i j z hz
  have he : S (A z) = B (R z) := hw12ActualProjectiveTransition_relabel_eqOn e i j hz
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : (fun k => S (D (v k))) = fun k => D' (R (v k)) :=
    funext (fun k => DFunLike.congr_fun hD (v k))
  change hw12ActualAmbientFS (A z) (fun k => D (v k)) = hw12ActualAmbientFS z v
  calc
    _ = hw12ActualAmbientFS (S (A z)) (fun k => S (D (v k))) :=
      (DFunLike.congr_fun
        (hw12AmbientFS_coordinate_permutation (hw12ProjectivePivotIndexPerm e j) (A z))
        (fun k => D (v k))).symm
    _ = hw12ActualAmbientFS (B (R z)) (fun k => D' (R (v k))) := by rw [he,hv]
    _ = hw12ActualAmbientFS (R z) (fun k => R (v k)) :=
      DFunLike.congr_fun h₀ (fun k => R (v k))
    _ = _ := DFunLike.congr_fun
      (hw12AmbientFS_coordinate_permutation (hw12ProjectivePivotIndexPerm e i) z) v

theorem hw12ActualProjectiveTransition_self_eqOn (i : H) :
    EqOn (hw12ActualProjectiveTransition i i : V → V) id
      (hw12ActualProjectiveTransition i i).source := by
  intro z hz
  exact (ordinaryStdChart i).right_inv hz.1

theorem hw12ActualProjective_all_overlap_FS (i j : H) (z : V)
    (hz : z ∈ (hw12ActualProjectiveTransition i j).source) :
    (hw12ActualAmbientFS (hw12ActualProjectiveTransition i j z)).compContinuousLinearMap
      (fderiv ℝ (hw12ActualProjectiveTransition i j : V → V) z) = hw12ActualAmbientFS z := by
  by_cases h : i = j
  · subst j
    have he := hw12ActualProjectiveTransition_self_eqOn i
    have hD := ((he.eventuallyEq_of_mem
      ((hw12ActualProjectiveTransition i i).open_source.mem_nhds hz)).fderiv_eq (𝕜 := ℝ)).trans
      fderiv_id
    rw [he hz,hD]
    rfl
  · let e := hw12ProjectivePairPerm i j
    have e0 : e 0 = i := hw12ProjectivePairPerm_zero i j h
    have e1 : e i₁ = j := hw12ProjectivePairPerm_one i j
    have hz' : z ∈ (hw12ActualProjectiveTransition (e 0) (e i₁)).source := by rwa [e0,e1]
    have hR : hw12ProjectivePivotRelabel e 0 z ∈ (hw12ProjectiveZeroToOne n).source :=
      (hw12ActualProjectiveTransition_source_relabel e 0 i₁ z).mpr hz'
    have hB := hw12ProjectiveZeroToOne_normalized_FS (hw12ProjectivePivotRelabel e 0 z) hR
    have hF := hw12ActualProjectiveFS_relabel_transport e 0 i₁ z hz' hB
    rwa [e0,e1] at hF

#print axioms hw12ActualProjectiveTransition_real_smooth
#print axioms hw12ActualProjectiveTransition_relabel_derivative
#print axioms hw12ActualProjectiveFS_relabel_transport
#print axioms hw12ActualProjectiveTransition_self_eqOn
#print axioms hw12ActualProjective_all_overlap_FS

end CannasHarness.Ch16HW12Log
