import CannasHarness.Chapter24ActualWeightedPivotOpenInverse

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000

noncomputable section
open Set Function
open scoped ContDiff

namespace CannasHarness.RawChapter24ActualWeightedPivotOpenInverse

open Chapter24WeightedFiniteCoordinateChart Chapter24ActualWeightedPivotTransitions
  Chapter24ActualWeightedPivotInverse Chapter24ActualWeightedPivotOpenInverse

theorem raw_actual_weighted_pivot_open_inverse
    {n : ℕ} (w : Fin n → ℕ) (i j : Fin n) (hji : j ≠ i)
    (hi : 0 < w i) (hj : 0 < w j) (v₀ : Transverse i) (h₀ : (sliceVector i v₀).val j ≠ 0) :
    let a := (sliceVector i v₀).val j
    let r := fun v : Transverse i => centeredRoot (w j) a ((sliceVector i v).val j)
    let F := fun v : Transverse i => actualWeightedCrossPivotByRoot w i j (r v) v
    let b := (sliceVector j (F v₀)).val i
    let c := (r v₀ * centeredRoot (w i) b b)⁻¹
    let G := fun u : Transverse j =>
      actualWeightedCrossPivotByRoot w j i (c * centeredRoot (w i) b ((sliceVector j u).val i)) u
    c ^ w i = 1 ∧
    ∃ e : OpenPartialHomeomorph (Transverse i) (Transverse j),
      v₀ ∈ e.source ∧ F v₀ ∈ e.target ∧
      (e : Transverse i → Transverse j) = F ∧ (e.symm : Transverse j → Transverse i) = G ∧
      e.source ⊆ {v | (sliceVector i v).val j ≠ 0} ∧
      e.target ⊆ {u | (sliceVector j u).val i ≠ 0} ∧
      ContDiffOn ℂ 1 F e.source ∧ ContDiffOn ℂ 1 G e.target :=
  ⟨actualWeightedPivotReversePhase_power w i j hi hj v₀ h₀,
    actualWeightedPivot_openPartialHomeomorph w i j hji hi hj v₀ h₀⟩

#print axioms raw_actual_weighted_pivot_open_inverse

end CannasHarness.RawChapter24ActualWeightedPivotOpenInverse
