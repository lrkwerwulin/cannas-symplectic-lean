import CannasHarness.Chapter17ActualHopfClockGridUniformError

/-! The positive block is literal: for n=4m, every vector of m
indices maps injectively by i ↦ m+i into the finite mesh. Every
one of its m⁴ sample points lies in the central quarter-box. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

noncomputable section
open Set
open scoped ContDiff BigOperators

namespace CannasHarness.Ch17ActualHopf

def hopfClockGridCentralSamples (m : ℕ) :
    (Fin 4 → Fin m) ↪ (Fin 4 → Fin (4*m)) where
  toFun x i := ⟨m+(x i).val,by have h := (x i).isLt; omega⟩
  inj' _ _ h := funext fun i => Fin.ext <| Nat.add_left_cancel
    (congrArg (fun x : Fin 4 → Fin (4*m) => (x i).val) h)

theorem hopfClockGrid_central_sample_mem (m : ℕ) (hm : 0<m) (x : Fin 4 → Fin m) :
    hopfClockGridBase (hopfClockGridCentralSamples m x) ∈ HopfClockGridCentralBox := by
  have hn : (0:ℝ) < ((4*m:ℕ):ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by decide) hm)
  refine ⟨fun j => hopfClockGridNode (4*m) (m+(x j).val),⟨?_,?_⟩,rfl⟩
  · intro i
    change (1:ℝ)/4 ≤ (↑(m+(x i).val):ℝ)/((4*m:ℕ):ℝ)
    rw [le_div_iff₀ hn]
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) (x i).val]
  · intro i
    change (↑(m+(x i).val):ℝ)/((4*m:ℕ):ℝ) ≤ (1:ℝ)/2
    rw [div_le_iff₀ hn]
    push_cast
    have hi : ((x i).val:ℝ) ≤ (m:ℝ) := Nat.cast_le.mpr (x i).isLt.le
    linarith only [hi]

theorem hopfClockGrid_true_density_sum_lower
    (B : HopfClockPlane → HopfClockAltThree)
    (hB : ∀ z ∈ HopfClockGridBox, 0 ≤ hopfCubeClockTopDensity B z)
    (a : ℝ) (ha : ∀ z ∈ HopfClockGridCentralBox, a ≤ hopfCubeClockTopDensity B z)
    (m : ℕ) (hm : 0<m) :
    a*(m:ℝ)^4 ≤ ∑ x : Fin 4 → Fin (4*m), hopfCubeClockTopDensity B (hopfClockGridBase x) := by
  let e := hopfClockGridCentralSamples m
  let g : (Fin 4 → Fin (4*m)) → ℝ := fun x => hopfCubeClockTopDensity B (hopfClockGridBase x)
  let S : Finset (Fin 4 → Fin (4*m)) := Finset.univ.map e
  have hN : 0<4*m := Nat.mul_pos (by decide) hm
  letI : NeZero (4*m) := ⟨Nat.ne_of_gt hN⟩
  have hmem (x : Fin 4 → Fin (4*m)) : hopfClockGridBase x ∈ HopfClockGridBox := by
    simpa using hopfClockGridBase_actual_edge_mem (0 : Fin 4) x (s:=0)
      le_rfl (hopfClockGridStep_pos (4*m) 0).le
  calc
    a*(m:ℝ)^4 = ∑ _ : Fin 4 → Fin m, a := by simp [mul_comm]
    _ ≤ ∑ x : Fin 4 → Fin m, g (e x) := by
      apply Finset.sum_le_sum
      intro x _
      exact ha _ (hopfClockGrid_central_sample_mem m hm x)
    _ = ∑ x ∈ S, g x := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ x : Fin 4 → Fin (4*m), g x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hB _ (hmem x)

#print axioms hopfClockGrid_central_sample_mem
#print axioms hopfClockGrid_true_density_sum_lower

end CannasHarness.Ch17ActualHopf
