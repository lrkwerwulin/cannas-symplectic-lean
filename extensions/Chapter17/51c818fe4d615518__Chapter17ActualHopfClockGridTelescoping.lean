import CannasHarness.Chapter17ActualHopfClockGridTrueFaces

/-! Finite summation of physical, directional differences. Each
direction uses its n/width normalization, and the actual face equality
kills each line independently, without a torus proxy or a replay of
the Kodaira–Thurston sheared face proof. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1150000

noncomputable section
open Set
open scoped BigOperators

namespace CannasHarness.Ch17ActualHopf

def hopfClockGridNode (n m : ℕ) : ℝ := (m:ℝ)/(n:ℝ)
def hopfClockGridBase {n : ℕ} (x : Fin 4 → Fin n) : HopfClockPlane :=
  hopfClockGridPoint (fun j => hopfClockGridNode n (x j).val)
def hopfClockGridTangentNodes {n : ℕ} (q : Fin 4) (x : Fin 4 → Fin n) : Fin 3 → ℝ :=
  fun j => hopfClockGridNode n ((Fin.removeNth q x) j).val

def hopfClockGridDirectionalDifference (B : HopfClockPlane → HopfClockAltThree)
    (n : ℕ) (q : Fin 4) (x : Fin 4 → Fin n) : ℝ :=
  let u := hopfClockGridTangentNodes q x
  ((n:ℝ)/hopfClockGridWidth q) *
    (hopfClockGridFaceSlot B q (hopfClockGridNode n ((x q).val+1)) u -
     hopfClockGridFaceSlot B q (hopfClockGridNode n (x q).val) u)

def hopfClockGridOrientedDifference (B : HopfClockPlane → HopfClockAltThree)
    (n : ℕ) (x : Fin 4 → Fin n) : ℝ :=
  ∑ q : Fin 4, (-1:ℝ)^q.val * hopfClockGridDirectionalDifference B n q x

theorem hopfClockGridFacePoint_meshShift {n : ℕ}
    (q : Fin 4) (x : Fin 4 → Fin n) (s : ℝ) :
    hopfClockGridFacePoint q (hopfClockGridNode n (x q).val+s) (hopfClockGridTangentNodes q x) =
      hopfClockGridBase x + (hopfClockGridWidth q*s) • hopfCubeClockBasis q :=
  hopfClockGridPoint_actual_line q (fun j => hopfClockGridNode n (x j).val) s

theorem hopfClockGrid_line_telescope (n : ℕ) [NeZero n] (c : ℝ) (f : ℝ → ℝ) :
    (∑ i : Fin n, c*(f (hopfClockGridNode n (i.val+1))-f (hopfClockGridNode n i.val))) =
      c*(f 1-f 0) := by
  let h : ℕ → ℝ := fun m => f (hopfClockGridNode n m)
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  change (∑ i : Fin n, c*(h (i.val+1)-h i.val)) = c*(f 1-f 0)
  rw [← Finset.mul_sum]
  have hh : (∑ i : Fin n, (h (i.val+1)-h i.val)) =
      ∑ i ∈ Finset.range n, (h (i+1)-h i) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    rw [dif_pos (Finset.mem_range.mp hi)]
  rw [hh,Finset.sum_range_sub]
  simp [h,hopfClockGridNode,hn]

theorem hopfClockGrid_actual_directional_sum_zero
    (B : HopfClockPlane → HopfClockAltThree) (hB : HopfClockGridActualFaceConditions B)
    (n : ℕ) [NeZero n] (q : Fin 4) :
    (∑ x : Fin 4 → Fin n, hopfClockGridDirectionalDifference B n q x) = 0 := by
  let e := Fin.insertNthEquiv (fun _ : Fin 4 => Fin n) q
  calc
    _ = ∑ p : Fin n × (Fin 3 → Fin n), hopfClockGridDirectionalDifference B n q (e p) :=
      (e.sum_comp (hopfClockGridDirectionalDifference B n q)).symm
    _ = ∑ i : Fin n, ∑ v : Fin 3 → Fin n, ((n:ℝ)/hopfClockGridWidth q) *
        (hopfClockGridFaceSlot B q (hopfClockGridNode n (i.val+1)) (fun j => hopfClockGridNode n (v j).val) -
         hopfClockGridFaceSlot B q (hopfClockGridNode n i.val) (fun j => hopfClockGridNode n (v j).val)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
      change hopfClockGridDirectionalDifference B n q (Fin.insertNth (α:=fun _ : Fin 4 => Fin n) q i v) = _
      have hv : hopfClockGridTangentNodes q
          (Fin.insertNth (α:=fun _ : Fin 4 => Fin n) q i v) =
          fun j => hopfClockGridNode n (v j).val := by
        funext j
        unfold hopfClockGridTangentNodes
        rw [Fin.removeNth_insertNth]
      unfold hopfClockGridDirectionalDifference
      rw [Fin.insertNth_apply_same,hv]
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro v _
      let f : ℝ → ℝ := fun t => hopfClockGridFaceSlot B q t (fun j => hopfClockGridNode n (v j).val)
      change (∑ i : Fin n, ((n:ℝ)/hopfClockGridWidth q) *
        (f (hopfClockGridNode n (i.val+1))-f (hopfClockGridNode n i.val))) = 0
      rw [hopfClockGrid_line_telescope n _ f]
      have hf : f 1 = f 0 := hopfClockGridFaceSlot_pair_equal B hB q _
      rw [hf,sub_self,mul_zero]

theorem hopfClockGrid_actual_oriented_sum_zero
    (B : HopfClockPlane → HopfClockAltThree) (hB : HopfClockGridActualFaceConditions B)
    (n : ℕ) [NeZero n] :
    (∑ x : Fin 4 → Fin n, hopfClockGridOrientedDifference B n x) = 0 := by
  unfold hopfClockGridOrientedDifference
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,hopfClockGrid_actual_directional_sum_zero B hB,mul_zero,Finset.sum_const_zero]

#print axioms hopfClockGridFacePoint_meshShift
#print axioms hopfClockGrid_line_telescope
#print axioms hopfClockGrid_actual_directional_sum_zero
#print axioms hopfClockGrid_actual_oriented_sum_zero

end CannasHarness.Ch17ActualHopf
