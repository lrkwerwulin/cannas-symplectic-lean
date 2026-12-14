import CannasHarness.Chapter17ActualKodairaThurstonTwistedGridFaces
import Mathlib.Data.Fintype.BigOperators

/-! Exactly telescoping four-dimensional mesh on the original complex
cover. The four face sums use the original affine deck identifications
and the increasing-order tangential frame on each face. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

noncomputable section
open Function
open scoped BigOperators

namespace CannasHarness.Ch17ActualKodairaThurston

def ktGridTripEquiv (n : ℕ) : KTGridIndex3 n ≃ (Fin 3 → Fin n) where
  toFun a := ![a.1,a.2.1,a.2.2]
  invFun u := (u 0,u 1,u 2)
  left_inv _ := rfl
  right_inv _ := by funext j; fin_cases j <;> rfl

def ktGridSampleEquiv (n : ℕ) (q : Fin 4) : (KTGridIndex3 n × Fin n) ≃ (Fin 4 → Fin n) :=
  (Equiv.prodComm (KTGridIndex3 n) (Fin n)).trans
    ((Equiv.prodCongr (Equiv.refl (Fin n)) (ktGridTripEquiv n)).trans
      (Fin.insertNthEquiv (fun _ : Fin 4 => Fin n) q))

theorem ktGridSampleEquiv_index (n : ℕ) (q : Fin 4) (a : KTGridIndex3 n) (i : Fin n) :
    (ktGridSampleEquiv n q (a,i)) q = i ∧
      (ktGridTripEquiv n).symm (Fin.removeNth q (ktGridSampleEquiv n q (a,i))) = a := by
  have h : ktGridSampleEquiv n q (a,i) = Fin.insertNth q i (ktGridTripEquiv n a) := rfl
  rw [h,Fin.insertNth_apply_same,Fin.removeNth_insertNth,Equiv.symm_apply_apply]
  exact ⟨rfl,rfl⟩

def ktGridPointFromCoords (x : Fin 4 → ℝ) : KTComplex :=
  ktGridComplexPoint (x 0) (x 1) (x 2) (x 3)

def ktGridFaceCoordinates {n : ℕ} (q : Fin 4) (s : ℝ) (a : KTGridIndex3 n) : Fin 4 → ℝ :=
  Fin.insertNth q s (fun j => ktGridMeshNode (ktGridTripEquiv n a j))

theorem ktGridPointFromCoords_face {n : ℕ} (q : Fin 4) (s : ℝ) (a : KTGridIndex3 n) :
    ktGridPointFromCoords (ktGridFaceCoordinates q s a) = ktGridFacePoint q s a := by
  fin_cases q <;> rfl

def ktGridNumericNode (n m : ℕ) : ℝ := (m : ℝ)/(n : ℝ)

def ktGridFaceScalar (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ))
    {n : ℕ} (q : Fin 4) (s : ℝ) (a : KTGridIndex3 n) : ℝ :=
  β (ktGridFacePoint q s a) (ktGridFaceBasis q)

def ktGridDirectionalDifference (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ))
    (n : ℕ) (q : Fin 4) (x : Fin 4 → Fin n) : ℝ :=
  let a := (ktGridTripEquiv n).symm (Fin.removeNth q x)
  (n : ℝ) * (ktGridFaceScalar β q (ktGridNumericNode n ((x q).val+1)) a -
    ktGridFaceScalar β q (ktGridNumericNode n (x q).val) a)

def ktGridSignedDifference (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ))
    (n : ℕ) (x : Fin 4 → Fin n) : ℝ :=
  ∑ q : Fin 4, (-1 : ℝ)^q.val * ktGridDirectionalDifference β n q x

private theorem ktGrid_line_telescope (n : ℕ) [NeZero n] (f : ℝ → ℝ) :
    (∑ i : Fin n, (n:ℝ) * (f (ktGridNumericNode n (i.val+1)) -
      f (ktGridNumericNode n i.val))) = (n:ℝ) * (f 1-f 0) := by
  let g : ℕ → ℝ := fun m => f (ktGridNumericNode n m)
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  change (∑ i : Fin n, (n:ℝ)*(g (i.val+1)-g i.val)) = (n:ℝ)*(f 1-f 0)
  rw [← Finset.mul_sum]
  have hs : (∑ i : Fin n, (g (i.val+1)-g i.val)) =
        ∑ i ∈ Finset.range n, (g (i+1)-g i) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    rw [dif_pos (Finset.mem_range.mp hi)]
  rw [hs,Finset.sum_range_sub]
  simp [g,ktGridNumericNode,hn]

/-- In each of the four real directions the actual unit-mesh forward
differences telescope exactly; tangential reindexing on the sheared face
happens only after adding all its samples. -/
theorem ktGrid_actual_directional_sum_zero
    (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ)) (hβ : ktGridDeckInvariant 3 β)
    (k : ℕ) (q : Fin 4) :
    (∑ x : Fin 4 → Fin (ktGridEvenSize k), ktGridDirectionalDifference β (ktGridEvenSize k) q x) = 0 := by
  let n := ktGridEvenSize k
  let e := ktGridSampleEquiv n q
  calc
    _ = ∑ p : KTGridIndex3 n × Fin n, ktGridDirectionalDifference β n q (e p) :=
      (e.sum_comp (ktGridDirectionalDifference β n q)).symm
    _ = ∑ a : KTGridIndex3 n, ∑ i : Fin n, (n:ℝ) *
        (ktGridFaceScalar β q (ktGridNumericNode n (i.val+1)) a -
         ktGridFaceScalar β q (ktGridNumericNode n i.val) a) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨hi,ha⟩ := ktGridSampleEquiv_index n q a i
      unfold ktGridDirectionalDifference e
      simp only [hi,ha]
    _ = ∑ a : KTGridIndex3 n, (n:ℝ) * (ktGridFaceScalar β q 1 a - ktGridFaceScalar β q 0 a) :=
      Finset.sum_congr rfl fun a _ => ktGrid_line_telescope n (fun t => ktGridFaceScalar β q t a)
    _ = (n:ℝ) * ((∑ a : KTGridIndex3 n, ktGridFaceScalar β q 1 a) -
        (∑ a : KTGridIndex3 n, ktGridFaceScalar β q 0 a)) := by
      rw [← Finset.mul_sum,Finset.sum_sub_distrib]
    _ = 0 := by
      have hf : (∑ a : KTGridIndex3 n, ktGridFaceScalar β q 1 a) =
          ∑ a : KTGridIndex3 n, ktGridFaceScalar β q 0 a :=
        ktGrid_actual_face_sums_cancel β hβ k q
      rw [hf,sub_self,mul_zero]

/-- The exact oriented discrete exterior derivative has zero total sum
on every even cross-section size of the original quotient. -/
theorem ktGrid_actual_oriented_sum_zero
    (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ)) (hβ : ktGridDeckInvariant 3 β) (k : ℕ) :
    (∑ x : Fin 4 → Fin (ktGridEvenSize k), ktGridSignedDifference β (ktGridEvenSize k) x) = 0 := by
  unfold ktGridSignedDifference
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,ktGrid_actual_directional_sum_zero β hβ,mul_zero,Finset.sum_const_zero]

#print axioms ktGridSampleEquiv_index
#print axioms ktGridPointFromCoords_face
#print axioms ktGrid_actual_directional_sum_zero
#print axioms ktGrid_actual_oriented_sum_zero

end CannasHarness.Ch17ActualKodairaThurston
