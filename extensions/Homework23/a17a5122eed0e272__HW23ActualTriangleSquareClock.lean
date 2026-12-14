import CannasHarness.HW23ActualSingularSignedSquare

/-! HW23(2c): a genuine square clock for the actual closed barycentric
2-simplex, with its literal top collapsed and its other sides the exact cofaces. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 390000

noncomputable section
open scoped unitInterval BigOperators

namespace CannasHarness.Smooth.HW23ActualTriangleSquareClock

open CannasHarness.Ch17ActualKodairaThurston
open CannasHarness.Smooth.HW23ActualSingularSignedSquare

/-- The actual nonnegative barycentric coordinates of the collapsed-top square clock. -/
def triangleSquareWeights (z : I × I) : Fin 3 → ℝ :=
  ![(1 - (z.2 : ℝ)) * (1 - (z.1 : ℝ)),(1 - (z.2 : ℝ)) * (z.1 : ℝ),(z.2 : ℝ)]

def triangleSquareClockPoint (z : I × I) : KTSingularDelta 2 := by
  refine ⟨triangleSquareWeights z,?_,?_⟩
  · intro j
    fin_cases j
    · change 0 ≤ (1 - (z.2 : ℝ)) * (1 - (z.1 : ℝ))
      exact mul_nonneg (sub_nonneg.mpr z.2.property.2) (sub_nonneg.mpr z.1.property.2)
    · change 0 ≤ (1 - (z.2 : ℝ)) * (z.1 : ℝ)
      exact mul_nonneg (sub_nonneg.mpr z.2.property.2) z.1.property.1
    · exact z.2.property.1
  · rw [Fin.sum_univ_three]
    change (1 - (z.2 : ℝ)) * (1 - (z.1 : ℝ)) + (1 - (z.2 : ℝ)) * (z.1 : ℝ) +
      (z.2 : ℝ) = 1
    ring

/-- Native continuous square-to-barycentric-simplex map. -/
def triangleSquareClock : C(I × I,KTSingularDelta 2) where
  toFun := triangleSquareClockPoint
  continuous_toFun := by
    have hx : Continuous (fun z : I × I ↦ (z.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hy : Continuous (fun z : I × I ↦ (z.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    fin_cases j
    · exact (continuous_const.sub hy).mul (continuous_const.sub hx)
    · exact (continuous_const.sub hy).mul hx
    · exact hy

theorem triangleSquareClock_coords (z : I × I) :
    (triangleSquareClock z).val 0 = (1 - (z.2 : ℝ)) * (1 - (z.1 : ℝ)) ∧
    (triangleSquareClock z).val 1 = (1 - (z.2 : ℝ)) * (z.1 : ℝ) ∧
    (triangleSquareClock z).val 2 = (z.2 : ℝ) :=
  ⟨rfl,rfl,rfl⟩

private theorem triangleCoface_clock_pivot (i : Fin 3) (s : KTSingularDelta 1) :
    (ktSingularCoface i s).val i = 0 := by
  change Fin.insertNth (α := fun _ : Fin 3 ↦ ℝ) i 0 s.val i = 0
  exact Fin.insertNth_apply_same _ _ _

private theorem triangleCoface_clock_skip (i : Fin 3) (j : Fin 2) (s : KTSingularDelta 1) :
    (ktSingularCoface i s).val (i.succAbove j) = s.val j := by
  change Fin.insertNth (α := fun _ : Fin 3 ↦ ℝ) i 0 s.val (i.succAbove j) = s.val j
  exact Fin.insertNth_apply_succAbove _ _ _ _

private theorem edgeClock_zero_weight (s : KTSingularDelta 1) :
    1 - (ktSingularEdgeClock s : ℝ) = s.val 0 := by
  rw [ktSingularEdgeClock_val]
  have hs := s.property.2
  rw [Fin.sum_univ_two] at hs
  linarith only [hs]

/-- Bottom, in the actual increasing edge clock, is the coface missing vertex 2. -/
theorem triangleSquareClock_bottom (s : KTSingularDelta 1) :
    triangleSquareClock (ktSingularEdgeClock s,0) = ktSingularCoface 2 s := by
  apply Subtype.ext
  funext j
  have h20 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  have h21 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
  fin_cases j
  · have htarget : (ktSingularCoface 2 s).val 0 = s.val 0 := by
      rw [← h20,triangleCoface_clock_skip]
    change (1 - (0 : ℝ)) * (1 - (ktSingularEdgeClock s : ℝ)) = (ktSingularCoface 2 s).val 0
    rw [htarget,sub_zero,one_mul,edgeClock_zero_weight]
  · have htarget : (ktSingularCoface 2 s).val 1 = s.val 1 := by
      rw [← h21,triangleCoface_clock_skip]
    change (1 - (0 : ℝ)) * (ktSingularEdgeClock s : ℝ) = (ktSingularCoface 2 s).val 1
    rw [htarget,sub_zero,one_mul,ktSingularEdgeClock_val]
  · change (0 : ℝ) = (ktSingularCoface 2 s).val 2
    exact (triangleCoface_clock_pivot 2 s).symm

/-- Right is the actual coface missing vertex 0. -/
theorem triangleSquareClock_right (s : KTSingularDelta 1) :
    triangleSquareClock (1,ktSingularEdgeClock s) = ktSingularCoface 0 s := by
  apply Subtype.ext
  funext j
  have h00 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
  have h01 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  fin_cases j
  · change (1 - (ktSingularEdgeClock s : ℝ)) * (1 - (1 : ℝ)) = (ktSingularCoface 0 s).val 0
    rw [triangleCoface_clock_pivot,sub_self,mul_zero]
  · have htarget : (ktSingularCoface 0 s).val 1 = s.val 0 := by
      rw [← h00,triangleCoface_clock_skip]
    change (1 - (ktSingularEdgeClock s : ℝ)) * (1 : ℝ) = (ktSingularCoface 0 s).val 1
    rw [mul_one,edgeClock_zero_weight,htarget]
  · have htarget : (ktSingularCoface 0 s).val 2 = s.val 1 := by
      rw [← h01,triangleCoface_clock_skip]
    change (ktSingularEdgeClock s : ℝ) = (ktSingularCoface 0 s).val 2
    rw [ktSingularEdgeClock_val,htarget]

/-- Left is the actual coface missing vertex 1. -/
theorem triangleSquareClock_left (s : KTSingularDelta 1) :
    triangleSquareClock (0,ktSingularEdgeClock s) = ktSingularCoface 1 s := by
  apply Subtype.ext
  funext j
  have h10 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  have h11 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  fin_cases j
  · have htarget : (ktSingularCoface 1 s).val 0 = s.val 0 := by
      rw [← h10,triangleCoface_clock_skip]
    change (1 - (ktSingularEdgeClock s : ℝ)) * (1 - (0 : ℝ)) = (ktSingularCoface 1 s).val 0
    rw [sub_zero,mul_one,edgeClock_zero_weight,htarget]
  · change (1 - (ktSingularEdgeClock s : ℝ)) * (0 : ℝ) = (ktSingularCoface 1 s).val 1
    rw [mul_zero,triangleCoface_clock_pivot]
  · have htarget : (ktSingularCoface 1 s).val 2 = s.val 1 := by
      rw [← h11,triangleCoface_clock_skip]
    change (ktSingularEdgeClock s : ℝ) = (ktSingularCoface 1 s).val 2
    rw [ktSingularEdgeClock_val,htarget]

/-- Every point of the actual top side is the very same third vertex. -/
theorem triangleSquareClock_top (t : I) :
    triangleSquareClock (t,1) = ktSingularVertex 2 2 := by
  apply Subtype.ext
  funext j
  fin_cases j
  · change (1 - (1 : ℝ)) * (1 - (t : ℝ)) = (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 0
    rw [sub_self,zero_mul,Pi.single_eq_of_ne (by decide)]
  · change (1 - (1 : ℝ)) * (t : ℝ) = (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 1
    rw [sub_self,zero_mul,Pi.single_eq_of_ne (by decide)]
  · change (1 : ℝ) = (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 2
    rw [Pi.single_eq_same]

/-- Compatibility on the actual singular generators, not merely on vertices. -/
theorem triangleSquareClock_edges {X : Type*} [TopologicalSpace X] (S : KTSingularSimplex X 2) :
    signedSquareBottom (S.comp triangleSquareClock) = ktSingularFace S 2 ∧
    signedSquareRight (S.comp triangleSquareClock) = ktSingularFace S 0 ∧
    signedSquareTop (S.comp triangleSquareClock) = ktSingularConstant 1 (S (ktSingularVertex 2 2)) ∧
    signedSquareLeft (S.comp triangleSquareClock) = ktSingularFace S 1 := by
  refine ⟨ContinuousMap.ext (fun s ↦ ?_),ContinuousMap.ext (fun s ↦ ?_),
    ContinuousMap.ext (fun s ↦ ?_),ContinuousMap.ext (fun s ↦ ?_)⟩
  · rw [signedSquareBottom_eval]
    exact congrArg S (triangleSquareClock_bottom s)
  · rw [signedSquareRight_eval]
    exact congrArg S (triangleSquareClock_right s)
  · rw [signedSquareTop_eval]
    exact congrArg S (triangleSquareClock_top (ktSingularEdgeClock s))
  · rw [signedSquareLeft_eval]
    exact congrArg S (triangleSquareClock_left s)

/-- The signed boundary of the pulled-back square is the actual triangle
boundary minus the genuine constant top edge. -/
theorem triangleSquareClock_signed_boundary {X : Type*} [TopologicalSpace X] (S : KTSingularSimplex X 2) :
    ktSingularBoundaryTwo X (actualSignedSquareFilling (S.comp triangleSquareClock)) =
      ktSingularBoundaryTwo X (FreeAbelianGroup.of S) -
        FreeAbelianGroup.of (ktSingularConstant 1 (S (ktSingularVertex 2 2))) := by
  obtain ⟨hb,hr,ht,hl⟩ := triangleSquareClock_edges S
  rw [actualSignedSquare_boundary,hb,hr,ht,hl,ktSingularBoundaryTwo_generator]
  abel

#print axioms triangleSquareClock
#print axioms triangleSquareClock_coords
#print axioms triangleSquareClock_bottom
#print axioms triangleSquareClock_right
#print axioms triangleSquareClock_left
#print axioms triangleSquareClock_top
#print axioms triangleSquareClock_edges
#print axioms triangleSquareClock_signed_boundary
end CannasHarness.Smooth.HW23ActualTriangleSquareClock
