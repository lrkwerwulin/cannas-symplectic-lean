import CannasHarness.Chapter17ActualVariableMetricHodgePairing

/-! The actual arbitrary-degree wedge of the same continuous real
coordinate forms; on true determinant generators it is concatenation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2100000

noncomputable section
open Function
open scoped BigOperators ContDiff

namespace CannasHarness.Ch17HodgeStar

variable {d k l : ℕ}

private def exteriorJoinedFrame {m : ℕ} {X : Type*} (h : k+l=m)
    (u : Fin k → X) (v : Fin l → X) : Fin m → X :=
  Sum.elim u v ∘ (hodgeJoinedSlots h).symm

private theorem exteriorJoinedFrame_left {m : ℕ} {X : Type*} (h : k+l=m)
    (u : Fin k → X) (v : Fin l → X) (i : Fin k) :
    exteriorJoinedFrame h u v (hodgeJoinedSlots h (Sum.inl i)) = u i := by
  simp [exteriorJoinedFrame]

private theorem exteriorJoinedFrame_right {m : ℕ} {X : Type*} (h : k+l=m)
    (u : Fin k → X) (v : Fin l → X) (i : Fin l) :
    exteriorJoinedFrame h u v (hodgeJoinedSlots h (Sum.inr i)) = v i := by
  simp [exteriorJoinedFrame]

private theorem exteriorJoinedFrame_eq_append_cast {m : ℕ} (h : k+l=m)
    {X : Type*} (u : Fin k → X) (v : Fin l → X) :
    exteriorJoinedFrame h u v = Fin.append u v ∘ Fin.cast h.symm := by
  subst m
  funext i
  refine Fin.addCases (m:=k) (n:=l) ?_ ?_ i
  · intro a
    change exteriorJoinedFrame rfl u v (hodgeJoinedSlots rfl (Sum.inl a)) =
      Fin.append u v (Fin.castAdd l a)
    rw [exteriorJoinedFrame_left,Fin.append_left]
  · intro b
    change exteriorJoinedFrame rfl u v (hodgeJoinedSlots rfl (Sum.inr b)) =
      Fin.append u v (Fin.natAdd k b)
    rw [exteriorJoinedFrame_right,Fin.append_right]

theorem hodgeJoinedFrame_eq_append_cast (h : k+l=d)
    (u : Fin k → CoordSpace d) (v : Fin l → CoordSpace d) :
    hodgeJoinedFrame h u v = Fin.append u v ∘ Fin.cast h.symm :=
  exteriorJoinedFrame_eq_append_cast h u v

private def wedgeSliceRightMulti (a : CoordAlt d (k+l)) (u : Fin k → CoordSpace d) :
    ContinuousMultilinearMap ℝ (fun _ : Fin l => CoordSpace d) ℝ :=
  (ContinuousMultilinearMap.domDomCongr (hodgeJoinedSlots (rfl : k+l=k+l)).symm
    a.toContinuousMultilinearMap).currySum u

private theorem wedgeSliceRightMulti_eval (a : CoordAlt d (k+l)) (u : Fin k → CoordSpace d)
    (v : Fin l → CoordSpace d) :
    wedgeSliceRightMulti a u v = a (exteriorJoinedFrame rfl u v) := rfl

private def wedgeSliceRight (a : CoordAlt d (k+l)) (u : Fin k → CoordSpace d) : CoordAlt d l :=
  { toAlternatingMap :=
      { toMultilinearMap := (wedgeSliceRightMulti a u).toMultilinearMap
        map_eq_zero_of_eq' := by
          intro v i j hij hne
          change wedgeSliceRightMulti a u v = 0
          rw [wedgeSliceRightMulti_eval]
          refine a.map_eq_zero_of_eq _
            (i:=(hodgeJoinedSlots rfl) (Sum.inr i)) (j:=(hodgeJoinedSlots rfl) (Sum.inr j)) ?_ ?_
          · rwa [exteriorJoinedFrame_right,exteriorJoinedFrame_right]
          · exact (hodgeJoinedSlots rfl).injective.ne (Sum.inr_injective.ne hne) }
    cont := (wedgeSliceRightMulti a u).cont }

private def wedgeSliceLeftMulti (a : CoordAlt d (k+l)) (v : Fin l → CoordSpace d) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => CoordSpace d) ℝ :=
  (ContinuousMultilinearMap.domDomCongr
    ((hodgeJoinedSlots (rfl : k+l=k+l)).symm.trans (Equiv.sumComm (Fin k) (Fin l)))
      a.toContinuousMultilinearMap).currySum v

private theorem wedgeSliceLeftMulti_eval (a : CoordAlt d (k+l)) (v : Fin l → CoordSpace d)
    (u : Fin k → CoordSpace d) :
    wedgeSliceLeftMulti a v u = a (exteriorJoinedFrame rfl u v) := by
  change a (Sum.elim v u ∘
    (((hodgeJoinedSlots (rfl : k+l=k+l)).symm).trans (Equiv.sumComm (Fin k) (Fin l)))) = _
  congr 1
  funext i
  change Sum.elim v u (Sum.swap ((hodgeJoinedSlots (rfl : k+l=k+l)).symm i)) =
    Sum.elim u v ((hodgeJoinedSlots (rfl : k+l=k+l)).symm i)
  cases (hodgeJoinedSlots (rfl : k+l=k+l)).symm i <;> rfl

private def wedgeSliceLeft (a : CoordAlt d (k+l)) (v : Fin l → CoordSpace d) : CoordAlt d k :=
  { toAlternatingMap :=
      { toMultilinearMap := (wedgeSliceLeftMulti a v).toMultilinearMap
        map_eq_zero_of_eq' := by
          intro u i j hij hne
          change wedgeSliceLeftMulti a v u = 0
          rw [wedgeSliceLeftMulti_eval]
          refine a.map_eq_zero_of_eq _
            (i:=(hodgeJoinedSlots rfl) (Sum.inl i)) (j:=(hodgeJoinedSlots rfl) (Sum.inl j)) ?_ ?_
          · rwa [exteriorJoinedFrame_left,exteriorJoinedFrame_left]
          · exact (hodgeJoinedSlots rfl).injective.ne (Sum.inl_injective.ne hne) }
    cont := (wedgeSliceLeftMulti a v).cont }

private theorem wedgeSliceRight_eval (a : CoordAlt d (k+l)) (u : Fin k → CoordSpace d)
    (v : Fin l → CoordSpace d) : wedgeSliceRight a u v = a (Fin.append u v) := by
  change wedgeSliceRightMulti a u v = _
  rw [wedgeSliceRightMulti_eval,exteriorJoinedFrame_eq_append_cast]
  rfl

private theorem wedgeSliceLeft_eval (a : CoordAlt d (k+l)) (v : Fin l → CoordSpace d)
    (u : Fin k → CoordSpace d) : wedgeSliceLeft a v u = a (Fin.append u v) := by
  change wedgeSliceLeftMulti a v u = _
  rw [wedgeSliceLeftMulti_eval,exteriorJoinedFrame_eq_append_cast]
  rfl

/-- A genuine alternating form, with no factorial loss on
concatenated exterior covectors. -/
def actualExteriorWedge (a : CoordAlt d k) (b : CoordAlt d l) : CoordAlt d (k+l) :=
  ∑ s : CoordSubset d k, ∑ t : CoordSubset d l,
    (a (orderedCoordFrame s) * b (orderedCoordFrame t)) •
      metricGramWedge (Fin.append (orderedCoordFrame s) (orderedCoordFrame t))

private def actualExteriorWedgeRight (a : CoordAlt d k) : CoordAlt d l →L[ℝ] CoordAlt d (k+l) :=
  ∑ s : CoordSubset d k, ∑ t : CoordSubset d l,
    (ContinuousAlternatingMap.apply ℝ (CoordSpace d) ℝ (orderedCoordFrame t)).smulRight
      (a (orderedCoordFrame s) • metricGramWedge (Fin.append (orderedCoordFrame s) (orderedCoordFrame t)))

private def actualExteriorWedgeLeft (b : CoordAlt d l) : CoordAlt d k →L[ℝ] CoordAlt d (k+l) :=
  ∑ s : CoordSubset d k, ∑ t : CoordSubset d l,
    (ContinuousAlternatingMap.apply ℝ (CoordSpace d) ℝ (orderedCoordFrame s)).smulRight
      (b (orderedCoordFrame t) • metricGramWedge (Fin.append (orderedCoordFrame s) (orderedCoordFrame t)))

private theorem actualExteriorWedgeRight_apply (a : CoordAlt d k) (b : CoordAlt d l) :
    actualExteriorWedgeRight a b = actualExteriorWedge a b := by
  simp only [actualExteriorWedgeRight,actualExteriorWedge,_root_.sum_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousAlternatingMap.apply_apply,smul_smul,mul_comm]

private theorem actualExteriorWedgeLeft_apply (a : CoordAlt d k) (b : CoordAlt d l) :
    actualExteriorWedgeLeft b a = actualExteriorWedge a b := by
  simp only [actualExteriorWedgeLeft,actualExteriorWedge,_root_.sum_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousAlternatingMap.apply_apply,smul_smul]

theorem actualExteriorWedge_sum_left {ι : Type*} (s : Finset ι)
    (a : ι → CoordAlt d k) (b : CoordAlt d l) :
    actualExteriorWedge (∑ i ∈ s, a i) b = ∑ i ∈ s, actualExteriorWedge (a i) b := by
  simpa only [actualExteriorWedgeLeft_apply] using map_sum (actualExteriorWedgeLeft b) a s

theorem actualExteriorWedge_sum_right {ι : Type*} (s : Finset ι)
    (a : CoordAlt d k) (b : ι → CoordAlt d l) :
    actualExteriorWedge a (∑ i ∈ s, b i) = ∑ i ∈ s, actualExteriorWedge a (b i) := by
  simpa only [actualExteriorWedgeRight_apply] using map_sum (actualExteriorWedgeRight a) b s

theorem actualExteriorWedge_smul_left (c : ℝ) (a : CoordAlt d k) (b : CoordAlt d l) :
    actualExteriorWedge (c • a) b = c • actualExteriorWedge a b := by
  simpa only [actualExteriorWedgeLeft_apply] using (actualExteriorWedgeLeft b).map_smul c a

theorem actualExteriorWedge_smul_right (c : ℝ) (a : CoordAlt d k) (b : CoordAlt d l) :
    actualExteriorWedge a (c • b) = c • actualExteriorWedge a b := by
  simpa only [actualExteriorWedgeRight_apply] using (actualExteriorWedgeRight a).map_smul c b

/-- This constant-coefficient construction is the actual exterior product:
it concatenates every pair of literal decomposable determinant forms. -/
theorem actualExteriorWedge_on_gram (u : Fin k → CoordSpace d) (v : Fin l → CoordSpace d) :
    actualExteriorWedge (metricGramWedge u) (metricGramWedge v) =
      metricGramWedge (Fin.append u v) := by
  apply ContinuousAlternatingMap.ext
  intro w
  unfold actualExteriorWedge
  simp only [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  calc
    _ = ∑ s : CoordSubset d k, metricGramWedge u (orderedCoordFrame s) *
      metricGramWedge w (Fin.append (orderedCoordFrame s) v) := by
      apply Finset.sum_congr rfl
      intro s _
      have hs := actualHodgePointwisePairing_gram_read
        (wedgeSliceRight (metricGramWedge w) (orderedCoordFrame s)) v
      unfold actualHodgePointwisePairing at hs
      simp_rw [wedgeSliceRight_eval] at hs
      rw [← hs,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [metricGramWedge_swap (Fin.append (orderedCoordFrame s) (orderedCoordFrame t)) w]
      ring
    _ = metricGramWedge w (Fin.append u v) := by
      have hs := actualHodgePointwisePairing_gram_read (wedgeSliceLeft (metricGramWedge w) v) u
      unfold actualHodgePointwisePairing at hs
      simp_rw [wedgeSliceLeft_eval] at hs
      simpa only [mul_comm] using hs
    _ = _ := metricGramWedge_swap _ _

theorem actualExteriorWedge_top (a : CoordAlt (k+l) k) (b : CoordAlt (k+l) l) :
    actualExteriorWedge a b = actualTopWedge (rfl : k+l=k+l) a b := by
  have hs (s : CoordSubset (k+l) k) (t : CoordSubset (k+l) l) :
      actualExteriorWedge (coordinateWedge s) (coordinateWedge t) =
        actualTopWedge (rfl : k+l=k+l) (coordinateWedge s) (coordinateWedge t) := by
    rw [← metricGramWedge_ordered_frame s,← metricGramWedge_ordered_frame t,
      actualExteriorWedge_on_gram,actualTopWedge_on_gram,hodgeJoinedFrame_eq_append_cast]
    rfl
  have ht (s : CoordSubset (k+l) k) :
      actualExteriorWedge (coordinateWedge s) b = actualTopWedge (rfl : k+l=k+l) (coordinateWedge s) b := by
    rw [← coordinateWedge_basis_expansion b]
    simp only [actualExteriorWedge_sum_right,actualExteriorWedge_smul_right,
      actualTopWedge_sum_right,actualTopWedge_smul_right,hs]
  rw [← coordinateWedge_basis_expansion a]
  simp only [actualExteriorWedge_sum_left,actualExteriorWedge_smul_left,
    actualTopWedge_sum_left,actualTopWedge_smul_left,ht]

theorem actualExteriorWedge_contDiffOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Set X) (a : X → CoordAlt d k) (b : X → CoordAlt d l)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun x => actualExteriorWedge (a x) (b x)) U := by
  unfold actualExteriorWedge
  apply ContDiffOn.sum
  intro s _
  apply ContDiffOn.sum
  intro t _
  let E := ContinuousAlternatingMap.apply ℝ (CoordSpace d) ℝ (orderedCoordFrame s)
  let F := ContinuousAlternatingMap.apply ℝ (CoordSpace d) ℝ (orderedCoordFrame t)
  exact ((E.contDiff.comp_contDiffOn ha).mul (F.contDiff.comp_contDiffOn hb)).smul_const _

#print axioms hodgeJoinedFrame_eq_append_cast
#print axioms actualExteriorWedge_sum_left
#print axioms actualExteriorWedge_sum_right
#print axioms actualExteriorWedge_smul_left
#print axioms actualExteriorWedge_smul_right
#print axioms actualExteriorWedge_on_gram
#print axioms actualExteriorWedge_top
#print axioms actualExteriorWedge_contDiffOn
end CannasHarness.Ch17HodgeStar
