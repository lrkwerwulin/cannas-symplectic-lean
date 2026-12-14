import CannasHarness.Chapter17ActualCoordinateHodgeStar
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! An invariant characterization of the actual coordinate star
on the genuine exterior metric duals of all tuples. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2200000

noncomputable section
open Function
open scoped BigOperators Matrix

namespace CannasHarness.Ch17HodgeStar
open Ch17ScalarHodge

variable {d k l : ℕ}

theorem euclideanAxis_eq_single (i : Fin d) :
    euclideanAxis i = Pi.single i (1 : ℝ) := by
  funext j
  by_cases h : j = i
  · subst j; simp [euclideanAxis]
  · simp [euclideanAxis,Ne.symm h]

/-- Actual metric evaluation on each vector of the tuple. -/
def metricTupleRead (u : Fin k → CoordSpace d) : CoordSpace d →L[ℝ] CoordSpace k :=
  ContinuousLinearMap.pi fun j =>
    ∑ i : Fin d, u j i • (ContinuousLinearMap.proj i : CoordSpace d →L[ℝ] ℝ)

theorem metricTupleRead_eval (u : Fin k → CoordSpace d) (w : CoordSpace d) (j : Fin k) :
    metricTupleRead u w j = w ⬝ᵥ u j := by
  rw [metricTupleRead,ContinuousLinearMap.pi_apply,dotProduct]
  simp only [_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,mul_comm]

/-- Genuine determinant of pairwise metric products, viewed as an
actual continuous alternating covector in the second tuple. -/
def metricGramWedge (u : Fin k → CoordSpace d) : CoordAlt d k :=
  (allDegreeDet k).compContinuousLinearMap (metricTupleRead u)

theorem metricGramWedge_eval (u w : Fin k → CoordSpace d) :
    metricGramWedge u w = (Matrix.of fun (i j : Fin k) => w i ⬝ᵥ u j).det := by
  rw [metricGramWedge,ContinuousAlternatingMap.compContinuousLinearMap_apply,allDegreeDet_eval]
  congr 1
  ext i j
  exact metricTupleRead_eval u (w i) j

theorem metricGramWedge_swap (u w : Fin k → CoordSpace d) :
    metricGramWedge u w = metricGramWedge w u := by
  have hM : (Matrix.of fun (i j : Fin k) => u i ⬝ᵥ w j) =
      (Matrix.of fun (i j : Fin k) => w i ⬝ᵥ u j)ᵀ := by
    ext i j
    exact dotProduct_comm (u i) (w j)
  rw [metricGramWedge_eval,metricGramWedge_eval,hM,Matrix.det_transpose]

theorem metricGramWedge_ordered_frame (s : CoordSubset d k) :
    metricGramWedge (orderedCoordFrame s) = coordinateWedge s := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [metricGramWedge_eval,coordinateWedge,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    allDegreeDet_eval]
  congr 1
  ext i j
  change v i ⬝ᵥ euclideanAxis (orderedCoordIndex s j) = v i (orderedCoordIndex s j)
  rw [euclideanAxis_eq_single,dotProduct_single_one]

/-- The actual block order on the full volume slots. -/
def hodgeJoinedSlots (h : k+l=d) : Fin k ⊕ Fin l ≃ Fin d :=
  finSumFinEquiv.trans (finCongr h)

def hodgeJoinedFrame (h : k+l=d) (u : Fin k → CoordSpace d) (v : Fin l → CoordSpace d) :
    Fin d → CoordSpace d :=
  Sum.elim u v ∘ (hodgeJoinedSlots h).symm

theorem hodgeJoinedFrame_left (h : k+l=d) (u : Fin k → CoordSpace d) (v : Fin l → CoordSpace d)
    (i : Fin k) : hodgeJoinedFrame h u v (hodgeJoinedSlots h (Sum.inl i)) = u i := by
  simp [hodgeJoinedFrame]

theorem hodgeJoinedFrame_right (h : k+l=d) (u : Fin k → CoordSpace d) (v : Fin l → CoordSpace d)
    (i : Fin l) : hodgeJoinedFrame h u v (hodgeJoinedSlots h (Sum.inr i)) = v i := by
  simp [hodgeJoinedFrame]

theorem hodgeJoinedFrame_comp (h : k+l=d) (u : Fin k → CoordSpace d) (v : Fin l → CoordSpace d)
    (g : CoordSpace d → CoordSpace d) :
    hodgeJoinedFrame h (g ∘ u) (g ∘ v) = g ∘ hodgeJoinedFrame h u v := by
  funext i
  obtain ⟨z,rfl⟩ := (hodgeJoinedSlots h).surjective i
  cases z <;> simp [hodgeJoinedFrame_left,hodgeJoinedFrame_right]

private def volumeTailMulti (h : k+l=d) (u : Fin k → CoordSpace d) :
    ContinuousMultilinearMap ℝ (fun _ : Fin l => CoordSpace d) ℝ :=
  (ContinuousMultilinearMap.domDomCongr (hodgeJoinedSlots h).symm
    (allDegreeDet d).toContinuousMultilinearMap).currySum u

private theorem volumeTailMulti_eval (h : k+l=d) (u : Fin k → CoordSpace d)
    (v : Fin l → CoordSpace d) :
    volumeTailMulti h u v = allDegreeDet d (hodgeJoinedFrame h u v) := rfl

/-- Literal contraction of the actual volume by the ordered tuple
u, retaining its full alternating nature on the remaining slots. -/
def metricVolumeTail (h : k+l=d) (u : Fin k → CoordSpace d) : CoordAlt d l :=
  { toAlternatingMap :=
      { toMultilinearMap := (volumeTailMulti h u).toMultilinearMap
        map_eq_zero_of_eq' := by
          intro v i j hij hne
          change volumeTailMulti h u v = 0
          rw [volumeTailMulti_eval]
          refine (allDegreeDet d).map_eq_zero_of_eq _
            (i:=(hodgeJoinedSlots h) (Sum.inr i)) (j:=(hodgeJoinedSlots h) (Sum.inr j)) ?_ ?_
          · rwa [hodgeJoinedFrame_right,hodgeJoinedFrame_right]
          · exact (hodgeJoinedSlots h).injective.ne (Sum.inr_injective.ne hne) }
    cont := (volumeTailMulti h u).cont }

theorem metricVolumeTail_eval (h : k+l=d) (u : Fin k → CoordSpace d) (v : Fin l → CoordSpace d) :
    metricVolumeTail h u v = allDegreeDet d (hodgeJoinedFrame h u v) :=
  volumeTailMulti_eval h u v

private theorem joined_perm_left (h : k+l=d) (s : CoordSubset d k) (i : Fin k) :
    orientedJoinedPerm h s (hodgeJoinedSlots h (Sum.inl i)) = orderedCoordIndex s i := by
  subst d
  change Fin.append (orderedCoordIndex s) (orderedCoordIndex (complementaryCoords rfl s))
    (Fin.castAdd l i) = orderedCoordIndex s i
  exact Fin.append_left _ _ _

private theorem joined_perm_right (h : k+l=d) (s : CoordSubset d k) (i : Fin l) :
    orientedJoinedPerm h s (hodgeJoinedSlots h (Sum.inr i)) =
      orderedCoordIndex (complementaryCoords h s) i := by
  subst d
  change Fin.append (orderedCoordIndex s) (orderedCoordIndex (complementaryCoords rfl s))
    (Fin.natAdd k i) = orderedCoordIndex (complementaryCoords rfl s) i
  exact Fin.append_right _ _ _

theorem metricVolumeTail_on_ordered_complement (h : k+l=d)
    (u : Fin k → CoordSpace d) (s : CoordSubset d k) :
    metricVolumeTail h u (orderedCoordFrame (complementaryCoords h s)) =
      orderedComplementOrientation h s * coordinateWedge s u := by
  classical
  let t := complementaryCoords h s
  let M : Matrix (Fin d) (Fin d) ℝ := hodgeJoinedFrame h u (orderedCoordFrame t)
  let As : Matrix (Fin k) (Fin k) ℝ := fun i j => u i (orderedCoordIndex s j)
  let Bt : Matrix (Fin k) (Fin l) ℝ := fun i j => u i (orderedCoordIndex t j)
  let e := hodgeJoinedSlots h
  let σ := orientedJoinedPerm h s
  have hblocks : ((M.submatrix id σ).submatrix e e) =
      Matrix.fromBlocks As Bt 0 (1 : Matrix (Fin l) (Fin l) ℝ) := by
    ext a b
    rcases a with i|i <;> rcases b with j|j
    · change hodgeJoinedFrame h u (orderedCoordFrame t) (hodgeJoinedSlots h (Sum.inl i))
        (orientedJoinedPerm h s (hodgeJoinedSlots h (Sum.inl j))) = As i j
      rw [hodgeJoinedFrame_left,joined_perm_left]
    · change hodgeJoinedFrame h u (orderedCoordFrame t) (hodgeJoinedSlots h (Sum.inl i))
        (orientedJoinedPerm h s (hodgeJoinedSlots h (Sum.inr j))) = Bt i j
      rw [hodgeJoinedFrame_left,joined_perm_right]
    · change hodgeJoinedFrame h u (orderedCoordFrame t) (hodgeJoinedSlots h (Sum.inr i))
        (orientedJoinedPerm h s (hodgeJoinedSlots h (Sum.inl j))) = 0
      rw [hodgeJoinedFrame_right,joined_perm_left]
      apply Matrix.one_apply_ne
      intro he
      have hm := orderedCoordIndex_mem s j
      exact (Finset.mem_compl.mp (orderedCoordIndex_mem t i)) (he.symm ▸ hm)
    · change hodgeJoinedFrame h u (orderedCoordFrame t) (hodgeJoinedSlots h (Sum.inr i))
        (orientedJoinedPerm h s (hodgeJoinedSlots h (Sum.inr j))) =
          (1 : Matrix (Fin l) (Fin l) ℝ) i j
      rw [hodgeJoinedFrame_right,joined_perm_right]
      change (1 : Matrix (Fin d) (Fin d) ℝ) (orderedCoordIndex t i) (orderedCoordIndex t j) =
        (1 : Matrix (Fin l) (Fin l) ℝ) i j
      simp only [Matrix.one_apply,(orderedCoordIndex t).injective.eq_iff]
  have hA : As.det = coordinateWedge s u := by
    rw [coordinateWedge,ContinuousAlternatingMap.compContinuousLinearMap_apply,allDegreeDet_eval]
    congr 1
  have hminor : (M.submatrix id σ).det = coordinateWedge s u := by
    calc
      _ = ((M.submatrix id σ).submatrix e e).det := (Matrix.det_submatrix_equiv_self e _).symm
      _ = _ := by rw [hblocks,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one,hA]
  have hcol : (M.submatrix id σ).det = orderedComplementOrientation h s * M.det := by
    rw [Matrix.det_permute',orderedComplementOrientation_eq_signed_permutation]
  rw [metricVolumeTail_eval,allDegreeDet_eval]
  change M.det = _
  rw [← hminor,hcol,← mul_assoc]
  rcases orderedComplementOrientation_unit h s with hs|hs <;> rw [hs] <;> ring

/-- The actual Hodge star characterized using only the Euclidean
metric and the normalized oriented volume, on every metric Gram wedge. -/
theorem coordinateHodgeStar_metric_volume (h : k+l=d) (u : Fin k → CoordSpace d) :
    coordinateHodgeStar h (metricGramWedge u) = metricVolumeTail h u := by
  apply coordinateAlt_ext_ordered_frame
  intro t
  let s := complementaryCoords ((Nat.add_comm l k).trans h) t
  have ht : complementaryCoords h s = t := complementaryCoords_twice ((Nat.add_comm l k).trans h) t
  rw [← ht,coordinateHodgeStar_complement_readout,metricVolumeTail_on_ordered_complement,
    metricGramWedge_swap,metricGramWedge_ordered_frame]

theorem coordinateHodgeStar_unique_metric_volume (h : k+l=d)
    (T : CoordAlt d k →L[ℝ] CoordAlt d l)
    (hT : ∀ u : Fin k → CoordSpace d, T (metricGramWedge u) = metricVolumeTail h u) :
    T = coordinateHodgeStar h := by
  ext α : 1
  rw [← coordinateWedge_basis_expansion α]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro s _
  rw [← metricGramWedge_ordered_frame s,hT,coordinateHodgeStar_metric_volume]

#print axioms metricGramWedge_eval
#print axioms metricGramWedge_swap
#print axioms metricGramWedge_ordered_frame
#print axioms hodgeJoinedFrame_comp
#print axioms metricVolumeTail_eval
#print axioms metricVolumeTail_on_ordered_complement
#print axioms coordinateHodgeStar_metric_volume
#print axioms coordinateHodgeStar_unique_metric_volume
end CannasHarness.Ch17HodgeStar
