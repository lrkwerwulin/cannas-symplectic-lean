import CannasHarness.CodexAIGCChapter11Unnumbered

/-! # The exact printed real coordinates on the odd sphere ambient model
All x coordinates are followed by all y coordinates, as in the unchanged
original statement. The native linear complex operator is (-y,x). -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
namespace CannasHarness.Smooth.Ch11SphereCoordinateComplex

/-- The actual index equivalence, not a dimension equality hypothesis. -/
def indexEquiv (n : ℕ) : Fin (n+1) ⊕ Fin (n+1) ≃ Fin ((2*n+1)+1) :=
  finSumFinEquiv.trans (finCongr (by omega))
def xIndex (n : ℕ) (i : Fin (n+1)) : Fin ((2*n+1)+1) := indexEquiv n (Sum.inl i)
def yIndex (n : ℕ) (i : Fin (n+1)) : Fin ((2*n+1)+1) := indexEquiv n (Sum.inr i)

theorem xIndex_val (n : ℕ) (i : Fin (n+1)) : (xIndex n i).val = i.val := rfl
theorem yIndex_val (n : ℕ) (i : Fin (n+1)) : (yIndex n i).val = n+1+i.val := rfl

theorem sum_coordinates (n : ℕ) (f : Fin ((2*n+1)+1) → ℝ) :
    ∑ j, f j = (∑ i : Fin (n+1), f (xIndex n i)) + ∑ i : Fin (n+1), f (yIndex n i) := by
  have h := (indexEquiv n).sum_comp f
  simpa only [Fintype.sum_sum_type,xIndex,yIndex] using h.symm

/-- Equality checked on the actual original x/y coordinate partition. -/
theorem ext_coordinates (n : ℕ) {u v : ReebSphereAmbient n}
    (hx : ∀ i : Fin (n+1), u (xIndex n i) = v (xIndex n i))
    (hy : ∀ i : Fin (n+1), u (yIndex n i) = v (yIndex n i)) : u = v := by
  ext j
  rcases h : (indexEquiv n).symm j with i | i
  · have hj : j = xIndex n i := by
      change j = indexEquiv n (Sum.inl i)
      rw [← h,(indexEquiv n).apply_symm_apply]
    rw [hj]
    exact hx i
  · have hj : j = yIndex n i := by
      change j = indexEquiv n (Sum.inr i)
      rw [← h,(indexEquiv n).apply_symm_apply]
    rw [hj]
    exact hy i

def complexVector (n : ℕ) (u : ReebSphereAmbient n) : ReebSphereAmbient n :=
  WithLp.toLp 2 (fun j => match (indexEquiv n).symm j with
    | Sum.inl i => -u (yIndex n i)
    | Sum.inr i => u (xIndex n i))

theorem complexVector_x (n : ℕ) (u : ReebSphereAmbient n) (i : Fin (n+1)) :
    complexVector n u (xIndex n i) = -u (yIndex n i) := by
  change (match (indexEquiv n).symm ((indexEquiv n) (Sum.inl i)) with
    | Sum.inl j => -u (yIndex n j) | Sum.inr j => u (xIndex n j)) = _
  rw [(indexEquiv n).symm_apply_apply]

theorem complexVector_y (n : ℕ) (u : ReebSphereAmbient n) (i : Fin (n+1)) :
    complexVector n u (yIndex n i) = u (xIndex n i) := by
  change (match (indexEquiv n).symm ((indexEquiv n) (Sum.inr i)) with
    | Sum.inl j => -u (yIndex n j) | Sum.inr j => u (xIndex n j)) = _
  rw [(indexEquiv n).symm_apply_apply]

def complexLinear (n : ℕ) : ReebSphereAmbient n →ₗ[ℝ] ReebSphereAmbient n where
  toFun := complexVector n
  map_add' := by
    intro u v
    apply ext_coordinates n
    · intro i
      simp only [complexVector_x,PiLp.add_apply,neg_add_rev]
      ring
    · intro i
      simp only [complexVector_y,PiLp.add_apply]
  map_smul' := by
    intro c u
    apply ext_coordinates n
    · intro i
      simp only [complexVector_x,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
      ring
    · intro i
      simp only [complexVector_y,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]

def complexOperator (n : ℕ) : ReebSphereAmbient n →L[ℝ] ReebSphereAmbient n :=
  (complexLinear n).toContinuousLinearMap

theorem complexOperator_x (n : ℕ) (u : ReebSphereAmbient n) (i : Fin (n+1)) :
    complexOperator n u (xIndex n i) = -u (yIndex n i) := complexVector_x n u i

theorem complexOperator_y (n : ℕ) (u : ReebSphereAmbient n) (i : Fin (n+1)) :
    complexOperator n u (yIndex n i) = u (xIndex n i) := complexVector_y n u i

/-- The actual operator squares to -id, with the literal model and indices. -/
theorem complexOperator_square (n : ℕ) (u : ReebSphereAmbient n) :
    complexOperator n (complexOperator n u) = -u := by
  apply ext_coordinates n
  · intro i
    rw [complexOperator_x,complexOperator_y]
    rfl
  · intro i
    rw [complexOperator_y,complexOperator_x]
    rfl

/-- The printed coordinate expansion is exactly the native Hilbert pairing. -/
theorem complexOperator_pair (n : ℕ) (u v : ReebSphereAmbient n) :
    inner ℝ (complexOperator n u) v =
      ∑ i : Fin (n+1), (u (xIndex n i) * v (yIndex n i) - u (yIndex n i) * v (xIndex n i)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial,dotProduct]
  rw [sum_coordinates n]
  simp only [complexOperator_x,complexOperator_y]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem complexOperator_skew (n : ℕ) (u v : ReebSphereAmbient n) :
    inner ℝ (complexOperator n u) v = -inner ℝ u (complexOperator n v) := by
  have hc : inner ℝ u (complexOperator n v) = inner ℝ (complexOperator n v) u := real_inner_comm _ _
  rw [hc,complexOperator_pair,complexOperator_pair,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
end CannasHarness.Smooth.Ch11SphereCoordinateComplex
