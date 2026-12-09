import CannasHarness.CodexAIGCChapter30NativeCircleOrthogonalDecomposition

/-! Assembly of the actual finite orthogonal integer planes into a
genuine ordered real Euclidean basis, with orientation corrected by
negating exactly one imaginary coordinate and its signed weight. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Function Module
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.NativeCartanExcision

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {a : NativeCircleAction E M} {p : M}

/-- Vectors of the actual real/imaginary pairs in the indexed finite list. -/
def integerPlaneListVectors (L : List (NativeCircleTangentRotationPlane a p))
    (j : Fin L.length × Fin 2) : E :=
  if j.2 = 0 then (L.get j.1).v else (L.get j.1).w

theorem integerPlaneListVectors_mem (L : List (NativeCircleTangentRotationPlane a p))
    (j : Fin L.length × Fin 2) : integerPlaneListVectors L j ∈ (L.get j.1).subspace := by
  unfold integerPlaneListVectors
  split_ifs
  · exact (L.get j.1).v_mem
  · exact (L.get j.1).w_mem

theorem integerPlaneListVectors_orthonormal
    (L : List (NativeCircleTangentRotationPlane a p))
    (h : L.Pairwise (fun (P Q : NativeCircleTangentRotationPlane a p) => Q.subspace ≤ P.subspaceᗮ)) :
    Orthonormal ℝ (integerPlaneListVectors L) := by
  refine ⟨?_,?_⟩
  · intro j
    have hsq : ‖integerPlaneListVectors L j‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      unfold integerPlaneListVectors
      split_ifs
      · exact (L.get j.1).norm_v
      · exact (L.get j.1).norm_w
    nlinarith [norm_nonneg (integerPlaneListVectors L j)]
  · rintro ⟨i,u⟩ ⟨j,v⟩ hne
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have H := List.pairwise_iff_get.mp h i j hlt
      exact ((L.get i).subspace.mem_orthogonal _).mp (H (integerPlaneListVectors_mem L (j,v))) _
        (integerPlaneListVectors_mem L (i,u))
    · subst j
      have hne' : u ≠ v := fun hv => hne (by rw [hv])
      fin_cases u <;> fin_cases v
      · exact (hne' rfl).elim
      · simpa [integerPlaneListVectors] using (L.get i).orthogonal
      · simpa [integerPlaneListVectors] using (L.get i).ortho_symm
      · exact (hne' rfl).elim
    · have H := List.pairwise_iff_get.mp h j i hgt
      rw [real_inner_comm]
      exact ((L.get j).subspace.mem_orthogonal _).mp (H (integerPlaneListVectors_mem L (i,u))) _
        (integerPlaneListVectors_mem L (j,v))

theorem integerPlaneListVectors_span (L : List (NativeCircleTangentRotationPlane a p))
    (h : (L.map NativeCircleTangentRotationPlane.subspace).foldr (· ⊔ ·) ⊥ = ⊤) :
    ⊤ ≤ Submodule.span ℝ (range (integerPlaneListVectors L)) := by
  have hl (Q : List (NativeCircleTangentRotationPlane a p)) (U : Submodule ℝ E)
      (hQ : ∀ P ∈ Q, P.subspace ≤ U) :
      (Q.map NativeCircleTangentRotationPlane.subspace).foldr (· ⊔ ·) ⊥ ≤ U := by
    induction Q with
    | nil => exact bot_le
    | cons P Q ih =>
      exact sup_le (hQ P (List.mem_cons_self)) (ih fun P' hP' => hQ P' (List.mem_cons_of_mem _ hP'))
  rw [← h]
  apply hl
  intro P hP
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hP
  subst P
  apply Submodule.span_le.2
  intro x hx
  change x ∈ ({(L.get i).v,(L.get i).w} : Set E) at hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact Submodule.subset_span ⟨(i,0),by simp [integerPlaneListVectors]⟩
  · rw [Set.mem_singleton_iff] at hx
    exact Submodule.subset_span ⟨(i,1),by simp [integerPlaneListVectors,hx]⟩

/-- The representation is expressed in the actual ordered block basis.
Either sign of a nonzero integer is meaningful for an ordered block. -/
structure NativeSignedWeightBasis (a : NativeCircleAction E M) (p : M) (n : ℕ) where
  basis : OrthonormalBasis (Fin n × Fin 2) ℝ E
  weights : Fin n → ℤ
  nonzero : ∀ i, weights i ≠ 0
  real_generator : ∀ i,
    circleTangentGenerator a p (basis (i,0)) = (weights i : ℝ) • basis (i,1)
  imag_generator : ∀ i,
    circleTangentGenerator a p (basis (i,1)) = (- (weights i : ℝ)) • basis (i,0)

def integerPlaneListBasis (L : List (NativeCircleTangentRotationPlane a p))
    (hOrth : L.Pairwise (fun (P Q : NativeCircleTangentRotationPlane a p) => Q.subspace ≤ P.subspaceᗮ))
    (hSpan : (L.map NativeCircleTangentRotationPlane.subspace).foldr (· ⊔ ·) ⊥ = ⊤) :
    NativeSignedWeightBasis a p L.length := by
  let B := OrthonormalBasis.mk
    (integerPlaneListVectors_orthonormal L hOrth) (integerPlaneListVectors_span L hSpan)
  have hb (j : Fin L.length × Fin 2) : B j = integerPlaneListVectors L j := by
    simp [B]
  refine ⟨B,fun i => (L.get i).weight,fun i => (L.get i).weight_ne,?_,?_⟩
  · intro i
    simpa [hb,integerPlaneListVectors] using (L.get i).gen_v
  · intro i
    simpa [hb,integerPlaneListVectors] using (L.get i).gen_w

end CannasHarness.Smooth.NativeCartanExcision
