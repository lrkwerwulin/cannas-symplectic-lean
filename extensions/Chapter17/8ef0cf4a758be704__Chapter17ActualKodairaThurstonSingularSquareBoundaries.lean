import CannasHarness.Chapter17ActualKodairaThurstonSingularConcatTriangle

/-! A fixed-endpoint continuous square supplies two actual singular
triangles. No chosen relation on formal path symbols is substituted
for their genuine singular boundary. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

noncomputable section
open Set Function
open scoped BigOperators unitInterval

namespace CannasHarness.Ch17ActualKodairaThurston

private theorem ktSingularClock_pair_constant (c : I) (x : KTSingularDelta 1) :
    ktSingularClock ![c,c] x = c := by
  have h : (![c,c] : Fin 2 → I) = fun _ => c := by funext j; fin_cases j <;> rfl
  rw [h,ktSingularClock_const]

theorem ktSingularClock_three_face (a b c : I) (i : Fin 3) (x : KTSingularDelta 1) :
    ktSingularClock ![a,b,c] (ktSingularCoface i x) =
      match i.val with
      | 0 => ktSingularClock ![b,c] x
      | 1 => ktSingularClock ![a,c] x
      | _ => ktSingularClock ![a,b] x := by
  rw [ktSingularClock_on_coface]
  fin_cases i
  · change ktSingularClock (fun j => (![a,b,c] : Fin 3 → I) ((0:Fin 3).succAbove j)) x =
      ktSingularClock ![b,c] x
    congr 1
  · change ktSingularClock (fun j => (![a,b,c] : Fin 3 → I) ((1:Fin 3).succAbove j)) x =
      ktSingularClock ![a,c] x
    congr 1
  · change ktSingularClock (fun j => (![a,b,c] : Fin 3 → I) ((2:Fin 3).succAbove j)) x =
      ktSingularClock ![a,b] x
    congr 1

def ktSingularSquareClock {n : ℕ} (a b : Fin (n+1) → I) : C(KTSingularDelta n, I×I) where
  toFun := fun x => (ktSingularClock a x,ktSingularClock b x)
  continuous_toFun := (ktSingularClock a).continuous.prodMk (ktSingularClock b).continuous

def ktSingularSquareA {X : Type*} [TopologicalSpace X] (H : C(I×I,X)) : KTSingularSimplex X 2 :=
  H.comp (ktSingularSquareClock ![0,1,1] ![0,0,1])

def ktSingularSquareB {X : Type*} [TopologicalSpace X] (H : C(I×I,X)) : KTSingularSimplex X 2 :=
  H.comp (ktSingularSquareClock ![0,0,1] ![0,1,1])

def ktSingularSquareDiagonal {X : Type*} [TopologicalSpace X] (H : C(I×I,X)) : KTSingularSimplex X 1 :=
  H.comp (ktSingularSquareClock ![0,1] ![0,1])

private theorem ktSingularSquareA_faces {X : Type*} [TopologicalSpace X] {x y : X}
    (r : Path x y) (H : C(I×I,X)) (hRight : ∀ t, H (1,t) = r t) (hBottom : ∀ s, H (s,0) = x) :
    ktSingularFace (ktSingularSquareA H) 0 = ktSingularPathEdge r ∧
    ktSingularFace (ktSingularSquareA H) 1 = ktSingularSquareDiagonal H ∧
    ktSingularFace (ktSingularSquareA H) 2 = ktSingularConstant 1 x := by
  refine ⟨ContinuousMap.ext (fun u => ?_), ContinuousMap.ext (fun u => ?_), ContinuousMap.ext (fun u => ?_)⟩
  · change H (ktSingularClock ![0,1,1] (ktSingularCoface 0 u),
      ktSingularClock ![0,0,1] (ktSingularCoface 0 u)) = _
    rw [ktSingularClock_three_face,ktSingularClock_three_face]
    change H (ktSingularClock ![1,1] u, ktSingularEdgeClock u) = r (ktSingularEdgeClock u)
    rw [ktSingularClock_pair_constant,hRight]
  · change H (ktSingularClock ![0,1,1] (ktSingularCoface 1 u),
      ktSingularClock ![0,0,1] (ktSingularCoface 1 u)) = _
    rw [ktSingularClock_three_face,ktSingularClock_three_face]
    rfl
  · change H (ktSingularClock ![0,1,1] (ktSingularCoface 2 u),
      ktSingularClock ![0,0,1] (ktSingularCoface 2 u)) = _
    rw [ktSingularClock_three_face,ktSingularClock_three_face]
    change H (ktSingularEdgeClock u,ktSingularClock ![0,0] u) = x
    rw [ktSingularClock_pair_constant,hBottom]

private theorem ktSingularSquareB_faces {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) (H : C(I×I,X)) (hLeft : ∀ t, H (0,t) = p t) (hTop : ∀ s, H (s,1) = y) :
    ktSingularFace (ktSingularSquareB H) 0 = ktSingularConstant 1 y ∧
    ktSingularFace (ktSingularSquareB H) 1 = ktSingularSquareDiagonal H ∧
    ktSingularFace (ktSingularSquareB H) 2 = ktSingularPathEdge p := by
  refine ⟨ContinuousMap.ext (fun u => ?_), ContinuousMap.ext (fun u => ?_), ContinuousMap.ext (fun u => ?_)⟩
  · change H (ktSingularClock ![0,0,1] (ktSingularCoface 0 u),
      ktSingularClock ![0,1,1] (ktSingularCoface 0 u)) = _
    rw [ktSingularClock_three_face,ktSingularClock_three_face]
    change H (ktSingularEdgeClock u,ktSingularClock ![1,1] u) = y
    rw [ktSingularClock_pair_constant,hTop]
  · change H (ktSingularClock ![0,0,1] (ktSingularCoface 1 u),
      ktSingularClock ![0,1,1] (ktSingularCoface 1 u)) = _
    rw [ktSingularClock_three_face,ktSingularClock_three_face]
    rfl
  · change H (ktSingularClock ![0,0,1] (ktSingularCoface 2 u),
      ktSingularClock ![0,1,1] (ktSingularCoface 2 u)) = _
    rw [ktSingularClock_three_face,ktSingularClock_three_face]
    change H (ktSingularClock ![0,0] u,ktSingularEdgeClock u) = p (ktSingularEdgeClock u)
    rw [ktSingularClock_pair_constant,hLeft]

theorem ktSingularFixedEndpointSquare_is_actual_boundary
    {X : Type*} [TopologicalSpace X] {x y : X} (p r : Path x y)
    (H : C(I×I,X)) (hLeft : ∀ t, H (0,t) = p t) (hRight : ∀ t, H (1,t) = r t)
    (hBottom : ∀ s, H (s,0) = x) (hTop : ∀ s, H (s,1) = y) :
    ktSingularBoundaryTwo X
      (FreeAbelianGroup.of (ktSingularSquareA H) - FreeAbelianGroup.of (ktSingularSquareB H) -
        FreeAbelianGroup.of (ktSingularConstant 2 x) + FreeAbelianGroup.of (ktSingularConstant 2 y)) =
      FreeAbelianGroup.of (ktSingularPathEdge r) - FreeAbelianGroup.of (ktSingularPathEdge p) := by
  obtain ⟨a0,a1,a2⟩ := ktSingularSquareA_faces r H hRight hBottom
  obtain ⟨b0,b1,b2⟩ := ktSingularSquareB_faces p H hLeft hTop
  rw [map_add,map_sub,map_sub,ktSingularBoundaryTwo_generator,ktSingularBoundaryTwo_generator,
    a0,a1,a2,b0,b1,b2,ktSingularConstantEdge_is_actual_boundary,
    ktSingularConstantEdge_is_actual_boundary]
  abel

def ktSingularPathReversalTriangle {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) : KTSingularSimplex X 2 :=
  p.toContinuousMap.comp (ktSingularClock ![0,1,0])

private theorem ktSingularPathReversal_faces {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) :
    ktSingularFace (ktSingularPathReversalTriangle p) 0 = ktSingularPathEdge p.symm ∧
      ktSingularFace (ktSingularPathReversalTriangle p) 1 = ktSingularConstant 1 x ∧
      ktSingularFace (ktSingularPathReversalTriangle p) 2 = ktSingularPathEdge p := by
  refine ⟨ContinuousMap.ext (fun u => ?_),ContinuousMap.ext (fun u => ?_),ContinuousMap.ext (fun u => ?_)⟩
  · change p (ktSingularClock ![0,1,0] (ktSingularCoface 0 u)) = _
    rw [ktSingularClock_three_face]
    change p (ktSingularClock ![1,0] u) = p (unitInterval.symm (ktSingularEdgeClock u))
    congr 1
    apply Subtype.ext
    rw [unitInterval.coe_symm_eq,ktSingularEdgeClock_val]
    change (∑ j : Fin 2, ((![1,0] : Fin 2 → I) j : ℝ) * u.1 j) = 1-u.1 1
    have hu : (∑ j : Fin 2, u.1 j) = 1 := u.2.2
    rw [Fin.sum_univ_two] at hu
    norm_num [Fin.sum_univ_two]
    linarith only [hu]
  · change p (ktSingularClock ![0,1,0] (ktSingularCoface 1 u)) = x
    rw [ktSingularClock_three_face]
    change p (ktSingularClock ![0,0] u) = x
    rw [ktSingularClock_pair_constant,p.source]
  · change p (ktSingularClock ![0,1,0] (ktSingularCoface 2 u)) = p (ktSingularEdgeClock u)
    rw [ktSingularClock_three_face]
    rfl

/-- Reversal is minus the path modulo actual singular boundaries, using
a genuine triangle even when the endpoints differ. -/
theorem ktSingularPathReversal_is_actual_boundary {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) :
    ktSingularBoundaryTwo X (FreeAbelianGroup.of (ktSingularPathReversalTriangle p) +
      FreeAbelianGroup.of (ktSingularConstant 2 x)) =
      FreeAbelianGroup.of (ktSingularPathEdge p)+FreeAbelianGroup.of (ktSingularPathEdge p.symm) := by
  obtain ⟨f0,f1,f2⟩ := ktSingularPathReversal_faces p
  rw [map_add,ktSingularBoundaryTwo_generator,f0,f1,f2,ktSingularConstantEdge_is_actual_boundary]
  abel

#print axioms ktSingularClock_three_face
#print axioms ktSingularFixedEndpointSquare_is_actual_boundary
#print axioms ktSingularPathReversal_is_actual_boundary

end CannasHarness.Ch17ActualKodairaThurston

