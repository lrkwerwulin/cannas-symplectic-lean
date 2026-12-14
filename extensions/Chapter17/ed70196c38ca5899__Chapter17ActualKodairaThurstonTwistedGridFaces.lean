import CannasHarness.Chapter17ActualKodairaThurstonComplexDeck
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Tactic.FieldSimp

/-! Actual printed deck identifications in the real coordinates
(Re ζ, Im ζ, Re η, Im η) of the same complex cover. On the first pair
of faces, the genuine shear and half-turn induce a finite permutation.
The exact sums are orientation-correct for any deck-invariant
continuous alternating three-covector field. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

noncomputable section
open Function
open scoped BigOperators

namespace CannasHarness.Ch17ActualKodairaThurston

def ktGridEvenSize (k : ℕ) : ℕ := 2 * (k+1)

theorem ktGridEvenSize_pos (k : ℕ) : 0 < ktGridEvenSize k := by
  unfold ktGridEvenSize
  omega

instance ktGridEvenSize_neZero (k : ℕ) : NeZero (ktGridEvenSize k) :=
  ⟨(ktGridEvenSize_pos k).ne'⟩

def ktGridMeshNode {n : ℕ} (i : Fin n) : ℝ := (i.val : ℝ)/(n : ℝ)

def ktGridHalfIndex (k : ℕ) : Fin (ktGridEvenSize k) :=
  ⟨k+1,by unfold ktGridEvenSize; omega⟩

theorem ktGridHalfIndex_node (k : ℕ) : ktGridMeshNode (ktGridHalfIndex k) = (1/2 : ℝ) := by
  have hk : (0 : ℝ) < (k:ℝ)+1 := by positivity
  simp [ktGridMeshNode,ktGridHalfIndex,ktGridEvenSize]
  field_simp

theorem ktGridMeshNode_add_carry {n : ℕ} [NeZero n] (i j : Fin n) :
    ktGridMeshNode i + ktGridMeshNode j =
      ktGridMeshNode (i+j) + (((i.val+j.val)/n : ℕ) : ℝ) := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have prime : (((i.val+j.val)%n : ℕ) : ℝ) +
      (n:ℝ) * (((i.val+j.val)/n : ℕ) : ℝ) = (i.val:ℝ)+(j.val:ℝ) := by
    exact_mod_cast Nat.mod_add_div (i.val+j.val) n
  rw [ktGridMeshNode,ktGridMeshNode,ktGridMeshNode,Fin.val_add,← add_div]
  apply (div_eq_iff hn).2
  rw [add_mul,div_mul_cancel₀ _ hn]
  linarith only [prime]

abbrev KTGridIndex3 (n : ℕ) := Fin n × Fin n × Fin n

def ktGridTwistedPermutation (k : ℕ) :
    KTGridIndex3 (ktGridEvenSize k) ≃ KTGridIndex3 (ktGridEvenSize k) where
  toFun i := (i.1,i.2.1+i.1,i.2.2+ktGridHalfIndex k)
  invFun i := (i.1,i.2.1-i.1,i.2.2-ktGridHalfIndex k)
  left_inv := by rintro ⟨i,j,l⟩; simp
  right_inv := by rintro ⟨i,j,l⟩; simp

def ktGridComplexPoint (a b c d : ℝ) : KTComplex := (⟨a,b⟩,⟨c,d⟩)

def ktGridFacePoint {n : ℕ} (q : Fin 4) (s : ℝ) (i : KTGridIndex3 n) : KTComplex :=
  match q.val with
  | 0 => ktGridComplexPoint s (ktGridMeshNode i.1) (ktGridMeshNode i.2.1) (ktGridMeshNode i.2.2)
  | 1 => ktGridComplexPoint (ktGridMeshNode i.1) s (ktGridMeshNode i.2.1) (ktGridMeshNode i.2.2)
  | 2 => ktGridComplexPoint (ktGridMeshNode i.1) (ktGridMeshNode i.2.1) s (ktGridMeshNode i.2.2)
  | _ => ktGridComplexPoint (ktGridMeshNode i.1) (ktGridMeshNode i.2.1) (ktGridMeshNode i.2.2) s

def ktGridBasis (q : Fin 4) : KTComplex :=
  ![(1,0),(Complex.I,0),(0,1),(0,Complex.I)] q

def ktGridFaceBasis (q : Fin 4) : Fin 3 → KTComplex :=
  Fin.removeNth q ktGridBasis

def ktGridDeckInvariant (n : ℕ)
    (β : KTComplex → (KTComplex [⋀^Fin n]→L[ℝ] ℝ)) : Prop :=
  ∀ (g : Coordinates) (w : KTComplex),
    (β (ktComplexDeck g w)).compContinuousLinearMap
      ((ktComplexDeckLinear g).restrictScalars ℝ) = β w

def ktGridTwist : Coordinates := ⟨0,0,0,1⟩

/-- Actual first face identification, including both integer carries.
The inverse/positive choice for the half-turn is only modulo the same
genuine imaginary-η unit translation. -/
theorem ktGrid_actual_twisted_face_pair (k : ℕ) (i : KTGridIndex3 (ktGridEvenSize k)) :
    ∃ h : Coordinates, h.d = 0 ∧
      ktComplexDeck ktGridTwist (ktGridFacePoint 0 0 i) =
        ktComplexDeck h (ktGridFacePoint 0 1 (ktGridTwistedPermutation k i)) := by
  let n := ktGridEvenSize k
  let j : ℕ := (i.2.1.val+i.1.val)/n
  let l : ℕ := (i.2.2.val+(ktGridHalfIndex k).val)/n
  refine ⟨⟨(l:ℤ)-1,(j:ℤ),0,0⟩,rfl,?_⟩
  have hj := ktGridMeshNode_add_carry i.2.1 i.1
  have hl := ktGridMeshNode_add_carry i.2.2 (ktGridHalfIndex k)
  rw [ktGridHalfIndex_node] at hl
  change ktGridMeshNode i.2.1 + ktGridMeshNode i.1 = ktGridMeshNode (i.2.1+i.1) + (j:ℝ) at hj
  change ktGridMeshNode i.2.2 + 1/2 = ktGridMeshNode (i.2.2+ktGridHalfIndex k) + (l:ℝ) at hl
  apply Prod.ext
  · apply Complex.ext <;>
      norm_num [ktGridTwist,ktGridFacePoint,ktGridComplexPoint,ktComplexDeck,ktGridTwistedPermutation]
  · apply Complex.ext <;>
      norm_num [ktGridTwist,ktGridFacePoint,ktGridComplexPoint,ktComplexDeck,ktGridTwistedPermutation,
        Complex.mul_re,Complex.mul_im]
    · linarith only [hj]
    · linarith only [hl]

theorem ktGrid_deck_linear_translation (g : Coordinates) (hg : g.d = 0) (v : KTComplex) :
    ktComplexDeckLinear g v = v := by
  rw [ktComplexDeckLinear_apply,hg]
  simp

theorem ktGrid_twisted_face_linear_image :
    (fun t => ktComplexDeckLinear ktGridTwist (ktGridFaceBasis 0 t)) =
      ![ktGridBasis 1+ktGridBasis 2,ktGridBasis 2,ktGridBasis 3] := by
  funext t
  fin_cases t <;>
    simp [ktGridFaceBasis,Fin.removeNth,ktGridBasis,ktGridTwist,ktComplexDeckLinear_apply]

theorem ktGrid_twisted_face_alternating
    (β : KTComplex [⋀^Fin 3]→L[ℝ] ℝ) :
    β (fun t => ktComplexDeckLinear ktGridTwist (ktGridFaceBasis 0 t)) =
      β (ktGridFaceBasis 0) := by
  rw [ktGrid_twisted_face_linear_image]
  let T : Fin 3 → KTComplex := ![ktGridBasis 1,ktGridBasis 2,ktGridBasis 3]
  have hT : T = ktGridFaceBasis 0 := by
    funext t
    fin_cases t <;> rfl
  have hL : ![ktGridBasis 1+ktGridBasis 2,ktGridBasis 2,ktGridBasis 3] =
      Function.update T 0 (ktGridBasis 1+ktGridBasis 2) := by
    funext t
    fin_cases t <;> simp [T,Function.update]
  have hA : Function.update T 0 (ktGridBasis 1) = T := by
    funext t
    fin_cases t <;> simp [T,Function.update]
  have hB : β (Function.update T 0 (ktGridBasis 2)) = 0 := by
    apply β.map_eq_zero_of_eq _ (i:=0) (j:=1) _ (by decide)
    simp [T,Function.update]
  rw [hL,β.map_update_add,hA,hB,add_zero,hT]

private theorem ktGrid_invariant_translation (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ))
    (hβ : ktGridDeckInvariant 3 β) (g : Coordinates) (hg : g.d = 0)
    (w : KTComplex) (a : Fin 3 → KTComplex) :
    β (ktComplexDeck g w) a = β w a := by
  have h := congrArg (fun f : KTComplex [⋀^Fin 3]→L[ℝ] ℝ => f a) (hβ g w)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h
  change β (ktComplexDeck g w) (fun t => ktComplexDeckLinear g (a t)) = β w a at h
  simpa only [ktGrid_deck_linear_translation g hg] using h

theorem ktGrid_actual_twisted_face_value
    (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ)) (hβ : ktGridDeckInvariant 3 β)
    (k : ℕ) (i : KTGridIndex3 (ktGridEvenSize k)) :
    β (ktGridFacePoint 0 1 (ktGridTwistedPermutation k i)) (ktGridFaceBasis 0) =
      β (ktGridFacePoint 0 0 i) (ktGridFaceBasis 0) := by
  obtain ⟨g,hg,heq⟩ := ktGrid_actual_twisted_face_pair k i
  have h := congrArg (fun f : KTComplex [⋀^Fin 3]→L[ℝ] ℝ => f (ktGridFaceBasis 0))
    (hβ ktGridTwist (ktGridFacePoint 0 0 i))
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h
  change β (ktComplexDeck ktGridTwist (ktGridFacePoint 0 0 i))
    (fun t => ktComplexDeckLinear ktGridTwist (ktGridFaceBasis 0 t)) =
      β (ktGridFacePoint 0 0 i) (ktGridFaceBasis 0) at h
  rw [ktGrid_twisted_face_alternating,heq,ktGrid_invariant_translation β hβ g hg] at h
  exact h

private theorem ktGrid_actual_ordinary_face_pair {n : ℕ} (q : Fin 4) (hq : q ≠ 0)
    (i : KTGridIndex3 n) :
    ∃ g : Coordinates, g.d = 0 ∧
      ktComplexDeck g (ktGridFacePoint q 0 i) = ktGridFacePoint q 1 i := by
  fin_cases q
  · exact (hq rfl).elim
  · refine ⟨⟨0,0,1,0⟩,rfl,?_⟩
    apply Prod.ext <;> apply Complex.ext <;> norm_num [ktComplexDeck,ktGridFacePoint,ktGridComplexPoint]
  · refine ⟨⟨0,1,0,0⟩,rfl,?_⟩
    apply Prod.ext <;> apply Complex.ext <;> norm_num [ktComplexDeck,ktGridFacePoint,ktGridComplexPoint]
  · refine ⟨⟨1,0,0,0⟩,rfl,?_⟩
    apply Prod.ext <;> apply Complex.ext <;> norm_num [ktComplexDeck,ktGridFacePoint,ktGridComplexPoint]

/-- Each exact upper-grid sum equals the corresponding lower-grid sum.
The first equality reindexes by the true twisted face permutation.
No inferred affine identity is used for the tangential frame. -/
theorem ktGrid_actual_face_sums_cancel
    (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ)) (hβ : ktGridDeckInvariant 3 β)
    (k : ℕ) (q : Fin 4) :
    (∑ i : KTGridIndex3 (ktGridEvenSize k), β (ktGridFacePoint q 1 i) (ktGridFaceBasis q)) =
      ∑ i : KTGridIndex3 (ktGridEvenSize k), β (ktGridFacePoint q 0 i) (ktGridFaceBasis q) := by
  by_cases hq : q = 0
  · subst q
    calc
      _ = ∑ i : KTGridIndex3 (ktGridEvenSize k),
          β (ktGridFacePoint 0 1 (ktGridTwistedPermutation k i)) (ktGridFaceBasis 0) :=
        ((ktGridTwistedPermutation k).sum_comp (fun i => β (ktGridFacePoint 0 1 i) (ktGridFaceBasis 0))).symm
      _ = _ := Finset.sum_congr rfl fun i _ => ktGrid_actual_twisted_face_value β hβ k i
  · apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨g,hg,heq⟩ := ktGrid_actual_ordinary_face_pair q hq i
    rw [← heq,ktGrid_invariant_translation β hβ g hg]

#print axioms ktGridMeshNode_add_carry
#print axioms ktGrid_actual_twisted_face_pair
#print axioms ktGrid_twisted_face_linear_image
#print axioms ktGrid_twisted_face_alternating
#print axioms ktGrid_actual_twisted_face_value
#print axioms ktGrid_actual_face_sums_cancel

end CannasHarness.Ch17ActualKodairaThurston
