import CannasHarness.Chapter17ActualScalarEuclideanHodgeLaplacian
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.StdBasis

/-! The ordered orthonormal-coordinate Hodge star on the actual
continuous alternating covectors in every degree. Both the wedge
monomials and their relative orientation use actual determinants. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2000000

noncomputable section
open Function Set
open scoped BigOperators

namespace CannasHarness.Ch17HodgeStar
open Ch17ScalarHodge

abbrev CoordSpace (d : ℕ) := Fin d → ℝ
abbrev CoordAlt (d k : ℕ) := (CoordSpace d) [⋀^Fin k]→L[ℝ] ℝ
abbrev CoordSubset (d k : ℕ) := {s : Finset (Fin d) // s.card = k}

def allDegreeDet : (d : ℕ) → CoordAlt d d
  | 0 => {toAlternatingMap := Matrix.detRowAlternating, cont := continuous_id.matrix_det}
  | n+1 => euclideanVolume (n:=n)

theorem allDegreeDet_eval (d : ℕ) (v : Fin d → CoordSpace d) :
    allDegreeDet d v = (Matrix.det v : ℝ) := by
  cases d <;> rfl

variable {d k l : ℕ}

def orderedCoordIndex (s : CoordSubset d k) : Fin k ↪o Fin d :=
  s.val.orderEmbOfFin s.property

theorem orderedCoordIndex_mem (s : CoordSubset d k) (i : Fin k) :
    orderedCoordIndex s i ∈ s.val := s.val.orderEmbOfFin_mem s.property i

theorem orderedCoordIndex_range (s : CoordSubset d k) :
    Set.range (orderedCoordIndex s) = (s.val : Set (Fin d)) :=
  s.val.range_orderEmbOfFin s.property

def orderedCoordFrame (s : CoordSubset d k) (i : Fin k) : CoordSpace d :=
  euclideanAxis (orderedCoordIndex s i)

def coordRead (s : CoordSubset d k) : CoordSpace d →L[ℝ] CoordSpace k :=
  ContinuousLinearMap.pi (fun j : Fin k => ContinuousLinearMap.proj (orderedCoordIndex s j))

/-- Actual wedge of the coordinate covectors of the ordered subset. -/
def coordinateWedge (s : CoordSubset d k) : CoordAlt d k :=
  (allDegreeDet k).compContinuousLinearMap (coordRead s)

theorem coordinateWedge_eval_ordered_frame (s t : CoordSubset d k) :
    coordinateWedge s (orderedCoordFrame t) = if s = t then 1 else 0 := by
  classical
  rw [coordinateWedge,ContinuousAlternatingMap.compContinuousLinearMap_apply,allDegreeDet_eval]
  let A : Matrix (Fin k) (Fin k) ℝ :=
    fun i j => (1 : Matrix (Fin d) (Fin d) ℝ) (orderedCoordIndex t i) (orderedCoordIndex s j)
  change A.det = _
  by_cases hst : s = t
  · rw [if_pos hst]
    have he : A = 1 := by
      ext i j
      change (1 : Matrix (Fin d) (Fin d) ℝ) (orderedCoordIndex t i)
        (orderedCoordIndex s j) = (1 : Matrix (Fin k) (Fin k) ℝ) i j
      rw [hst]
      simp only [Matrix.one_apply,(orderedCoordIndex t).injective.eq_iff]
    rw [he,Matrix.det_one]
  · rw [if_neg hst]
    have ht : ¬t.val ⊆ s.val := by
      intro hsub
      apply hst
      apply Subtype.ext
      exact (Finset.eq_of_subset_of_card_le hsub ((s.property.trans t.property.symm).le)).symm
    obtain ⟨b,hbt,hbs⟩ := Finset.not_subset.mp ht
    have hr : b ∈ Set.range (orderedCoordIndex t) := by rw [orderedCoordIndex_range]; exact hbt
    obtain ⟨i,hi⟩ := hr
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    change (1 : Matrix (Fin d) (Fin d) ℝ) (orderedCoordIndex t i) (orderedCoordIndex s j) = 0
    rw [hi]
    exact Matrix.one_apply_ne (fun hh => hbs (hh.symm ▸ orderedCoordIndex_mem s j))

def complementaryCoords (h : k+l=d) (s : CoordSubset d k) : CoordSubset d l :=
  ⟨s.valᶜ,by rw [Finset.card_compl,Fintype.card_fin,s.property]; omega⟩

theorem complementaryCoords_injective (h : k+l=d) :
    Injective (complementaryCoords h) := by
  intro s t ht
  apply Subtype.ext
  have hv := congrArg Subtype.val ht
  change s.valᶜ = t.valᶜ at hv
  simpa only [compl_compl] using congrArg Compl.compl hv

theorem complementaryCoords_twice (h : k+l=d) (s : CoordSubset d k) :
    complementaryCoords ((Nat.add_comm l k).trans h) (complementaryCoords h s) = s := by
  apply Subtype.ext
  change (s.valᶜ)ᶜ = s.val
  exact compl_compl _

/-- The ordered first block and its actual ordered complement form a
genuine permutation of the complete ordered coordinate frame. -/
def orientedJoinedIndex (h : k+l=d) (s : CoordSubset d k) (t : CoordSubset d l) :
    Fin d → Fin d :=
  Fin.append (orderedCoordIndex s) (orderedCoordIndex t) ∘ Fin.cast h.symm

theorem orientedJoinedIndex_complement_injective
    (h : k+l=d) (s : CoordSubset d k) :
    Injective (orientedJoinedIndex h s (complementaryCoords h s)) := by
  apply Function.Injective.comp _ (Fin.cast_injective h.symm)
  apply Fin.append_injective_iff.mpr
  refine ⟨(orderedCoordIndex s).injective,
    (orderedCoordIndex (complementaryCoords h s)).injective,?_⟩
  intro i j he
  have hj : orderedCoordIndex (complementaryCoords h s) j ∈ s.valᶜ :=
    orderedCoordIndex_mem _ _
  have hi : orderedCoordIndex s i ∈ s.val := orderedCoordIndex_mem _ _
  rw [he] at hi
  exact (Finset.mem_compl.mp hj) hi

def orientedJoinedPerm (h : k+l=d) (s : CoordSubset d k) : Equiv.Perm (Fin d) :=
  Equiv.ofBijective _ (orientedJoinedIndex_complement_injective h s).bijective_of_finite

/-- Orientation read by the actual determinant on the joined frame;
no choice of a parity in lieu of the outward determinant. -/
def orderedComplementOrientation (h : k+l=d) (s : CoordSubset d k) : ℝ :=
  allDegreeDet d (euclideanAxis ∘ orientedJoinedIndex h s (complementaryCoords h s))

theorem orderedComplementOrientation_eq_signed_permutation (h : k+l=d) (s : CoordSubset d k) :
    orderedComplementOrientation h s =
      (((Equiv.Perm.sign (orientedJoinedPerm h s)) : ℤ) : ℝ) := by
  rw [orderedComplementOrientation,allDegreeDet_eval]
  change ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix (orientedJoinedPerm h s) id).det = _
  rw [Matrix.det_permute,Matrix.det_one,mul_one]

theorem orderedComplementOrientation_unit (h : k+l=d) (s : CoordSubset d k) :
    orderedComplementOrientation h s = 1 ∨ orderedComplementOrientation h s = -1 := by
  rw [orderedComplementOrientation_eq_signed_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (orientedJoinedPerm h s)) with he|he
  · left; rw [he]; norm_num
  · right; rw [he]; norm_num

/-- The genuine continuous linear Hodge operator in the standard
oriented orthonormal coordinates, in every complementary degree. -/
def coordinateHodgeStar (h : k+l=d) : CoordAlt d k →L[ℝ] CoordAlt d l :=
  ∑ s : CoordSubset d k, (orderedComplementOrientation h s) •
    (ContinuousAlternatingMap.apply ℝ (CoordSpace d) ℝ (orderedCoordFrame s)).smulRight
      (coordinateWedge (complementaryCoords h s))

theorem coordinateHodgeStar_eval (h : k+l=d) (α : CoordAlt d k)
    (v : Fin l → CoordSpace d) :
    coordinateHodgeStar h α v =
      ∑ s : CoordSubset d k,
        orderedComplementOrientation h s * α (orderedCoordFrame s) *
          coordinateWedge (complementaryCoords h s) v := by
  let E : (CoordAlt d k →L[ℝ] CoordAlt d l) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.apply ℝ (CoordSpace d) ℝ v).comp
      (ContinuousLinearMap.apply ℝ (CoordAlt d l) α)
  let C (s : CoordSubset d k) : CoordAlt d k →L[ℝ] CoordAlt d l :=
    (orderedComplementOrientation h s) •
      (ContinuousAlternatingMap.apply ℝ (CoordSpace d) ℝ (orderedCoordFrame s)).smulRight
        (coordinateWedge (complementaryCoords h s))
  change E (∑ s, C s) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  change ((orderedComplementOrientation h s) •
    (α (orderedCoordFrame s) • coordinateWedge (complementaryCoords h s))) v =
      (orderedComplementOrientation h s * α (orderedCoordFrame s)) *
        coordinateWedge (complementaryCoords h s) v
  rw [smul_smul,ContinuousAlternatingMap.smul_apply,smul_eq_mul]

theorem coordinateHodgeStar_complement_readout (h : k+l=d) (α : CoordAlt d k)
    (s : CoordSubset d k) :
    coordinateHodgeStar h α (orderedCoordFrame (complementaryCoords h s)) =
      orderedComplementOrientation h s * α (orderedCoordFrame s) := by
  rw [coordinateHodgeStar_eval,Finset.sum_eq_single s]
  · rw [coordinateWedge_eval_ordered_frame,if_pos rfl,mul_one]
  · intro t _ hts
    have hn : complementaryCoords h t ≠ complementaryCoords h s :=
      fun ht => hts (complementaryCoords_injective h ht)
    rw [coordinateWedge_eval_ordered_frame,if_neg hn,mul_zero]
  · intro ht
    exact (ht (Finset.mem_univ _)).elim

theorem coordinateHodgeStar_elementary_wedge (h : k+l=d) (s : CoordSubset d k) :
    coordinateHodgeStar h (coordinateWedge s) =
      orderedComplementOrientation h s • coordinateWedge (complementaryCoords h s) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [coordinateHodgeStar_eval,Finset.sum_eq_single s]
  · rw [coordinateWedge_eval_ordered_frame,if_pos rfl,mul_one]
    rfl
  · intro t _ hts
    rw [coordinateWedge_eval_ordered_frame,if_neg (Ne.symm hts),mul_zero,zero_mul]
  · intro ht
    exact (ht (Finset.mem_univ _)).elim

private theorem basisFun_eq_euclideanAxis (j : Fin d) :
    Pi.basisFun ℝ (Fin d) j = euclideanAxis j := by
  ext i
  rw [Pi.basisFun_apply]
  by_cases hji : j = i
  · subst i; simp [euclideanAxis]
  · simp [euclideanAxis,hji,Ne.symm hji]

theorem coordinateAlt_ext_ordered_frame {α β : CoordAlt d k}
    (h : ∀ s : CoordSubset d k, α (orderedCoordFrame s) = β (orderedCoordFrame s)) :
    α = β := by
  apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin k => Pi.basisFun ℝ (Fin d))
  intro w
  have he : (fun i => (Pi.basisFun ℝ (Fin d)) (w i)) = (euclideanAxis ∘ w) := by
    funext i
    exact basisFun_eq_euclideanAxis (w i)
  change α (fun i => (Pi.basisFun ℝ (Fin d)) (w i)) =
    β (fun i => (Pi.basisFun ℝ (Fin d)) (w i))
  rw [he]
  by_cases hw : Injective w
  · let s : CoordSubset d k := ⟨Finset.univ.image w,by
        rw [Finset.card_image_of_injective _ hw,Finset.card_univ,Fintype.card_fin]⟩
    let e : Fin k ≃ s.val := (s.val.orderIsoOfFin s.property).toEquiv
    let p : Fin k → s.val := fun i => ⟨w i,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hp : Function.Injective p := fun i j h => hw (congrArg Subtype.val h)
    let σ : Equiv.Perm (Fin k) :=
      Equiv.ofBijective (e.symm ∘ p) (e.symm.injective.comp hp).bijective_of_finite
    have ht : orderedCoordFrame s ∘ σ = euclideanAxis ∘ w := by
      funext i
      change euclideanAxis ((e (e.symm (p i))).val) = euclideanAxis (w i)
      rw [e.apply_symm_apply]
    rw [← ht]
    calc
      _ = (Equiv.Perm.sign σ) • α (orderedCoordFrame s) :=
        α.toAlternatingMap.map_perm (orderedCoordFrame s) σ
      _ = (Equiv.Perm.sign σ) • β (orderedCoordFrame s) := congrArg _ (h s)
      _ = _ := (β.toAlternatingMap.map_perm (orderedCoordFrame s) σ).symm
  · obtain ⟨i,j,hij,hn⟩ : ∃ i j, w i = w j ∧ i ≠ j := by
      by_contra hc
      apply hw
      intro i j heq
      by_contra hne
      exact hc ⟨i,j,heq,hne⟩
    have hh : (euclideanAxis ∘ w) i = (euclideanAxis ∘ w) j := congrArg euclideanAxis hij
    rw [α.map_eq_zero_of_eq _ hh hn,β.map_eq_zero_of_eq _ hh hn]

/-- Exact spanning by the genuine elementary wedges, with the
coefficients of the original continuous alternating form. -/
theorem coordinateWedge_basis_expansion (α : CoordAlt d k) :
    (∑ s : CoordSubset d k, α (orderedCoordFrame s) • coordinateWedge s) = α := by
  apply coordinateAlt_ext_ordered_frame
  intro t
  rw [ContinuousAlternatingMap.sum_apply,Finset.sum_eq_single t]
  · rw [ContinuousAlternatingMap.smul_apply,coordinateWedge_eval_ordered_frame,if_pos rfl,
      smul_eq_mul,mul_one]
  · intro s _ hst
    rw [ContinuousAlternatingMap.smul_apply,coordinateWedge_eval_ordered_frame,if_neg hst,smul_zero]
  · intro ht
    exact (ht (Finset.mem_univ _)).elim

#print axioms allDegreeDet_eval
#print axioms orderedCoordIndex_range
#print axioms coordinateWedge_eval_ordered_frame
#print axioms complementaryCoords_injective
#print axioms complementaryCoords_twice
#print axioms orientedJoinedIndex_complement_injective
#print axioms orderedComplementOrientation_eq_signed_permutation
#print axioms orderedComplementOrientation_unit
#print axioms coordinateHodgeStar_complement_readout
#print axioms coordinateHodgeStar_elementary_wedge
#print axioms coordinateAlt_ext_ordered_frame
#print axioms coordinateWedge_basis_expansion
end CannasHarness.Ch17HodgeStar
