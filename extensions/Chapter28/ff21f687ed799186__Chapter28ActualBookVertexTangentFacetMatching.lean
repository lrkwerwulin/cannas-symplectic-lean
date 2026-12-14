import CannasHarness.Chapter28ActualBookVertexDirectionCone

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12500000
noncomputable section

open Set Function Module
namespace CannasHarness.Chapter28ActualBookVertexTangentFacetMatching
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookVertexDirectionCone

variable {n : ℕ} {F : Type}
local notation "K" => Fin n
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)

theorem actualBookOutwardBasis_unitReadout (B : Basis K ℤ Z) (i : K) :
    HasUnitReadout (actualIntegerOutwardBasis B i) := by
  refine ⟨-(B i),?_⟩
  have hs := actualIntegerOutwardBasis_pairing B i i
  rw [if_pos rfl] at hs
  calc
    _ = -(∑ k : K, actualIntegerOutwardBasis B i k * B i k) := by
      simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
    _ = 1 := by rw [hs,neg_neg]

/-- Each canonical dual ray has a genuine strict violation point
in the actual ambient book dual, and all the other inequalities
there are equalities. No primitive or independence clause is assumed. -/
def actualBookEdgeDirectionPresentation (B : Basis K ℤ Z) :
    ActualPrimitiveFacetPresentation K K (actualBookEdgeDirectionCone B) where
  indices := Finset.univ
  rows := actualIntegerOutwardBasis B
  bounds := fun _ ↦ 0
  carrier := rfl
  witness := by
    intro i _
    refine ⟨-(actualBookIntegralEdgeCovector B i),?_,?_⟩
    · change 0 < -actualBookIntegralEdgeCovector B i
        (actualIntegerVectorCast (actualIntegerOutwardBasis B i))
      rw [actualBookIntegralEdge_outward_pairing,if_pos rfl,neg_neg]
      norm_num
    · intro j _ hj
      change -actualBookIntegralEdgeCovector B i
        (actualIntegerVectorCast (actualIntegerOutwardBasis B j)) ≤ 0
      rw [actualBookIntegralEdge_outward_pairing,if_neg (Ne.symm hj),neg_zero,neg_zero]
  unitReadout := fun i _ ↦ actualBookOutwardBasis_unitReadout B i

theorem actualBookEdgeDirectionPresentation_strict (B : Basis K ℤ Z) :
    ∃ x : V, ∀ i ∈ (actualBookEdgeDirectionPresentation B).indices,
      x (realRow ((actualBookEdgeDirectionPresentation B).rows i)) <
        (actualBookEdgeDirectionPresentation B).bounds i := by
  classical
  refine ⟨∑ j : K, actualBookIntegralEdgeCovector B j,?_⟩
  intro i _
  change (∑ j : K, actualBookIntegralEdgeCovector B j)
      (actualIntegerVectorCast (actualIntegerOutwardBasis B i)) < 0
  simp only [sum_apply]
  simp_rw [actualBookIntegralEdge_outward_pairing]
  have h : (∑ j : K, -(if j = i then (1 : ℝ) else 0)) = -1 := by simp
  rw [h]
  norm_num

/-- Every original irredundance witness gives the literal
violation witness for its active direction row by subtracting the
same center. Rows are not reselected or weakened. -/
def actualBookActiveDirectionPresentation {bookQ : Set V} (A : ActualPrimitiveFacetPresentation K F bookQ)
    (q : V) (D : Set V) (hD : D = actualBookActiveDirectionCone A q) :
    ActualPrimitiveFacetPresentation K F D where
  indices := actualBookActiveRows A q
  rows := A.rows
  bounds := fun _ ↦ 0
  carrier := hD
  witness := by
    intro f hf
    obtain ⟨hfA,hfTight⟩ := (mem_actualBookActiveRows A q f).mp hf
    obtain ⟨y,hy,hOther⟩ := A.witness f hfA
    refine ⟨y-q,?_,?_⟩
    · change 0 < y (realRow (A.rows f)) - q (realRow (A.rows f))
      rw [hfTight]
      exact sub_pos.mpr hy
    · intro j hj hji
      obtain ⟨hjA,hjTight⟩ := (mem_actualBookActiveRows A q j).mp hj
      change y (realRow (A.rows j)) - q (realRow (A.rows j)) ≤ 0
      rw [hjTight]
      exact sub_nonpos.mpr (hOther j hjA hji)
  unitReadout := fun f hf ↦ A.unitReadout f ((mem_actualBookActiveRows A q f).mp hf).1

/-- Apply the actual primitive irredundant presentation permutation
to the two proven equal direction carriers. The resulting bijection
contains every active ORIGINAL row, with the precise original
height and unchanged signed primitive integral vector. -/
theorem actualBookVertex_primitiveActiveLabels {bookQ : Set V} (A : ActualPrimitiveFacetPresentation K F bookQ)
    (q : V) (hq : q ∈ bookQ) (B : Basis K ℤ Z) (U : Set V) (hU : IsOpen U) (hqU : q ∈ U)
    (hGerm : ∀ x ∈ U, x ∈ bookQ ↔ ∀ i : K,
      x (realRow (actualIntegerOutwardBasis B i)) ≤ q (realRow (actualIntegerOutwardBasis B i))) :
    ∃ e : K ≃ ↥(actualBookActiveRows A q), ∀ i : K,
      A.rows (e i).val = actualIntegerOutwardBasis B i ∧
      A.bounds (e i).val = q (realRow (actualIntegerOutwardBasis B i)) := by
  let D := actualBookEdgeDirectionCone B
  have hCone : D = actualBookActiveDirectionCone A q :=
    (actualBookActiveDirectionCone_eq_edgeCone A q hq B U hU hqU hGerm).symm
  let L := actualBookEdgeDirectionPresentation B
  let M := actualBookActiveDirectionPresentation A q D hCone
  obtain ⟨x,hx⟩ := actualBookEdgeDirectionPresentation_strict B
  obtain ⟨e,he⟩ := actualPrimitiveFacetPresentations_exact_reindex L M x hx
  let e₀ : K ≃ ↥(Finset.univ : Finset K) :=
    { toFun := fun i ↦ ⟨i,Finset.mem_univ i⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let g : K ≃ ↥(actualBookActiveRows A q) := e₀.trans e
  refine ⟨g,fun i ↦ ?_⟩
  have hn : actualIntegerOutwardBasis B i = A.rows (g i).val :=
    congrArg Prod.fst (he (e₀ i))
  have ht := ((mem_actualBookActiveRows A q (g i).val).mp (g i).property).2
  refine ⟨hn.symm,?_⟩
  rw [hn]
  exact ht.symm

#print axioms actualBookOutwardBasis_unitReadout
#print axioms actualBookEdgeDirectionPresentation_strict
#print axioms actualBookActiveDirectionPresentation
#print axioms actualBookVertex_primitiveActiveLabels
end CannasHarness.Chapter28ActualBookVertexTangentFacetMatching
