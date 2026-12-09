import CannasHarness.CodexAIGCChapter30CircleFixedCoverTotalH2Neg
import CannasHarness.CodexAIGCChapter30CircleTotalRefinement

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]
  {U : ι → Set B} {V : κ → Set B}

/-- Native abelian group on actual fixed-cover total degree-two cohomology. -/
instance fixedCoverTotalH2AddCommGroup (hU : ∀ i, IsOpen (U i)) :
    AddCommGroup (FixedCoverTotalH2 (E := E) hU) := by
  letI : Add (FixedCoverTotalH2 (E := E) hU) := ⟨fixedCoverTotalH2Add hU⟩
  letI : Zero (FixedCoverTotalH2 (E := E) hU) := ⟨fixedCoverTotalH2Zero hU⟩
  letI : Neg (FixedCoverTotalH2 (E := E) hU) := ⟨fixedCoverTotalH2Neg hU⟩
  exact
    { add := fixedCoverTotalH2Add hU
      zero := fixedCoverTotalH2Zero hU
      neg := fixedCoverTotalH2Neg hU
      add_assoc := fixedCoverTotalH2Add_assoc hU
      zero_add := fixedCoverTotalH2Zero_add hU
      add_zero := fixedCoverTotalH2Add_zero hU
      neg_add_cancel := fixedCoverTotalH2Neg_add hU
      add_comm := fixedCoverTotalH2Add_comm hU
      nsmul := nsmulRec
      zsmul := zsmulRec }

theorem fixedCoverTotalH2_add_mk (hU : ∀ i, IsOpen (U i))
    (a b : {z : TotalTwo (E := E) U // z.IsClosed hU}) :
    Quotient.mk (totalTwoSetoid (E := E) hU) a +
      Quotient.mk (totalTwoSetoid (E := E) hU) b =
      Quotient.mk (totalTwoSetoid (E := E) hU) ⟨a.val.add b.val,a.property.add b.property⟩ :=
  rfl

theorem fixedCoverTotalH2_zero_eq (hU : ∀ i, IsOpen (U i)) :
    (0 : FixedCoverTotalH2 (E := E) hU) =
      Quotient.mk (totalTwoSetoid (E := E) hU)
        ⟨totalD1 hU TotalOne.zero,totalD2_totalD1_zero hU TotalOne.zero⟩ :=
  rfl

theorem fixedCoverTotalH2_neg_mk (hU : ∀ i, IsOpen (U i))
    (a : {z : TotalTwo (E := E) U // z.IsClosed hU}) :
    -(Quotient.mk (totalTwoSetoid (E := E) hU) a) =
      Quotient.mk (totalTwoSetoid (E := E) hU) ⟨a.val.nativeNeg hU,
        TotalTwo.IsClosed.difference (totalD2_totalD1_zero hU TotalOne.zero) a.property⟩ :=
  rfl

namespace CechRefinement
variable (r : CechRefinement U V)
  (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))

theorem totalH2_add (a b : FixedCoverTotalH2 (E := E) hU) :
    r.totalH2 hU hV (a + b) = r.totalH2 hU hV a + r.totalH2 hU hV b := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b => rfl

theorem totalH2_zero :
    r.totalH2 hU hV (0 : FixedCoverTotalH2 (E := E) hU) = 0 := by
  have hz : r.totalOne (E := E) TotalOne.zero = TotalOne.zero := rfl
  change Quotient.mk (totalTwoSetoid (E := E) hV)
    ⟨r.totalTwo (totalD1 hU TotalOne.zero),r.totalTwo_closed (totalD2_totalD1_zero hU TotalOne.zero)⟩ =
    Quotient.mk (totalTwoSetoid (E := E) hV)
      ⟨totalD1 hV TotalOne.zero,totalD2_totalD1_zero hV TotalOne.zero⟩
  apply congrArg (Quotient.mk (totalTwoSetoid (E := E) hV))
  apply Subtype.ext
  change r.totalTwo (totalD1 hU TotalOne.zero) = totalD1 hV TotalOne.zero
  rw [← r.totalD1_comm hU hV, hz]

/-- Actual refinement packaged as an additive homomorphism. -/
def totalH2AddHom :
    FixedCoverTotalH2 (E := E) hU →+ FixedCoverTotalH2 (E := E) hV where
  toFun := r.totalH2 hU hV
  map_zero' := r.totalH2_zero hU hV
  map_add' := r.totalH2_add hU hV

theorem totalH2_neg (a : FixedCoverTotalH2 (E := E) hU) :
    r.totalH2 hU hV (-a) = -r.totalH2 hU hV a :=
  map_neg (r.totalH2AddHom hU hV) a

end CechRefinement

#print axioms fixedCoverTotalH2AddCommGroup
#print axioms fixedCoverTotalH2_add_mk
#print axioms fixedCoverTotalH2_zero_eq
#print axioms fixedCoverTotalH2_neg_mk
#print axioms CechRefinement.totalH2AddHom
#print axioms CechRefinement.totalH2_add
#print axioms CechRefinement.totalH2_neg
end CannasHarness.Smooth.Ch30Chern
