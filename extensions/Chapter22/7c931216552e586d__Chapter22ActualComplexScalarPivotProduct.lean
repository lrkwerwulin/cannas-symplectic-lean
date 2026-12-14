import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
Cannas da Silva §22.2, PDF143:b011 to PDF144:b003 (printed 135–136).
The actual original scalar action on the nonzero-pivot opens of the
homogeneous total space has the expected complex-smooth product
coordinates. This does not rebuild the topology or atlas of projective space.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace CannasHarness.Chapter22ActualComplexScalarPivotProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => ι → ℂ
local notation "CJ" => 𝓘(ℂ, ℂ)

abbrev PivotResidual (i : ι) := {j : ι // j ≠ i} → ℂ

/-- The actual nonzero complex scalars, with the original open-subset atlas. -/
def nonzeroScalarOpen : Opens ℂ :=
  ⟨{z | z ≠ 0}, (isClosed_singleton : IsClosed ({0} : Set ℂ)).isOpen_compl⟩

/-- The literal open subset of actual homogeneous vectors having nonzero coordinate i. -/
def pivotVectorOpen (i : ι) : Opens V :=
  ⟨{v | v i ≠ 0}, (isClosed_eq (continuous_apply i) continuous_const).isOpen_compl⟩

def pivotCoordinate (i : ι) (v : pivotVectorOpen i) : nonzeroScalarOpen :=
  ⟨v.val i,v.property⟩

def residualCoordinates (i : ι) (v : V) : PivotResidual i :=
  fun j => v j.val / v i

def pivotOneVector (i : ι) (w : PivotResidual i) : V :=
  fun j => if h : j = i then 1 else w ⟨j,h⟩

omit [Fintype ι] in
@[simp] theorem pivotOneVector_pivot (i : ι) (w : PivotResidual i) :
    pivotOneVector i w i = 1 := by
  simp [pivotOneVector]

omit [Fintype ι] in
@[simp] theorem pivotOneVector_other (i : ι) (w : PivotResidual i) (j : {j : ι // j ≠ i}) :
    pivotOneVector i w j.val = w j := by
  simp [pivotOneVector,j.property]

def splitPivotVector (i : ι) (v : pivotVectorOpen i) : nonzeroScalarOpen × PivotResidual i :=
  (pivotCoordinate i v,residualCoordinates i v.val)

/-- Reconstruct the original vector via the actual scalar multiple of
the affine section. -/
def joinPivotVector (i : ι) (p : nonzeroScalarOpen × PivotResidual i) : pivotVectorOpen i :=
  ⟨p.1.val • pivotOneVector i p.2,by
    change p.1.val * pivotOneVector i p.2 i ≠ 0
    rw [pivotOneVector_pivot,mul_one]
    exact p.1.property⟩

omit [Fintype ι] in
theorem join_split_orig (i : ι) : LeftInverse (joinPivotVector i) (splitPivotVector i) := by
  intro v
  apply Subtype.ext
  funext j
  change v.val i * pivotOneVector i (residualCoordinates i v.val) j = v.val j
  by_cases h : j = i
  · subst j
    rw [pivotOneVector_pivot,mul_one]
  · rw [show pivotOneVector i (residualCoordinates i v.val) j = v.val j / v.val i from
        pivotOneVector_other i _ ⟨j,h⟩,mul_comm,div_mul_cancel₀ _ v.property]

omit [Fintype ι] in
theorem split_join_orig (i : ι) : RightInverse (joinPivotVector i) (splitPivotVector i) := by
  rintro ⟨a,w⟩
  apply Prod.ext
  · apply Subtype.ext
    change a.val * pivotOneVector i w i = a.val
    rw [pivotOneVector_pivot,mul_one]
  · funext j
    change (a.val * pivotOneVector i w j.val) / (a.val * pivotOneVector i w i) = w j
    rw [pivotOneVector_pivot,pivotOneVector_other,mul_one,mul_div_cancel_left₀ _ a.property]

theorem pivotOneVector_contDiff (i : ι) : ContDiff ℂ ∞ (pivotOneVector i) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : j = i
  · simp only [pivotOneVector,h,dif_pos]
    exact contDiff_const
  · have he : (fun w : PivotResidual i => pivotOneVector i w j) =
        (fun w : PivotResidual i => w (⟨j,h⟩ : {k : ι // k ≠ i})) := by
      funext w
      exact pivotOneVector_other i w ⟨j,h⟩
    rw [he]
    exact contDiff_apply ℂ ℂ (⟨j,h⟩ : {k : ι // k ≠ i})

theorem residualCoordinates_contDiffAt (i : ι) {v : V} (hv : v i ≠ 0) :
    ContDiffAt ℂ ∞ (residualCoordinates i) v := by
  apply contDiffAt_pi.mpr
  intro j
  exact (contDiffAt_apply ℂ ℂ j.val v).div (contDiffAt_apply ℂ ℂ i v) hv

omit [DecidableEq ι] in
private theorem pivotCoordinate_contMDiff (i : ι) :
    ContMDiff 𝓘(ℂ,V) CJ ∞ (pivotCoordinate i) := by
  apply (ContMDiff.subtypeVal_comp_iff (I := 𝓘(ℂ,V)) (I' := CJ)
    nonzeroScalarOpen (pivotCoordinate i)).mp
  have hval : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ∞
      (Subtype.val : pivotVectorOpen i → V) := contMDiff_subtype_val
  exact (contDiff_apply ℂ ℂ i).contMDiff.comp hval

private theorem residualOnPivot_contMDiff (i : ι) :
    ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,PivotResidual i) ∞ (fun v : pivotVectorOpen i => residualCoordinates i v.val) := by
  intro v
  have hval : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) ∞
      (Subtype.val : pivotVectorOpen i → V) v := contMDiff_subtype_val.contMDiffAt
  exact (residualCoordinates_contDiffAt i v.property).comp_contMDiffAt hval

theorem splitPivotVector_contMDiff (i : ι) :
    ContMDiff 𝓘(ℂ,V) ((CJ).prod 𝓘(ℂ,PivotResidual i)) ∞ (splitPivotVector i) :=
  (pivotCoordinate_contMDiff i).prodMk (residualOnPivot_contMDiff i)

theorem joinPivotVector_contMDiff (i : ι) :
    ContMDiff ((CJ).prod 𝓘(ℂ,PivotResidual i)) 𝓘(ℂ,V) ∞ (joinPivotVector i) := by
  apply (ContMDiff.subtypeVal_comp_iff (I := (CJ).prod 𝓘(ℂ,PivotResidual i)) (I' := 𝓘(ℂ,V))
    (pivotVectorOpen i) (joinPivotVector i)).mp
  have hval : ContMDiff CJ CJ ∞ (Subtype.val : nonzeroScalarOpen → ℂ) := contMDiff_subtype_val
  have hp : ContMDiff ((CJ).prod 𝓘(ℂ,PivotResidual i)) 𝓘(ℂ,ℂ × PivotResidual i) ∞
      (fun p : nonzeroScalarOpen × PivotResidual i => (p.1.val,p.2)) :=
    (hval.comp contMDiff_fst).prodMk_space contMDiff_snd
  have h : ContDiff ℂ ∞ (fun q : ℂ × PivotResidual i => q.1 • pivotOneVector i q.2) :=
    contDiff_fst.smul ((pivotOneVector_contDiff i).comp contDiff_snd)
  exact h.comp_contMDiff hp

/-- Genuine complex-smooth coordinates on the total pivot-open set. -/
def actualComplexPivotDiffeomorph (i : ι) :
    pivotVectorOpen i ≃ₘ⟮𝓘(ℂ,V),(CJ).prod 𝓘(ℂ,PivotResidual i)⟯
      (nonzeroScalarOpen × PivotResidual i) where
  toEquiv := ⟨splitPivotVector i,joinPivotVector i,join_split_orig i,split_join_orig i⟩
  contMDiff_toFun := splitPivotVector_contMDiff i
  contMDiff_invFun := joinPivotVector_contMDiff i

theorem actualComplexPivotDiffeomorph_apply (i : ι) (v : pivotVectorOpen i) :
    actualComplexPivotDiffeomorph i v = (pivotCoordinate i v,residualCoordinates i v.val) := rfl

theorem actualComplexPivotDiffeomorph_symm_apply (i : ι)
    (p : nonzeroScalarOpen × PivotResidual i) :
    ((actualComplexPivotDiffeomorph i).symm p).val = p.1.val • pivotOneVector i p.2 := rfl

/-- The action on the same open subset uses the actual unit scalar. -/
def unitOnPivot (i : ι) (a : ℂˣ) (v : pivotVectorOpen i) : pivotVectorOpen i :=
  ⟨(a : ℂ) • v.val,by
    change (a : ℂ) * v.val i ≠ 0
    exact mul_ne_zero a.ne_zero v.property⟩

def unitOnNonzeroScalar (a : ℂˣ) (z : nonzeroScalarOpen) : nonzeroScalarOpen :=
  ⟨(a : ℂ)*z.val,mul_ne_zero a.ne_zero z.property⟩

theorem actualComplexPivotDiffeomorph_equivariant (i : ι) (a : ℂˣ)
    (v : pivotVectorOpen i) :
    actualComplexPivotDiffeomorph i (unitOnPivot i a v) =
      (unitOnNonzeroScalar a (actualComplexPivotDiffeomorph i v).1,
        (actualComplexPivotDiffeomorph i v).2) := by
  apply Prod.ext
  · rfl
  · funext j
    change ((a : ℂ) * v.val j.val) / ((a : ℂ) * v.val i) = v.val j.val / v.val i
    exact mul_div_mul_left _ _ a.ne_zero

/-- Same normalized coordinates are precisely one actual scalar orbit. -/
theorem actualComplexPivot_same_residual_iff_unique_unit (i : ι) (v w : pivotVectorOpen i) :
    (actualComplexPivotDiffeomorph i v).2 = (actualComplexPivotDiffeomorph i w).2 ↔
      ∃! a : ℂˣ, unitOnPivot i a v = w := by
  constructor
  · intro h
    let a : ℂˣ := Units.mk0 (w.val i / v.val i) (div_ne_zero w.property v.property)
    have ha : unitOnPivot i a v = w := by
      apply (actualComplexPivotDiffeomorph i).injective
      change actualComplexPivotDiffeomorph i (unitOnPivot i a v) = actualComplexPivotDiffeomorph i w
      rw [actualComplexPivotDiffeomorph_equivariant]
      apply Prod.ext
      · apply Subtype.ext
        change (w.val i / v.val i) * v.val i = w.val i
        exact div_mul_cancel₀ _ v.property
      · exact h
    refine ⟨a,ha,?_⟩
    intro b hb
    apply Units.ext
    have he := congrArg (fun z : pivotVectorOpen i => z.val i) (hb.trans ha.symm)
    exact mul_right_cancel₀ v.property he
  · rintro ⟨a,ha,_⟩
    rw [← ha,actualComplexPivotDiffeomorph_equivariant]

#print axioms pivotOneVector_contDiff
#print axioms residualCoordinates_contDiffAt
#print axioms splitPivotVector_contMDiff
#print axioms joinPivotVector_contMDiff
#print axioms actualComplexPivotDiffeomorph
#print axioms actualComplexPivotDiffeomorph_symm_apply
#print axioms actualComplexPivotDiffeomorph_equivariant
#print axioms actualComplexPivot_same_residual_iff_unique_unit

end CannasHarness.Chapter22ActualComplexScalarPivotProduct
