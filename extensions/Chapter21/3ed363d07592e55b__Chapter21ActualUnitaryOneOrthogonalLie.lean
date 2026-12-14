import CannasHarness.Chapter21ActualUnitaryOneOrthogonalGram

/-! Cannas §21.2 p136 b003. The same smooth realification respects the
actual matrix operations on the determinant-one subgroup. The subgroup
has the existing O(2) Gram open-submanifold atlas, not an atlas
transported from U(1) or from the historical standalone SO(2). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Function Matrix Topology
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
namespace CannasHarness.Chapter21ActualUnitaryOneOrthogonalLie
open CannasHarness.Chapter21ActualUnitaryOneCircle
open CannasHarness.Chapter21ActualUnitaryOneNativeCircle
open CannasHarness.Chapter21ActualOrthogonalSignSheets
open CannasHarness.Chapter21ActualOrthogonalGramAtlas
open CannasHarness.Chapter21ActualOrthogonalLieGroup
open CannasHarness.Chapter21ActualUnitaryOneOrthogonalGram

local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IO" => 𝓘(ℝ,GramModel2)
local notation "IOO" => ModelWithCorners.prod IO IO
attribute [local instance] unitaryOneNativeChartedSpace
  nativeOrthogonalChartedSpace nativeOrthogonal_isManifold

/-- The true determinant-one subgroup, whose carrier is exactly the
already checked open positive sheet of the original O(2). -/
def positiveOrthogonalTwoGroup : Subgroup Orthogonal2 where
  carrier := positiveSheet
  one_mem' := by
    change ((1 : Orthogonal2).val).det = 1
    exact Matrix.det_one
  mul_mem' := by
    intro A B hA hB
    change A.val.det = 1 at hA
    change B.val.det = 1 at hB
    change (A * B).val.det = 1
    rw [actualOrthogonal_mul_val,Matrix.det_mul,hA,hB,mul_one]
  inv_mem' := by
    intro A hA
    change A.val.det = 1 at hA
    change (A⁻¹).val.det = 1
    rwa [actualOrthogonal_inv_val,Matrix.det_transpose]

abbrev PositiveGroup := ↥positiveOrthogonalTwoGroup
abbrev StockSO2 := ↥(Matrix.specialOrthogonalGroup (Fin 2) ℝ)

theorem positiveOrthogonalTwoGroup_carrier :
    (positiveOrthogonalTwoGroup : Set Orthogonal2) = positiveOrthogonalTwo :=
  rfl

@[implicit_reducible]
def positiveOrthogonalTwoGroupChartedSpace : ChartedSpace GramModel2 PositiveGroup :=
  inferInstanceAs (ChartedSpace GramModel2 positiveOrthogonalTwo)

attribute [local instance] positiveOrthogonalTwoGroupChartedSpace

local instance : IsManifold IO ∞ PositiveGroup :=
  inferInstanceAs (IsManifold IO ∞ positiveOrthogonalTwo)

theorem positiveOrthogonalTwoGroup_mul_smooth :
    ContMDiff IOO IO ∞ (fun q : PositiveGroup × PositiveGroup => q.1 * q.2) := by
  let p : PositiveGroup × PositiveGroup → positiveOrthogonalTwo := fun q => q.1 * q.2
  apply (ContMDiff.subtypeVal_comp_iff positiveOrthogonalTwo p).mp
  have h : ContMDiff IO IO ∞ (Subtype.val : positiveOrthogonalTwo → Orthogonal2) :=
    contMDiff_subtype_val
  exact nativeOrthogonal_mul_smooth.comp ((h.comp contMDiff_fst).prodMk (h.comp contMDiff_snd))

theorem positiveOrthogonalTwoGroup_inv_smooth :
    ContMDiff IO IO ∞ (fun Q : PositiveGroup => Q⁻¹) := by
  let p : PositiveGroup → positiveOrthogonalTwo := fun Q => (show PositiveGroup from Q⁻¹)
  apply (ContMDiff.subtypeVal_comp_iff positiveOrthogonalTwo p).mp
  have h : ContMDiff IO IO ∞ (Subtype.val : positiveOrthogonalTwo → Orthogonal2) :=
    contMDiff_subtype_val
  exact nativeOrthogonal_inv_smooth.comp h

theorem positiveOrthogonalTwoGroup_lieGroup : LieGroup IO ∞ PositiveGroup where
  contMDiff_mul := positiveOrthogonalTwoGroup_mul_smooth
  contMDiff_inv := positiveOrthogonalTwoGroup_inv_smooth

private theorem planarMatrix_mul (z w : ℂ) :
    planarMatrix (z * w) = planarMatrix z * planarMatrix w := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [planarMatrix,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]
  all_goals ring

/-- Typed as the actual subgroup, but literally the earlier smooth map. -/
def unitaryOneRealifyToGroup (A : U1) : PositiveGroup := unitaryOneRealification A

theorem unitaryOneRealification_preserves_mul (A B : U1) :
    unitaryOneRealifyToGroup (A*B) =
      unitaryOneRealifyToGroup A * unitaryOneRealifyToGroup B := by
  apply Subtype.ext
  apply Subtype.ext
  change planarMatrix (entry (A*B).val) =
    planarMatrix (entry A.val) * planarMatrix (entry B.val)
  exact (congrArg planarMatrix (actualUnitaryOneCircle_mul A B)).trans
    (planarMatrix_mul (entry A.val) (entry B.val))

/-- The underlying function is exactly the diffeomorphism already proved,
now checked to preserve the actual group product. -/
def unitaryOnePositiveOrthogonalMulEquiv : U1 ≃* PositiveGroup where
  toEquiv := unitaryOnePositiveOrthogonalDiffeomorph.toEquiv
  map_mul' := unitaryOneRealification_preserves_mul

theorem unitaryOnePositiveOrthogonalMaps_inv (A : U1) :
    unitaryOneRealifyToGroup A⁻¹ = (unitaryOneRealifyToGroup A)⁻¹ :=
  map_inv unitaryOnePositiveOrthogonalMulEquiv A

/-- Direct algebraic identification of the positive subgroup with the
actual stock SO(2) matrix type; this statement says nothing about other
smooth structures placed on that separate stock subtype. -/
def positiveOrthogonalTwoStockMulEquiv : PositiveGroup ≃* StockSO2 where
  toFun Q := toSO Q.val Q.property
  invFun Q := ⟨includeSO Q,includeSO_det Q⟩
  left_inv Q := Subtype.ext (Subtype.ext (show Q.val.val = Q.val.val from rfl))
  right_inv Q := Subtype.ext (show Q.val = Q.val from rfl)
  map_mul' _ _ := Subtype.ext rfl

def unitaryOneStockSO2MulEquiv : U1 ≃* StockSO2 :=
  unitaryOnePositiveOrthogonalMulEquiv.trans positiveOrthogonalTwoStockMulEquiv

theorem unitaryOneStockSO2MulEquiv_matrix (A : U1) :
    (unitaryOneStockSO2MulEquiv A).val = planarMatrix (entry A.val) :=
  rfl

#print axioms positiveOrthogonalTwoGroup_carrier
#print axioms positiveOrthogonalTwoGroup_mul_smooth
#print axioms positiveOrthogonalTwoGroup_inv_smooth
#print axioms positiveOrthogonalTwoGroup_lieGroup
#print axioms unitaryOneRealification_preserves_mul
#print axioms unitaryOnePositiveOrthogonalMulEquiv
#print axioms unitaryOnePositiveOrthogonalMaps_inv
#print axioms unitaryOneStockSO2MulEquiv
#print axioms unitaryOneStockSO2MulEquiv_matrix
end CannasHarness.Chapter21ActualUnitaryOneOrthogonalLie
