import CannasHarness.HW23ActualComplexOrdinaryEvaluation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra Polynomial
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.HW23
open Smooth Smooth.Ch06RiemannianCoordinates

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "Q" => Quotient (MulAction.orbitRel Circle M)
local notation "B" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
local notation "IB" => 𝓘(ℝ,B)
local notation "Forms" => invariantForms IM M

open scoped CannasHarness.HW23ComplexScalar ActualComplexOrdinaryInstances
local notation "Cartan" => equivariant IM M

omit [FiniteDimensional ℝ E] [ContinuousConstSMul Circle M] [T2Space M] in
private theorem real_view_sub (n : ℕ)
    (p q : actualCartanCochainDegree (E:=E) M n) :
    hw23ActualRealCartanView n (p-q) =
      hw23ActualRealCartanView n p + (-1:ℝ) • hw23ActualRealCartanView n q := by
  apply Subtype.ext
  change p.val-q.val = p.val+(-1:ℝ) • q.val
  exact (sub_eq_add_neg _ _).trans (congrArg (p.val + ·) (neg_one_smul ℝ q.val).symm)

private theorem split_arrow_cycle_zero
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℕ) (v : actualCartanCycles (E:=E) M (hw23StockCircle_time_smooth act) n) :
    hw23ActualFinitePairArrow act G free n
      (hw23ActualHaarTotalToFiniteColumns act G free n (hw23ActualRealCartanView n v.val)) = 0 := by
  let h := hw23StockCircle_time_smooth act
  let z := hw23ActualRealCartanView n v.val
  let φ := hw23ActualHaarTotalToFiniteColumns act G free (n+1)
  have hv : actualCartanDegreeD (E:=E) M h n v.val = 0 := LinearMap.mem_ker.mp v.property
  have hz : hw23ActualOriginalCartanArrow h n z = 0 :=
    (hw23ActualRealCartanView_D act n v.val).symm.trans
      ((congrArg (hw23ActualRealCartanView (n+1)) hv).trans (Subtype.ext rfl))
  exact (hw23ActualHaarTotalArrow_forward act G free n z).symm.trans
    ((congrArg φ hz).trans φ.map_zero)

private theorem real_view_split_cycle_residual
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℕ) (v : actualCartanCycles (E:=E) M (hw23StockCircle_time_smooth act) n) :
    let Φ := hw23ActualHaarTotalToFiniteColumns act G free n
    let w := Φ (hw23ActualRealCartanView n v.val)
    let u := hw23ActualComplexOrdinaryInclusion act free n
      (hw23ActualComplexOrdinaryEvaluation act G free n v.val)
    (hw23ActualFinitePairArrow act G free ((n:ℤ)-1)
       (hw23ActualHaarFiniteHomotopy act G free n w)).val =
      (Φ (hw23ActualRealCartanView n (v.val-u))).val := by
  dsimp only
  let Φ := hw23ActualHaarTotalToFiniteColumns act G free n
  let w := Φ (hw23ActualRealCartanView n v.val)
  let E0 := hw23ActualHaarOrdinaryEval act G free n
  let I0 := hw23ActualHaarOrdinaryIncl act free n
  let t := hw23ActualComplexOrdinaryEvaluation act G free n v.val
  let u := hw23ActualComplexOrdinaryInclusion act free n t
  let D := hw23ActualFinitePairArrow act G free
  let H := hw23ActualHaarFiniteHomotopy act G free
  change (D ((n:ℤ)-1) (H n w)).val = (Φ (hw23ActualRealCartanView n (v.val-u))).val
  have hw : D n w = 0 := split_arrow_cycle_zero act G free n v
  have h0 : H ((n:ℤ)+1) (D n w) = 0 :=
    (congrArg (H ((n:ℤ)+1)) hw).trans ((H ((n:ℤ)+1)).map_zero)
  have hh := hw23ActualHaarFiniteHomotopy_identity act G free n w
  dsimp only at hh
  have hv0 := congrArg Subtype.val h0
  change (H ((n:ℤ)+1) (D n w)).val = 0 at hv0
  rw [hv0,add_zero] at hh
  have hI : Φ (hw23ActualRealCartanView n u) = I0 (E0 w) :=
    (hw23ActualComplexOrdinaryInclusion_split_coordinates act G free n t).trans
      (congrArg I0 (hw23ActualComplexOrdinaryEvaluation_coords act G free n v.val))
  let vR := hw23ActualRealCartanView n v.val
  let uR := hw23ActualRealCartanView n u
  have hAdd : Φ (hw23ActualRealCartanView n (v.val-u)) =
      w + (-1:ℝ) • Φ uR :=
    (congrArg Φ (real_view_sub n v.val u)).trans
      ((Φ.map_add vR ((-1:ℝ) • uR)).trans
        (congrArg (w + ·) (Φ.map_smul (-1:ℝ) uR)))
  have hva : (Φ (hw23ActualRealCartanView n (v.val-u))).val =
      w.val+(-1:ℝ) • (Φ uR).val := congrArg Subtype.val hAdd
  have hv : (Φ (hw23ActualRealCartanView n (v.val-u))).val =
      w.val-(I0 (E0 w)).val := calc
    _ = w.val+(-1:ℝ) • (I0 (E0 w)).val :=
      hva.trans (congrArg (fun z => w.val+(-1:ℝ) • z) (congrArg Subtype.val hI))
    _ = w.val+(-(I0 (E0 w)).val) := by
      apply congrArg (w.val + ·)
      exact Prod.ext (neg_one_smul ℝ (I0 (E0 w)).val.1) (neg_one_smul ℝ (I0 (E0 w)).val.2)
    _ = _ := (sub_eq_add_neg _ _).symm
  exact hh.trans hv.symm

theorem hw23ActualComplexOrdinaryEvaluation_cycles_grade_zero
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (v : actualCartanCycles (E:=E) M (hw23StockCircle_time_smooth act) 0) :
    hw23ActualComplexOrdinaryInclusion act free 0
      (hw23ActualComplexOrdinaryEvaluation act G free 0 v.val) = v.val := by
  let Φ := hw23ActualHaarTotalToFiniteColumns act G free 0
  let w := Φ (hw23ActualRealCartanView 0 v.val)
  let u := hw23ActualComplexOrdinaryInclusion act free 0
    (hw23ActualComplexOrdinaryEvaluation act G free 0 v.val)
  let D := hw23ActualFinitePairArrow act G free (0-1)
  let H := hw23ActualHaarFiniteHomotopy act G free 0
  change u = v.val
  have h0 : (D (H w)).val = 0 :=
    congrArg Subtype.val ((congrArg D (hw23ActualHaarFiniteHomotopy_grade_zero act G free w)).trans D.map_zero)
  have hs : 0 = (Φ (hw23ActualRealCartanView 0 (v.val-u))).val :=
    h0.symm.trans (real_view_split_cycle_residual act G free 0 v)
  have hΦ : Φ (hw23ActualRealCartanView 0 (v.val-u)) = 0 := Subtype.ext hs.symm
  have hv := Φ.injective (hΦ.trans Φ.map_zero.symm)
  have huv : v.val.val-u.val = 0 := congrArg Subtype.val hv
  exact Subtype.ext (sub_eq_zero.mp huv).symm

private theorem split_arrow_retag_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {i j : ℤ} (h : i=j) (w : hw23ActualQuotientSplitGrade act free i) :
    let C := hw23ActualQuotientSplitGrade act free
    (hw23ActualFinitePairArrow act G free j
       (LinearEquiv.ofEq _ _ (congrArg C h) w)).val =
      (hw23ActualFinitePairArrow act G free i w).val := by
  subst j
  rfl

theorem hw23ActualComplexOrdinaryEvaluation_cycles_boundary
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℕ) (v : actualCartanCycles (E:=E) M (hw23StockCircle_time_smooth act) (n+1)) :
    ∃ b : actualCartanCochainDegree (E:=E) M n,
      v.val.val - (hw23ActualComplexOrdinaryInclusion act free (n+1)
        (hw23ActualComplexOrdinaryEvaluation act G free (n+1) v.val)).val =
        actualCartanDifferential (E:=E) M (hw23StockCircle_time_smooth act) b.val := by
  let h := hw23StockCircle_time_smooth act
  let Φ := hw23ActualHaarTotalToFiniteColumns act G free (n+1)
  let φ := hw23ActualHaarTotalToFiniteColumns act G free n
  let w := Φ (hw23ActualRealCartanView (n+1) v.val)
  let u := hw23ActualComplexOrdinaryInclusion act free (n+1)
    (hw23ActualComplexOrdinaryEvaluation act G free (n+1) v.val)
  let C := hw23ActualQuotientSplitGrade act free
  let D := hw23ActualFinitePairArrow act G free
  let H := hw23ActualHaarFiniteHomotopy act G free
  have hi : (((n+1:ℕ):ℤ)-1) = (n:ℤ) := by omega
  let e := LinearEquiv.ofEq _ _ (congrArg C hi)
  let x := e (H (n+1) w)
  let b := hw23ActualComplexCartanView n (φ.symm x)
  refine ⟨b,?_⟩
  have ht : (D n x).val = (D (((n+1:ℕ):ℤ)-1) (H (n+1) w)).val :=
    split_arrow_retag_value act G free hi _
  have hE : Φ (hw23ActualRealCartanView (n+1) (v.val-u)) =
      Φ (hw23ActualRealCartanView (n+1) (actualCartanDegreeD (E:=E) M h n b)) := by
    apply Subtype.ext
    rw [hw23ActualRealCartanView_D act n b,
      hw23ActualHaarTotalArrow_forward act G free n (hw23ActualRealCartanView n b)]
    change _ = (D n (φ (φ.symm x))).val
    rw [φ.apply_symm_apply]
    exact ((real_view_split_cycle_residual act G free (n+1) v).symm.trans ht.symm)
  change (hw23ActualRealCartanView (n+1) (v.val-u)).val =
    (hw23ActualRealCartanView (n+1) (actualCartanDegreeD (E:=E) M h n b)).val
  exact congrArg Subtype.val (Φ.injective hE)

#print axioms hw23ActualComplexOrdinaryEvaluation_cycles_grade_zero
#print axioms hw23ActualComplexOrdinaryEvaluation_cycles_boundary
end CannasHarness.HW23
