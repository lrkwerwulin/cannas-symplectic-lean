import CannasHarness.HW23ActualQuotientFiniteColumns
import CannasHarness.HW23ActualQuotientFinitePairArrow

/-! Two finite support arrays in the literal quotient forms, with exact
integer exponents and the true expected same- plus shifted-index arrow. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Topology Manifold ExteriorAlgebra Polynomial
open scoped ContDiff Manifold TensorProduct
open CannasHarness.Smooth CannasHarness.Smooth.Ch06RiemannianCoordinates
open CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "Q" => Quotient (MulAction.orbitRel Circle M)
local notation "B" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
local notation "Coeffs" => ((Q → EA (Module.Dual ℝ B)) × (Q → EA (Module.Dual ℝ B)))

theorem original_total_has_unique_true_finite_Haar_columns_RAW
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun z : Circle × M => z.1 • z.2))
    (G : SmoothRiemannianMetric E M)
    (free : ∀ (p : M) (a : Circle), a • p = p → a = 1) (n : ℕ)
    (t : equivariant IM M) (ht : t ∈ totalDegree IM M n) :
    letI : ContinuousSMul Circle M := ⟨act.continuous⟩
    ∃! c : (ℕ →₀ Coeffs) × (ℕ →₀ Coeffs),
      ∃ (ha : ∀ j : ℕ, c.1 j ∈ hw23ActualQuotientPairGrade act free ((n:ℤ)-2*(j:ℤ)))
        (hb : ∀ j : ℕ, c.2 j ∈ hw23ActualQuotientPairGrade act free ((n:ℤ)-1-2*(j:ℤ))),
        ((hw23ActualHaarTotalToFiniteColumns act G free n).symm ⟨c,ha,hb⟩).val = t := by
  letI : ContinuousSMul Circle M := ⟨act.continuous⟩
  let e := hw23ActualHaarTotalToFiniteColumns act G free n
  let x : totalDegree IM M n := ⟨t,ht⟩
  let c := e x
  refine ⟨c.val,⟨c.property.1,c.property.2,congrArg Subtype.val (e.symm_apply_apply x)⟩,?_⟩
  rintro d ⟨ha,hb,h⟩
  let y : hw23ActualQuotientSplitGrade act free n := ⟨d,ha,hb⟩
  have h0 : e.symm y = x := Subtype.ext h
  exact congrArg Subtype.val ((e.apply_symm_apply y).symm.trans (congrArg e h0))

theorem exact_Haar_finite_split_arrow_RAW
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun z : Circle × M => z.1 • z.2))
    (G : SmoothRiemannianMetric E M)
    (free : ∀ (p : M) (a : Circle), a • p = p → a = 1) (n : ℤ)
    (a b : ℕ →₀ Coeffs) :
    letI : ContinuousSMul Circle M := ⟨act.continuous⟩
    ∀ (ha : ∀ j : ℕ, a j ∈ hw23ActualQuotientPairGrade act free (n-2*(j:ℤ)))
      (hb : ∀ j : ℕ, b j ∈ hw23ActualQuotientPairGrade act free (n-1-2*(j:ℤ))) (j : ℕ),
      let out := hw23ActualFinitePairArrow act G free n ⟨(a,b),ha,hb⟩
      let A := hw23ActualColumnExteriorD act free n ⟨a,ha⟩
      let D := hw23ActualColumnExteriorD act free (n-1) ⟨b,hb⟩
      let K := hw23ActualColumnCurvature act G free (n-1) ⟨b,hb⟩
      (out.val.1 (j+1),out.val.2 (j+1)) =
        (A.val (j+1) + K.val (j+1) - b j,- D.val (j+1)) := by
  letI : ContinuousSMul Circle M := ⟨act.continuous⟩
  dsimp only
  intro ha hb j
  rw [hw23ActualFinitePairArrow_values]
  simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.neg_apply,hw23ActualColumnTimesX_next]

#print axioms original_total_has_unique_true_finite_Haar_columns_RAW
#print axioms exact_Haar_finite_split_arrow_RAW
