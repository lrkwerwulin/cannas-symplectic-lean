import CannasHarness.HW23ActualBaseNativeForms
import CannasHarness.HW23ActualHaarNativeConnectionForm
import CannasHarness.HW23NativeCartanComponentsSquare

/-! The genuine normalized Haar connection splits every original
homogeneous invariant form uniquely into a horizontal component and
the actual wedge of the connection with another horizontal component. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 24000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra
open scoped ContDiff Manifold
namespace CannasHarness.HW23
open Smooth Smooth.Ch06RiemannianCoordinates

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Forms" => invariantForms IM M
local notation "Pure" => formDegree IM M Forms

omit [ContinuousConstSMul Circle M] in
theorem hw23ActualHaarInsert_wedge_basic
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (a : Forms) (ha : actualCartanContraction M (hw23StockCircle_time_smooth act) a = 0) :
    actualCartanContraction M (hw23StockCircle_time_smooth act)
      ((hw23ActualHaarNativeOne act G free).val * a) = a := by
  let h := hw23StockCircle_time_smooth act
  let θ := hw23ActualHaarNativeOne act G free
  let c := actualCartanContraction M h
  have hs := invariantInsert_super IM M (circleOrbitField IM M) (circleOrbitField_smooth IM M h)
    (circleOrbitField_related IM M h (circleRotation_MDifferentiable_of_nativeTime M h))
    θ.property a
  change c (θ.val * a) = c θ.val * a + (-1:ℝ)^1 • (θ.val * c a) at hs
  rw [hw23ActualHaarNativeOne_insert act G free,ha] at hs
  simpa only [one_mul,mul_zero,smul_zero,add_zero] using hs

omit [ContinuousConstSMul Circle M] [T2Space M] in
def hw23ActualHaarVerticalPure
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    {n : ℕ} (a : Pure (n+1)) : Pure n :=
  ⟨actualCartanContraction M (hw23StockCircle_time_smooth act) a.val,by
    simpa only [Nat.add_sub_cancel] using
      (actualCartanContraction_lower_degree M (hw23StockCircle_time_smooth act) a.property)⟩

omit [ContinuousConstSMul Circle M] [T2Space M] in
theorem hw23ActualHaarVerticalPure_horizontal
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    {n : ℕ} (a : Pure (n+1)) :
    hw23OriginalHorizontal (hw23ActualHaarVerticalPure act a) :=
  (hw23OriginalHorizontal_iff_actualContraction (hw23StockCircle_time_smooth act) _).mpr
    (actualCartanContraction_square_full M (hw23StockCircle_time_smooth act) a.val)

omit [ContinuousConstSMul Circle M] in
def hw23ActualHaarHorizontalPure
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : Pure (n+1)) : Pure (n+1) := by
  let θ := hw23ActualHaarNativeOne act G free
  let b := hw23ActualHaarVerticalPure act a
  have hb : θ.val*b.val ∈ Pure (n+1) := fun p => by
    change θ.val.val p * b.val.val p ∈ ⋀[ℝ]^(n+1) _
    simpa only [Nat.add_comm 1 n] using fibre_wedge (θ.property p) (b.property p)
  exact ⟨a.val-θ.val*b.val,Submodule.sub_mem _ a.property hb⟩

omit [ContinuousConstSMul Circle M] in
theorem hw23ActualHaarHorizontalPure_horizontal
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : Pure (n+1)) :
    hw23OriginalHorizontal (hw23ActualHaarHorizontalPure act G free a) := by
  let h := hw23StockCircle_time_smooth act
  let c := actualCartanContraction M h
  let θ := hw23ActualHaarNativeOne act G free
  let b := hw23ActualHaarVerticalPure act a
  apply (hw23OriginalHorizontal_iff_actualContraction h _).mpr
  change c (a.val-θ.val*b.val) = 0
  have hB : c b.val = 0 := actualCartanContraction_square_full M h a.val
  have hθ := hw23ActualHaarInsert_wedge_basic act G free b.val hB
  rw [map_sub,hθ]
  change c a.val - c a.val = 0
  exact sub_self _

def hw23ActualHaarSplitPair
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : Pure (n+1)) :
    HW23ActualBasePure act free (n+1) × HW23ActualBasePure act free n :=
  (hw23ActualBasePure_descend act free (hw23ActualHaarHorizontalPure act G free a)
      (hw23ActualHaarHorizontalPure_horizontal act G free a),
    hw23ActualBasePure_descend act free (hw23ActualHaarVerticalPure act a)
      (hw23ActualHaarVerticalPure_horizontal act a))

theorem hw23ActualHaarSplitPair_reconstruct
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : Pure (n+1)) :
    let c := hw23ActualHaarSplitPair act G free a
    a.val = (hw23ActualBasePure_pull act free c.1).val +
      (hw23ActualHaarNativeOne act G free).val * (hw23ActualBasePure_pull act free c.2).val := by
  dsimp only [hw23ActualHaarSplitPair]
  rw [hw23ActualBasePure_pull_descend,hw23ActualBasePure_pull_descend]
  exact (sub_add_cancel _ _).symm

theorem hw23ActualHaarSplit_positive_unique
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : Pure (n+1)) :
    ∃! coeff : HW23ActualBasePure act free (n+1) × HW23ActualBasePure act free n,
      a.val = (hw23ActualBasePure_pull act free coeff.1).val +
        (hw23ActualHaarNativeOne act G free).val * (hw23ActualBasePure_pull act free coeff.2).val := by
  let h := hw23StockCircle_time_smooth act
  let c := actualCartanContraction M h
  let θ := hw23ActualHaarNativeOne act G free
  let u := hw23ActualHaarHorizontalPure act G free a
  let v := hw23ActualHaarVerticalPure act a
  refine ⟨hw23ActualHaarSplitPair act G free a,hw23ActualHaarSplitPair_reconstruct act G free a,?_⟩
  intro b hb
  let b₀ := hw23ActualBasePure_pull act free b.1
  let b₁ := hw23ActualBasePure_pull act free b.2
  change a.val = b₀.val + θ.val * b₁.val at hb
  have h₀ : c b₀.val = 0 := (hw23OriginalHorizontal_iff_actualContraction h b₀).mp
    (hw23ActualBasePure_pull_horizontal act free b.1)
  have h₁ : c b₁.val = 0 := (hw23OriginalHorizontal_iff_actualContraction h b₁).mp
    (hw23ActualBasePure_pull_horizontal act free b.2)
  have hθ : c (θ.val * b₁.val) = b₁.val := hw23ActualHaarInsert_wedge_basic act G free b₁.val h₁
  have hv : v.val = b₁.val := by
    change c a.val = _
    rw [hb,map_add,h₀,hθ,zero_add]
  have hu : u.val = b₀.val := by
    change a.val-θ.val*v.val = _
    rw [hv,hb,add_sub_cancel_right]
  apply Prod.ext
  · apply hw23ActualBasePure_pull_injective act free
    exact (Subtype.ext hu.symm).trans
      (hw23ActualBasePure_pull_descend act free u (hw23ActualHaarHorizontalPure_horizontal act G free a)).symm
  · apply hw23ActualBasePure_pull_injective act free
    exact (Subtype.ext hv.symm).trans
      (hw23ActualBasePure_pull_descend act free v (hw23ActualHaarVerticalPure_horizontal act a)).symm

theorem hw23ActualHaarSplit_zero_unique
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (a : Pure 0) :
    ∃! b : HW23ActualBasePure act free 0, a.val = (hw23ActualBasePure_pull act free b).val := by
  have ha : hw23OriginalHorizontal a := fun _ _ i => Fin.elim0 i
  let b := hw23ActualBasePure_descend act free a ha
  have he : hw23ActualBasePure_pull act free b = a := hw23ActualBasePure_pull_descend act free a ha
  refine ⟨b,congrArg Subtype.val he.symm,?_⟩
  intro d hd
  apply hw23ActualBasePure_pull_injective act free
  exact (Subtype.ext hd.symm).trans he.symm

#print axioms hw23ActualHaarInsert_wedge_basic
#print axioms hw23ActualHaarVerticalPure_horizontal
#print axioms hw23ActualHaarHorizontalPure_horizontal
#print axioms hw23ActualHaarSplitPair_reconstruct
#print axioms hw23ActualHaarSplit_positive_unique
#print axioms hw23ActualHaarSplit_zero_unique

end CannasHarness.HW23
