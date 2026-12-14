import CannasHarness.HW23ActualQuotientFinitePairArrow

/-! The already defined finite column arrow on a single true quotient
coefficient, with the source and target degrees and the X shift literal. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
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
local notation "Coeff" => ((Q → EA (Module.Dual ℝ B)) × (Q → EA (Module.Dual ℝ B)))

theorem hw23ActualPairDAtInteger_nat_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (i : ℕ)
    (a : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) :
    (hw23ActualPairDAtInteger act free (i:ℤ)
      (hw23ActualQuotientPairGrade_ofNatEquiv act free i a)).val =
      ((hw23ActualBasePure_d act free a.1).val,(hw23ActualBasePure_d act free a.2).val) := by
  unfold hw23ActualPairDAtInteger
  rw [dif_pos (Int.natCast_nonneg i)]
  change (hw23ActualPairDLinear act free i
    (hw23ActualQuotientPairGrade_ofNatEquiv act free i a)).val = _
  rw [hw23ActualPairDLinear_real_imag]
  rfl

theorem hw23ActualPairCurvatureAtInteger_nat_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (i : ℕ)
    (b : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) :
    let β := hw23ActualHaarBaseCurvature act G free
    (hw23ActualPairCurvatureAtInteger act G free (i:ℤ)
      (hw23ActualQuotientPairGrade_ofNatEquiv act free i b)).val =
      ((hw23ActualBasePure_wedge act free β b.1).val,(hw23ActualBasePure_wedge act free β b.2).val) := by
  dsimp only
  unfold hw23ActualPairCurvatureAtInteger
  rw [dif_pos (Int.natCast_nonneg i)]
  change (hw23ActualPairCurvatureLinear act G free i
    (hw23ActualQuotientPairGrade_ofNatEquiv act free i b)).val = _
  rw [hw23ActualPairCurvatureLinear_real_imag]
  rfl

private theorem pairD_regrade
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) {m : ℤ} (i : ℕ) (hm : m=(i:ℤ))
    (a : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) :
    (hw23ActualPairDAtInteger act free m
      (LinearEquiv.ofEq _ _ (congrArg (hw23ActualQuotientPairGrade act free) hm.symm)
        (hw23ActualQuotientPairGrade_ofNatEquiv act free i a))).val =
      ((hw23ActualBasePure_d act free a.1).val,(hw23ActualBasePure_d act free a.2).val) := by
  subst m
  exact hw23ActualPairDAtInteger_nat_value act free i a

private theorem pairCurvature_regrade
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {m : ℤ} (i : ℕ) (hm : m=(i:ℤ))
    (a : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) :
    let β := hw23ActualHaarBaseCurvature act G free
    (hw23ActualPairCurvatureAtInteger act G free m
      (LinearEquiv.ofEq _ _ (congrArg (hw23ActualQuotientPairGrade act free) hm.symm)
        (hw23ActualQuotientPairGrade_ofNatEquiv act free i a))).val =
      ((hw23ActualBasePure_wedge act free β a.1).val,(hw23ActualBasePure_wedge act free β a.2).val) := by
  subst m
  exact hw23ActualPairCurvatureAtInteger_nat_value act G free i a

theorem hw23ActualColumnD_single
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℤ) (i j : ℕ)
    (hn : n-2*(j:ℤ) = i)
    (a : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i)
    (w : hw23ActualQuotientSingleColumn act free n)
    (h : w.val = Finsupp.single j (a.1.val,a.2.val)) :
    (hw23ActualColumnExteriorD act free n w).val =
      Finsupp.single j ((hw23ActualBasePure_d act free a.1).val,(hw23ActualBasePure_d act free a.2).val) := by
  apply Finsupp.ext
  intro k
  rw [hw23ActualColumnExteriorD_value]
  by_cases e : k=j
  · subst k
    have hw : w.val j = (a.1.val,a.2.val) := by rw [h,Finsupp.single_eq_same]
    have p : (⟨w.val j,w.property j⟩ : hw23ActualQuotientPairGrade act free (n-2*(j:ℤ))) =
        LinearEquiv.ofEq _ _ (congrArg (hw23ActualQuotientPairGrade act free) hn.symm)
          (hw23ActualQuotientPairGrade_ofNatEquiv act free i a) := Subtype.ext hw
    rw [p,Finsupp.single_eq_same]
    exact pairD_regrade act free i hn a
  · have hw : w.val k = 0 := by rw [h,Finsupp.single_eq_of_ne e]
    have p : (⟨w.val k,w.property k⟩ : hw23ActualQuotientPairGrade act free (n-2*(k:ℤ))) = 0 :=
      Subtype.ext hw
    rw [p,(hw23ActualPairDAtInteger act free (n-2*(k:ℤ))).map_zero,Finsupp.single_eq_of_ne e]
    rfl

theorem hw23ActualColumnCurvature_single
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (i j : ℕ) (hn : n-2*(j:ℤ) = i)
    (b : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i)
    (w : hw23ActualQuotientSingleColumn act free n)
    (h : w.val = Finsupp.single j (b.1.val,b.2.val)) :
    let β := hw23ActualHaarBaseCurvature act G free
    (hw23ActualColumnCurvature act G free n w).val =
      Finsupp.single j ((hw23ActualBasePure_wedge act free β b.1).val,
        (hw23ActualBasePure_wedge act free β b.2).val) := by
  dsimp only
  apply Finsupp.ext
  intro k
  rw [hw23ActualColumnCurvature_value]
  by_cases e : k=j
  · subst k
    have hw : w.val j = (b.1.val,b.2.val) := by rw [h,Finsupp.single_eq_same]
    have p : (⟨w.val j,w.property j⟩ : hw23ActualQuotientPairGrade act free (n-2*(j:ℤ))) =
        LinearEquiv.ofEq _ _ (congrArg (hw23ActualQuotientPairGrade act free) hn.symm)
          (hw23ActualQuotientPairGrade_ofNatEquiv act free i b) := Subtype.ext hw
    rw [p,Finsupp.single_eq_same]
    exact pairCurvature_regrade act G free i hn b
  · have hw : w.val k = 0 := by rw [h,Finsupp.single_eq_of_ne e]
    have p : (⟨w.val k,w.property k⟩ : hw23ActualQuotientPairGrade act free (n-2*(k:ℤ))) = 0 :=
      Subtype.ext hw
    rw [p,(hw23ActualPairCurvatureAtInteger act G free (n-2*(k:ℤ))).map_zero,Finsupp.single_eq_of_ne e]
    rfl

theorem hw23ActualColumnTimesX_single
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℤ) (j : ℕ) (b : Coeff)
    (w : hw23ActualQuotientSingleColumn act free n) (h : w.val = Finsupp.single j b) :
    (hw23ActualColumnTimesX act free n w).val = Finsupp.single (j+1) b := by
  apply Finsupp.ext
  intro k
  cases k with
  | zero =>
    rw [hw23ActualColumnTimesX_zero,Finsupp.single_eq_of_ne (by omega : 0≠j+1)]
  | succ k =>
    rw [hw23ActualColumnTimesX_next,h]
    by_cases e : k=j
    · subst k; rw [Finsupp.single_eq_same,Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne e,Finsupp.single_eq_of_ne (fun h' => e (Nat.succ.inj h'))]

theorem hw23ActualFiniteArrow_horizontal_single
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (i j : ℕ) (hn : n-2*(j:ℤ)=(i:ℤ))
    (b : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i)
    (w : hw23ActualQuotientSplitGrade act free n)
    (hw : w.val = (Finsupp.single j (b.1.val,b.2.val),0)) :
    (hw23ActualFinitePairArrow act G free n w).val =
      (Finsupp.single j ((hw23ActualBasePure_d act free b.1).val,(hw23ActualBasePure_d act free b.2).val),0) := by
  let a : hw23ActualQuotientSingleColumn act free n := ⟨w.val.1,w.property.1⟩
  let v : hw23ActualQuotientSingleColumn act free (n-1) := ⟨w.val.2,w.property.2⟩
  have ha : a.val = Finsupp.single j (b.1.val,b.2.val) := congrArg Prod.fst hw
  have hv : v=0 := Subtype.ext (congrArg Prod.snd hw)
  have hd := hw23ActualColumnD_single act free n i j hn b a ha
  have h := hw23ActualFinitePairArrow_values act G free n w
  change (hw23ActualFinitePairArrow act G free n w).val =
    ((hw23ActualColumnExteriorD act free n a).val +
        (hw23ActualColumnCurvature act G free (n-1) v).val -
        (hw23ActualColumnTimesX act free (n-1) v).val,
      -(hw23ActualColumnExteriorD act free (n-1) v).val) at h
  let K := hw23ActualColumnCurvature act G free (n-1)
  let X := hw23ActualColumnTimesX act free (n-1)
  let D := hw23ActualColumnExteriorD act free (n-1)
  have ek : (K v).val = 0 :=
    congrArg Subtype.val ((congrArg K hv).trans K.map_zero)
  have ex : (X v).val = 0 :=
    congrArg Subtype.val ((congrArg X hv).trans X.map_zero)
  have ed : (D v).val = 0 :=
    congrArg Subtype.val ((congrArg D hv).trans D.map_zero)
  exact h.trans (by
    change ((hw23ActualColumnExteriorD act free n a).val + (K v).val - (X v).val,
      -(D v).val) = _
    rw [hd,ek,ex,ed,add_zero,sub_zero,neg_zero])

theorem hw23ActualFiniteArrow_vertical_single
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (i j : ℕ) (hn : n-1-2*(j:ℤ)=(i:ℤ))
    (b : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i)
    (w : hw23ActualQuotientSplitGrade act free n)
    (hw : w.val = (0,Finsupp.single j (b.1.val,b.2.val))) :
    let β := hw23ActualHaarBaseCurvature act G free
    (hw23ActualFinitePairArrow act G free n w).val =
      (Finsupp.single j ((hw23ActualBasePure_wedge act free β b.1).val,
          (hw23ActualBasePure_wedge act free β b.2).val) - Finsupp.single (j+1) (b.1.val,b.2.val),
        -Finsupp.single j ((hw23ActualBasePure_d act free b.1).val,
          (hw23ActualBasePure_d act free b.2).val)) := by
  let a : hw23ActualQuotientSingleColumn act free n := ⟨w.val.1,w.property.1⟩
  let v : hw23ActualQuotientSingleColumn act free (n-1) := ⟨w.val.2,w.property.2⟩
  have ha : a=0 := Subtype.ext (congrArg Prod.fst hw)
  have hv : v.val=Finsupp.single j (b.1.val,b.2.val) := congrArg Prod.snd hw
  have hd := hw23ActualColumnD_single act free (n-1) i j hn b v hv
  have hk := hw23ActualColumnCurvature_single act G free (n-1) i j hn b v hv
  have hx := hw23ActualColumnTimesX_single act free (n-1) j _ v hv
  have h := hw23ActualFinitePairArrow_values act G free n w
  change (hw23ActualFinitePairArrow act G free n w).val =
    ((hw23ActualColumnExteriorD act free n a).val +
        (hw23ActualColumnCurvature act G free (n-1) v).val -
        (hw23ActualColumnTimesX act free (n-1) v).val,
      -(hw23ActualColumnExteriorD act free (n-1) v).val) at h
  dsimp only at hk
  let D := hw23ActualColumnExteriorD act free n
  have ed : (D a).val = 0 :=
    congrArg Subtype.val ((congrArg D ha).trans D.map_zero)
  exact h.trans (by rw [ed,hk,hx,hd,zero_add])

#print axioms hw23ActualPairDAtInteger_nat_value
#print axioms hw23ActualPairCurvatureAtInteger_nat_value
#print axioms hw23ActualColumnD_single
#print axioms hw23ActualColumnCurvature_single
#print axioms hw23ActualColumnTimesX_single
#print axioms hw23ActualFiniteArrow_horizontal_single
#print axioms hw23ActualFiniteArrow_vertical_single
end CannasHarness.HW23
