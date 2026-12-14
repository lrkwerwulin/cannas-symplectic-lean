import CannasHarness.HW23ActualHaarDEvalChain
import Mathlib.Tactic.Abel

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

local notation "RForms" => (Q → EA (Module.Dual ℝ B))
local notation "V" => (RForms × RForms)
local notation "Poly" => (ℕ →₀ V)

private theorem d_cast
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {i j : ℤ} (h : i = j) (a : hw23ActualQuotientSingleColumn act free i) :
    let d := hw23ActualColumnExteriorD act free
    let C := hw23ActualQuotientSingleColumn act free
    (d j ((LinearEquiv.ofEq _ _ (congrArg C h)) a)).val = (d i a).val := by
  subst j
  rfl

/-- The chain-homotopy equation on the *frozen* split arrow and actual
ordinary entire integer grades. The equality is stated on literal
coefficient pairs, avoiding any arithmetic casts between equal grades. -/
theorem hw23ActualHaarFiniteHomotopy_identity
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (w : hw23ActualQuotientSplitGrade act free n) :
    let D := hw23ActualFinitePairArrow act G free
    let H := hw23ActualHaarFiniteHomotopy act G free
    let I0 := hw23ActualHaarOrdinaryIncl act free
    let E0 := hw23ActualHaarOrdinaryEval act G free
    (D (n-1) (H n w)).val + (H (n+1) (D n w)).val =
      w.val - (I0 n (E0 n w)).val := by
  dsimp only
  let C := hw23ActualQuotientSingleColumn act free
  let D := hw23ActualFinitePairArrow act G free
  let d := hw23ActualColumnExteriorD act free
  let H := hw23ActualHaarFiniteHomotopy act G free
  let I0 := hw23ActualHaarOrdinaryIncl act free
  let E0 := hw23ActualHaarOrdinaryEval act G free
  let L := hw23ActualHaarXSubCurvature act G free
  let q := hw23ActualHaarDivision act G free
  let a : C n := ⟨w.val.1,w.property.1⟩
  let b : C (n-1) := ⟨w.val.2,w.property.2⟩
  let x := H n w
  let ax : C (n-1) := ⟨x.val.1,x.property.1⟩
  let bx : C ((n-1)-1) := ⟨x.val.2,x.property.2⟩
  let qa := hw23ActualHaarDivisionGraded act G free n a
  let da := d n a
  have hD (i : ℤ) (t : hw23ActualQuotientSplitGrade act free i) :
      let a0 : C i := ⟨t.val.1,t.property.1⟩
      let b0 : C (i-1) := ⟨t.val.2,t.property.2⟩
      (D i t).val = ((d i a0).val - L b0.val,-(d (i-1) b0).val) := by
    dsimp only
    let a0 : C i := ⟨t.val.1,t.property.1⟩
    let b0 : C (i-1) := ⟨t.val.2,t.property.2⟩
    let x0 := (hw23ActualColumnTimesX act free (i-1) b0).val
    let k0 := (hw23ActualColumnCurvature act G free (i-1) b0).val
    have h := hw23ActualFinitePairArrow_values act G free i t
    change (D i t).val = ((d i a0).val+k0-x0,-(d (i-1) b0).val) at h
    have hL : L b0.val = x0-k0 := hw23ActualHaarXSubCurvature_column_value act G free _ b0
    let y := (d i a0).val
    have hv : y+k0-x0 = y-L b0.val := calc
      y+k0-x0 = y+(k0-x0) := add_sub_assoc _ _ _
      _ = y+(-L b0.val) :=
        congrArg (y + ·) ((neg_sub _ _).symm.trans (congrArg Neg.neg hL.symm))
      _ = y-L b0.val := (sub_eq_add_neg _ _).symm
    exact h.trans (Prod.ext hv rfl)
  have hx : x.val = (0,-q a.val) := hw23ActualHaarFiniteHomotopy_values act G free n w
  have hax : ax = 0 := Subtype.ext (congrArg Prod.fst hx)
  have hbx : bx.val = -q a.val := congrArg Prod.snd hx
  have hqa : qa.val = q a.val := rfl
  have hdbx : (d ((n-1)-1) bx).val = -(d (n-2) qa).val := by
    have he : (n-1)-1 = n-2 := by omega
    let e := LinearEquiv.ofEq _ _ (congrArg C he.symm)
    have hv : e qa = (-1:ℝ) • bx := by
      apply Subtype.ext
      change qa.val = (-1:ℝ) • bx.val
      rw [neg_one_smul,hqa,hbx,neg_neg]
    have eD : (d ((n-1)-1) (e qa)).val = (d (n-2) qa).val :=
      d_cast act free he.symm qa
    let g := d ((n-1)-1)
    have hgd : g (e qa) = (-1:ℝ) • g bx :=
      (congrArg g hv).trans (g.map_smul (-1:ℝ) bx)
    have hgv : (g (e qa)).val = (-1:ℝ) • (g bx).val := congrArg Subtype.val hgd
    have he' : (d (n-2) qa).val = -(g bx).val :=
      eD.symm.trans (hgv.trans (neg_one_smul _ _))
    simpa only [neg_neg] using (congrArg Neg.neg he').symm
  have hdqa : (d (n-2) qa).val = q da.val :=
    (hw23ActualHaarDivisionColumn_d_commutes_value act G free n a).symm
  have hEval : (E0 n w).val = Finsupp.lsum ℝ
      (fun j : ℕ => hw23ActualHaarCurvatureSections act G free ^ j) a.val := rfl
  have hh : (H (n+1) (D n w)).val = (0,-q (da.val-L b.val)) := by
    have h := hw23ActualHaarFiniteHomotopy_values act G free (n+1) (D n w)
    change (H (n+1) (D n w)).val = (0,-q (D n w).val.1) at h
    exact h.trans (congrArg (fun u : Poly => (0,-q u)) (congrArg Prod.fst (hD n w)))
  have hDX : (D (n-1) x).val = ((d (n-1) ax).val-L bx.val,-(d ((n-1)-1) bx).val) := hD (n-1) x
  have hSum := congrArg₂ (fun u v : Poly × Poly => u+v) hDX hh
  change (D (n-1) x).val + (H (n+1) (D n w)).val = w.val-(I0 n (E0 n w)).val
  refine hSum.trans ?_
  change ((d (n-1) ax).val-L bx.val+0,-(d ((n-1)-1) bx).val + -q (da.val-L b.val)) =
    (a.val-Finsupp.single 0 (E0 n w).val,b.val-0)
  have hZero : (d (n-1) ax).val = (0:Poly) :=
    congrArg Subtype.val ((congrArg (d (n-1)) hax).trans ((d (n-1)).map_zero))
  have hNeg : L bx.val = -L (q a.val) := (congrArg L hbx).trans (L.map_neg _)
  apply Prod.ext
  · calc
      (d (n-1) ax).val-L bx.val+0 = (0:Poly) - (-L (q a.val)) + 0 :=
        congrArg (fun z : Poly => z+0) (congrArg₂ (fun p r : Poly => p-r) hZero hNeg)
      _ = L (q a.val) := by simp
      _ = a.val-Finsupp.single 0 (E0 n w).val :=
        (hw23ActualHaarXSubCurvature_division act G free a.val).trans
          (congrArg (fun z : V => a.val-Finsupp.single 0 z) hEval.symm)
  · have hf : q (da.val-L b.val) = q da.val-b.val :=
      (q.map_sub _ _).trans (congrArg (q da.val - ·) (hw23ActualHaarDivision_xSubCurvature act G free b.val))
    have hgg : -(d ((n-1)-1) bx).val = q da.val :=
      ((congrArg Neg.neg hdbx).trans (neg_neg _)).trans hdqa
    calc
      -(d ((n-1)-1) bx).val + -q (da.val-L b.val) = q da.val + -(q da.val-b.val) :=
        congrArg₂ (fun p r : Poly => p+(-r)) hgg hf
      _ = b.val-0 := by abel

/-- The same identity as an equality of maps on the exact submodule.
The only transports are the integer equalities (n-1)+1=n and
(n+1)-1=n, and their realizations have unchanged underlying columns. -/
theorem hw23ActualHaarFiniteHomotopy_map_identity
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) :
    let C := hw23ActualQuotientSplitGrade act free
    let D := hw23ActualFinitePairArrow act G free
    let H := hw23ActualHaarFiniteHomotopy act G free
    let I0 := hw23ActualHaarOrdinaryIncl act free
    let E0 := hw23ActualHaarOrdinaryEval act G free
    let e₁ := LinearEquiv.ofEq _ _ (congrArg C (by omega : (n-1)+1=n))
    let e₂ := LinearEquiv.ofEq _ _ (congrArg C (by omega : (n+1)-1=n))
    let dH : C n →ₗ[ℝ] C n := e₁.toLinearMap.comp ((D (n-1)).comp (H n))
    let Hd : C n →ₗ[ℝ] C n := e₂.toLinearMap.comp ((H (n+1)).comp (D n))
    let IE : C n →ₗ[ℝ] C n := (I0 n).comp (E0 n)
    dH + Hd = (LinearMap.id : C n →ₗ[ℝ] C n) + (-1:ℝ) • IE := by
  dsimp only
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  let D := hw23ActualFinitePairArrow act G free
  let H := hw23ActualHaarFiniteHomotopy act G free
  let u := (hw23ActualHaarOrdinaryIncl act free n) (hw23ActualHaarOrdinaryEval act G free n w)
  change (D (n-1) (H n w)).val + (H (n+1) (D n w)).val =
    w.val + (-1:ℝ) • u.val
  exact (hw23ActualHaarFiniteHomotopy_identity act G free n w).trans
    ((sub_eq_add_neg _ _).trans (congrArg (w.val + ·) (neg_one_smul ℝ u.val).symm))

#print axioms hw23ActualHaarFiniteHomotopy_identity
#print axioms hw23ActualHaarFiniteHomotopy_map_identity
end CannasHarness.HW23
