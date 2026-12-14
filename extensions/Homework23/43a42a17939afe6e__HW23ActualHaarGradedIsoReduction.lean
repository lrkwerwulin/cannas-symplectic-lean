import CannasHarness.HW23ActualQuotientGradedExponentIso
import Mathlib.Algebra.Group.Finsupp

/-! A genuinely single original polynomial exponent goes to two single
finitely supported columns, with the same exact quotient coefficients. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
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
local notation "BS" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
local notation "Coeff" => ((Q → EA (Module.Dual ℝ BS)) × (Q → EA (Module.Dual ℝ BS)))

theorem hw23ActualHaarBlockGradedIso_positive
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (i j : ℕ) :
    hw23ActualHaarBlockGradedIso act G free (i+1+2*j) j =
      hw23ActualHaarBlockGradedPositive act G free i j := by
  let n := (i+1) + 2*j
  let C := fun n => hw23ActualHaarCoordBlock act G free n j
  let A := fun n : ℕ => hw23ActualQuotientPairGrade act free ((n:ℤ)-2*(j:ℤ))
  let B := fun n : ℕ => hw23ActualQuotientPairGrade act free ((n:ℤ)-1-2*(j:ℤ))
  let plug (p : {k : ℕ // k+2*j=n}) : C n ≃ₗ[ℝ] (A n × B n) := by
    let k := p.val
    have he : k+2*j=n := p.property
    have ec : C n = C (k+2*j) := congrArg C he.symm
    have ea : A (k+2*j) = A n := congrArg A he
    have eb : B (k+2*j) = B n := congrArg B he
    let e (k : ℕ) : C (k+2*j) ≃ₗ[ℝ] (A (k+2*j) × B (k+2*j)) := by
      cases k with
      | zero => exact hw23ActualHaarBlockGradedZero act G free j
      | succ k => exact hw23ActualHaarBlockGradedPositive act G free k j
    exact (LinearEquiv.ofEq _ _ ec).trans
      ((e k).trans ((LinearEquiv.ofEq _ _ ea).prodCongr (LinearEquiv.ofEq _ _ eb)))
  have hn : 2*j≤n := by dsimp [n]; omega
  let p : {k : ℕ // k+2*j=n} := ⟨n-2*j,Nat.sub_add_cancel hn⟩
  let q : {k : ℕ // k+2*j=n} := ⟨(i+1),rfl⟩
  have hp : p=q := Subtype.ext (Nat.add_sub_cancel _ _)
  have hleft : hw23ActualHaarBlockGradedIso act G free n j = plug p := by
    unfold hw23ActualHaarBlockGradedIso
    rw [dif_pos hn]
  have hright : plug q = hw23ActualHaarBlockGradedPositive act G free i j := by
    apply LinearEquiv.ext
    intro x
    apply Prod.ext <;> apply Subtype.ext <;> rfl
  exact hleft.trans ((congrArg plug hp).trans hright)

theorem hw23ActualHaarBlockGradedIso_zero
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (j : ℕ) :
    hw23ActualHaarBlockGradedIso act G free (0+2*j) j =
      hw23ActualHaarBlockGradedZero act G free j := by
  let n := 0 + 2*j
  let C := fun n => hw23ActualHaarCoordBlock act G free n j
  let A := fun n : ℕ => hw23ActualQuotientPairGrade act free ((n:ℤ)-2*(j:ℤ))
  let B := fun n : ℕ => hw23ActualQuotientPairGrade act free ((n:ℤ)-1-2*(j:ℤ))
  let plug (p : {k : ℕ // k+2*j=n}) : C n ≃ₗ[ℝ] (A n × B n) := by
    let k := p.val
    have he : k+2*j=n := p.property
    have ec : C n = C (k+2*j) := congrArg C he.symm
    have ea : A (k+2*j) = A n := congrArg A he
    have eb : B (k+2*j) = B n := congrArg B he
    let e (k : ℕ) : C (k+2*j) ≃ₗ[ℝ] (A (k+2*j) × B (k+2*j)) := by
      cases k with
      | zero => exact hw23ActualHaarBlockGradedZero act G free j
      | succ k => exact hw23ActualHaarBlockGradedPositive act G free k j
    exact (LinearEquiv.ofEq _ _ ec).trans
      ((e k).trans ((LinearEquiv.ofEq _ _ ea).prodCongr (LinearEquiv.ofEq _ _ eb)))
  have hn : 2*j≤n := by dsimp [n]; omega
  let p : {k : ℕ // k+2*j=n} := ⟨n-2*j,Nat.sub_add_cancel hn⟩
  let q : {k : ℕ // k+2*j=n} := ⟨0,rfl⟩
  have hp : p=q := Subtype.ext (Nat.add_sub_cancel _ _)
  have hleft : hw23ActualHaarBlockGradedIso act G free n j = plug p := by
    unfold hw23ActualHaarBlockGradedIso
    rw [dif_pos hn]
  have hright : plug q = hw23ActualHaarBlockGradedZero act G free j := by
    apply LinearEquiv.ext
    intro x
    apply Prod.ext <;> apply Subtype.ext <;> rfl
  exact hleft.trans ((congrArg plug hp).trans hright)

private theorem productRight_cast_fst {X Y V : Type} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] [AddCommMonoid V] [Module ℝ V]
    {P Rgt : Submodule ℝ V} (e : P=Rgt) (f : X ≃ₗ[ℝ] (Y × Rgt)) (x : X) :
    (Eq.mpr (congrArg (fun W : Submodule ℝ V => X ≃ₗ[ℝ] (Y × W)) e) f x).1 = (f x).1 := by
  subst Rgt
  rfl

theorem hw23ActualHaarBlockGradedZero_values
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (j : ℕ)
    (t : hw23ActualHaarCoordBlock act G free (0+2*j) j) :
    let c := hw23ActualHaarBlockComplexifiedZero act G free j t
    let d := hw23ActualHaarBlockGradedZero act G free j t
    d.1.val = (c.1.val,c.2.val) ∧ d.2.val = 0 := by
  dsimp only
  have hz := hw23ActualQuotientPairGrade_neg act free
    (by omega : ((0+2*j:ℕ):ℤ)-1-2*(j:ℤ)<0)
  constructor
  · let P := hw23ActualQuotientPairGrade act free
    let H := P (((0+2*j:ℕ):ℤ)-2*(j:ℤ))
    let Z := P (((0+2*j:ℕ):ℤ)-1-2*(j:ℤ))
    let T := hw23ActualHaarCoordBlock act G free (0+2*j) j
    let e := hw23ActualHaarBlockComplexifiedZero act G free j
    have ha : (0:ℤ) = ((0+2*j:ℕ):ℤ)-2*(j:ℤ) := by omega
    let a := (hw23ActualQuotientPairGrade_ofNatEquiv act free 0).trans
      (LinearEquiv.ofEq _ _ (congrArg P ha))
    let f : T ≃ₗ[ℝ] (H × ↥(⊥ : Submodule ℝ Coeff)) :=
      (e.trans a).trans LinearEquiv.prodUnique.symm
    have hleft : hw23ActualHaarBlockGradedZero act G free j =
      Eq.mpr (congrArg (fun W : Submodule ℝ Coeff => T ≃ₗ[ℝ] (H×W)) hz) f := rfl
    have he : ((hw23ActualHaarBlockGradedZero act G free j) t).1 = (f t).1 :=
      (congrArg (fun u : T ≃ₗ[ℝ] (H×Z) => (u t).1) hleft).trans
        (productRight_cast_fst hz f t)
    exact (congrArg Subtype.val he).trans rfl
  · let b := ((hw23ActualHaarBlockGradedZero act G free j) t).2.val
    have h : b ∈ hw23ActualQuotientPairGrade act free (((0+2*j:ℕ):ℤ)-1-2*(j:ℤ)) :=
      ((hw23ActualHaarBlockGradedZero act G free j) t).2.property
    have hbot : b ∈ (⊥ : Submodule ℝ Coeff) := hz ▸ h
    exact (Submodule.mem_bot ℝ).mp hbot

#print axioms hw23ActualHaarBlockGradedIso_positive
#print axioms hw23ActualHaarBlockGradedIso_zero
#print axioms hw23ActualHaarBlockGradedZero_values
end CannasHarness.HW23
