import CannasHarness.Chapter28ActualBookMarkedMomentCoframe
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter28ActualStockSignedAffineRead
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualStockPeriodExponentialJet

variable {N I J:Type} [Fintype N] [Fintype I] [Fintype J]
local notation "D" => CircleProductModel N
local notation "W" => (I→ℂ)
local notation "Y" => (J→ℝ)
local notation "B" => (D→L[ℝ]ℝ)
local notation "b" => actualBookMarkedNativeBasis
local instance dualNormedGroup : NormedAddCommGroup B := ContinuousLinearMap.toNormedAddCommGroup
local instance dualNormedSpace : NormedSpace ℝ B := ContinuousLinearMap.toNormedSpace

/-- Each actual ambient marked native covector, not a coordinate label. -/
def actualStockMarkedDualAtom (R:Basis (I⊕J) ℝ (N→ℝ)) (i:I⊕J) : B :=
  ((b R).coord i).toContinuousLinearMap

omit [Fintype I] [Fintype J] in
theorem actualStockMarkedDualAtom_eval [DecidableEq (I⊕J)]
    (R:Basis (I⊕J) ℝ (N→ℝ)) (i j:I⊕J) :
    actualStockMarkedDualAtom R i (b R j)=if j=i then 1 else 0 := by
  change (b R).coord i (b R j)=_
  rw [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]

/-- Genuine linear free summand using the original native dual basis. -/
def actualStockSignedAffineLinear (R:Basis (I⊕J) ℝ (N→ℝ)) : Y→L[ℝ]B :=
  ∑j : J,(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J↦ℝ) j).smulRight
    (actualStockMarkedDualAtom R (Sum.inr j))

/-- Actual centered negative norm-square tail in all marked active
positions, and no nonlinear free component after normalization. -/
def actualStockSignedAffineTail (R:Basis (I⊕J) ℝ (N→ℝ)) (w:W) : B :=
  ∑i : I,(-Complex.normSq (w i))•actualStockMarkedDualAtom R (Sum.inl i)

omit [Fintype J] in
theorem actualStockSignedAffineTail_smooth (R:Basis (I⊕J) ℝ (N→ℝ)) :
    ContDiff ℝ ∞ (actualStockSignedAffineTail R) := by
  have h : ContDiff ℝ ∞ Complex.normSq := by
    rw [show Complex.normSq=(fun x:ℂ↦Complex.reCLM x*Complex.reCLM x+Complex.imCLM x*Complex.imCLM x) from
      funext Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact ContDiff.sum (fun i _↦((h.comp (contDiff_apply ℝ ℂ i)).neg).smul contDiff_const)

omit [Fintype J] in
@[simp] theorem actualStockSignedAffineTail_zero (R:Basis (I⊕J) ℝ (N→ℝ)) :
    actualStockSignedAffineTail R 0=0 := by simp [actualStockSignedAffineTail]

omit [Fintype I] in
theorem actualStockSignedAffineLinear_free (R:Basis (I⊕J) ℝ (N→ℝ)) (y:Y) (j:J) :
    actualStockSignedAffineLinear R y (b R (Sum.inr j))=y j := by
  classical
  simp [actualStockSignedAffineLinear,actualStockMarkedDualAtom_eval,mul_ite]

omit [Fintype I] in
theorem actualStockSignedAffineLinear_active (R:Basis (I⊕J) ℝ (N→ℝ)) (y:Y) (i:I) :
    actualStockSignedAffineLinear R y (b R (Sum.inl i))=0 := by
  classical
  simp [actualStockSignedAffineLinear,actualStockMarkedDualAtom_eval]

omit [Fintype J] in
theorem actualStockSignedAffineTail_free (R:Basis (I⊕J) ℝ (N→ℝ)) (w:W) (j:J) :
    actualStockSignedAffineTail R w (b R (Sum.inr j))=0 := by
  classical
  simp [actualStockSignedAffineTail,actualStockMarkedDualAtom_eval]

omit [Fintype J] in
theorem actualStockSignedAffineTail_active (R:Basis (I⊕J) ℝ (N→ℝ)) (w:W) (i:I) :
    actualStockSignedAffineTail R w (b R (Sum.inl i))= -Complex.normSq (w i) := by
  classical
  simp [actualStockSignedAffineTail,actualStockMarkedDualAtom_eval,mul_ite]

/-- Derived full ambient native covector, not just tested scalar entries. -/
theorem actualStockSignedAffineReadout_of_columns
    (R:Basis (I⊕J) ℝ (N→ℝ)) (μ c:B) (y:Y) (w:W)
    (hf:∀j:J,μ (b R (Sum.inr j))=c (b R (Sum.inr j))+y j)
    (ha:∀i:I,μ (b R (Sum.inl i))=c (b R (Sum.inl i))-Complex.normSq (w i)) :
    μ=c+actualStockSignedAffineLinear R y+actualStockSignedAffineTail R w := by
  let k := c+actualStockSignedAffineLinear R y+actualStockSignedAffineTail R w
  have h : μ.toLinearMap=k.toLinearMap := (b R).ext (fun m↦by
    change μ (b R m)=c (b R m)+actualStockSignedAffineLinear R y (b R m)+
      actualStockSignedAffineTail R w (b R m)
    cases m with
    | inl i => rw [actualStockSignedAffineLinear_active,actualStockSignedAffineTail_active,add_zero,←sub_eq_add_neg]; exact ha i
    | inr j => rw [actualStockSignedAffineLinear_free,actualStockSignedAffineTail_free,add_zero]; exact hf j)
  exact ContinuousLinearMap.ext (fun u↦LinearMap.congr_fun h u)

#print axioms actualStockSignedAffineTail_smooth
#print axioms actualStockSignedAffineReadout_of_columns
end CannasHarness.Chapter28ActualStockSignedAffineRead
