import CannasHarness.Chapter28ActualStockAffineOverlapSelectedAxis
import CannasHarness.Chapter28ActualNativeBoundarylessInverseWindow
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockSelectedAxisParameters
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeBoundarylessInverseWindow
open CannasHarness.Chapter28ActualStockAffineOverlapSelectedAxis

variable {I J:Type} [Fintype I] [Fintype J] [DecidableEq I]

abbrev StockSelectedAxisParameters (J:Type) {I:Type} (i:I) :=
  CircleProductModel J × ((J→ℝ) × ({j:I // j≠i}→Complex))

local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "K" => fun i:I↦({j:I // j≠i}→Complex)
local notation "Pₐ" => StockSelectedAxisParameters J
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance angleLie : LieGroup Iᴸ ∞ L := standardCircleProductLieGroup J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

/-- Continuous linear insertion into an actual selected complex
coordinate; the other coordinates are individually retained. -/
def actualStockSelectedAxisJoin (i:I) : (K i × Complex)→L[ℝ]W :=
  ContinuousLinearMap.pi fun j:I↦if h:j=i then ContinuousLinearMap.snd ℝ (K i) Complex
    else (ContinuousLinearMap.proj (R:=ℝ) (⟨j,h⟩ : {j:I // j≠i})).comp
      (ContinuousLinearMap.fst ℝ (K i) Complex)

omit [Fintype I] in
@[simp] theorem actualStockSelectedAxisJoin_selected (i:I) (w:K i) (z:Complex) :
    actualStockSelectedAxisJoin i (w,z) i=z := by
  simp [actualStockSelectedAxisJoin]

omit [Fintype I] in
theorem actualStockSelectedAxisJoin_other {i j:I} (h:j≠i) (w:K i) (z:Complex) :
    actualStockSelectedAxisJoin i (w,z) j=w ⟨j,h⟩ := by
  simp [actualStockSelectedAxisJoin,h]

def actualStockAxisAngleChart (l:L) : PartialDiffeomorph Iᴸ Iᴸ L D ∞ :=
  actualNativePartialChart (E:=D) l

def actualStockAxisParameterRead (i:I) (l:L) (x:X) : Pₐ i :=
  ((actualStockAxisAngleChart l) x.1,x.2.1,fun j↦x.2.2 j.val)

def actualStockNativeAxisInsert (i:I) (l:L) (x:Pₐ i × Complex) : X :=
  ((actualStockAxisAngleChart l).symm x.1.1,x.1.2.1,actualStockSelectedAxisJoin i (x.1.2.2,x.2))

def actualStockNativeAxisInput (i:I) (l:L) : Set (Pₐ i × Complex) :=
  {x | x.1.1∈(actualStockAxisAngleChart l).target}

omit [Fintype I] [DecidableEq I] in
theorem actualStockNativeAxisInput_open (i:I) (l:L) :
    IsOpen (actualStockNativeAxisInput i l) :=
  (actualStockAxisAngleChart l).open_target.preimage (continuous_fst.comp continuous_fst)

omit [Fintype I] [DecidableEq I] in
theorem actualStockNativeAxisInput_center (i:I) (x:X) (z:Complex) :
    (actualStockAxisParameterRead i x.1 x,z)∈actualStockNativeAxisInput i x.1 :=
  (actualStockAxisAngleChart x.1).map_source (mem_chart_source D x.1)

omit [Fintype I] in
/-- The genuine original point is recovered at its actual axis
component, in the native angular chart at its angular coordinate. -/
theorem actualStockNativeAxisInsert_recovers (i:I) (x:X) :
    actualStockNativeAxisInsert i x.1 (actualStockAxisParameterRead i x.1 x,x.2.2 i)=x := by
  apply Prod.ext
  · exact (actualStockAxisAngleChart x.1).left_inv (mem_chart_source D x.1)
  · refine Prod.ext ?_ ?_
    · rfl
    · funext j
      by_cases he:j=i
      · subst j
        apply actualStockSelectedAxisJoin_selected
      · exact actualStockSelectedAxisJoin_other he _ _

omit [Fintype I] in
theorem actualStockNativeAxisInsert_read (i:I) (l:L) (x:Pₐ i × Complex) :
    (actualStockNativeAxisInsert i l x).2.2 i=x.2 :=
  actualStockSelectedAxisJoin_selected i _ _

omit [Fintype I] in
/-- Rotating the literal extra complex factor before insertion is
the already proved stock single-slot rotation, with exactly the
same other coordinates and native angular parameter. -/
theorem actualStockNativeAxisInsert_rotate (i:I) (l:L) (a:Circle) (x:Pₐ i × Complex) :
    actualStockNativeAxisInsert i l (x.1,(a:Complex)*x.2)=
      actualStockSingleRotate i a (actualStockNativeAxisInsert i l x) := by
  refine Prod.ext ?_ ?_
  · rfl
  · refine Prod.ext ?_ ?_
    · rfl
    · funext j
      by_cases h:j=i
      · subst j
        have hR := actualStockSingleRotate_read i a (actualStockNativeAxisInsert i l x)
        rw [hR,actualStockNativeAxisInsert_read,actualStockNativeAxisInsert_read]
      · have hR := actualStockSingleRotate_other h a (actualStockNativeAxisInsert i l x)
        rw [hR]
        change actualStockSelectedAxisJoin i (x.1.2.2,(a:Complex)*x.2) j=
          actualStockSelectedAxisJoin i (x.1.2.2,x.2) j
        rw [actualStockSelectedAxisJoin_other h,actualStockSelectedAxisJoin_other h]

theorem actualStockNativeAxisInsert_smoothOn (i:I) (l:L) :
    ContMDiffOn 𝓘(ℝ,Pₐ i × Complex) Iₓ ∞ (actualStockNativeAxisInsert i l)
      (actualStockNativeAxisInput i l) := by
  let E := Pₐ i × Complex
  let V := actualStockNativeAxisInput i l
  let c := actualStockAxisAngleChart l
  have ha : ContDiff ℝ ∞ (fun x:E↦x.1.1) := by fun_prop
  have hA : ContMDiffOn 𝓘(ℝ,E) Iᴸ ∞ (fun x:E↦c.symm x.1.1) V :=
    c.contMDiffOn_invFun.comp ha.contMDiff.contMDiffOn (fun _ h↦h)
  have hf : ContDiff ℝ ∞ (fun x:E↦x.1.2.1) := by fun_prop
  have hh : ContDiff ℝ ∞ (fun x:E↦(x.1.2.2,x.2)) := by fun_prop
  have hw : ContDiff ℝ ∞ (fun x:E↦actualStockSelectedAxisJoin i (x.1.2.2,x.2)) :=
    (actualStockSelectedAxisJoin i).contDiff.comp hh
  have hF : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F×W) ∞
      (fun x:E↦(x.1.2.1,actualStockSelectedAxisJoin i (x.1.2.2,x.2))) V :=
    (hf.prodMk hw).contMDiff.contMDiffOn
  rw [modelWithCornersSelf_prod]
  exact hA.prodMk hF

omit [DecidableEq I] in
theorem actualStockNativeAxisEvaluation_smooth (i:I) :
    ContMDiff Iₓ 𝓘(ℝ,Complex) ∞ (fun x:X↦x.2.2 i) := by
  have h : ContMDiff Iₓ 𝓘(ℝ,F×W) ∞ (@Prod.snd L (F×W)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  let q : (F×W)→L[ℝ]Complex := (ContinuousLinearMap.proj (R:=ℝ) i).comp
    (ContinuousLinearMap.snd ℝ F W)
  exact q.contDiff.contMDiff.comp h

#print axioms actualStockNativeAxisInsert_recovers
#print axioms actualStockNativeAxisInsert_rotate
#print axioms actualStockNativeAxisInsert_smoothOn
end CannasHarness.Chapter28ActualStockSelectedAxisParameters
