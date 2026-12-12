import CannasHarness.Chapter29ActualBoundaryPivotSmoothSection
import CannasHarness.Chapter29BookResidualNormalization
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29ActualBoundaryPivotSymplectic
open CannasHarness.Smooth
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalZeroNativeTangents
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Chapter29OriginalComplexStandardForm
open CannasHarness.Chapter29BookResidualNormalization
open CannasHarness.Chapter29ActualBoundaryPivotData
open CannasHarness.Chapter29ActualBoundaryPivotOpenSlice
open CannasHarness.Chapter29ActualBoundaryPivotQuotientChart
open CannasHarness.Chapter29ActualBoundaryPivotSmoothSection

private theorem mfderiv_comp_actual_clm {E H A Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace H] [ChartedSpace E H] {f : H→A} {x : H}
    (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,A) f x) (L : A→L[ℝ]Y) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Y) (L∘f) x=L.comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,A) f x) := by
  have hL : HasMFDerivAt 𝓘(ℝ,A) 𝓘(ℝ,Y) L (f x) L := L.hasFDerivAt.hasMFDerivAt
  rw [mfderiv_comp x hL.mdifferentiableAt hf,hL.mfderiv]

private theorem boundary_pullback_eval_two {F H A Y : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace H] [ChartedSpace F H] [TopologicalSpace Y] [ChartedSpace A Y]
    (f : H→Y) (w : Form A Y 2) (p : H) (u v : F) :
    Form.eval₂ (Form.pullback f w) p u v=
      Form.eval₂ w (f p) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,A) f p u) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,A) f p v) := by
  change w (f p) (fun i↦mfderiv 𝓘(ℝ,F) 𝓘(ℝ,A) f p (![u,v] i))=
    w (f p) ![mfderiv 𝓘(ℝ,F) 𝓘(ℝ,A) f p u,mfderiv 𝓘(ℝ,F) 𝓘(ℝ,A) f p v]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem boundary_eval_two_smul {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [ChartedSpace F H] (a : ℝ) (w : Form F H 2) (p : H) (u v : F) :
    Form.eval₂ (a•w) p u v=a*Form.eval₂ w p u v := rfl

/-- Ordinary constant positive sum dx_k wedge dy_k on the literal
tuple space, by reindexing the original standard ambient tensor. -/
def actualPivotStandardTupleForm (n : ℕ) : Form (Fin n→ℂ) (Fin n→ℂ) 2 :=
  fun _↦(actualComplexStandardAlternating (Finset.univ : Finset (Fin n))).compContinuousLinearMap
    (ContinuousLinearMap.pi (fun k : (Finset.univ : Finset (Fin n))↦ContinuousLinearMap.proj k.val))

theorem actualPivotStandardTupleForm_eval (n : ℕ) (w u v : Fin n→ℂ) :
    Form.eval₂ (actualPivotStandardTupleForm n) w u v=
      ∑k : Fin n,((u k).re*(v k).im-(u k).im*(v k).re) := by
  change actualComplexStandardOmega (Finset.univ : Finset (Fin n)) (fun i↦u i.val) (fun i↦v i.val)=_
  rw [actualComplexStandardOmega_value]
  let e : (Finset.univ : Finset (Fin n))≃Fin n :=
    ⟨Subtype.val,fun k↦⟨k,Finset.mem_univ k⟩,fun k↦Subtype.ext rfl,fun _↦rfl⟩
  exact e.sum_comp (fun k↦(u k).re*(v k).im-(u k).im*(v k).re)

variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
  {xi : D→L[ℝ]ℝ} (B : ActualBoundaryPivotData (n:=n) Gamma normal bounds P S xi)
local notation "NN" => ActualBoundaryNonpivot Gamma normal bounds P S B
local notation "EI" => actualPivotIndexEquiv B.pivot.index
local notation "X0" => Fin n→ℂ
local notation "A0" => S.indices→ℂ
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "WC" => actualBoundaryPivotComplexOpens Gamma normal bounds Z0 R0 h0 P S B
local notation "fill" => actualBoundaryPivotFill Gamma normal bounds Z0 R0 h0 P S B
local notation "F" => (fun w : WC↦fill w.val)
local notation "Vco" => (fun w : WC↦w.val)
local notation "secZ" => (fun w : WC↦actualBoundaryPivotZeroSection Gamma normal bounds Z0 R0 h0 P S B w)
local notation "qMap" => (pi0∘secZ)
local notation "dF" => mfderiv 𝓘(ℝ,X0) 𝓘(ℝ,A0) F
local notation "dV" => mfderiv 𝓘(ℝ,X0) 𝓘(ℝ,X0) Vco

/-- The actual derivative of a pivot row is precisely that coordinate
of the original complex window's literal inclusion. -/
theorem actualBoundaryFill_pivot_native_derivative (w : WC) (u : X0) (k : Fin n) :
    dF w u (B.pivot.index k)=dV w u k := by
  let L : A0→L[ℝ]ℂ := ContinuousLinearMap.proj (B.pivot.index k)
  let J : X0→L[ℝ]ℂ := ContinuousLinearMap.proj k
  have he : L∘F=J∘Vco := funext (fun z↦
    actualBoundaryPivotFill_pivot Gamma normal bounds Z0 R0 h0 P S B z.val k)
  have hL := mfderiv_comp_actual_clm
    ((actualBoundaryPivotFill_contMDiff_open Gamma normal bounds Z0 R0 h0 P S B).mdifferentiableAt (x:=w) (by simp)) L
  have hJ := mfderiv_comp_actual_clm
    ((contMDiff_subtype_val (I:=𝓘(ℝ,X0)) (U:=WC) (n:=∞)).mdifferentiableAt (x:=w) (by simp)) J
  rw [he] at hL
  exact congrArg (fun a : X0→L[ℝ]ℂ↦a u) (hL.symm.trans hJ)

/-- The actual nonpivot derivative lies on the real axis at every
point, including when unrelated pivot coordinates vanish. -/
theorem actualBoundaryFill_nonpivot_native_derivative_im (w : WC) (u : X0) (i : NN) :
    (dF w u i.val).im=0 := by
  let L : A0→L[ℝ]ℝ := Complex.imCLM.comp (ContinuousLinearMap.proj i.val)
  have he : L∘F=(fun _ : WC↦(0:ℝ)) := funext (fun z↦
    (actualBoundaryPivotFill_nonpivot_positive Gamma normal bounds Z0 R0 h0 P S B z.val z.property i).2)
  have h := mfderiv_comp_actual_clm
    ((actualBoundaryPivotFill_contMDiff_open Gamma normal bounds Z0 R0 h0 P S B).mdifferentiableAt (x:=w) (by simp)) L
  rw [he,mfderiv_const] at h
  exact congrArg (fun a : X0→L[ℝ]ℝ↦a u) h.symm

/-- EXACT actual ambient pullback tensor: the nonpivot terms vanish
because both their derivatives are real, not by suppressing such rows
in the standard tensor. -/
theorem actualBoundaryFill_native_standard_tensor (w : WC) (u v : X0) :
    actualComplexStandardOmega S.indices (dF w u) (dF w v)=
      Form.eval₂ (actualPivotStandardTupleForm n) w.val (dV w u) (dV w v) := by
  classical
  letI : Fintype NN := Fintype.ofFinite _
  rw [actualComplexStandardOmega_value,actualPivotStandardTupleForm_eval]
  rw [←(EI).sum_comp (fun i↦(dF w u i).re*(dF w v i).im-(dF w u i).im*(dF w v i).re),
    Fintype.sum_sum_type]
  simp only [actualPivotIndexEquiv_pivot,actualPivotIndexEquiv_free,
    actualBoundaryFill_pivot_native_derivative,actualBoundaryFill_nonpivot_native_derivative_im,
    mul_zero,zero_mul,sub_self,Finset.sum_const_zero,add_zero]

local notation "IMQ" => actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "omegaB" => actualBookReducedSymplecticForm Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

/-- Exact constant-form pullback by the actual quotient chart inverse,
with the book scaling retained. The underlying map is the SAME old
positive gauge section followed by the literal original projection. -/
theorem actualBoundaryPivotBookForm_eval (w : WC) (u v : X0) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := IMQ
    Form.eval₂ (Form.pullback (E:=X0) qMap (omegaB).form) w u v=
      (2*Real.pi)⁻¹*Form.eval₂ (Form.pullback (E:=X0) Vco (actualPivotStandardTupleForm n)) w u v := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := IMQ
  let j : Z→A0 := Subtype.val
  let dz := mfderiv 𝓘(ℝ,X0) 𝓘(ℝ,HZ) secZ w
  let pz := mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 (secZ w)
  let jz := mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,A0) j (secZ w)
  have hh := congrArg (fun a : Form HZ Z 2↦Form.eval₂ a (secZ w) (dz u) (dz v))
    (actualBookReducedSymplecticForm_pullback Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)
  have h : Form.eval₂ (omegaB).form (qMap w) ((pz.comp dz) u) ((pz.comp dz) v)=
      (2*Real.pi)⁻¹*Form.eval₂ (actualComplexStandardForm S.indices) (secZ w).val ((jz.comp dz) u) ((jz.comp dz) v) := by
    simpa only [boundary_pullback_eval_two,boundary_eval_two_smul,ContinuousLinearMap.comp_apply,
      Function.comp_apply,pz,jz,j] using hh
  have hs := (actualBoundaryPivotZeroSection_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts B).mdifferentiableAt (x:=w) (by simp)
  have hp := (actualOriginalZeroQuotientProjection_contMDiff Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts).mdifferentiableAt (x:=secZ w) (by simp)
  have hj := (actualOriginalZeroInclusion_contMDiff Gamma normal bounds Z0 R0 h0 P S
    hCompact hPrim hCharts).mdifferentiableAt (x:=secZ w) (by simp)
  have hpd : mfderiv 𝓘(ℝ,X0) 𝓘(ℝ,HQ) qMap w=pz.comp dz := mfderiv_comp w hp hs
  have hjd : dF w=jz.comp dz := mfderiv_comp w hj hs
  rw [←hpd,←hjd,actualComplexStandardForm_eval] at h
  simp only [boundary_pullback_eval_two]
  exact h.trans (congrArg (fun c : ℝ↦(2*Real.pi)⁻¹*c)
    (actualBoundaryFill_native_standard_tensor Gamma normal bounds Z0 R0 h0 P S B w u v))

/-- Full equality of native 2-forms, not just a statement about a
selected pair of tangent directions or the regular open orbit. -/
theorem actualBoundaryPivotBookForm_pullback :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := IMQ
    Form.pullback (E:=X0) qMap (omegaB).form=
      (2*Real.pi)⁻¹ • Form.pullback (E:=X0) Vco (actualPivotStandardTupleForm n) := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := IMQ
  funext w
  apply ContinuousAlternatingMap.ext
  intro vs
  have hV : vs=![vs 0,vs 1] := by funext k;fin_cases k <;> rfl
  rw [hV]
  exact actualBoundaryPivotBookForm_eval Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    B w (vs 0) (vs 1)
end CannasHarness.Chapter29ActualBoundaryPivotSymplectic
