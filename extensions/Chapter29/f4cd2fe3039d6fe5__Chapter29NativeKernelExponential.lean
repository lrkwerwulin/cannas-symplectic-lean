import CannasHarness.Chapter29OriginalKernelCompactFreeAction
import CannasHarness.Chapter29ActualNormalKernelOneParameter

/-! The literal radian exponential from the ORIGINAL real normal
kernel into the ORIGINAL native Lie subgroup is genuinely smooth.
Its true derivative is calibrated in the original complex coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29NativeKernelExponential
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Chapter29ActualNormalKernelOneParameter
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalKernelCompactFreeAction
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
local notation "N0" => OriginalNativeKernel Gamma normal Z0 S.indices
local notation "K0" => LinearMap.ker (actualOriginalRealNormalMap Gamma normal S.indices)
local notation "C0" => ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "HN" => CircleProductModel C0
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "Exp0" => actualOriginalKernelExp Gamma normal Z0 R0 h0 S.indices
local notation "F0" => actualOriginalKernelTorusHomeomorph Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts

/-- Literal radian exponential is smooth into the unchanged native N
atlas. Its free coordinates are the actual original exp(v_j). -/
theorem actualNativeKernelExp_contMDiff :
    letI := CSN
    ContMDiff 𝓘(ℝ,K0) 𝓘(ℝ,HN) ∞ Exp0 := by
  letI := standardCircleProductChartedSpace C0
  letI := CSN
  let f := actualOriginalKernelCoordinatesDiffeomorph Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
  have hc (c : C0) : ContMDiff 𝓘(ℝ,K0) (𝓡 1) ∞ (fun v : K0↦F0 (Exp0 v) c) := by
    have h := (contMDiff_circleExp (m := ∞)).comp
      (((ContinuousLinearMap.proj c.val).comp (actualOriginalRealNormalMap Gamma normal S.indices).ker.subtypeL).contDiff.contMDiff)
    convert! h using 1
  have hC := standardCircleProduct_contMDiff_of_coords C0 𝓘(ℝ,K0) (fun v : K0↦F0 (Exp0 v)) hc
  have h := f.symm.contMDiff.comp hC
  convert! h using 1
  funext v
  exact ((F0).symm_apply_apply (Exp0 v)).symm

omit [FiniteDimensional ℝ D] in
/-- At zero the actual exponential is the original identity. -/
theorem actualNativeKernelExp_zero : Exp0 0=(1 : N0) := by
  apply Subtype.ext
  change nativeProductExp (0 : S.indices→ℝ)=1
  exact nativeProductExp_zero

/-- The true native exponential differential, NOT a relabelling of
its domain as the native Lie algebra. -/
def actualNativeKernelExpDifferential :
    letI := CSN
    K0→L[ℝ]TangentSpace 𝓘(ℝ,HN) (1 : N0) :=
  letI := CSN
  mfderiv 𝓘(ℝ,K0) 𝓘(ℝ,HN) Exp0 0

/-- Calibration in ORIGINAL complex selected coordinates: literal
RADIAN derivative is i*v, with no hidden 2pi rescaling. -/
theorem actualNativeKernelExpDifferential_complex (v : K0) :
    letI := CSN
    mfderiv 𝓘(ℝ,HN) 𝓘(ℝ,S.indices→ℂ)
      (fun g : N0↦fun j↦(g.val j : ℂ)) 1
      (actualNativeKernelExpDifferential Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v)=
        fun j↦Complex.I*(v.val j : ℂ) := by
  letI := CSN
  let inc : N0→S.indices→ℂ := fun g j↦(g.val j : ℂ)
  have he := (actualNativeKernelExp_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).mdifferentiableAt (x := (0 : K0)) (by simp)
  have hi := (actualOriginalKernel_complex_inclusion_contMDiff Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts).mdifferentiableAt (x := Exp0 0) (by simp)
  have ht : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,K0) (fun t : ℝ↦t•v) 0
      (ContinuousLinearMap.toSpanSingleton ℝ v) := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).hasFDerivAt).hasMFDerivAt
  have hf : HasMFDerivAt 𝓘(ℝ,K0) 𝓘(ℝ,S.indices→ℂ) (inc∘Exp0) ((0 : ℝ)•v)
      ((mfderiv 𝓘(ℝ,HN) 𝓘(ℝ,S.indices→ℂ) inc (Exp0 0)).comp
        (mfderiv 𝓘(ℝ,K0) 𝓘(ℝ,HN) Exp0 0)) := by
    rw [zero_smul]
    exact hi.hasMFDerivAt.comp (0 : K0) he.hasMFDerivAt
  have h := hf.comp (0 : ℝ) ht
  have hh := h.hasFDerivAt.hasDerivAt
  have hz : Exp0 0=(1 : N0) := actualNativeKernelExp_zero Gamma normal bounds Z0 R0 h0 P S
  have hfun : inc∘Exp0∘(fun t : ℝ↦t•v)=actualKernelOrbitCurve Gamma normal Z0 R0 h0 S.indices v (fun _↦(1 : ℂ)) := by
    funext t
    funext j
    change (Circle.exp (t*v.val j) : ℂ)=(Circle.exp (t*v.val j) : ℂ)*1
    exact (mul_one _).symm
  have hCal := actualKernelOrbitCurve_hasDerivAt_zero Gamma normal Z0 R0 h0 S.indices v (fun _↦(1 : ℂ))
  rw [←hfun] at hCal
  have hd := hh.unique hCal
  change (mfderiv 𝓘(ℝ,HN) 𝓘(ℝ,S.indices→ℂ) inc (Exp0 0))
    ((mfderiv 𝓘(ℝ,K0) 𝓘(ℝ,HN) Exp0 0) ((1 : ℝ)•v))=_ at hd
  rw [one_smul,hz] at hd
  change (mfderiv 𝓘(ℝ,HN) 𝓘(ℝ,S.indices→ℂ) inc 1)
    ((mfderiv 𝓘(ℝ,K0) 𝓘(ℝ,HN) Exp0 0) v)=_
  calc
    _ = actualKernelFundamental Gamma normal S.indices (fun _↦(1 : ℂ)) v := hd
    _ = (fun j : S.indices↦Complex.I*(v.val j : ℂ)) := by
      funext j
      rw [actualKernelFundamental_value]
      ring

/-- Genuine injectivity is proved by that actual complex derivative,
not by assuming Lie-algebra dimension or an immersion witness. -/
theorem actualNativeKernelExpDifferential_injective :
    letI := CSN
    Function.Injective (actualNativeKernelExpDifferential Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts) := by
  letI := CSN
  intro v w h
  have hv := actualNativeKernelExpDifferential_complex Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v
  have hw := actualNativeKernelExpDifferential_complex Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts w
  rw [h] at hv
  have heq := hv.symm.trans hw
  apply Subtype.ext
  funext j
  have hj := congrFun heq j
  have hh : (v.val j : ℂ)=(w.val j : ℂ) := mul_left_cancel₀ Complex.I_ne_zero hj
  exact Complex.ofReal_injective hh

end CannasHarness.Chapter29NativeKernelExponential
