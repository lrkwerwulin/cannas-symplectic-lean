import CannasHarness.Chapter29ActualFacetNativePeriodKernel
import CannasHarness.Chapter29ActualFacetBookCharacteristicLinear
import CannasHarness.Chapter29ActualFacetOriginalQuotientVertical
import CannasHarness.Chapter29ActualFacetZeroInclusionKernelRange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetNativeOrbitFundamental
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualFacetKernelOriginalLieAtlas
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetZeroNativeInclusionJet
open CannasHarness.Chapter29ActualFacetZeroInclusionKernelRange
open CannasHarness.Chapter29ActualFacetVertexWindowPhaseGauge
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientVertical
open CannasHarness.Chapter29ActualFacetNativePeriodKernel
open CannasHarness.Chapter29ActualFacetBookCharacteristicLinear

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "E" => (↥A.indices → ℂ)
local notation "N" => facetNormalKernel A
local notation "H" => (facetPhaseNormal A).ker
local notation "Z" => facetLevel A
local notation "Ez" => facetZeroModel A
local notation "Ip" => 𝓘(ℝ,N)
local notation "Iz" => 𝓘(ℝ,Ez)
local notation "Ia" => 𝓘(ℝ,E)
local notation "Inc" => facetZeroAmbientInclusion A
local notation "Per" => facetPeriodKernelMap A
local notation "Action" => facetOriginalNativeOrbitMap A

/-- Actual original phase action, differentiated in its ambient coordinates
along the literal normal-kernel exponential. -/
theorem facetOriginalPeriodOrbit_ambient_hasFDerivAt (x : Z) :
    HasFDerivAt (fun a : N ↦ (Action x (Per a)).val) (facetPeriodFundamentalLinear A x.val) 0 := by
  apply hasFDerivAt_pi''
  intro i
  let q : N →L[ℝ] ℝ := (2 * Real.pi) • ((ContinuousLinearMap.proj i).comp (facetNormalKernel A).subtypeL)
  have h0 : q (0 : N) = 0 := map_zero q
  have hc : HasFDerivAt (Real.cos ∘ q) (0 : N →L[ℝ] ℝ) 0 := by
    have ch := (Real.hasDerivAt_cos (q (0 : N))).hasFDerivAt.comp (0 : N) q.hasFDerivAt
    have hz : (ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin (q (0 : N)))).comp q = 0 := by
      ext a
      simp [h0]
    rwa [hz] at ch
  have hs : HasFDerivAt (Real.sin ∘ q) q 0 := by
    have sh := (Real.hasDerivAt_sin (q (0 : N))).hasFDerivAt.comp (0 : N) q.hasFDerivAt
    have hq : (ContinuousLinearMap.toSpanSingleton ℝ (Real.cos (q (0 : N)))).comp q = q := by
      ext a
      simp [h0,ContinuousLinearMap.toSpanSingleton_apply]
    rwa [hq] at sh
  have hj := (hc.smul_const (x.val i)).add (hs.smul_const (Complex.I * x.val i))
  have hF : (fun a : N ↦ (Action x (Per a)).val i) =
      (fun a : N ↦ Real.cos (q a) • x.val i + Real.sin (q a) • (Complex.I * x.val i)) := by
    funext a
    change ((Per a).val i : ℂ) * x.val i = _
    rw [facetPeriodKernelMap_apply]
    change (Circle.exp (q a) : ℂ) * x.val i = _
    rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp only [Complex.real_smul,add_mul,mul_assoc]
  rw [hF]
  have hJ : (ContinuousLinearMap.proj i).comp (facetPeriodFundamentalLinear A x.val) =
      (0 : N →L[ℝ] ℝ).smulRight (x.val i) + q.smulRight (Complex.I * x.val i) := by
    rw [ContinuousLinearMap.zero_smulRight,zero_add]
    rfl
  rw [hJ]
  exact hj

/-- The one-parameter subgroup's true original ambient orbit velocity
has the same coefficient 2π, at zero time rather than at a chart parameter. -/
theorem facetOriginalPeriodLineOrbit_ambient_hasDerivAt (x : Z) (a : N) :
    HasDerivAt (fun t : ℝ ↦ (Action x (facetPeriodKernelLine A a t)).val)
      (facetPeriodFundamentalLinear A x.val a) 0 := by
  let L : ℝ →L[ℝ] N := ContinuousLinearMap.toSpanSingleton ℝ a
  have hzero : L (0 : ℝ) = 0 := map_zero L
  have h := facetOriginalPeriodOrbit_ambient_hasFDerivAt A x
  rw [← hzero] at h
  have ht := (h.comp (0 : ℝ) L.hasFDerivAt).hasDerivAt
  have he : L 1 = a := ContinuousLinearMap.toSpanSingleton_apply_one ℝ a
  change HasDerivAt (fun t : ℝ ↦ (Action x (facetPeriodKernelLine A a t)).val)
    (facetPeriodFundamentalLinear A x.val (L 1)) 0 at ht
  rwa [he] at ht

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "VI" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP VI
local notation "Mark" => FacetQuotientVertexMark A
local notation "HA(" m ")" => facetKernelNativeChartedSpace A (m).vertex (m).dual
local notation "Eh(" m ")" => CircleProductModel (facetPhysicalInactive A (m).vertex)
local notation "Ih(" m ")" => 𝓘(ℝ,Eh(m))
local notation "Lin" => facetZeroNativeTangentEquiv A hP VI

theorem facetOriginalNativeOrbitMap_one (x : Z) : Action x (1 : H) = x := by
  apply Subtype.ext
  funext i
  change ((1 : Circle) : ℂ) * x.val i = x.val i
  rw [Circle.coe_one,one_mul]

theorem facetOriginalPeriodLineOrbit_contMDiff (m : Mark) (x : Z) (a : N) :
    letI := ZA
    letI := HA(m)
    ContMDiff 𝓘(ℝ,ℝ) Iz ∞ (Action x ∘ facetPeriodKernelLine A a) := by
  letI := ZA
  letI := HA(m)
  exact (facetOriginalNativeOrbitMap_contMDiff A hP hInt m x).comp
    (facetPeriodKernelLine_contMDiff A m.vertex m.dual a)

set_option backward.isDefEq.respectTransparency false in
/-- Simultaneously for every real normal-kernel direction: the derivative
of the actual native H-orbit map at identity, preceded by the derivative
of the actual period map, reads as the genuine ambient generator in d j. -/
theorem facetOriginalOrbit_period_mfderiv_readout (m : Mark) (x : Z) (a : N) :
    letI := ZA
    letI := HA(m)
    ((Lin x) (mfderiv Ih(m) Iz (Action x) (1 : H)
      (mfderiv Ip Ih(m) Per (0 : N) a))).val = facetPeriodFundamentalLinear A x.val a := by
  letI := ZA
  letI := HA(m)
  let dP : N →L[ℝ] Eh(m) := mfderiv Ip Ih(m) Per (0 : N)
  let dO : Eh(m) →L[ℝ] Ez := mfderiv Ih(m) Iz (Action x) (1 : H)
  let dJ : Ez →L[ℝ] E := mfderiv Iz Ia Inc x
  have hP0 : Per (0 : N) = (1 : H) := facetPeriodKernelMap_zero A
  have hO1 : Action x (1 : H) = x := facetOriginalNativeOrbitMap_one A x
  have hp := ((facetPeriodKernelMap_contMDiff A m.vertex m.dual) (0 : N)).mdifferentiableAt (by simp)
  have ho := ((facetOriginalNativeOrbitMap_contMDiff A hP hInt m x) (1 : H)).mdifferentiableAt (by simp)
  have hj := ((facetZeroAmbientInclusion_contMDiff A hP VI) x).mdifferentiableAt (by simp)
  have hm : HasMFDerivAt Ih(m) Iz (Action x) (Per (0 : N)) dO := by
    rw [hP0]
    exact ho.hasMFDerivAt
  have hmp : HasMFDerivAt Ip Iz (Action x ∘ Per) (0 : N) (dO.comp dP) :=
    hm.comp (0 : N) hp.hasMFDerivAt
  have hj' : HasMFDerivAt Iz Ia Inc ((Action x ∘ Per) (0 : N)) dJ := by
    rw [Function.comp_apply,hP0,hO1]
    exact hj.hasMFDerivAt
  have hmap : (dJ.comp (dO.comp dP)) = facetPeriodFundamentalLinear A x.val :=
    (hj'.comp (0 : N) hmp).mfderiv.symm.trans
      ((facetOriginalPeriodOrbit_ambient_hasFDerivAt A x).hasMFDerivAt).mfderiv
  have hread := DFunLike.congr_fun (facetZeroAmbientInclusion_mfderiv_readout A hP VI x) (dO (dP a))
  change dJ (dO (dP a)) = (Lin x (dO (dP a))).val at hread
  exact hread.symm.trans (DFunLike.congr_fun hmap a)

#print axioms facetOriginalPeriodOrbit_ambient_hasFDerivAt
#print axioms facetOriginalPeriodLineOrbit_ambient_hasDerivAt
#print axioms facetOriginalNativeOrbitMap_one
#print axioms facetOriginalPeriodLineOrbit_contMDiff
#print axioms facetOriginalOrbit_period_mfderiv_readout
end CannasHarness.Chapter29ActualFacetNativeOrbitFundamental
