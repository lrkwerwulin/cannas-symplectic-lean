import CannasHarness.Chapter28NativeLeftInvariantGroupCurve
import CannasHarness.Chapter28CanonicalInfinitesimalKernelPropagation
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-! A genuine original left-invariant group trajectory with native
kernel tangent ACTUALLY fixes the original point throughout its open
time interval. This is proved, not assumed subgroup-curve membership. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Function Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeLeftCurveStabilizer
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeLeftInvariantGroupCurve
variable {D E G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (psi : SmoothAction D G E M) (p : M)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Literal original orbit differential along a native left-invariant
velocity; no equivariance of an unrelated selected field is assumed. -/
theorem original_orbit_leftInvariant_derivative (g : G) (b : D) :
    mfderiv ID IE (fun h : G ↦ psi.action h p) g
      (mfderiv ID ID (fun h : G ↦ g*h) 1 b)=
    mfderiv IE IE (psi.action g) p (mfderiv ID IE (fun h : G ↦ psi.action h p) 1 b) := by
  let f : G→M := fun h ↦ psi.action h p
  have hf : ContMDiff ID IE ∞ f := psi.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have ha : ContMDiff IE IE ∞ (psi.action g) :=
    psi.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hL := mfderiv_comp (1 : G) (hf.contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_mul_left (I := ID) (n := ∞) (a := g)).contMDiffAt.mdifferentiableAt (by simp))
  have hR := mfderiv_comp (1 : G) (ha.contMDiffAt.mdifferentiableAt (by simp))
    (hf.contMDiffAt.mdifferentiableAt (by simp))
  have hFun : f ∘ (fun h : G ↦ g*h)=psi.action g ∘ f := funext (fun h ↦ psi.mul g h p)
  change (mfderiv ID IE (f ∘ (fun h : G ↦ g*h)) 1 : D→L[ℝ]E)=
    (mfderiv ID IE f (g*1)).comp (mfderiv ID ID (fun h : G ↦ g*h) 1) at hL
  change (mfderiv ID IE (psi.action g ∘ f) 1 : D→L[ℝ]E)=
    (mfderiv IE IE (psi.action g) (f 1)).comp (mfderiv ID IE f 1) at hR
  have hBase : f 1=p := psi.one p
  rw [hFun,mul_one] at hL
  rw [hBase] at hR
  exact congrArg (fun L : D→L[ℝ]E ↦ L b) (hL.symm.trans hR)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Actual original orbit curve is a ZERO vector-field integral curve
when the original unit tangent is in ker(dOrbit_1). -/
theorem original_orbit_curve_zero (b : D)
    (hb : mfderiv ID IE (fun h : G ↦ psi.action h p) 1 b=0)
    (eps : ℝ) (gamma : ℝ→G)
    (hCurve : IsMIntegralCurveOn (I := ID) gamma (nativeLeftInvariantField (G := G) b).atPoint (Ioo (-eps) eps)) :
    IsMIntegralCurveOn (I := IE) (fun t ↦ psi.action (gamma t) p) (fun _ : M ↦ 0) (Ioo (-eps) eps) := by
  intro t ht
  have hG := (hCurve t ht).hasMFDerivAt (isOpen_Ioo.mem_nhds ht)
  have hf : MDifferentiableAt ID IE (fun g : G ↦ psi.action g p) (gamma t) :=
    (psi.smooth.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt.mdifferentiableAt (by simp)
  have hd := hf.hasMFDerivAt.comp t hG
  have hZero : (mfderiv ID IE (fun g : G ↦ psi.action g p) (gamma t)).comp
      ((1 : ℝ→L[ℝ]ℝ).smulRight ((nativeLeftInvariantField (G := G) b).atPoint (gamma t)))=0 := by
    apply ContinuousLinearMap.ext
    intro s
    change mfderiv ID IE (fun g : G ↦ psi.action g p) (gamma t)
      (s•mfderiv ID ID (fun h : G ↦ gamma t*h) 1 b)=0
    rw [map_smul,original_orbit_leftInvariant_derivative,hb,map_zero,smul_zero]
  rw [hZero] at hd
  convert! hd.hasMFDerivWithinAt using 1
  apply ContinuousLinearMap.ext
  intro s
  simp

/-- No subgroup-curve witness is supplied: membership in actual full H
is a theorem from the native ODE and genuine zero-field uniqueness. -/
theorem original_leftInvariant_curve_fixes_kernel_point
    [FiniteDimensional ℝ E] [T2Space M] (b : D)
    (hb : mfderiv ID IE (fun h : G ↦ psi.action h p) 1 b=0)
    (eps : ℝ) (hEps : 0<eps) (gamma : ℝ→G) (hUnit : gamma 0=1)
    (hCurve : IsMIntegralCurveOn (I := ID) gamma (nativeLeftInvariantField (G := G) b).atPoint (Ioo (-eps) eps)) :
    ∀t ∈ Ioo (-eps) eps,psi.action (gamma t) p=p := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h0 : (0 : ℝ)∈Ioo (-eps) eps := ⟨neg_lt_zero.mpr hEps,hEps⟩
  have hConst : IsMIntegralCurveOn (I := IE) (fun _ : ℝ ↦ p) (fun _ : M ↦ 0) (Ioo (-eps) eps) := by
    intro t _ht
    convert! (hasMFDerivAt_const (I := IR) (I' := IE) p t).hasMFDerivWithinAt using 1
    apply ContinuousLinearMap.ext
    intro s
    simp
  have hSmooth : ContMDiff IE (IE).tangent 1 (fun q : M ↦ (⟨q,0⟩ : TangentBundle IE M)) :=
    contMDiff_zeroSection _ _
  have he := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0 hSmooth
    (original_orbit_curve_zero psi p b hb eps gamma hCurve) hConst
    (show psi.action (gamma 0) p=p from by rw [hUnit,psi.one])
  exact he

end CannasHarness.Chapter28NativeLeftCurveStabilizer
