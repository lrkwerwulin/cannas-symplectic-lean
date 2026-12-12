import CannasHarness.Chapter28CornerNativeRadialData
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval BigOperators
namespace CannasHarness.Chapter28CornerRegularRadialExactness
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter28RelativeCornerIntervalIntegral
open CannasHarness.Chapter28CornerNativeRadialData

variable {ι : Type} [Fintype ι]
local notation "V" => (ι→ℝ)

variable (τ : (ι→ℝ)→(ι→ℝ)) (S : Set (ι→ℝ)) (hS : IsOpen S) (hCv : Convex ℝ S)
  (hτ : ContDiffOn ℝ ∞ τ S) (c x : ι→ℝ) (hc : c∈S) (hx : x∈S)

include hS hCv hτ hc hx in
theorem cornerRadialIntegrandSpatialD_formula (v : V) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    cornerRadialIntegrandSpatialD τ c (x,t) v=
      cornerDot (τ (cornerRadialPoint c (x,t))) v+
        t*cornerDot (fderiv ℝ τ (cornerRadialPoint c (x,t)) v) (x-c) := by
  let p := cornerRadialPoint c (x,t)
  have hp : p∈S := cornerRadialPoint_mem S hCv c x hc hx t ht
  have hτn := ((hτ.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hρ := cornerRadialPoint_hasFDerivAt_spatial c x t
  have hB := cornerCovector.hasFDerivAt.comp x (hτn.comp x hρ)
  have hX := ((ContinuousLinearMap.id ℝ V).hasFDerivAt (x:=x)).sub_const c
  have h := hB.clm_apply hX
  have hD := cornerRadialIntegrand_hasFDerivAt_spatial τ S hS hCv hτ c x hc hx t ht
  have hE := hD.fderiv.symm.trans h.fderiv
  have hV := congrArg (fun L : V→L[ℝ]ℝ↦L v) hE
  change cornerRadialIntegrandSpatialD τ c (x,t) v=
    cornerCovector (τ p) v+cornerCovector (fderiv ℝ τ p (t•v)) (x-c) at hV
  rw [map_smul,map_smul,smul_apply,smul_eq_mul,cornerCovector_apply,cornerCovector_apply] at hV
  exact hV

variable (hClosed : ∀p∈S,∀u v : ι→ℝ,
  cornerDot v (fderiv ℝ τ p u)=cornerDot u (fderiv ℝ τ p v))

include hS hCv hτ hc hx hClosed in
/-- Actual time derivative that turns the spatial derivative of the
integrand into the endpoint value of the original closed one-form. -/
theorem cornerRadialFTC_time_derivative (v : V) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    HasDerivAt (fun t' ↦ t' * cornerCovector v (τ (cornerRadialPoint c (x,t'))))
      (cornerRadialIntegrandSpatialD τ c (x,t) v) t := by
  let p := cornerRadialPoint c (x,t)
  have hp : p∈S := cornerRadialPoint_mem S hCv c x hc hx t ht
  have hτn := ((hτ.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hR := hτn.comp_hasDerivAt t (cornerRadialPoint_hasDerivAt_time c x t)
  have hV := (cornerCovector v).hasFDerivAt.comp_hasDerivAt t hR
  have h := (hasDerivAt_id t).mul hV
  apply h.congr_deriv
  change 1*cornerCovector v (τ p)+t*cornerCovector v (fderiv ℝ τ p (x-c))=
    cornerRadialIntegrandSpatialD τ c (x,t) v
  rw [one_mul,cornerCovector_apply,cornerCovector_apply,hClosed p hp (x-c) v,
    cornerRadialIntegrandSpatialD_formula τ S hS hCv hτ c x hc hx v t ht]
  rw [cornerDot_comm v (τ p),cornerDot_comm (x-c) (fderiv ℝ τ p v)]

include hS hCv hτ hc hx hClosed in
/-- Genuine native regular primitive of the actual closed covector
field. No gradient formula or open Poincaré lemma is supplied. -/
theorem cornerRadialPotential_hasFDerivAt_regular :
    HasFDerivAt (cornerRadialPotential τ c) (cornerCovector (τ x)) x := by
  have hG := cornerRadialIntegrand_continuousOn_relative τ S hCv hτ.continuousOn c hc
  have hB := cornerRadialIntegrandSpatialD_continuousOn τ S hS hCv hτ c hc
  let B := fun t : ℝ↦cornerRadialIntegrandSpatialD τ c (x,t)
  have hμ : HasFDerivAt (cornerRadialPotential τ c) (∫ t : ℝ in 0..1,B t) x :=
    relativeUnitAverage_hasFDerivAt_open (cornerRadialIntegrand τ c) (cornerRadialIntegrandSpatialD τ c)
      S hS x hx hG hB
      (fun y hy t ht↦cornerRadialIntegrand_hasFDerivAt_spatial τ S hS hCv hτ c y hc hy t ht)
  apply hμ.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  have hCb : ContinuousOn B (Icc (0:ℝ) 1) := hB.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ ht↦⟨hx,ht⟩)
  have hIb : IntervalIntegrable B volume 0 1 := hCb.intervalIntegrable_of_Icc zero_le_one
  have hIv : IntervalIntegrable (fun t↦B t v) volume 0 1 :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hCb).intervalIntegrable_of_Icc zero_le_one
  rw [ContinuousLinearMap.intervalIntegral_apply hIb v]
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht↦
    cornerRadialFTC_time_derivative τ S hS hCv hτ c x hc hx hClosed v t
      (by simpa only [uIcc_of_le zero_le_one] using ht)) hIv
  rw [cornerRadialPoint_one,one_mul,zero_mul,sub_zero] at hf
  rw [hf,cornerCovector_apply,cornerCovector_apply,cornerDot_comm]
end CannasHarness.Chapter28CornerRegularRadialExactness
