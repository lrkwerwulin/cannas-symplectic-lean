import CannasHarness.Chapter11ViterboActualLpIntegratedUnique
import CannasHarness.Chapter11ViterboActualLpEndomorphism
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Module

/-! A genuine nonresonant slope at infinity excludes its shifted
inverse from the spectrum's eigenvalues for the actual native
periodic operator. This follows from the integrated ODE, rather
than an assumed Fourier series calibration. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 72000000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology MeasureTheory Module End
open scoped ENNReal NNReal

namespace CannasHarness.Smooth.Ch11ViterboActualPeriodicResolventNonresonance
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualPeriodicLpBounded
open Ch11ViterboActualLpEndomorphism Ch11ViterboActualSmoothPeriodicInverse
open Ch11ViterboActualLpIntegratedUnique Ch11ViterboActualLpIntegratedODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem actual_viterbo_period_shifted_slope_not_eigenvalue (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T ell : ℝ) (hT : 0≤T)
    (hnk : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    (hnEll : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠ell*T) (hAdd : k+ell≠0) :
    ¬HasEigenvalue (actualViterboLpEndomorphism J k T hT).toLinearMap ((k+ell)⁻¹) := by
  intro hE
  obtain ⟨u,hu,hne⟩ := hE.exists_hasEigenvector
  let K := actualViterboLpEndomorphism J k T hT
  let a := k+ell
  let x := actualViterboPeriodicInverse J k T u
  let μ := actualViterboPeriodMeasure T
  have hKu : K u=a⁻¹•u := mem_eigenspace_iff.mp hu
  have hKa : (K u:ℝ→E)=ᵐ[μ] x := actual_viterbo_Lp_endomorphism_formula_ae J k T hT u
  rw [hKu] at hKa
  have hU : (u:ℝ→E)=ᵐ[μ] (fun t=>a•x t) := by
    filter_upwards [hKa,Lp.coeFn_smul a⁻¹ u] with t ht ht'
    have he : a⁻¹•u t=x t := ht'.symm.trans ht
    rw [←he,smul_smul,mul_inv_cancel₀ hAdd,one_smul]
  have hx : ActualViterboCyclicIntegralSolution J k T u x :=
    (actual_viterbo_Lp_integrated_ode_exists_unique J hJ k T hT hnk u).1
  let z : ActualViterboLpForcing E T := 0
  have hz0 : (z:ℝ→E)=ᵐ[μ] 0 := Lp.coeFn_zero E 2 μ
  have hxn : ActualViterboCyclicIntegralSolution J (-ell) T z x := by
    refine ⟨hx.1,hx.2.1,?_⟩
    intro s t hs hst ht
    rw [hx.2.2 s t hs hst ht]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hst]
    have hsub : Ioc s t⊆Ioc (0:ℝ) T := Ioc_subset_Ioc hs ht
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hU,
      ae_mono (Measure.restrict_mono hsub le_rfl) hz0] with w hw hzw
    change J (u w)-k•J (x w)=J (z w)-(-ell)•J (x w)
    change z w=0 at hzw
    rw [hw,hzw,map_smul,map_zero,zero_sub]
    dsimp [a]
    module
  have hNneg : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(-ell)*T := by
    intro m hm
    apply hnEll (-m)
    rw [Int.cast_neg]
    linarith only [hm]
  have hXzero := (actual_viterbo_Lp_integrated_ode_exists_unique J hJ (-ell) T hT hNneg z).2.2 x hxn
  have h0 (t : ℝ) (ht : t∈Icc 0 T) : x t=0 := by
    let A := actualViterboLpBoundedContinuousInverse J (-ell) T hT
    have hEval := congrArg (fun v : C(↥(Icc (0:ℝ) T),E)=>v ⟨t,ht⟩) A.map_zero
    exact (hXzero ht).trans hEval
  apply hne
  apply Lp.ext
  filter_upwards [hU,hz0,ae_restrict_mem (μ:=(volume : Measure ℝ))
    (measurableSet_Ioc (a:=(0:ℝ)) (b:=T))] with t ht hzt hmem
  change z t=0 at hzt
  rw [ht,hzt,h0 t (Ioc_subset_Icc_self hmem),smul_zero]

#print axioms actual_viterbo_period_shifted_slope_not_eigenvalue
end CannasHarness.Smooth.Ch11ViterboActualPeriodicResolventNonresonance
