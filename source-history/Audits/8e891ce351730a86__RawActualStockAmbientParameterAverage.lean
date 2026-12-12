import CannasHarness.Chapter28ActualStockAmbientHaarAverage

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.RawActualStockAmbientParameterAverage
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockParameterRetraction
open CannasHarness.Chapter28ActualStockAmbientHaarAverage

local notation "T" => (Unit→Circle)
local notation "Iᵀ" => 𝓘(ℝ,CircleProductModel Unit)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local instance actualRawStockAtlas : ChartedSpace (CircleProductModel Unit) T :=
  standardCircleProductChartedSpace Unit
local instance actualRawStockMeasurable : MeasurableSpace (Unit→Circle) := borel (Unit→Circle)
local instance actualRawStockBorel : BorelSpace (Unit→Circle) := ⟨rfl⟩

/-- The ambient retraction has its literal off-torus values.
A radius-two point returns the actual positive unit phase. -/
theorem raw_nonunit_stock_parameter_retracts :
    actualStockParameterRetraction (fun _ : Unit↦(2:ℂ))=(1:T) := by
  classical
  have h : (fun _ : Unit↦(2:ℂ))∈(actualStockParameterNeighborhood (K:=Unit):Set (Unit→ℂ)) :=
    fun _↦by norm_num
  rw [actualStockParameterRetraction,dif_pos h]
  funext k
  apply Subtype.ext
  change ‖(2:ℂ)‖⁻¹ • (2:ℂ)=1
  rw [show ‖(2:ℂ)‖=(2:ℝ) by norm_num [←Complex.ofReal_ofNat],Complex.real_smul]
  norm_num

private def rawPhase (g:T) : ℝ := (g ():ℂ).re

private theorem rawPhase_smooth :
    ContMDiff Iᵀ Iᵣ ∞ rawPhase := by
  letI := finrank_real_complex_fact'
  exact Complex.reCLM.contDiff.contMDiff.comp
    ((contMDiff_coe_sphere (E:=ℂ) (n:=1)).comp (standardCircleProduct_eval_contMDiff Unit ()))

/-- A genuine nonconstant stock phase family. The exact normalized
Haar integral kills the odd phase term, leaving the true smooth
quadratic on the original real axis. -/
theorem raw_literal_haar_mean_of_nonconstant_phase :
    let f (p:ℝ×T) := p.1*p.1+rawPhase p.2
    let h (x:ℝ) := ∫g,f (x,g) ∂actualStockAmbientProbabilityHaar Unit
    ContDiff ℝ ∞ h ∧ ∀x:ℝ,h x=x*x := by
  let μ := actualStockAmbientProbabilityHaar Unit
  let F (q:ℝ×T) := q.1*q.1+rawPhase q.2
  have hSquare : ContDiff ℝ ∞ (fun x:ℝ↦x*x) := contDiff_id.mul contDiff_id
  have hf : ContMDiff ((Iᵣ).prod Iᵀ) Iᵣ ∞ F :=
    (hSquare.contMDiff.comp contMDiff_fst).add (rawPhase_smooth.comp contMDiff_snd)
  have hm := actualStockAmbientAverage_contDiffOn μ F isOpen_univ hf.contMDiffOn
  let a : T := fun _↦ -(1:Circle)
  have hN (g:T) : rawPhase (a*g)=-rawPhase g := by
    change ((a ()*g ():Circle):ℂ).re=-((g ():ℂ).re)
    simp [a]
  have hH := actualStockAmbientHaar_integral_mul_left rawPhase a
  simp_rw [hN,integral_neg] at hH
  have hz : (∫g,rawPhase g ∂μ)=0 := by linarith only [hH]
  have hi : Integrable rawPhase μ := rawPhase_smooth.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  exact ⟨contDiffOn_univ.mp hm,fun x↦by
    change (∫g:T,x*x+rawPhase g ∂μ)=x*x
    rw [integral_add (integrable_const _) hi,hz,add_zero,integral_const,
      measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]⟩

#print axioms raw_nonunit_stock_parameter_retracts
#print axioms raw_literal_haar_mean_of_nonconstant_phase
end CannasHarness.RawActualStockAmbientParameterAverage
