import CannasHarness.Chapter30MarkedActualPencilIntegralEquation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 330000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter CannasHarness.Smooth.Ch11ActualRadialMesh
open scoped Topology

local notation "I" => (Icc (0 : ℝ) 1)

private def kink (t : ℝ) : ℝ := |t-1/2|

private theorem kink_cont : Continuous kink := by
  exact continuous_abs.comp (continuous_id.sub continuous_const)

-- Continuity (not differentiability) of this integrand is enough, including at its kink.
example : HasDerivWithinAt (markedEndpointIntegral kink 1) 0 I (1/2) := by
  have h := marked_endpoint_integral_hasDerivWithinAt isCompact_Icc (convex_Icc 0 1)
    kink_cont.continuousOn (show (1:ℝ) ∈ I by norm_num) (show (1/2:ℝ) ∈ I by norm_num)
  simpa only [show kink (1/2) = 0 by norm_num [kink]] using h

-- Evaluate at an actual endpoint, without extending either the derivative or the clock.
example : HasDerivWithinAt (markedEndpointIntegral kink 1) (1/2) I 0 := by
  have h := marked_endpoint_integral_hasDerivWithinAt isCompact_Icc (convex_Icc 0 1)
    kink_cont.continuousOn (show (1:ℝ) ∈ I by norm_num) (show (0:ℝ) ∈ I by norm_num)
  simpa only [show kink 0 = 1/2 by norm_num [kink]] using h

private def pathPair (t : ℝ) : ℝ × ℝ := (kink t,kink (1-t))

private theorem pathPair_cont : Continuous pathPair :=
  kink_cont.prodMk (kink_cont.comp (continuous_const.sub continuous_id))

-- True uniform signed Riemann sums over both endpoints (forward, backward, and equal).
example :
    TendstoUniformlyOn (fun n : ℕ => fun q : ℝ × ℝ => markedEndpointSum pathPair (n+1) q.1 q.2)
      (fun q : ℝ × ℝ => markedEndpointIntegral pathPair q.1 q.2) atTop (I ×ˢ I) :=
  marked_endpoint_sum_uniform_Icc pathPair_cont.continuousOn

-- The split is genuinely descending and nonsymmetric: [1,0] cut at 3/5.
example :
    markedEndpointSum pathPair 5 1 0 =
      markedEndpointSum pathPair 2 1 (3/5) + markedEndpointSum pathPair 3 (3/5) 0 := by
  have h := marked_endpoint_sum_cut pathPair 1 0 (m := 2) (n := 3) (by decide) (by decide)
  change markedEndpointSum pathPair 5 1 0 =
    markedEndpointSum pathPair 2 1 (markedClockBetween 1 0 (meshPoint 5 2)) +
      markedEndpointSum pathPair 3 (markedClockBetween 1 0 (meshPoint 5 2)) 0 at h
  simpa only [show markedClockBetween 1 0 (meshPoint 5 2) = 3/5 by
    norm_num [markedClockBetween,meshPoint]] using h

-- Exact orientation and magnitude from an independent primitive (not supplied to the FTC).
example : markedEndpointIntegral (fun t : ℝ => 2*t) (3/4) (1/4) = -(1/2) := by
  have hf : Continuous (fun t : ℝ => 2*t) := continuous_const.mul continuous_id
  have hg (t : ℝ) (_ : t ∈ I) : HasDerivWithinAt (fun u : ℝ => u^2) (2*t) I t := by
    have h := (hasDerivAt_id t).fun_pow 2
    exact (h.congr_deriv (by simp)).hasDerivWithinAt
  calc
    _ = (1/4:ℝ)^2 - (3/4:ℝ)^2 :=
      marked_endpoint_integral_eq_sub_of_hasDerivWithinAt isCompact_Icc
        (convex_Icc 0 1) hf.continuousOn hg (by norm_num) (by norm_num)
    _ = _ := by norm_num

-- The picard equation sees the actual original vector formula, not an arbitrary new field.
private abbrev P := ℝ × ℝ
private abbrev Cov := P →L[ℝ] ℝ
private abbrev Two := P [⋀^Fin 2]→L[ℝ] ℝ
private abbrev T := (Unit →* ℝ ≃L[ℝ] ℝ)
private def stockR : T := 1
local notation "RR" => (splitLinearRepresentation stockR stockR)

example {O : Set P} {B δ : P → Two} {α : P → Cov}
    (h : MarkedActualMoserPencilData stockR stockR O B δ α) {c : P} {r : ℝ}
    (H : MarkedInvariantUnitCurveControl RR c r (markedRelativeMoserVector B δ α)
      (markedPencilLocus B δ (markedRadialCore O)))
    {γ : ℝ → P} (hγ₀ : γ 0 ∈ markedInvariantCurveEntry RR c r)
    (hγ : ContinuousOn γ I) (hW : MapsTo γ I (markedInvariantCurveMargin RR c r))
    (hPicard : ∀ t ∈ I,
      γ t = γ 0 + markedEndpointIntegral (fun u => markedRelativeMoserVector B δ α (γ u,u)) 0 t) :
    HasDerivWithinAt γ (markedRelativeMoserVector B δ α (γ (1/2),1/2)) I (1/2) := by
  have hEq : EqOn γ (markedPicardUpdate (markedRelativeMoserVector B δ α) (γ 0) γ) I := hPicard
  have hODE := (actual_marked_pencil_integral_equation_iff stockR stockR h H hγ₀).2
    ⟨hγ,hW,hEq⟩
  exact hODE (1/2) (by norm_num)

#print axioms marked_endpoint_mean_uniform
#print axioms marked_endpoint_sum_uniform_Icc
#print axioms marked_endpoint_integral_sub_norm_le
#print axioms marked_endpoint_sum_cut
#print axioms marked_endpoint_cut_nat
#print axioms marked_endpoint_sum_reverse_error
#print axioms marked_endpoint_integral_reverse
#print axioms marked_endpoint_cut_clock
#print axioms marked_endpoint_integral_add
#print axioms marked_endpoint_integral_hasDerivWithinAt
#print axioms marked_endpoint_integral_eq_sub_of_hasDerivWithinAt
#print axioms marked_unit_solves_iff_integral
#print axioms marked_picard_update_difference_bound
#print axioms actual_marked_pencil_integral_equation_iff
end Cannas.ActualCoisotropicAffine
