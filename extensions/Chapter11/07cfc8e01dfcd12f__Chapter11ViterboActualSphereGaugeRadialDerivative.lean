import CannasHarness.Chapter11ViterboActualSphereGauge
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The actual ambient differential of the original radial gauge is
nonzero along its genuine level set, with the exact degree-two
normalized radial derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Set Function Filter Topology Metric Module
open scoped RealInnerProductSpace NNReal ContDiff Manifold

namespace CannasHarness.Smooth.Ch11ViterboActualSphereGaugeRadialDerivative
open Ch11ViterboActualSphereGauge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E=n+1)]
local notation "S" => Metric.sphere (0:E) 1
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))

theorem actual_viterbo_gauge_radial_derivative (r : S→ℝ) (hr : ∀p,0<r p)
    (hR : ContMDiff IV IR ∞ r) (x : E) (hx : x≠0) :
    fderiv ℝ (actualViterboSphereGauge r) x x=2*actualViterboSphereGauge r x := by
  let g := actualViterboSphereGauge r
  have hD : HasFDerivAt g (fderiv ℝ g x) x :=
    ((actual_viterbo_gauge_contDiffOn_punctured r hr hR).contDiffAt
      (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
  have hLine : HasDerivAt (fun a : ℝ=>a•x) x 1 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (1:ℝ)).smul_const x
  have hChain : HasDerivAt (fun a : ℝ=>g (a•x)) (fderiv ℝ g x x) 1 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (1:ℝ) hD hLine (one_smul ℝ x).symm
  have hNear : (fun a : ℝ=>g (a•x))=ᶠ[𝓝 1] (fun a=>a^2*g x) := by
    filter_upwards [lt_mem_nhds zero_lt_one] with a ha
    exact actual_viterbo_gauge_homogeneity r x hx ha
  have hPoly : HasDerivAt (fun a : ℝ=>a^2*g x) (2*g x) 1 := by
    simpa only [Nat.reduceSub, pow_one, mul_one, Nat.cast_ofNat] using
      (hasDerivAt_pow 2 (1:ℝ)).mul_const (g x)
  exact hChain.unique (hPoly.congr_of_eventuallyEq hNear)

theorem actual_viterbo_gauge_unit_level_regular (r : S→ℝ) (hr : ∀p,0<r p)
    (hR : ContMDiff IV IR ∞ r) (x : E) (hx : actualViterboSphereGauge r x=1) :
    x≠0 ∧ fderiv ℝ (actualViterboSphereGauge r) x x=2 ∧
      fderiv ℝ (actualViterboSphereGauge r) x≠0 := by
  have hnx : x≠0 := by
    rintro rfl
    simp [actualViterboSphereGauge] at hx
  have hg := actual_viterbo_gauge_radial_derivative r hr hR x hnx
  rw [hx,mul_one] at hg
  refine ⟨hnx,hg,?_⟩
  intro h
  rw [h,zero_apply] at hg
  norm_num at hg

#print axioms actual_viterbo_gauge_radial_derivative
#print axioms actual_viterbo_gauge_unit_level_regular
end CannasHarness.Smooth.Ch11ViterboActualSphereGaugeRadialDerivative
