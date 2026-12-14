import CannasHarness.Chapter28NativeCyclicStratumChartJets

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeCyclicStratumOverlaps
open CannasHarness.Chapter28NativeCyclicStratumCharts
open CannasHarness.Chapter28NativeCyclicStratumChartJets

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable {S : Set M} {f₀ f₁ : M → M} {p₀ p₁ : S}
local notation "K₀" => nativeCyclicStratumModel (E:=E) f₀ p₀
local notation "K₁" => nativeCyclicStratumModel (E:=E) f₁ p₁
local notation "I₀" => 𝓘(ℝ,K₀)
local notation "I₁" => 𝓘(ℝ,K₁)

variable (A₀ : ActualCyclicStratumChart (E:=E) S f₀ p₀)
  (A₁ : ActualCyclicStratumChart (E:=E) S f₁ p₁)

/-- The actual transition passes through the same literal stratum
subtype. Its domain is not the abstract intersection of model charts. -/
def cyclicStratumTransition : OpenPartialHomeomorph K₀ K₁ := A₀.chart.symm.trans A₁.chart

theorem cyclicStratumTransition_source_iff (v : K₀) :
    v ∈ (cyclicStratumTransition A₀ A₁).source ↔
      v ∈ A₀.chart.target ∧ A₀.chart.symm v ∈ A₁.chart.source := Iff.rfl

theorem cyclicStratumTransition_readout (v : K₀) :
    cyclicStratumTransition A₀ A₁ v = cyclicStratumAmbientReadout A₁ (cyclicStratumActualParameter A₀ v) :=
  A₁.chart_formula (A₀.chart.symm v)

/-- The actual whole overlap is native smooth, with neither
arbitrary target extensions nor extra coordinate model isomorphisms. -/
theorem cyclicStratumTransition_contMDiffOn :
    ContMDiffOn I₀ I₁ ∞ (cyclicStratumTransition A₀ A₁) (cyclicStratumTransition A₀ A₁).source := by
  have hS : (cyclicStratumTransition A₀ A₁).source ⊆ A₀.chart.target :=
    fun v hv ↦ (cyclicStratumTransition_source_iff A₀ A₁ v).mp hv |>.1
  have hT : MapsTo (cyclicStratumActualParameter A₀)
      (cyclicStratumTransition A₀ A₁).source A₁.ambient.source := by
    intro v hv
    have hQ := ((cyclicStratumTransition_source_iff A₀ A₁ v).mp hv).2
    rw [A₁.source_eq] at hQ
    exact hQ
  have h := (cyclicStratumAmbientReadout_contMDiffOn A₁).comp
    ((cyclicStratumActualParameter_contMDiffOn A₀).mono hS) hT
  exact h.congr fun v _ ↦ cyclicStratumTransition_readout A₀ A₁ v

theorem cyclicStratumTransition_inverse_contMDiffOn :
    ContMDiffOn I₁ I₀ ∞ (cyclicStratumTransition A₀ A₁).symm (cyclicStratumTransition A₀ A₁).target := by
  have he : (cyclicStratumTransition A₀ A₁).symm = cyclicStratumTransition A₁ A₀ := by
    unfold cyclicStratumTransition
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]
  have h : ContMDiffOn I₁ I₀ ∞ (cyclicStratumTransition A₀ A₁).symm
      (cyclicStratumTransition A₀ A₁).symm.source := he.symm ▸ cyclicStratumTransition_contMDiffOn A₁ A₀
  exact h

/-- At every true overlap point the coordinate derivative and the
actual inverse jet give a genuine continuous linear equivalence.
No fixed dimension or connectedness of the original stratum assumed. -/
theorem cyclicStratumTransition_derivative_equiv (v : K₀) (hv : v ∈ (cyclicStratumTransition A₀ A₁).source) :
    ∃ L : K₀ ≃L[ℝ] K₁,
      HasFDerivAt (cyclicStratumTransition A₀ A₁ : K₀ → K₁) (L : K₀ →L[ℝ] K₁) v ∧
      HasFDerivAt ((cyclicStratumTransition A₀ A₁).symm : K₁ → K₀)
        (L.symm : K₁ →L[ℝ] K₀) (cyclicStratumTransition A₀ A₁ v) := by
  let e := cyclicStratumTransition A₀ A₁
  let w := e v
  have hw : w ∈ e.target := e.map_source hv
  have hF : DifferentiableAt ℝ (e : K₀ → K₁) v :=
    (((cyclicStratumTransition_contMDiffOn A₀ A₁).contMDiffAt
      (e.open_source.mem_nhds hv)).contDiffAt).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (e.symm : K₁ → K₀) w :=
    (((cyclicStratumTransition_inverse_contMDiffOn A₀ A₁).contMDiffAt
      (e.open_target.mem_nhds hw)).contDiffAt).differentiableAt (by simp)
  let L : K₀ →L[ℝ] K₁ := fderiv ℝ (e : K₀ → K₁) v
  let Q : K₁ →L[ℝ] K₀ := fderiv ℝ (e.symm : K₁ → K₀) w
  have hL : HasFDerivAt (e : K₀ → K₁) L v := hF.hasFDerivAt
  have hQ : HasFDerivAt (e.symm : K₁ → K₀) Q w := hG.hasFDerivAt
  have hLeftEq : ((e.symm : K₁ → K₀) ∘ e) =ᶠ[𝓝 v] id := by
    filter_upwards [e.open_source.mem_nhds hv] with x hx
    exact e.left_inv hx
  have hRightEq : ((e : K₀ → K₁) ∘ e.symm) =ᶠ[𝓝 w] id := by
    filter_upwards [e.open_target.mem_nhds hw] with x hx
    exact e.right_inv hx
  have hInv : e.symm w = v := e.left_inv hv
  have hL' : HasFDerivAt (e : K₀ → K₁) L (e.symm w) := hInv.symm ▸ hL
  have hLeft : Q.comp L = ContinuousLinearMap.id ℝ K₀ :=
    (hQ.comp v hL).unique ((hasFDerivAt_id v).congr_of_eventuallyEq hLeftEq)
  have hRight : L.comp Q = ContinuousLinearMap.id ℝ K₁ :=
    (hL'.comp w hQ).unique ((hasFDerivAt_id w).congr_of_eventuallyEq hRightEq)
  let T := ContinuousLinearEquiv.equivOfInverse' L Q hRight hLeft
  exact ⟨T,hL,hQ⟩

#print axioms cyclicStratumTransition_source_iff
#print axioms cyclicStratumTransition_readout
#print axioms cyclicStratumTransition_contMDiffOn
#print axioms cyclicStratumTransition_inverse_contMDiffOn
#print axioms cyclicStratumTransition_derivative_equiv
end CannasHarness.Chapter28NativeCyclicStratumOverlaps
