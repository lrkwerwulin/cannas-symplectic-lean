import CannasHarness.Chapter11ViterboActualBoundaryMinimax
import CannasHarness.Chapter11ViterboActualReducedLipschitzPS
import Mathlib.Analysis.InnerProductSpace.Dual

/-! The exact Riesz gradient of the actual Fréchet derivative allows
the new boundary-fixed minimax to apply to an actual C¹ reduced
potential and its true Fréchet Palais–Smale condition. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology
open scoped NNReal ContDiff RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualFrechetBoundaryMinimax
open Ch11ViterboActualBoundaryMinimax Ch11ViterboActualReducedLipschitzPS
variable {E Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace Q] [CompactSpace Q] [Nonempty Q]

theorem actual_viterbo_frechet_boundary_minimax_critical (f : E→ℝ)
    (hf : ContDiff ℝ 1 f) {L : ℝ≥0} (hL : LipschitzWith L (fderiv ℝ f))
    (hPS : ActualViterboFrechetPS f)
    (g₀ : C(Q,E)) (B : Set Q) (a b : ℝ) (hab : a<b)
    (hB : ∀z∈B,f (g₀ z)≤a)
    (hLink : ∀g : C(Q,E),EqOn g g₀ B→∃ z : Q,b≤f (g z)) :
    ∃ x : E,fderiv ℝ f x=0 ∧ b≤f x ∧ f x≤sSup (range (f∘g₀)) := by
  let R := InnerProductSpace.toDual ℝ E
  let p : E→E := R.symm∘(fderiv ℝ f)
  have hP (x : E) : R (p x)=fderiv ℝ f x := R.apply_symm_apply _
  have hD (x : E) : HasFDerivAt f (innerSL ℝ (p x)) x := by
    change HasFDerivAt f (R (p x)) x
    rw [hP]
    exact (hf.differentiable (by simp) x).hasFDerivAt
  have hPL : LipschitzWith (1*L) p := R.symm.isometry.lipschitz.comp hL
  have hPSP (u : ℕ→E) (hu : Tendsto (p∘u) atTop (𝓝 0)) :
      ∃ x : E,∃ σ : ℕ→ℕ,StrictMono σ ∧ Tendsto (u∘σ) atTop (𝓝 x) ∧ p x=0 := by
    have hh := (R.continuous.continuousAt : ContinuousAt R 0).tendsto.comp hu
    change Tendsto (fun n=>R (p (u n))) atTop (𝓝 (R 0)) at hh
    rw [map_zero] at hh
    simp only [hP] at hh
    obtain ⟨x,σ,hσ,hx,hD0⟩ := hPS u hh
    refine ⟨x,σ,hσ,hx,?_⟩
    change R.symm (fderiv ℝ f x)=0
    rw [hD0,map_zero]
  obtain ⟨x,hx,hlo,hhi⟩ := actual_viterbo_boundary_minimax_critical f p hD hPL hPSP
    g₀ B a b hab hB hLink
  refine ⟨x,?_,hlo,hhi⟩
  rw [←hP x,hx,map_zero]

#print axioms actual_viterbo_frechet_boundary_minimax_critical
end CannasHarness.Smooth.Ch11ViterboActualFrechetBoundaryMinimax
