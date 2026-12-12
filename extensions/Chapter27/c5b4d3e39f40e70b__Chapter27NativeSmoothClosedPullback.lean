import CannasHarness.Chapter27ActualLocalPullbackSmooth
import CannasHarness.Chapter16LocalExteriorCalculus
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27NativePullback
open Ch27ActualPullback Ch16LocalExteriorCalculus
variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] {k : ℕ}

/-- Actual all-chart native smoothness of pullback, using true native
chain rules; no smoothness of the pullback is assumed. -/
theorem native_pullback_smooth (f : N → M) (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
    (A : Form E M k) (hA : Form.IsSmooth A) :
    Form.IsSmooth (Form.pullback (E := F) f A) := by
  intro q
  let c := chartAt F q
  let g : F → M := f ∘ c.symm
  have hg : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ g c.target :=
    hf.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ,F)) (n := ∞))
  have heq (y : F) (hy : y ∈ c.target) :
      Form.inChart (Form.pullback (E := F) f A) q y = Form.pullback (E := F) g A y := by
    have hc := ((contMDiffOn_chart_symm (I := 𝓘(ℝ,F)) (n := ∞) y hy).contMDiffAt
      (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
    have hd := mfderiv_comp y (hf.mdifferentiableAt (by simp)) hc
    apply ContinuousAlternatingMap.ext
    intro vs
    change (show E [⋀^Fin k]→L[ℝ] ℝ from A (f (c.symm y)))
        (fun i => (show F →L[ℝ] E from mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) f (c.symm y))
          ((show F →L[ℝ] F from mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) c.symm y) (vs i))) =
      (show E [⋀^Fin k]→L[ℝ] ℝ from A (f (c.symm y)))
        (fun i => (show F →L[ℝ] E from mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) g y) (vs i))
    apply congrArg (show E [⋀^Fin k]→L[ℝ] ℝ from A (f (c.symm y)))
    funext i
    exact (congrArg (fun V : F →L[ℝ] E => V (vs i)) hd).symm
  have h : ContDiffOn ℝ ∞ (fun y : F =>
      (show F [⋀^Fin k]→L[ℝ] ℝ from Form.pullback (E := F) g A y)) c.target := by
    intro y hy
    exact (actual_local_pullback_contDiffAt A hA g c.open_target hg y hy).contDiffWithinAt
  exact h.congr heq

omit [FiniteDimensional ℝ F] in
/-- Actual coordinate closedness follows from zero native exterior
section, using proved all-chart naturality rather than an interface. -/
theorem native_closed_of_exterior_zero (A : Form F N k) (hA : Form.IsSmooth A)
    (h0 : ∀ p, Form.exteriorDerivative A p = 0) : Form.IsClosed A := by
  intro p y hy
  rw [← exteriorDerivative_inChart A hA p y hy]
  unfold Form.inChart Form.pullback
  rw [h0]
  ext vs
  rfl

/-- Actual global closed pullback in genuine manifold charts. -/
theorem native_pullback_closed (f : N → M) (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
    (A : Form E M k) (hA : Form.IsSmooth A) (hc : Form.IsClosed A) :
    Form.IsClosed (Form.pullback (E := F) f A) := by
  apply native_closed_of_exterior_zero _ (native_pullback_smooth f hf A hA)
  intro q
  rw [exteriorDerivative_pullback_onOpen f isOpen_univ hf.contMDiffOn A hA q (mem_univ q)]
  have hz : Form.exteriorDerivative A (f q) = 0 := by
    let c := chartAt E (f q)
    let L : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c (f q)
    have hzero := hc (f q) (c (f q)) (c.map_source (mem_chart_source E (f q)))
    exact (congrArg (fun B : E [⋀^Fin (k+1)]→L[ℝ] ℝ => B.compContinuousLinearMap L) hzero).trans
      (by ext vs; rfl)
  rw [hz]
  ext vs
  rfl
#print axioms native_pullback_smooth
#print axioms native_closed_of_exterior_zero
#print axioms native_pullback_closed
end CannasHarness.Smooth.Ch27NativePullback
