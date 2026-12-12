import CannasHarness.Chapter28BasicDescentRegularity

/-! Narrow native chart composition: pullback C-infinity on a genuine
finite-dimensional native manifold source, reducing to the pinned
normed-source pullback supplier on each true inverse chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativePullbackSmooth
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch06LocalFormTransport
open CannasHarness.Chapter28BasicDescentRegularity
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
  {k : ℕ}

/-- Genuine native arbitrary-degree pullback regularity; no global
preferred tangent coefficient regularity or supplied chart identity. -/
theorem native_pullback_smooth (f : M → N)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (A : Form F N k) (hA : Form.IsSmooth A) :
    Form.IsSmooth (Form.pullback (E := E) (F := F) f A) := by
  intro p
  let c := chartAt E p
  have hC : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hFOn : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f univ := hf.contMDiffOn
  have hFC : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (f ∘ c.symm) c.target :=
    hFOn.comp hC (fun _ _ ↦ mem_univ _)
  have hAU : Form.IsSmoothOn A univ := by
    intro q y hy
    exact (hA q y hy.1).mono inter_subset_left
  have hPull := model_pullback_smoothOn (D := E) (E := F) (f ∘ c.symm) c.open_target hFC A
    isOpen_univ hAU (fun _ _ ↦ mem_univ _)
  apply hPull.congr
  intro y hy
  have hCD := (hC y hy).contMDiffAt (c.open_target.mem_nhds hy)
  have hFD := hf.mdifferentiableAt (by simp) (x := c.symm y)
  have hChain := tensor_pullback_comp_at (E := E) (F := E) (V := F) c.symm f A y
    (hCD.mdifferentiableAt (by simp)) hFD
  exact hChain

/-- Genuine all-chart native pullback closedness, not merely the
preferred-base-chart exterior equation. -/
theorem native_pullback_closed (f : M → N)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (A : Form F N k)
    (hA : Form.IsSmooth A) (hClosed : Form.IsClosed A) :
    Form.IsClosed (Form.pullback (E := E) (F := F) f A) := by
  have hPull := native_pullback_smooth f hf A hA
  have hD : Form.exteriorDerivative (Form.pullback (E := E) (F := F) f A) = 0 := by
    funext p
    have hNat := CannasHarness.Smooth.Ch16LocalExteriorCalculus.exteriorDerivative_pullback_onOpen
      f isOpen_univ hf.contMDiffOn A hA p (mem_univ _)
    have hZero : Form.exteriorDerivative A (f p) = 0 := by
      dsimp only [Form.exteriorDerivative]
      rw [hClosed (f p) (chartAt F (f p) (f p))
        ((chartAt F (f p)).map_source (mem_chart_source F (f p)))]
      apply ContinuousAlternatingMap.ext
      intro vs
      rfl
    rw [hNat,hZero]
    apply ContinuousAlternatingMap.ext
    intro vs
    rfl
  intro q y hy
  rw [← CannasHarness.Smooth.Ch16LocalExteriorCalculus.exteriorDerivative_inChart
    (Form.pullback (E := E) (F := F) f A) hPull q y hy,hD]
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

end CannasHarness.Chapter28NativePullbackSmooth
