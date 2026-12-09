import CannasHarness.CodexAIGCChapter27LocalChartDerivativeEquiv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! If the actual critical locus is flat along the tangent factor in a
smooth chart, the actual chart Hessian annihilates that factor. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter ChartedSpace
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27FlatChartTangentRadical

variable {E M K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup N] [NormedSpace ℝ N]

theorem chartHessian_tangent_eq_zero
    (H : M → ℝ) (hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H)
    (κ : OpenPartialHomeomorph M (K × N)) (p : M) (hp : p ∈ κ.source) (h0 : κ p = 0)
    (hκs : ContMDiffOn 𝓘(ℝ,K × N) 𝓘(ℝ,E) ∞ (κ.symm : K × N → M) κ.target)
    (hcrit : ∀ q ∈ κ.source, (κ q).2 = 0 →
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H q : E →L[ℝ] ℝ) = 0)
    (u : K) :
    fderiv ℝ (fderiv ℝ (H ∘ (κ.symm : K × N → M))) 0 (u, 0) = 0 := by
  let f := H ∘ (κ.symm : K × N → M)
  have hz : (0 : K × N) ∈ κ.target := h0 ▸ κ.map_source hp
  have hf : ContDiffOn ℝ ∞ f κ.target := (hH.comp_contMDiffOn hκs).contDiffOn
  have hf₀ : ContDiffAt ℝ ∞ f 0 := hf.contDiffAt (κ.open_target.mem_nhds hz)
  have h21 : (1 : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hfD := (hf₀.fderiv_right h21).differentiableAt_one
  have hDf₀ (z : K × N) (hz' : z ∈ κ.target) (hn : z.2 = 0) :
      fderiv ℝ f z = 0 := by
    have hzq : κ.symm z ∈ κ.source := κ.map_target hz'
    have hM := hcrit (κ.symm z) hzq (by rw [κ.right_inv hz']; exact hn)
    have hAt := hκs.contMDiffAt (κ.open_target.mem_nhds hz')
    have h' := mfderiv_comp z (hH.mdifferentiableAt (x := κ.symm z) (by simp))
      (hAt.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h'
    change fderiv ℝ f z =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H (κ.symm z) : E →L[ℝ] ℝ).comp
        (mfderiv 𝓘(ℝ,K × N) 𝓘(ℝ,E) (κ.symm : K × N → M) z :
          (K × N) →L[ℝ] E) at h'
    rw [hM, ContinuousLinearMap.zero_comp] at h'
    exact h'
  let γ : ℝ → K × N := fun t ↦ t • (u, (0 : N))
  have hγ₀ : γ 0 = 0 := zero_smul ℝ _
  have hγ : HasDerivAt γ (u, (0 : N)) 0 := by
    simpa only [γ, one_smul] using (hasDerivAt_id' (𝕜 := ℝ) (x := 0)).smul_const (u, (0 : N))
  have hγNear : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ κ.target :=
    hγ.continuousAt.eventually (κ.open_target.mem_nhds (hγ₀.symm ▸ hz))
  have hGerm : (fderiv ℝ f ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ : ℝ ↦ 0 :=
    hγNear.mono fun t ht ↦ hDf₀ (γ t) ht (by simp [γ])
  have hComp := hfD.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ hγ₀.symm
  have hConst := hasDerivAt_const (0 : ℝ) (0 : (K × N) →L[ℝ] ℝ)
  exact hComp.unique (hConst.congr_of_eventuallyEq hGerm)

end CannasHarness.Smooth.Ch27FlatChartTangentRadical
