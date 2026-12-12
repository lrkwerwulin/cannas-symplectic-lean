import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Actual time-dependent vector fields pushed out of one chart

The Euclidean extension has a fixed compact spatial support inside
the original chart target. Pushing by the actual inverse derivative
and zero-extending off the source produces a genuine smooth map into
the original tangent bundle. No separate chart-compatibility or
pushforward-smoothness provider is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Filter Topology Bundle
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch06TimeChartPushback

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "IE" => 𝓘(ℝ, E)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IS" => ModelWithCorners.prod (𝓘(ℝ, ℝ)) (𝓘(ℝ, E))

/-- The literal inverse-chart differential, and zero elsewhere. -/
def chartPushback (p : M) (g : ℝ × E → E) (t : ℝ) (x : M) : TangentSpace IE x := by
  classical
  exact if x ∈ (chartAt E p).source then
    mfderiv IE IE (chartAt E p).symm (chartAt E p x) (g (t, chartAt E p x))
  else 0

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem chartPushback_eq {p x : M} (g : ℝ × E → E) (t : ℝ)
    (hx : x ∈ (chartAt E p).source) :
    chartPushback p g t x =
      mfderiv IE IE (chartAt E p).symm (chartAt E p x) (g (t, chartAt E p x)) := by
  simp only [chartPushback, if_pos hx]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem chartPushback_zero_off_image (p : M) (g : ℝ × E → E) (K : Set E)
    (hgzero : ∀ t y, y ∉ K → g (t, y) = 0)
    (t : ℝ) (x : M) (hx : x ∉ (chartAt E p).symm '' K) :
    chartPushback p g t x = 0 := by
  classical
  by_cases hxs : x ∈ (chartAt E p).source
  · rw [chartPushback_eq g t hxs]
    have hy : chartAt E p x ∉ K := fun h => hx
      ⟨chartAt E p x, h, (chartAt E p).left_inv hxs⟩
    rw [hgzero t _ hy, map_zero]
  · simp only [chartPushback, if_neg hxs]

/-- On the chart source this is the actual tangent pushforward,
not a coordinate-wise placeholder. -/
theorem chartPushback_total_eq_tangentMapWithin {p x : M}
    (g : ℝ × E → E) (t : ℝ) (hx : x ∈ (chartAt E p).source) :
    (⟨x, chartPushback p g t x⟩ : TangentBundle IE M) =
      tangentMapWithin IE IE (chartAt E p).symm (chartAt E p).target
        (⟨chartAt E p x, g (t, chartAt E p x)⟩ : TangentBundle IE E) := by
  let e := chartAt E p
  have hy : e x ∈ e.target := e.map_source hx
  have hInv : ContMDiffOn IE IE ∞ e.symm e.target := contMDiffOn_chart_symm
  have hsm : ContMDiffAt IE IE ∞ e.symm (e x) :=
    (hInv (e x) hy).contMDiffAt (e.open_target.mem_nhds hy)
  have hd : mfderivWithin IE IE e.symm e.target (e x) =
      mfderiv IE IE e.symm (e x) :=
    mfderivWithin_eq_mfderiv (e.open_target.uniqueMDiffWithinAt hy)
      (hsm.mdifferentiableAt (by simp))
  rw [chartPushback_eq g t hx]
  change (⟨x, mfderiv IE IE e.symm (e x) (g (t, e x))⟩ : TangentBundle IE M) =
    ⟨e.symm (e x), mfderivWithin IE IE e.symm e.target (e x) (g (t, e x))⟩
  rw [hd, e.left_inv hx]

/-- A compactly supported chart extension is smooth as a map into
the genuine spatial tangent bundle, with time jointly varying. -/
theorem chartPushback_smooth [T2Space M] (p : M) (g : ℝ × E → E)
    (hg : ContDiff ℝ ∞ g) (K : Set E) (hK : IsCompact K)
    (hKU : K ⊆ (chartAt E p).target)
    (hgzero : ∀ t y, y ∉ K → g (t, y) = 0) :
    ContMDiff IS 𝓘(ℝ, E).tangent ∞
      (fun z : ℝ × M => (⟨z.2, chartPushback p g z.1 z.2⟩ : TangentBundle IE M)) := by
  intro z
  let e := chartAt E p
  by_cases hx : z.2 ∈ e.source
  · have he : ContMDiffAt IE IE ∞ e z.2 :=
      (contMDiffOn_chart (I := IE) (x := p) z.2 hx).contMDiffAt (e.open_source.mem_nhds hx)
    have hA : ContMDiffAt IS IE ∞ (fun q : ℝ × M => e q.2) z :=
      he.comp z contMDiffAt_snd
    have ht : ContMDiffAt IS IR ∞ (fun q : ℝ × M => q.1) z := contMDiffAt_fst
    have hpair : ContMDiffAt IS 𝓘(ℝ, ℝ × E) ∞
        (fun q : ℝ × M => (q.1, e q.2)) z :=
      ht.prodMk_space hA
    have hB : ContMDiffAt IS IE ∞ (fun q : ℝ × M => g (q.1, e q.2)) z :=
      hg.contMDiff.contMDiffAt.comp z hpair
    let Q (q : ℝ × M) : TangentBundle IE E := ⟨e q.2, g (q.1, e q.2)⟩
    have hQ : ContMDiffAt IS 𝓘(ℝ, E).tangent ∞ Q z := by
      change ContMDiffAt IS 𝓘(ℝ, E).tangent ∞
        ((tangentBundleModelSpaceDiffeomorph IE (⊤ : ℕ∞)).symm ∘
          fun q : ℝ × M => (e q.2, g (q.1, e q.2))) z
      apply (tangentBundleModelSpaceDiffeomorph IE (⊤ : ℕ∞)).symm.contMDiffAt.comp z
      rw [← modelWithCornersSelf_prod]
      exact hA.prodMk_space hB
    have hInv : ContMDiffOn IE IE ∞ e.symm e.target := contMDiffOn_chart_symm
    have hT := hInv.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      e.open_target.uniqueMDiffOn
    have hzQ : (Q z).proj ∈ e.target := e.map_source hx
    have hopen : IsOpen ((TotalSpace.proj : TangentBundle IE E → E) ⁻¹' e.target) :=
      e.open_target.preimage (FiberBundle.continuous_proj E (TangentSpace IE (M := E)))
    have hTA : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
        (tangentMapWithin IE IE e.symm e.target) (Q z) :=
      (hT (Q z) hzQ).contMDiffAt (hopen.mem_nhds hzQ)
    apply (hTA.comp z hQ).congr_of_eventuallyEq
    filter_upwards [(e.open_source.preimage continuous_snd).mem_nhds hx] with q hq
    exact chartPushback_total_eq_tangentMapWithin g q.1 hq
  · have hImage : IsCompact (e.symm '' K) :=
      hK.image_of_continuousOn (e.continuousOn_symm.mono hKU)
    have hxImage : z.2 ∉ e.symm '' K := by
      rintro ⟨y, hy, hEq⟩
      exact hx (hEq ▸ e.map_target (hKU hy))
    have hZ : ContMDiff IS 𝓘(ℝ, E).tangent ∞
        (fun q : ℝ × M => (⟨q.2, (0 : TangentSpace IE q.2)⟩ : TangentBundle IE M)) :=
      (contMDiff_zeroSection ℝ (TangentSpace IE)).comp contMDiff_snd
    apply hZ.contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(hImage.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hxImage]
      with q hq
    exact congrArg (fun v : TangentSpace IE q.2 =>
      (⟨q.2, v⟩ : TangentBundle IE M)) (chartPushback_zero_off_image p g K hgzero q.1 q.2 hq)

/-- Recovering an original tangent vector after coordinate readout
uses both actual chart derivatives, with no extra inverse premise. -/
theorem chartPushback_coordinate_readout {p x : M} {t : ℝ}
    (g : ℝ × E → E) (β : E → ℝ) (X : ℝ → (y : M) → TangentSpace IE y)
    (hx : x ∈ (chartAt E p).source)
    (hg : g (t, chartAt E p x) =
      β (chartAt E p x) •
        mfderiv IE IE (chartAt E p) x (X t x)) :
    chartPushback p g t x = β (chartAt E p x) • X t x := by
  rw [chartPushback_eq g t hx, hg, map_smul]
  congr 1
  have hInv := (mdifferentiable_chart (I := IE) p).symm_comp_deriv hx
  exact congrArg (fun A : E →L[ℝ] E => A (X t x)) hInv

end CannasHarness.Smooth.Ch06TimeChartPushback
