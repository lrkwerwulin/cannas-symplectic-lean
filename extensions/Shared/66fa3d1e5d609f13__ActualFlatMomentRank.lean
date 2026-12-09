import CannasHarness.NativeFlatPartialRank

/-! Full rank of any finite family of actual partial moment components
on the parameter factor of the native flattened critical chart. -/
set_option autoImplicit false
noncomputable section
open Set ChartedSpace Function Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27ActualFlatMomentRank

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27NativeRangeNormal
open Ch27NativeCriticalPartialRank Ch27NativeFlatPartialRank

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem actual_flat_partial_moment_rank {I : Type*} [Fintype I] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (Y : I → TorusVector n) (p : M)
      (_hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0),
      let e := chartAt E p
      let D := fderiv ℝ (fundamentalInChart ψ X p) (e p)
      let K := D.ker
      let N := D.toLinearMap.range
      let d : E →ₗ[ℝ] (I → ℝ) := LinearMap.pi
        (fun i ↦ (fderiv ℝ (componentInChart μ (Y i) p) (e p)).toLinearMap)
      Surjective d →
      ∃ κ : OpenPartialHomeomorph M (K × N), p ∈ κ.source ∧ κ p = 0 ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,K × N) ∞ (κ : M → K × N) κ.source ∧
        ContMDiffOn 𝓘(ℝ,K × N) 𝓘(ℝ,E) ∞ (κ.symm : K × N → M) κ.target ∧
        (∀ q ∈ κ.source, (show E →L[ℝ] ℝ from
          mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun z : M ↦ μ z X) q) = 0 ↔ (κ q).2 = 0) ∧
        Surjective (fun k : K ↦ fun i ↦
          fderiv ℝ (fun y : K × N ↦ μ (κ.symm y) (Y i)) 0 (k,0)) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X Y p hp e D K N d hd
  obtain ⟨_,κ,hκp,hκ0,hκ,hκs,hflat⟩ :=
    actualMomentCriticalLocus_nativeRangeNormal n ψ w μ hm hψ X p hp
  have hs : Surjective (d.comp K.subtype) :=
    actual_partial_differentials_surjective_on_critical_kernel n ψ w μ hm hψ X Y p hp hd
  refine ⟨κ,hκp,hκ0,hκ,hκs,hflat,?_⟩
  intro a
  obtain ⟨v,hv⟩ := hs a
  obtain ⟨k,hk⟩ := actual_flat_inverse_preferred_lifts_critical_tangent
    n ψ w μ hm X p hp κ hκp hκ0 hκ hκs hflat v
  let G : K × N → E := fun y ↦ e (κ.symm y)
  have hz : (0 : K × N) ∈ κ.target := hκ0 ▸ κ.map_source hκp
  have hi : κ.symm 0 = p := by rw [← hκ0,κ.left_inv hκp]
  have hκAt : ContMDiffAt 𝓘(ℝ,K × N) 𝓘(ℝ,E) ∞ κ.symm 0 :=
    (hκs 0 hz).contMDiffAt (κ.open_target.mem_nhds hz)
  have hsrc : p ∈ e.source := mem_chart_source E p
  have he : e.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) := mdifferentiable_chart p
  have heAt : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e (κ.symm 0) := by
    rw [hi]
    exact he.mdifferentiableAt hsrc
  have hG : DifferentiableAt ℝ G 0 :=
    (heAt.comp (0 : K × N) (hκAt.mdifferentiableAt (by simp))).differentiableAt
  have hG0 : G 0 = e p := congrArg e hi
  have hnear : ∀ᶠ y in 𝓝 (0 : K × N), κ.symm y ∈ e.source := by
    have hto : Tendsto (κ.symm : K × N → M) (𝓝 (0 : K × N)) (𝓝 p) := by
      have hc := hκAt.continuousAt
      change Tendsto (κ.symm : K × N → M) (𝓝 (0 : K × N)) (𝓝 (κ.symm 0)) at hc
      rwa [hi] at hc
    exact hto.eventually (e.open_source.mem_nhds hsrc)
  refine ⟨k,funext fun i ↦ ?_⟩
  let z : M → ℝ := fun q ↦ μ q (Y i)
  let U : E → ℝ := componentInChart μ (Y i) p
  let Ev : (TorusVector n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Y i)
  have hzsm : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ z :=
    Ev.contDiff.contMDiff.comp hm.smooth
  have hUsm : ContDiffOn ℝ ∞ U e.target :=
    (hzsm.comp_contMDiffOn contMDiffOn_chart_symm).contDiffOn
  have hU : DifferentiableAt ℝ U (G 0) := by
    rw [hG0]
    have hx := e.map_source hsrc
    exact ((hUsm _ hx).contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hh := hU.hasFDerivAt.comp (0 : K × N) hG.hasFDerivAt
  have heq : (fun y : K × N ↦ z (κ.symm y)) =ᶠ[𝓝 (0 : K × N)] U ∘ G := by
    filter_upwards [hnear] with y hy
    change μ (κ.symm y) (Y i) = μ (e.symm (e (κ.symm y))) (Y i)
    rw [e.left_inv hy]
  have hdf := (hh.congr_of_eventuallyEq heq).fderiv
  have hv' : fderiv ℝ U (e p) v.val = a i := congrFun hv i
  change fderiv ℝ (fun y : K × N ↦ z (κ.symm y)) 0 (k,0) = a i
  rw [hdf,ContinuousLinearMap.comp_apply,hG0]
  change fderiv ℝ U (e p) (fderiv ℝ G 0 (k,0)) = a i
  rw [show fderiv ℝ G 0 (k,0) = v.val from hk]
  exact hv'

end CannasHarness.Smooth.Ch27ActualFlatMomentRank
