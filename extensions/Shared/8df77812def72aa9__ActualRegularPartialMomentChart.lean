import CannasHarness.ActualFlatMomentRank
import CannasHarness.PartialLevelActualChart

/-! Actual regular partial moment level in an actual critical normal
chart, with the critical locus on the resulting zero-normal slice. -/
set_option autoImplicit false
noncomputable section
open Set ChartedSpace Function
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27ActualRegularPartialMomentChart

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27ActualFlatMomentRank
open CannasHarness.Chapter27PartialLevelActualChart

def HasPartialLevelModel {K N W : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : K × N → W) (U : Set (K × N)) (critical : K × N → Prop) : Prop :=
  ∃ (L : K × N →L[ℝ] W), L = fderiv ℝ f 0 ∧
    ∃ V : Set (K × N), IsOpen V ∧ 0 ∈ V ∧ V ⊆ U ∧
      ∃ T : Set ((L.toLinearMap.comp (LinearMap.inl ℝ K N)).ker × N),
        IsOpen T ∧ 0 ∈ T ∧
        ∃ h : {y : K × N // y ∈ V ∧ f y = f 0} ≃ₜ T,
          (∀ y, y.val = 0 → (h y).val = 0) ∧
          (∀ y, (h y).val.2 = y.val.2) ∧
          ∀ y, (h y).val.2 = 0 ↔ critical y.val

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem actual_regular_partial_moment_critical_slice {I : Type*} [Fintype I] (n : ℕ) :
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
        HasPartialLevelModel
          (fun (y : K × N) (i : I) ↦ μ (κ.symm y) (Y i)) κ.target
          (fun y ↦ (show E →L[ℝ] ℝ from
            mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) (κ.symm y)) = 0) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X Y p hp e D K N d hd
  obtain ⟨κ,hκp,hκ0,_,hκs,hflat,hsur⟩ :=
    actual_flat_partial_moment_rank n ψ w μ hm hψ X Y p hp hd
  refine ⟨κ,hκp,hκ0,?_⟩
  let f : K × N → I → ℝ := fun y i ↦ μ (κ.symm y) (Y i)
  let L : K × N →L[ℝ] (I → ℝ) := fderiv ℝ f 0
  have hK0 : (0 : K × N) ∈ κ.target := hκ0 ▸ κ.map_source hκp
  have hfi (i : I) : ContDiffOn ℝ ∞ (fun y ↦ f y i) κ.target := by
    let Ev : (TorusVector n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Y i)
    have hh : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun q ↦ μ q (Y i)) :=
      Ev.contDiff.contMDiff.comp hm.smooth
    exact (hh.comp_contMDiffOn hκs).contDiffOn
  have hf : ContDiffOn ℝ ∞ f κ.target := contDiffOn_pi.mpr hfi
  have hfd : DifferentiableAt ℝ f 0 :=
    ((hf 0 hK0).contDiffAt (κ.open_target.mem_nhds hK0)).differentiableAt (by simp)
  have hpi (i : I) : ((ContinuousLinearMap.proj i).comp L) =
      fderiv ℝ (fun y ↦ f y i) 0 :=
    ((ContinuousLinearMap.proj i).hasFDerivAt.comp (0 : K × N) hfd.hasFDerivAt).fderiv.symm
  have hs : Surjective (fun k : K ↦ L (k,0)) := by
    intro a
    obtain ⟨k,hk⟩ := hsur a
    refine ⟨k,funext fun i ↦ ?_⟩
    have hp' := congrArg (fun Q : K × N →L[ℝ] ℝ ↦ Q (k,0)) (hpi i)
    change (L (k,0)) i = fderiv ℝ (fun y ↦ f y i) 0 (k,0) at hp'
    exact hp'.trans (congrFun hk i)
  obtain ⟨V,hVo,hV0,hV, T,hTo,hT0,h,h0,hn⟩ :=
    actual_partialLevel_product_chart f κ.target κ.open_target hK0 hf L hfd.hasFDerivAt hs
  change HasPartialLevelModel f κ.target _
  refine ⟨L,rfl,V,hVo,hV0,hV,T,hTo,hT0,h,h0,hn,?_⟩
  intro y
  have hy := hV y.property.1
  have hy' := hflat (κ.symm y.val) (κ.map_target hy)
  rw [κ.right_inv hy] at hy'
  rw [hn]
  exact hy'.symm

end CannasHarness.Smooth.Ch27ActualRegularPartialMomentChart
