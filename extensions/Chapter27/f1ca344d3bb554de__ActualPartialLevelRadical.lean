import CannasHarness.ActualFlatMomentRank
import CannasHarness.CodexAIGCChapter27FlatChartKernel
import CannasHarness.CodexAIGCChapter27NativeRangeHessian
import CannasHarness.CodexAIGCChapter27HessianNormalSlice
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option autoImplicit false
noncomputable section
open Set ChartedSpace Function
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27ActualPartialLevelRadical

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27ActualFlatMomentRank
open Ch27FlatChartKernel Ch27NativeRangeHessian
open CannasHarness.Chapter27HessianNormalSlice

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- On the actual flat chart, use the derivative of the genuine partial moment equations.
The Hessian restricted to its kernel has exactly the zero-normal radical. -/
def HasRestrictedRadical {K N W : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : K × N → W) (h : K × N → ℝ) : Prop :=
  let L := fderiv ℝ f 0
  let C := fderiv ℝ (fderiv ℝ h) 0
  C.ker = (LinearMap.inl ℝ K N).range ∧
  (∀ v : L.ker, (∀ w : L.ker, C v.val w.val = 0) ↔ v.val.2 = 0) ∧
  Function.Surjective (fun v : L.ker ↦ v.val.2)

theorem actual_regular_partial_moment_restricted_radical {I : Type*} [Fintype I] (n : ℕ) :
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
        HasRestrictedRadical
          (fun (y : K × N) (i : I) ↦ μ (κ.symm y) (Y i))
          (fun y ↦ μ (κ.symm y) X) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X Y p hp e D K N d hd
  obtain ⟨κ,hκp,hκ0,hκ,hκs,hflat,hsur⟩ :=
    actual_flat_partial_moment_rank n ψ w μ hm hψ X Y p hp hd
  refine ⟨κ,hκp,hκ0,?_⟩
  let f : K × N → I → ℝ := fun y i ↦ μ (κ.symm y) (Y i)
  let L : K × N →L[ℝ] (I → ℝ) := fderiv ℝ f 0
  have hK0 : (0 : K × N) ∈ κ.target := hκ0 ▸ κ.map_source hκp
  have hμ (Z : TorusVector n) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun q ↦ μ q Z) :=
    (ContinuousLinearMap.apply ℝ ℝ Z).contDiff.contMDiff.comp hm.smooth
  have hfi (i : I) : ContDiffOn ℝ ∞ (fun y ↦ f y i) κ.target :=
    ((hμ (Y i)).comp_contMDiffOn hκs).contDiffOn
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
    have h := congrArg (fun Q : K × N →L[ℝ] ℝ ↦ Q (k,0)) (hpi i)
    exact h.trans (congrFun hk i)
  let H : M → ℝ := fun q ↦ μ q X
  let h : K × N → ℝ := H ∘ κ.symm
  let C : (K × N) →L[ℝ] (K × N) →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ h) 0
  let T : Submodule ℝ (K × N) := (LinearMap.inl ℝ K N).range
  obtain ⟨hker,hsym,_,_⟩ := actualMomentHessian_generatorRange_nondegenerate n ψ w μ hm hψ X p hp
  have hdim : Module.finrank ℝ (fderiv ℝ (fderiv ℝ (H ∘ e.symm)) (e p)).ker =
      Module.finrank ℝ K := by
    change Module.finrank ℝ (fderiv ℝ (fderiv ℝ (componentInChart μ X p)) (e p)).ker = _
    rw [hker]
  have hcrit (q : M) (hq : q ∈ κ.source) (hz : (κ q).2 = 0) :
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H q : E →L[ℝ] ℝ) = 0 := (hflat q hq).mpr hz
  obtain ⟨hT,_,_⟩ := chartHessian_ker_eq_tangent_and_normal_nondegenerate
    H (hμ X) κ p hκp hκ0 hκ hκs hcrit hdim hsym
  change C.ker = T at hT
  have hCs : ∀ u v, C u v = C v u := by
    have hhd : ContDiffOn ℝ ∞ h κ.target := ((hμ X).comp_contMDiffOn hκs).contDiffOn
    have hc := hhd.contDiffAt (κ.open_target.mem_nhds hK0)
    exact hc.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)
  have hTzero (z : K × N) : z ∈ T ↔ z.2 = 0 := by
    constructor
    · rintro ⟨k,rfl⟩
      rfl
    · intro hz
      refine ⟨z.1, ?_⟩
      exact Prod.ext rfl hz.symm
  have hLT : Surjective (L.toLinearMap.comp T.subtype) := by
    intro a
    obtain ⟨k,hk⟩ := hs a
    exact ⟨⟨(k,0),(hTzero (k,0)).2 rfl⟩, hk⟩
  change HasRestrictedRadical f h
  refine ⟨hT, ?_, ?_⟩
  · intro v
    constructor
    · intro hv
      apply (hTzero v.val).1
      rw [← hT]
      change C v.val = 0
      apply ContinuousLinearMap.ext
      intro y
      obtain ⟨k,z,hy⟩ := exists_radical_add_level_tangent T L.toLinearMap hLT y
      have hk : C k.val = 0 := by
        change k.val ∈ C.ker
        rw [hT]
        exact k.property
      change C v.val y = 0
      rw [hy,map_add,hv z,hCs v.val k.val,hk]
      simp
    · intro hz w
      have hv : v.val ∈ C.ker := hT.symm ▸ (hTzero v.val).2 hz
      change C v.val = 0 at hv
      change C v.val w.val = 0
      rw [hv]
      rfl
  · intro y
    obtain ⟨k,z,he⟩ := exists_radical_add_level_tangent T L.toLinearMap hLT (0,y)
    refine ⟨z, ?_⟩
    have hk := (hTzero k.val).1 k.property
    have hv := congrArg Prod.snd he
    change y = k.val.2 + z.val.2 at hv
    simpa only [hk,zero_add] using hv.symm

end CannasHarness.Smooth.Ch27ActualPartialLevelRadical
