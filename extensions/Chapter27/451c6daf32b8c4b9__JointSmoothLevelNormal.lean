import CannasHarness.ActualFlatMomentRank
import CannasHarness.SmoothPartialLevelCoordinate
import CannasHarness.PartialChartHessian
import CannasHarness.ActualPartialChartHessian
import CannasHarness.ActualNormalDescent
import CannasHarness.CodexAIGCChapter27FlatChartKernel
import CannasHarness.CodexAIGCChapter27NativeRangeHessian
import CannasHarness.CodexAIGCChapter27HessianNormalSlice
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Actual regular partial moment level in an actual critical normal
chart, with the critical locus on the resulting zero-normal slice. -/
set_option autoImplicit false
noncomputable section
open Set ChartedSpace Function Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27JointSmoothLevelNormal

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27ActualFlatMomentRank
open CannasHarness.Chapter27SmoothPartialLevelCoordinate Ch27PartialChartHessian

open Ch27ActualNormalDescent
open Ch27FlatChartKernel Ch27NativeRangeHessian

/-- A native smooth coordinate for the fixed partial level, normalized at its center. -/
def HasPartialLevelSmoothHessian {K N W : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : K × N → W) (h : K × N → ℝ) (U : Set (K × N)) (critical : K × N → Prop) : Prop :=
  ∃ e : OpenPartialHomeomorph (K × N) (K × N),
    e.source ⊆ U ∧ 0 ∈ e.source ∧ e 0 = 0 ∧
    ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
    HasFDerivAt e (ContinuousLinearMap.id ℝ (K × N)) 0 ∧
    (∀ y ∈ e.source, (f y = f 0 ↔ e y ∈ (fderiv ℝ f 0).ker) ∧
      (e y).2 = y.2 ∧ ((e y).2 = 0 ↔ critical y)) ∧
    ∀ u v : K × N,
      fderiv ℝ (fderiv ℝ (h ∘ e.symm)) 0 u v = fderiv ℝ (fderiv ℝ h) 0 u v

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- Produce the partial level coordinates and the canonical descended Hessian
using exactly the same actual flat chart and the same genuine height. -/
theorem actual_regular_smooth_partial_level_normal_chart {I : Type*} [Fintype I] (n : ℕ) :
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
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,K × N) ∞ κ κ.source ∧
        ContMDiffOn 𝓘(ℝ,K × N) 𝓘(ℝ,E) ∞ κ.symm κ.target ∧
        HasNormalDescent
          (fun (y : K × N) (i : I) ↦ μ (κ.symm y) (Y i))
          (fun y : K × N ↦ μ (κ.symm y) X) ∧
        HasPartialLevelSmoothHessian
          (fun (y : K × N) (i : I) ↦ μ (κ.symm y) (Y i))
          (fun y : K × N ↦ μ (κ.symm y) X) κ.target
          (fun y ↦ (show E →L[ℝ] ℝ from
            mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) (κ.symm y)) = 0) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X Y p hp e D K N d hd
  obtain ⟨κ,hκp,hκ0,hκ,hκs,hflat,hsur⟩ :=
    actual_flat_partial_moment_rank n ψ w μ hm hψ X Y p hp hd
  refine ⟨κ,hκp,hκ0,hκ,hκs,?_⟩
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
  let C : K →L[ℝ] (I → ℝ) :=
    L.comp ((ContinuousLinearMap.id ℝ K).prod (0 : K →L[ℝ] N))
  have hsC : Surjective C := hs
  obtain ⟨B,hB⟩ := C.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsC)
  have hBr (a : I → ℝ) : L (B a,0) = a :=
    congrArg (fun A : (I → ℝ) →L[ℝ] (I → ℝ) ↦ A a) hB
  obtain ⟨c,hc0,hcs,hc0v,hcf,hci,hcd,hcl⟩ :=
    regularVector_smooth_coordinate_preserving_normal
      f κ.target κ.open_target 0 hK0 hf L hfd.hasFDerivAt B hBr
  let h : K × N → ℝ := fun y ↦ μ (κ.symm y) X
  let H : M → ℝ := fun q ↦ μ q X
  let Ev : (TorusVector n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H := Ev.contDiff.contMDiff.comp hm.smooth
  have hh : ContDiffOn ℝ ∞ h κ.target := (hH.comp_contMDiffOn hκs).contDiffOn
  have hhi : κ.symm 0 = p := (congrArg κ.symm hκ0).symm.trans (κ.left_inv hκp)
  have hκa := (hκs 0 hK0).contMDiffAt (κ.open_target.mem_nhds hK0)
  have hcder := mfderiv_comp (0 : K × N) (hH.mdifferentiableAt (by simp))
    (hκa.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hcder
  change fderiv ℝ h 0 =
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H (κ.symm 0)).comp
      (mfderiv 𝓘(ℝ,K × N) 𝓘(ℝ,E) κ.symm 0) at hcder
  rw [hhi] at hcder
  have hcrit : fderiv ℝ h 0 = 0 := by
    rw [hcder]
    let A : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H p
    let B : K × N →L[ℝ] E := mfderiv 𝓘(ℝ,K × N) 𝓘(ℝ,E) κ.symm 0
    change A.comp B = 0
    have hA : A = 0 := hp
    rw [hA, ContinuousLinearMap.zero_comp]
  have hh₂ : ContDiffOn ℝ 2 h κ.target :=
    hh.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  let Hess : (K × N) →L[ℝ] (K × N) →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ h) 0
  let T : Submodule ℝ (K × N) := (LinearMap.inl ℝ K N).range
  obtain ⟨hker,hsym,_,_⟩ := actualMomentHessian_generatorRange_nondegenerate n ψ w μ hm hψ X p hp
  have hdim : Module.finrank ℝ (fderiv ℝ (fderiv ℝ (H ∘ e.symm)) (e p)).ker =
      Module.finrank ℝ K := by
    change Module.finrank ℝ (fderiv ℝ (fderiv ℝ (componentInChart μ X p)) (e p)).ker = _
    rw [hker]
  have hcritOnFlat (q : M) (hq : q ∈ κ.source) (hz : (κ q).2 = 0) :
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H q : E →L[ℝ] ℝ) = 0 := (hflat q hq).mpr hz
  obtain ⟨hT,_,_⟩ := chartHessian_ker_eq_tangent_and_normal_nondegenerate
    H hH κ p hκp hκ0 hκ hκs hcritOnFlat hdim hsym
  change Hess.ker = T at hT
  have hCs : ∀ u v, Hess u v = Hess v u := by
    have hhd : ContDiffOn ℝ ∞ h κ.target := (hH.comp_contMDiffOn hκs).contDiffOn
    have hc := hhd.contDiffAt (κ.open_target.mem_nhds hK0)
    exact hc.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)
  refine ⟨hasNormalDescent_of_ambient f h hT hCs hs, ?_⟩
  change HasPartialLevelSmoothHessian f h κ.target _
  refine ⟨c,hcs,hc0,hc0v,hcf,hci,hcd,?_,?_⟩
  · intro y hy
    obtain ⟨heq,hn⟩ := hcl y hy
    have hj := hflat (κ.symm y) (κ.map_target (hcs hy))
    rw [κ.right_inv (hcs hy)] at hj
    have hz : (c y).2 = y.2 := by simpa using hn
    refine ⟨?_,hz,?_⟩
    · change f y = f 0 ↔ L (c y) = 0
      rw [heq,sub_eq_zero]
    · rw [hz]
      exact hj.symm
  · exact hessian_in_normalized_partial_chart c h κ.target κ.open_target hcs
      hc0 hc0v hcd
      (hci.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) hh₂ hcrit

end CannasHarness.Smooth.Ch27JointSmoothLevelNormal
