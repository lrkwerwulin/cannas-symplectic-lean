import CannasHarness.CodexAIGCChapter27NativeRangeNormal
import CannasHarness.LocallyConstantCriticalValues
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
noncomputable section
open Set ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27ActualScalarCriticalValues

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27NativeRangeNormal Ch27MomentComponentCriticalLocus

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- Critical values of a genuine moment component are locally constant on its
critical locus. The neighborhood is open in the original manifold. -/
theorem actualMomentComponent_criticalLocallyConstant (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ψ.IsSymplectic w →
      ∀ (X : TorusVector n) (p : M),
      let H : M → ℝ := fun q ↦ μ q X
      let C : Set M := {q | (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H q : E →L[ℝ] ℝ) = 0}
      p ∈ C → ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ C ∩ U, H q = H p := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X p H C hp
  let D := fderiv ℝ (fundamentalInChart ψ X p) (chartAt E p p)
  let K := D.ker
  let N := D.toLinearMap.range
  obtain ⟨_,κ,hpκ,h0,_,hs,hflat⟩ :=
    actualMomentCriticalLocus_nativeRangeNormal n ψ w μ hm hψ X p hp
  let i : K →L[ℝ] K × N := ContinuousLinearMap.inl ℝ K N
  have h0t : (0 : K × N) ∈ κ.target := h0 ▸ κ.map_source hpκ
  have hi0 : (0 : K) ∈ i ⁻¹' κ.target := by simpa [mem_preimage] using h0t
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp (κ.open_target.preimage i.continuous) 0 hi0
  let B := Metric.ball (0 : K) r
  have hB0 : (0 : K) ∈ B := Metric.mem_ball_self hr
  let g : K → ℝ := fun b ↦ H (κ.symm (i b))
  let ev : (TorusVector n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H := ev.contDiff.contMDiff.comp hm.smooth
  have hg (b : K) (hb : b ∈ B) : HasFDerivAt g (0 : K →L[ℝ] ℝ) b := by
    have hbt : i b ∈ κ.target := hB hb
    have hqa : κ.symm (i b) ∈ κ.source := κ.map_target hbt
    have hq : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H (κ.symm (i b)) : E →L[ℝ] ℝ) = 0 :=
      (hflat _ hqa).2 (by rw [κ.right_inv hbt]; rfl)
    have hk := (hs.contMDiffAt (κ.open_target.mem_nhds hbt)).mdifferentiableAt (by simp)
    let k : K → M := κ.symm ∘ i
    have hk' : MDifferentiableAt 𝓘(ℝ,K) 𝓘(ℝ,E) k b :=
      hk.comp b ((i.contDiff.contMDiff : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,K × N) ∞ i).mdifferentiableAt (by simp))
    have hga := (hH.mdifferentiableAt (x := k b) (by simp)).comp b hk'
    have heq := mfderiv_comp b (hH.mdifferentiableAt (x := k b) (by simp)) hk'
    rw [mfderiv_eq_fderiv] at heq
    change fderiv ℝ g b = (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H (κ.symm (i b))).comp _ at heq
    rw [hq, ContinuousLinearMap.zero_comp] at heq
    exact heq ▸ hga.differentiableAt.hasFDerivAt
  have hconst (b : K) (hb : b ∈ B) : g b = g 0 :=
    ((convex_ball (0 : K) r).is_const_of_fderivWithin_eq_zero
      (fun x hx ↦ (hg x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hg x hx).hasFDerivWithinAt.fderivWithin
        (Metric.isOpen_ball.uniqueDiffOn x hx)) hB0 hb).symm
  let U : Set M := κ.source ∩ (fun q ↦ (κ q).1) ⁻¹' B
  refine ⟨U, (continuous_fst.comp_continuousOn κ.continuousOn).isOpen_inter_preimage
    κ.open_source Metric.isOpen_ball, ⟨hpκ, ?_⟩, ?_⟩
  · change (κ p).1 ∈ B
    rw [h0]
    exact hB0
  · rintro q ⟨hq, hqκ, hqb⟩
    have hq0 : (κ q).2 = 0 := (hflat q hqκ).1 hq
    have hproj : i (κ q).1 = κ q := Prod.ext rfl hq0.symm
    have hqi : g (κ q).1 = H q := by
      change H (κ.symm (i (κ q).1)) = H q
      rw [hproj, κ.left_inv hqκ]
    have hpi : g 0 = H p := by
      change H (κ.symm (i 0)) = H p
      rw [map_zero, ← h0, κ.left_inv hpκ]
    exact hqi.symm.trans ((hconst _ hqb).trans hpi)

/-- Every actual scalar torus moment component on a compact manifold has
only finitely many critical values, for any real direction. -/
theorem actualMomentComponent_finite_criticalValues [CompactSpace M] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ψ.IsSymplectic w → ∀ X : TorusVector n,
      let H : M → ℝ := fun q ↦ μ q X
      (H '' {q | (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H q : E →L[ℝ] ℝ) = 0}).Finite := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X H
  let C : Set M := {q | (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H q : E →L[ℝ] ℝ) = 0}
  have heq : C = ⋂ g : closure (range (periodOneTorusOneParameter X)),
      {q : M | ψ.action g q = q} := by
    ext q
    exact (torus_momentComponent_critical_iff_fixed_oneParameter_closure n ψ w μ hm X q).trans
      (by simp only [mem_iInter, mem_setOf_eq, Subtype.forall])
  have hc : IsClosed C := by
    rw [heq]
    refine isClosed_iInter fun g ↦ isClosed_eq ?_ continuous_id
    have hpair : Continuous (fun q : M ↦ ((g : PeriodOneGroup n),q)) :=
      continuous_const.prodMk continuous_id
    exact ψ.smooth.continuous.comp hpair
  exact LocallyConstantCriticalValues.finite_image_of_local_constancy C hc.isCompact H
    (actualMomentComponent_criticalLocallyConstant n ψ w μ hm hψ X)

end CannasHarness.Smooth.Ch27ActualScalarCriticalValues
