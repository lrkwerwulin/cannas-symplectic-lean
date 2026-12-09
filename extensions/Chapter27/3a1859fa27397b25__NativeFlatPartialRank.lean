import CannasHarness.NativeCriticalPartialRank
import CannasHarness.CodexAIGCChapter27MomentComponentFixedVelocityEquality

/-! Transport of native critical tangent directions to the parameter
block of a genuine flattened critical chart. -/
set_option autoImplicit false
noncomputable section
open Set ChartedSpace Function Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27NativeFlatPartialRank

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentCriticalLocus Ch27MomentComponentChartHessian Ch27MomentComponentTangentRepresentation
open Ch27MomentComponentFixedLocusLocalization Ch27MomentComponentFixedVelocityEquality
open Ch27NativeRangeNormal Ch27NativeCriticalPartialRank

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem actual_flat_inverse_preferred_lifts_critical_tangent (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (X : TorusVector n) (p : M)
      (_hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0),
      let e := chartAt E p
      let D := fderiv ℝ (fundamentalInChart ψ X p) (e p)
      let K := D.ker
      let N := D.toLinearMap.range
      ∀ (κ : OpenPartialHomeomorph M (K × N))
        (_hκp : p ∈ κ.source) (_hκ0 : κ p = 0)
        (_hκ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,K × N) ∞ (κ : M → K × N) κ.source)
        (_hκs : ContMDiffOn 𝓘(ℝ,K × N) 𝓘(ℝ,E) ∞ (κ.symm : K × N → M) κ.target)
        (_hflat : ∀ q ∈ κ.source, (show E →L[ℝ] ℝ from
            mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun z : M ↦ μ z X) q) = 0 ↔ (κ q).2 = 0)
        (v : K),
        ∃ k : K, fderiv ℝ (fun y : K × N ↦ e (κ.symm y)) 0 (k,0) = v.val := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm X p hp e D K N κ hκp hκ0 hκ hκs hflat v
  let C : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e p)
  let J : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v.val
  obtain ⟨γ,hγ0,_,hγd,hγfix⟩ :=
    (actualMomentFixedCurveVelocity_iff_generatorKernel n ψ w μ hm X p hp v.val).mp v.property
  change HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ 0 (C.comp J) at hγd
  have hγt : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 p) := hγ0 ▸ hγd.continuousAt
  have hγκ : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ κ.source :=
    hγt.eventually (κ.open_source.mem_nhds hκp)
  have hκAt : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,K × N) ∞ κ p :=
    (hκ p hκp).contMDiffAt (κ.open_source.mem_nhds hκp)
  let A := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,K × N) κ p
  have hA : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,K × N) κ (γ 0) A := by
    rw [hγ0]
    exact (hκAt.mdifferentiableAt (by simp)).hasMFDerivAt
  let L := (ContinuousLinearMap.fst ℝ K N).comp (A.comp (C.comp J))
  let η : ℝ → K := fun t ↦ (κ (γ t)).1
  have hη : HasFDerivAt η L 0 := by
    have h := (hA.comp (0 : ℝ) hγd).hasFDerivAt
    exact (ContinuousLinearMap.fst ℝ K N).hasFDerivAt.comp 0 h
  let i : K →L[ℝ] K × N := (ContinuousLinearMap.id ℝ K).prod (0 : K →L[ℝ] N)
  let σ : ℝ → K × N := i ∘ η
  have hσ0 : σ 0 = 0 := by
    change ((κ (γ 0)).1, (0 : N)) = 0
    rw [hγ0,hκ0]
    rfl
  have hσ : HasFDerivAt σ (i.comp L) 0 := i.hasFDerivAt.comp 0 hη
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ), κ.symm (σ t) = γ t := by
    filter_upwards [hγκ,hγfix] with t ht hfix
    have hc := (actualRealFlowFixed_iff_closedGeneratedFixed n ψ X (γ t)).mp hfix
    have hd := (torus_momentComponent_critical_iff_fixed_oneParameter_closure n ψ w μ hm X (γ t)).mpr
      (fun g hg ↦ hc ⟨g, by
        change g ∈ (torusGeneratedClosedSubgroup X : Set (PeriodOneGroup n))
        rw [torusGeneratedClosedSubgroup_coe X]
        exact hg⟩)
    have hnormal := (hflat (γ t) ht).mp hd
    have heq : σ t = κ (γ t) := Prod.ext rfl hnormal.symm
    rw [heq,κ.left_inv ht]
  have htar : (0 : K × N) ∈ κ.target := hκ0 ▸ κ.map_source hκp
  have hinv0 : κ.symm 0 = p := by rw [← hκ0,κ.left_inv hκp]
  have hCp : ContMDiffAt 𝓘(ℝ,K × N) 𝓘(ℝ,E) ∞ κ.symm 0 :=
    (hκs 0 htar).contMDiffAt (κ.open_target.mem_nhds htar)
  have hep : e.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) := mdifferentiable_chart p
  have hEP : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e p :=
    hep.mdifferentiableAt (mem_chart_source E p)
  have hG : DifferentiableAt ℝ (fun y : K × N ↦ e (κ.symm y)) 0 := by
    have h := hEP
    rw [← hinv0] at h
    exact (h.comp 0 (hCp.mdifferentiableAt (by simp))).differentiableAt
  let G : K × N → E := fun y ↦ e (κ.symm y)
  have hGG : HasFDerivAt G (fderiv ℝ G 0) (σ 0) := by
    rw [hσ0]
    exact hG.hasFDerivAt
  have hcomp : HasFDerivAt (G ∘ σ) ((fderiv ℝ G 0).comp (i.comp L)) 0 :=
    hGG.comp 0 hσ
  let B := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  have hBC : B.comp C = ContinuousLinearMap.id ℝ E := by
    have hs := mem_chart_source E p
    have h := hep.comp_symm_deriv (e.map_source hs)
    rw [e.left_inv hs] at h
    exact h
  have hBe : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,E) e (γ 0) B := by
    rw [hγ0]
    exact hEP.hasMFDerivAt
  have heγ : HasFDerivAt (e ∘ γ) J 0 := by
    have h := (hBe.comp (0 : ℝ) hγd).hasFDerivAt
    change HasFDerivAt (e ∘ γ) ((B.comp C).comp J) 0 at h
    have hJ : (B.comp C).comp J = J :=
      (congrArg (fun T : E →L[ℝ] E ↦ T.comp J) hBC).trans (ContinuousLinearMap.id_comp J)
    exact h.congr_fderiv hJ
  have hsame : G ∘ σ =ᶠ[𝓝 (0 : ℝ)] e ∘ γ :=
    hf.mono (fun _ h ↦ congrArg e h)
  have hder := hcomp.unique (heγ.congr_of_eventuallyEq hsame)
  refine ⟨L 1, ?_⟩
  have heq := congrArg (fun Q : ℝ →L[ℝ] E ↦ Q 1) hder
  change fderiv ℝ G 0 (L 1,0) = (1 : ℝ) • v.val at heq
  rwa [one_smul] at heq

end CannasHarness.Smooth.Ch27NativeFlatPartialRank
