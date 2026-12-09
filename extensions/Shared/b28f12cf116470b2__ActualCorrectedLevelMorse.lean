import CannasHarness.ActualMomentMultiplier
import CannasHarness.SplitLevelMorse

set_option autoImplicit false
noncomputable section
open Set Function ChartedSpace
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.Ch27ActualCorrectedLevelMorse

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27ActualMomentMultiplier
open Ch27ActualSplitLevel Ch27SplitLevelMorse
open CannasHarness.Chapter27PartialKernelProduct

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- At a constrained critical point of the original actual moment component,
the true fixed partial level has a smooth Morse–Bott quadratic model for that
original centered height. The quadratic form is the actual normal Hessian block
of the multiplier-corrected component. -/
theorem actual_corrected_partial_level_morse {I : Type*} [Fintype I] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (Y : I → TorusVector n) (p : M)
      (L : E →L[ℝ] (I → ℝ)),
      HasFDerivAt (fun y i ↦ componentInChart μ (Y i) p y) L (chartAt E p p) →
      Surjective L →
      (∀ v ∈ L.ker, fderiv ℝ (componentInChart μ X p) (chartAt E p p) v = 0) →
      ∃ a : I → ℝ, let Z := X - ∑ i, a i • Y i
        let D := fderiv ℝ (fundamentalInChart ψ Z p) (chartAt E p p)
        let K := D.ker
        let N := D.toLinearMap.range
        ∃ κ : OpenPartialHomeomorph M (K × N),
          p ∈ κ.source ∧ κ p = 0 ∧
          let f : K × N → I → ℝ := fun y i ↦ μ (κ.symm y) (Y i)
          let h : K × N → ℝ := fun y ↦ μ (κ.symm y) Z
          let A := fderiv ℝ f 0
          let T := tangentKernel A
          ∃ (σ : (T × N) ≃L[ℝ] A.ker)
            (e : OpenPartialHomeomorph (K × N) (K × N))
            (m : OpenPartialHomeomorph (T × N) (T × N)),
            e.source ⊆ κ.target ∧ (0 : K × N) ∈ e.source ∧ e 0 = 0 ∧
            ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
            (κ.symm (e.symm (σ (0 : T × N)).val) = p) ∧
            (∀ y ∈ e.source, f y = f 0 ↔ e y ∈ A.ker) ∧
            (∀ x ∈ m.source, (σ x).val ∈ e.target) ∧
            (0 : T × N) ∈ m.source ∧ m 0 = 0 ∧
            ContDiffOn ℝ ∞ m m.source ∧ ContDiffOn ℝ ∞ m.symm m.target ∧
            ∀ x ∈ m.source, let q := κ.symm (e.symm (σ x).val)
              (∀ i, μ q (Y i) = μ p (Y i)) ∧ (m x).1 = x.1 ∧
              μ q X - μ p X = (1 / 2 : ℝ) *
                fderiv ℝ (fderiv ℝ h) 0 (0,(m x).2) (0,(m x).2) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X Y p L hL hsur hcrit
  obtain ⟨a,hp,heq⟩ := actual_moment_multiplier ψ w μ hm X Y p L hL hsur hcrit
  let Z := X - ∑ i, a i • Y i
  let d : E →ₗ[ℝ] (I → ℝ) := LinearMap.pi
    (fun i ↦ (fderiv ℝ (componentInChart μ (Y i) p) (chartAt E p p)).toLinearMap)
  have hproj (i : I) :
      (ContinuousLinearMap.proj i).comp L =
        fderiv ℝ (componentInChart μ (Y i) p) (chartAt E p p) :=
    (((ContinuousLinearMap.proj i).hasFDerivAt.comp (chartAt E p p) hL).fderiv).symm
  have hd : Surjective d := by
    intro b
    obtain ⟨v,hv⟩ := hsur b
    refine ⟨v,funext fun i ↦ ?_⟩
    change fderiv ℝ (componentInChart μ (Y i) p) (chartAt E p p) v = b i
    rw [← hproj i, ContinuousLinearMap.comp_apply, hv]
    rfl
  obtain ⟨κ,hκp,hκ0,_,hκi,⟨σ,hσ,_⟩,hdesc,hchart⟩ :=
    actual_regular_smooth_partial_level_split_chart n ψ w μ hm hψ Z Y p hp hd
  let D := fderiv ℝ (fundamentalInChart ψ Z p) (chartAt E p p)
  let K := D.ker
  let N := D.toLinearMap.range
  let f : K × N → I → ℝ := fun y i ↦ μ (κ.symm y) (Y i)
  let H : M → ℝ := fun q ↦ μ q Z
  let h : K × N → ℝ := H ∘ κ.symm
  let ev : (TorusVector n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ Z
  have hmZ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H :=
    ev.contDiff.contMDiff.comp hm.smooth
  have hh : ContDiffOn ℝ ∞ h κ.target := (hmZ.comp_contMDiffOn hκi).contDiffOn
  let crit : K × N → Prop := fun y ↦
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H (κ.symm y) : E →L[ℝ] ℝ) = 0
  have hcritChart (y : K × N) (hy : y ∈ κ.target) (hc : crit y) :
      fderiv ℝ h y = 0 := by
    have hκa := (hκi y hy).contMDiffAt (κ.open_target.mem_nhds hy)
    have hhcomp := mfderiv_comp y (hmZ.mdifferentiableAt (by simp))
      (hκa.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hhcomp
    change fderiv ℝ h y =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H (κ.symm y)).comp
        (mfderiv 𝓘(ℝ,K × N) 𝓘(ℝ,E) κ.symm y) at hhcomp
    rw [hhcomp, show mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H (κ.symm y) = 0 from hc,
      ContinuousLinearMap.zero_comp]
    rfl
  obtain ⟨e,m,hes,he,he0,hfe,hie,hlev,hmem,hm0,hm00,hmS,hmI,hform⟩ :=
    split_regular_level_morse f h κ.target crit κ.open_target hh hcritChart hdesc hchart σ hσ
  refine ⟨a,κ,hκp,hκ0,σ,e,m,hes,he,he0,hfe,hie,?_,hlev,hmem,hm0,hm00,hmS,hmI,?_⟩
  · have heinv : e.symm (0 : K × N) = 0 :=
      (congrArg e.symm he0).symm.trans (e.left_inv he)
    have hκinv : κ.symm (0 : K × N) = p :=
      (congrArg κ.symm hκ0).symm.trans (κ.left_inv hκp)
    rw [map_zero]
    change κ.symm (e.symm 0) = p
    rw [heinv,hκinv]
  intro x hx
  obtain ⟨_,hlevel,hmX,hscalar⟩ := hform x hx
  have hκinv : κ.symm (0 : K × N) = p :=
    (congrArg κ.symm hκ0).symm.trans (κ.left_inv hκp)
  let q := κ.symm (e.symm (σ x).val)
  have hyi (i : I) : μ q (Y i) = μ p (Y i) := by
    have ht := congrFun hlevel i
    change μ q (Y i) = μ (κ.symm 0) (Y i) at ht
    exact ht.trans (congrArg (fun r : M ↦ μ r (Y i)) hκinv)
  refine ⟨hyi,hmX,?_⟩
  change μ q Z - μ (κ.symm 0) Z = _ at hscalar
  rw [hκinv] at hscalar
  exact (heq q hyi).symm.trans hscalar

end CannasHarness.Smooth.Ch27ActualCorrectedLevelMorse
