import CannasHarness.CriticalPartialSignedBox
import CannasHarness.MomentRegularPartialSlices

set_option autoImplicit false
noncomputable section
open Set Function ChartedSpace QuadraticForm
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.Ch27EveryPartialHeightBox

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27ActualMomentMultiplier
open Ch27ActualSplitLevel Ch27SplitLevelMorse Ch27ActualChartNormalCompare
open Ch27ActualNormalDescent Ch27NativeRangeHessian Ch27RangedInertiaParity
open CannasHarness.Chapter27PartialKernelProduct

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

open Ch27CriticalPartialSignedBox Ch27ActualRegularPartialSlices
open CannasHarness.Chapter27LinearHeightSection
open CannasHarness.Chapter27SignedHeightInterval CannasHarness.Chapter27LocalHeightSigns

private theorem signedHeightInterval_two_sided (c d : ℝ) (hd : 0 < d) :
    (fun t : ℝ ↦ c + t) '' signedHeightInterval True True (Real.sqrt d) =
      Ioo (c - d) (c + d) := by
  have hh : signedHeightInterval True True (Real.sqrt d) = Ioo (-d) d := by
    ext t
    simp [signedHeightInterval, Real.sq_sqrt hd.le]
  rw [hh]
  ext h
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · intro hh
    exact ⟨h-c,⟨by linarith [hh.1],by linarith [hh.2]⟩,by ring⟩

theorem every_point_has_partial_height_box {I : Type*} [Fintype I] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (Y : I → TorusVector n) (p : M)
      (L : E →L[ℝ] (I → ℝ)),
      HasFDerivAt (fun y i ↦ componentInChart μ (Y i) p y) L (chartAt E p p) →
      Surjective L →
      let S : Set M := {q | ∀ i, μ q (Y i) = μ p (Y i)}
      let pS : S := ⟨p, fun _ ↦ rfl⟩
      let H : S → ℝ := fun q ↦ μ (q : M) X
      ∃ pos neg : Prop, ∀ W : Set S, IsOpen W → pS ∈ W →
        ∃ (U : Set S) (r : ℝ), 0 < r ∧ IsOpen U ∧ pS ∈ U ∧ U ⊆ W ∧
          IsPathConnected U ∧
          H '' U = (fun t : ℝ ↦ H pS + t) '' signedHeightInterval pos neg r ∧
          (∃ σ : ℝ → S, ContinuousOn σ (H '' U) ∧ σ (H pS) = pS ∧
            ∀ t ∈ H '' U, σ t ∈ U ∧ H (σ t) = t) ∧
          (∀ t : ℝ, {q ∈ U | H q = t}.Nonempty → IsPathConnected {q ∈ U | H q = t}) ∧
          ∀ q ∈ U, H q = H pS →
            (HasLocalRight H q ↔ pos) ∧ (HasLocalLeft H q ↔ neg) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X Y p L df hL
  dsimp only
  by_cases h : ∀ v ∈ L.ker, fderiv ℝ (componentInChart μ X p) (chartAt E p p) v = 0
  · exact actual_critical_partial_signed_box n ψ w μ hm hψ X Y p L df hL h
  · push Not at h
    let H₀ : M → ℝ := fun q ↦ μ q X
    let m := chartAt E p
    let y := m p
    let l := fderiv ℝ (componentInChart μ X p) y
    have hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H₀ :=
      (ContinuousLinearMap.apply ℝ ℝ X).contDiff.contMDiff.comp hm.smooth
    have hx : ContDiffOn ℝ ∞ (H₀ ∘ m.symm) m.target :=
      (hH.comp_contMDiffOn contMDiffOn_chart_symm).contDiffOn
    have hy : y ∈ m.target := m.map_source (mem_chart_source E p)
    have dh : HasFDerivAt (componentInChart μ X p) l y :=
      ((hx.contDiffAt (m.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    let S : Set M := {q | ∀ i, μ q (Y i) = μ p (Y i)}
    let H : S → ℝ := fun q ↦ H₀ q
    let pS : S := ⟨p,fun _ ↦ rfl⟩
    refine ⟨True,True,?_⟩
    intro W hW hpW
    let f : M → I → ℝ := fun q i ↦ μ q (Y i)
    have hfi (i : I) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun q ↦ μ q (Y i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (Y i)).contDiff.contMDiff.comp hm.smooth
    have hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ, I → ℝ) ∞ f := contMDiff_pi_space.mpr hfi
    obtain ⟨c,v,hpc,hc0,hv,hc⟩ :=
      actual_partialLevel_linearHeight f H₀ p hf hH L l df dh hL h
    have hset : S = {q | f q = f p} := by
      ext q
      exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
    let j := Homeomorph.setCongr hset
    let b := j.transOpenPartialHomeomorph c
    have hpb : pS ∈ b.source := by
      change j pS ∈ c.source
      exact hpc
    have hb0 : b pS = 0 := by
      change c (j pS) = 0
      exact hc0
    let Lh := l.comp L.ker.subtypeL
    have hb (q : S) (hq : q ∈ b.source) : H q - H pS = Lh (b q) := by
      change j q ∈ c.source at hq
      exact hc (j q) hq
    obtain ⟨U,d,hd,hU,hpU,hUW,hPC,hI,hsec,hsl⟩ :=
      linearHeightChart_exists_open_section_and_slices b pS hpb hb0 H Lh v hv hb
        (W ∩ b.source) (hW.inter b.open_source) ⟨hpW,hpb⟩
    refine ⟨U,Real.sqrt d,Real.sqrt_pos.2 hd,hU,hpU,hUW.trans inter_subset_left,hPC,
      hI.trans (signedHeightInterval_two_sided (H pS) d hd).symm,hsec,hsl,?_⟩
    intro q hq _hq0
    have hboth (O : Set S) (hO : IsOpen O) (hqO : q ∈ O) :
        ∃ r : ℝ, 0 < r ∧ Ioo (H q-r) (H q+r) ⊆ H '' O := by
      obtain ⟨r,γ,hr,_hγ,_he,hval⟩ := linearHeight_section_through_point b pS q H Lh v hv hb (hUW hq).2 O hO hqO
      exact ⟨r,hr,fun t ht ↦ ⟨γ t,(hval t ht).1.2,(hval t ht).2⟩⟩
    constructor
    · refine ⟨fun _ ↦ trivial,fun _ O hO hqO ↦ ?_⟩
      obtain ⟨r,hr,hsub⟩ := hboth O hO hqO
      exact ⟨r,hr,fun t ht ↦ hsub ⟨(sub_lt_self _ hr).trans ht.1,ht.2⟩⟩
    · refine ⟨fun _ ↦ trivial,fun _ O hO hqO ↦ ?_⟩
      obtain ⟨r,hr,hsub⟩ := hboth O hO hqO
      exact ⟨r,hr,fun t ht ↦ hsub ⟨ht.1,ht.2.trans (lt_add_of_pos_right _ hr)⟩⟩

end CannasHarness.Smooth.Ch27EveryPartialHeightBox
