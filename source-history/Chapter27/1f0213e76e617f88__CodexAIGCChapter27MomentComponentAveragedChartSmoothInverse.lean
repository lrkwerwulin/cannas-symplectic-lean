import CannasHarness.CodexAIGCChapter27MomentComponentAveragedChartSmooth

/-! Cannas da Silva, January 2006, Homework 21(2–3), pp.174–175,
PDF182:b004 and PDF183:b001–b002. Upgrade the already verified genuine
Haar-coordinate local inverse to an actual smooth local diffeomorphism
by restricting to an open neighborhood of invertible derivatives. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open Set Filter ChartedSpace
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27MomentComponentAveragedChartSmoothInverse

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentInvariantChartNeighborhood Ch27MomentComponentTangentRepresentation
open Ch27MomentComponentAveragedChartDerivative Ch27MomentComponentAveragedChartInverse
open Ch27MomentComponentAveragedChartSmooth

section Restrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Restrict the existing open partial homeomorphism, without changing
its actual forward and inverse functions, to the open invertible
derivative locus inside the already smooth neighborhood. -/
theorem smoothInverse_restrictOpen_of_isUnit (I : OpenPartialHomeomorph E E)
    (O : Set E) (hO : IsOpen O) (x : E) (hxO : x ∈ O) (hxI : x ∈ I.source)
    (hA : ContDiffOn ℝ ∞ (I : E → E) O) (hDx : IsUnit (fderiv ℝ (I : E → E) x)) :
    ∃ J : OpenPartialHomeomorph E E,
      (J : E → E) = I ∧ (J.symm : E → E) = I.symm ∧
      x ∈ J.source ∧ J.source ⊆ O ∧
      ContDiffOn ℝ ∞ (J : E → E) J.source ∧ ContDiffOn ℝ ∞ J.symm J.target := by
  let D : E → E →L[ℝ] E := fderiv ℝ (I : E → E)
  let U : Set (E →L[ℝ] E) := {L | IsUnit L}
  let V : Set E := O ∩ D ⁻¹' U
  have hD : ContinuousOn D O := ((contDiffOn_infty_iff_fderiv_of_isOpen hO).mp hA).2.continuousOn
  have hU : IsOpen U := Units.isOpen
  have hV : IsOpen V := hD.isOpen_inter_preimage hO hU
  let J : OpenPartialHomeomorph E E := I.restrOpen V hV
  have hj : (J : E → E) = I := rfl
  have hji : (J.symm : E → E) = I.symm := rfl
  have hsource : J.source = I.source ∩ V := OpenPartialHomeomorph.restrOpen_source I V hV
  have hxJ : x ∈ J.source := hsource.symm ▸ ⟨hxI,hxO,hDx⟩
  have hsub : J.source ⊆ O := by
    intro y hy
    rw [hsource] at hy
    exact hy.2.1
  have hJ : ContDiffOn ℝ ∞ (J : E → E) J.source := by
    rw [hj]
    exact hA.mono hsub
  have hJs : ContDiffOn ℝ ∞ J.symm J.target := by
    intro y hy
    have hz : J.symm y ∈ J.source := J.map_target hy
    have hzO : J.symm y ∈ O := hsub hz
    have hu : IsUnit (D (J.symm y)) := by
      rw [hsource] at hz
      exact hz.2.2
    obtain ⟨u,hu⟩ := hu
    let L : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit u
    have hL : (L : E →L[ℝ] E) = D (J.symm y) := hu
    have hCs : ContDiffAt ℝ ∞ (I : E → E) (J.symm y) := hA.contDiffAt (hO.mem_nhds hzO)
    have hDiff : HasFDerivAt (J : E → E) (L : E →L[ℝ] E) (J.symm y) := by
      rw [hj,hL]
      exact (hCs.differentiableAt (by simp)).hasFDerivAt
    have hCJ : ContDiffAt ℝ ∞ (J : E → E) (J.symm y) := by
      rw [hj]
      exact hCs
    exact (J.contDiffAt_symm hy hDiff hCJ).contDiffWithinAt
  exact ⟨J,hj,hji,hxJ,hsub,hJ,hJs⟩

end Restrict

section Actual

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- The genuine normalized Haar coordinate map has an actual local
smooth inverse on an open target containing zero. Its source stays
inside the original invariant chart image. -/
theorem actualMomentAveragedChartInCoordinates_smoothLocalInverse (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (hm : IsMomentMap ψ w μ) (X : TorusVector n) (p : M)
      (hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0),
      let H := torusGeneratedClosedSubgroup X
      let e := chartAt E p
      let A := actualMomentAveragedChartInCoordinates n ψ w μ hm X p hp
      ∃ J : OpenPartialHomeomorph E E, (J : E → E) = A ∧ e p ∈ J.source ∧
        J.source ⊆ e '' subgroupActionCore ψ H e.source ∧
        (0 : E) ∈ J.target ∧ J.symm 0 = e p ∧
        ContDiffOn ℝ ∞ (J : E → E) J.source ∧ ContDiffOn ℝ ∞ J.symm J.target := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm X p hp
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let e := chartAt E p
  let x := e p
  let A := actualMomentAveragedChartInCoordinates n ψ w μ hm X p hp
  obtain ⟨I,hI,hxI,_,_,_⟩ := actualMomentAveragedChartInCoordinates_localInverse n ψ w μ hm X p hp
  obtain ⟨r,hr,himage,hCd,_⟩ :=
    actualMomentAveragedChartInCoordinates_smooth_allOrders n ψ w μ hm X p hp
  let O : Set E := Metric.ball x r
  have hO : IsOpen O := Metric.isOpen_ball
  have hxO : x ∈ O := Metric.mem_ball_self hr
  have hCI : ContDiffOn ℝ ∞ (I : E → E) O := by
    rw [hI]
    exact hCd
  have hA : HasFDerivAt A (ContinuousLinearMap.id ℝ E) x :=
    actualMomentAveragedChartInCoordinates_hasFDerivAt_center n ψ w μ hm X p hp
  have hDI : IsUnit (fderiv ℝ (I : E → E) x) := by
    rw [hI,hA.fderiv,← ContinuousLinearMap.one_def]
    exact isUnit_one
  obtain ⟨J,hJ,_,hxJ,hJO,hF,hB⟩ := smoothInverse_restrictOpen_of_isUnit I O hO x hxO hxI hCI hDI
  have hJA : (J : E → E) = A := hJ.trans hI
  have hAx : A x = 0 := actualMomentAveragedChartInCoordinates_center_zero n ψ w μ hm X p hp
  have hJx : J x = 0 := (congrFun hJA x).trans hAx
  have ht : (0 : E) ∈ J.target := hJx ▸ J.map_source hxJ
  have hi : J.symm (0 : E) = x := by rw [← hJx,J.left_inv hxJ]
  exact ⟨J,hJA,hxJ,hJO.trans himage,ht,hi,hF,hB⟩

end Actual

end CannasHarness.Smooth.Ch27MomentComponentAveragedChartSmoothInverse
