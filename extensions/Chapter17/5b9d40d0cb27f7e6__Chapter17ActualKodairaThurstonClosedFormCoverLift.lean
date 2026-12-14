import CannasHarness.Chapter17ActualKodairaThurstonGlobalAtlasPeriodsAndExactness
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Pull an arbitrary actual closed smooth covector field on the original
Kodaira–Thurston quotient back to the literal real cover, with genuine
chart recovery and invariance for the actual deck permutations. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualKodairaThurston

theorem ktRealChart_of_cover_projection (x z : Phase) :
    (ktComplexChart x).symm (ktComplexCoordinates z) = ktProjection z := by
  rw [ktComplexChart_symm_apply,ktComplexCoordinates_leftInverse z]

theorem ktComplexCoordinate_mem_chartTarget {x z : Phase} (h : z ∈ ktLocalCube x) :
    ktComplexCoordinates z ∈ (ktComplexChart x).target := by
  rw [ktComplexChart_target]
  change ktRealCoordinates (ktComplexCoordinates z) ∈ ktLocalCube x
  rwa [ktComplexCoordinates_leftInverse z]

/-- The derivative of the true quotient in the preferred real view of
its original chart, computed through any actual covering sheet. -/
theorem ktRealPreferredChartProjection_hasFDerivAt (x z : Phase)
    (h : z ∈ ktLocalCube x) :
    HasFDerivAt (chartAt KTComplex (ktProjection z) ∘ ktProjection)
      ((fderiv ℝ (chartAt KTComplex (ktProjection z) ∘ (ktComplexChart x).symm)
        (ktComplexCoordinates z)).comp (fderiv ℝ ktComplexCoordinates z)) z := by
  let q := ktProjection z
  let C := chartAt KTComplex q
  have hc : ContDiffAt ℝ ω (C ∘ (ktComplexChart x).symm) (ktComplexCoordinates z) := by
    have hy₀ : C ∈ Set.range ktComplexChart := chart_mem_atlas KTComplex q
    obtain ⟨y,hy⟩ := hy₀
    have hq : (ktComplexChart x).symm (ktComplexCoordinates z) ∈ (ktComplexChart y).source := by
      rw [hy,ktRealChart_of_cover_projection]
      exact mem_chart_source KTComplex q
    have hT : ktComplexCoordinates z ∈ (ktComplexTransition x y).source := by
      rw [ktComplexTransition,OpenPartialHomeomorph.trans_source]
      exact ⟨ktComplexCoordinate_mem_chartTarget h,hq⟩
    rw [← hy]
    exact ((ktComplexTransition_contDiffOn x y ω).restrict_scalars ℝ).contDiffAt
      ((ktComplexTransition x y).open_source.mem_nhds hT)
  have hn : (ω : ℕ∞ω) ≠ 0 := by decide
  have he : (C ∘ (ktComplexChart x).symm) ∘ ktComplexCoordinates = C ∘ ktProjection := by
    funext t
    change C ((ktComplexChart x).symm (ktComplexCoordinates t)) = C (ktProjection t)
    rw [ktRealChart_of_cover_projection]
  have hd := (hc.differentiableAt hn).hasFDerivAt.comp z
    ((ktComplexCoordinates_realContDiff ω).differentiable hn z).hasFDerivAt
  rw [he] at hd
  exact hd

def ktActualOneFormCoverLift (α : KTNativeOneForm) (z : Phase) : Phase →L[ℝ] ℝ :=
  (α (ktProjection z)).comp (fderiv ℝ (chartAt KTComplex (ktProjection z) ∘ ktProjection) z)

theorem ktActualOneFormCoverLift_local (α : KTNativeOneForm) (x z : Phase)
    (h : z ∈ ktLocalCube x) :
    ktActualOneFormCoverLift α z =
      (ktActualChartFormCoefficients α x (ktComplexCoordinates z)).comp (fderiv ℝ ktComplexCoordinates z) := by
  unfold ktActualOneFormCoverLift ktActualChartFormCoefficients
  rw [ktRealChart_of_cover_projection, (ktRealPreferredChartProjection_hasFDerivAt x z h).fderiv]
  rfl

theorem ktActualOneFormCoverLift_local_eventually (α : KTNativeOneForm) (z : Phase) :
    ktActualOneFormCoverLift α =ᶠ[𝓝 z] fun r =>
      (ktActualChartFormCoefficients α z (ktComplexCoordinates r)).comp (fderiv ℝ ktComplexCoordinates r) := by
  have h : ∀ᶠ r in 𝓝 z, r ∈ ktLocalCube z :=
    (ktLocalCube_isOpen z).mem_nhds (ktLocalCube_self z)
  exact h.mono fun r hr => ktActualOneFormCoverLift_local α z r hr

theorem ktActualOneFormCoverLift_smooth (α : KTNativeOneForm) (h : KTAtlasOneFormSmooth α) :
    ContDiff ℝ ∞ (ktActualOneFormCoverLift α) := by
  apply contDiff_iff_contDiffAt.2
  intro z
  have hb := (h z).contDiffAt ((ktComplexChart z).open_target.mem_nhds
    (ktComplexCoordinate_mem_chartTarget (ktLocalCube_self z)))
  have hκ := ktComplexCoordinates_realContDiff ∞
  have hD : ContDiff ℝ ∞ (fderiv ℝ ktComplexCoordinates) :=
    (ktComplexCoordinates_realContDiff ω).fderiv_right le_top
  exact ((hb.comp z hκ.contDiffAt).clm_comp hD.contDiffAt).congr_of_eventuallyEq
    (ktActualOneFormCoverLift_local_eventually α z)

theorem ktActualOneFormCoverLift_closed (α : KTNativeOneForm)
    (hs : KTAtlasOneFormSmooth α) (hc : KTAtlasOneFormClosed α) (z u v : Phase) :
    fderiv ℝ (ktActualOneFormCoverLift α) z u v =
      fderiv ℝ (ktActualOneFormCoverLift α) z v u := by
  let C : KTComplex → KTComplex →L[ℝ] ℝ := ktActualChartFormCoefficients α z
  let κ : Phase → KTComplex := ktComplexCoordinates
  have hw := ktComplexCoordinate_mem_chartTarget (ktLocalCube_self z)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by decide
  have hC : DifferentiableAt ℝ C (κ z) :=
    ((hs z).contDiffAt ((ktComplexChart z).open_target.mem_nhds hw)).differentiableAt hn
  have hκ : DifferentiableAt ℝ κ z := (ktComplexCoordinates_realContDiff ∞).differentiable hn z
  have hκ' : DifferentiableAt ℝ (fderiv ℝ κ) z :=
    ((ktComplexCoordinates_realContDiff ω).fderiv_right (m := ∞) le_top).differentiable hn z
  have h2 : IsSymmSndFDerivAt ℝ κ z :=
    (ktComplexCoordinates_realContDiff ω).contDiffAt.isSymmSndFDerivAt_of_omega
  have hC2 (s t : KTComplex) : fderiv ℝ C (κ z) s t = fderiv ℝ C (κ z) t s :=
    sub_eq_zero.mp (hc z (κ z) hw s t)
  have hD := ((hC.hasFDerivAt.comp z hκ.hasFDerivAt).clm_comp hκ'.hasFDerivAt).fderiv
  have hEq : fderiv ℝ (ktActualOneFormCoverLift α) z =
      fderiv ℝ (fun r => ((C ∘ κ) r).comp (fderiv ℝ κ r)) z :=
    (ktActualOneFormCoverLift_local_eventually α z).fderiv_eq
  rw [hEq,hD]
  change C (κ z) (fderiv ℝ (fderiv ℝ κ) z u v) +
      fderiv ℝ C (κ z) (fderiv ℝ κ z u) (fderiv ℝ κ z v) =
    C (κ z) (fderiv ℝ (fderiv ℝ κ) z v u) +
      fderiv ℝ C (κ z) (fderiv ℝ κ z v) (fderiv ℝ κ z u)
  rw [h2.eq u v,hC2 (fderiv ℝ κ z u) (fderiv ℝ κ z v)]

/-- Exact invariance of the lifted arbitrary form under the actual deck
permutation, using differentiation of the literal projection equality. -/
theorem ktActualOneFormCoverLift_deck (α : KTNativeOneForm) (γ : PrintedGamma) (z : Phase) :
    (ktActualOneFormCoverLift α (γ • z)).comp (fderiv ℝ (fun r => γ • r : Phase → Phase) z) =
      ktActualOneFormCoverLift α z := by
  let q := ktProjection z
  let P : Phase → KTComplex := chartAt KTComplex q ∘ ktProjection
  let G : Phase → Phase := fun r => γ • r
  have hq : ktProjection (G z) = q := ktProjection_smul γ z
  have hn : (∞ : ℕ∞ω) ≠ 0 := by decide
  have hγ : DifferentiableAt ℝ G z := (original_gamma_transformation_smooth γ).differentiable hn z
  have hP : DifferentiableAt ℝ P (G z) := by
    have hp := (ktRealPreferredChartProjection_hasFDerivAt (G z) (G z) (ktLocalCube_self _)).differentiableAt
    rw [hq] at hp
    exact hp
  have he : P ∘ G = P := by
    funext t
    change chartAt KTComplex q (ktProjection (γ • t)) = chartAt KTComplex q (ktProjection t)
    rw [ktProjection_smul]
  have hd := (hP.hasFDerivAt.comp z hγ.hasFDerivAt).fderiv
  rw [he] at hd
  change ((α (ktProjection (G z))).comp
    (fderiv ℝ (chartAt KTComplex (ktProjection (G z)) ∘ ktProjection) (G z))).comp
      (fderiv ℝ G z) = (α q).comp (fderiv ℝ P z)
  rw [hq]
  apply ContinuousLinearMap.ext
  intro t
  exact congrArg (fun D : Phase →L[ℝ] KTComplex => α q (D t)) hd.symm

/-- Exact recovery of the original chart covector by the true inverse
coordinates of the old complex homeomorphism. -/
theorem ktActualOneFormCoverLift_recovers_chart (α : KTNativeOneForm) (x : Phase)
    {w : KTComplex} (h : w ∈ (ktComplexChart x).target) :
    (ktActualOneFormCoverLift α (ktRealCoordinates w)).comp (fderiv ℝ ktRealCoordinates w) =
      ktActualChartFormCoefficients α x w := by
  let z := ktRealCoordinates w
  have hz : z ∈ ktLocalCube x := h
  have hw : ktComplexCoordinates z = w := ktComplexCoordinates_rightInverse w
  have hn : (ω : ℕ∞ω) ≠ 0 := by decide
  have hC := ((ktComplexCoordinates_realContDiff ω).differentiable hn z).hasFDerivAt
  have hR := ((ktRealCoordinates_realContDiff ω).differentiable hn w).hasFDerivAt
  have hI : ktComplexCoordinates ∘ ktRealCoordinates = id := funext ktComplexCoordinates_rightInverse
  have hd := hC.comp w hR
  rw [hI] at hd
  have hi : (fderiv ℝ ktComplexCoordinates z).comp (fderiv ℝ ktRealCoordinates w) =
      ContinuousLinearMap.id ℝ KTComplex := hd.unique (hasFDerivAt_id w)
  rw [ktActualOneFormCoverLift_local α x z hz,hw]
  apply ContinuousLinearMap.ext
  intro u
  exact congrArg (fun D : KTComplex →L[ℝ] KTComplex => ktActualChartFormCoefficients α x w (D u)) hi

#print axioms ktRealPreferredChartProjection_hasFDerivAt
#print axioms ktActualOneFormCoverLift_local
#print axioms ktActualOneFormCoverLift_smooth
#print axioms ktActualOneFormCoverLift_closed
#print axioms ktActualOneFormCoverLift_deck
#print axioms ktActualOneFormCoverLift_recovers_chart

end CannasHarness.Ch17ActualKodairaThurston
