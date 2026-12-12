import CannasHarness.Chapter28HamiltonianBandComparison
import CannasHarness.Chapter28ActualComparisonTransitionPhase
import CannasHarness.Chapter28OriginalBandGaugePatching

/-! Actual one-cut gluing with NO supplied overlap compatibility. The
true smooth transition phase is derived, its inverse is cut off by the
proved global symplectic gauge construction, and the corrected right map
is natively glued to the unchanged left comparison across a true collar.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CorrectedNativeOneCut
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter28OneCutHeightHomeomorph
open CannasHarness.Chapter28HamiltonianBandComparison
open CannasHarness.Chapter28ActualComparisonTransitionPhase
open CannasHarness.Chapter28OriginalBandGaugePatching
local notation "MI" => 𝓘(ℝ,ℂ)
local notation "RI" => 𝓘(ℝ,ℝ)
local notation "CI" => 𝓘(ℝ,CircleModel)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold MI ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- CONSTRUCT a native full-moment equivariant symplectic one-cut
comparison from TWO actual comparisons at an actual regular overlap.
No phase, logarithm, compatible collar, correction, piecewise inverse or
smoothness at the cut is input. The whole left comparison is unchanged
at and below the cut, permitting a genuine finite extension induction.
-/
theorem exists_corrected_native_oneCut
    (ψ : SmoothAction CircleModel Circle ℂ M) (χ : SmoothAction CircleModel Circle ℂ N)
    (η : SymplecticForm ℂ M) (θ : SymplecticForm ℂ N)
    (μ : M → CircleModel →L[ℝ] ℝ) (ν : N → CircleModel →L[ℝ] ℝ)
    (hm : IsMomentMap ψ η μ) (hn : IsMomentMap χ θ ν)
    (hη : ψ.IsSymplectic η) (hθ : χ.IsSymplectic θ)
    (hEffM : ψ.IsEffective) (hEffN : χ.IsEffective)
    (C D : HamiltonianBandComparison ψ χ η θ μ ν) (p : M)
    (hpC : p ∈ C.map.source) (hpD : p ∈ D.map.source)
    (hp : ¬∀ u : Circle, ψ.action u p = p) :
    ∃ E : HamiltonianBandComparison ψ χ η θ μ ν,
      E.domain = cutDomain C.domain D.domain (μ p generatorModel) ∧
      ∀ x : M, μ x generatorModel ≤ μ p generatorModel → E.map x = C.map x := by
  obtain ⟨J,hJ,hpJ,_hBand,h,hh,hPhase⟩ :=
    exists_actual_comparison_transition_phase ψ χ η θ μ ν hm hn hη hθ hEffM hEffN
      C.map D.map C.smooth D.smooth
      (fun u _ hx ↦ source_saturated C hm u hx) (fun u _ hx ↦ source_saturated D hm u hx)
      C.equivariant D.equivariant C.full_moment D.full_moment p hpC hpD hp
  let c := μ p generatorModel
  have hpCD : c ∈ C.domain ∩ D.domain := by
    have hC := hpC
    have hD := hpD
    rw [C.source_band] at hC
    rw [D.source_band] at hD
    exact ⟨hC,hD⟩
  let W := J ∩ (C.domain ∩ D.domain)
  have hW : IsOpen W := hJ.inter (C.domain_open.inter D.domain_open)
  have hpW : c ∈ W := ⟨hpJ,hpCD⟩
  have hInv : ContMDiffOn RI CI ∞ (fun t ↦ (h t)⁻¹) W := hh.inv.mono inter_subset_left
  obtain ⟨r,R,hr,hrR,hRW,G,hGMom,hGEq,hGForm,hGInner,_hGOut,_hGOff,_hGFixed⟩ :=
    exists_original_smooth_symplectic_band_correction χ θ ν hn hθ
      (fun t ↦ (h t)⁻¹) W hW hInv c hpW
  let D' := postcompose D G hGMom hGEq hGForm
  let V := ball c r
  have hVo : IsOpen V := isOpen_ball
  have hcV : c ∈ V := mem_ball_self hr
  have hVW (t : ℝ) (ht : t ∈ V) : t ∈ W := by
    apply hRW
    change dist t c ≤ R
    exact (show dist t c < r from ht).le.trans hrR.le
  have hV : V ⊆ C.domain ∩ D'.domain := fun t ht ↦ (hVW t ht).2
  have hAgree : EqOn C.map D'.map ((fun x ↦ μ x generatorModel) ⁻¹' V) := by
    intro x hx
    have hxW := hVW (μ x generatorModel) hx
    have hxD : x ∈ D.map.source := D.source_band.symm ▸ hxW.2.2
    have hRead : ν (D.map x) generatorModel = μ x generatorModel :=
      congrArg (fun ξ : CircleModel →L[ℝ] ℝ ↦ ξ generatorModel) (D.full_moment x hxD)
    have hxInner : ν (D.map x) generatorModel ∈ closedBall c r := by
      rw [hRead]
      exact ball_subset_closedBall hx
    have he : D'.map x = C.map x := by
      change G (D.map x) = C.map x
      rw [hGInner (D.map x) hxInner,hRead,hPhase x hxW.1,← χ.mul,inv_mul_cancel,χ.one]
    exact he.symm
  let E := nativeOneCut hm hn C D' c V hVo hcV hV hAgree
  refine ⟨E,rfl,?_⟩
  intro x hx
  exact nativeOneCut_left hm hn C D' c V hVo hcV hV hAgree x hx

end CannasHarness.Chapter28CorrectedNativeOneCut
