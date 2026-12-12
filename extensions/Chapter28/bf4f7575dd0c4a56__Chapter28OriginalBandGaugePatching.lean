import CannasHarness.Chapter28ActualCircleMomentGauge
import CannasHarness.Chapter28CircleLocalGaugeCutoff

/-! CONSTRUCTED smooth symplectic band corrections on the original
Hamiltonian Circle surface. A genuine smooth local overlap phase is
extended by an actual compactly supported angle gauge. This yields a
GLOBAL original diffeomorphism, exactly the requested phase on a smaller
whole moment band and identity away from the overlap band. Fixed poles
are included in the native form calculation, not removed from the claim.
This does not yet choose a full compatible covering of comparison maps. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalBandGaugePatching
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter28OriginalMomentFiniteOrbits
open CannasHarness.Chapter28ActualCircleMomentGauge
open CannasHarness.Chapter28CircleLocalGaugeCutoff
local notation "MI" => 𝓘(ℝ,ℂ)
local notation "RI" => 𝓘(ℝ,ℝ)
local notation "CI" => 𝓘(ℝ,CircleModel)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]

/-- Given an ACTUAL smooth local overlap phase, construct a GLOBAL
native smooth symplectic correction of the original surface. Its actual
inverse, full moment preservation, exact equivariance, fixed-pole
behavior and identity off a compact inner band are all proved.
No logarithm, global phase extension, diffeomorphism, smoothness at poles,
or native pullback law is supplied as an additional assumption. -/
theorem exists_original_smooth_symplectic_band_correction
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ) (hη : ψ.IsSymplectic η)
    (h : ℝ → Circle) (J : Set ℝ) (hJ : IsOpen J) (hh : ContMDiffOn RI CI ∞ h J)
    (c : ℝ) (hc : c ∈ J) :
    ∃ (r R : ℝ), 0 < r ∧ r < R ∧ closedBall c R ⊆ J ∧
      ∃ G : M ≃ₘ⟮MI,MI⟯ M,
        (∀ q : M, μ (G q) = μ q) ∧
        (∀ (u : Circle) (q : M), G (ψ.action u q) = ψ.action u (G q)) ∧
        Form.pullback G η.form = η.form ∧
        (∀ q : M, μ q generatorModel ∈ closedBall c r → G q = ψ.action (h (μ q generatorModel)) q) ∧
        (∀ q : M, R ≤ dist (μ q generatorModel) c → G q = q) ∧
        (∀ q : M, μ q generatorModel ∉ J → G q = q) ∧
        ∀ q : M, (∀ u : Circle, ψ.action u q = q) → G q = q := by
  obtain ⟨r,R,hr,hrR,hRJ,γ,hγ,hAgree,hOut⟩ := exists_smooth_circleGauge_cutoff h J hJ hh c hc
  let H : M → ℝ := fun q ↦ μ q generatorModel
  have hH : ContMDiff MI RI ∞ H := scalar_moment_contMDiff ψ η μ hm
  have hInv (u : Circle) (q : M) : H (ψ.action u q) = H q :=
    congrArg (fun ξ : CircleModel →L[ℝ] ℝ ↦ ξ generatorModel) (originalCircle_moment_invariant ψ η μ hm u q)
  let G := momentGaugeDiffeomorph ψ H hH hInv γ hγ
  have hG (q : M) : G q = ψ.action (γ (H q)) q := rfl
  refine ⟨r,R,hr,hrR,hRJ,G,?_,?_,?_,?_,?_,?_,?_⟩
  · intro q
    exact originalCircle_moment_invariant ψ η μ hm _ q
  · intro u q
    exact momentGauge_equivariant ψ H hInv γ u q
  · exact momentGauge_pullback ψ η hη H hH hInv
      (fun q v ↦ hm.hamiltonian unitPeriodGenerator q v) γ hγ
  · intro q hq
    rw [hG,hAgree hq]
  · intro q hq
    rw [hG,hOut (H q) hq,ψ.one]
  · intro q hq
    have hDist : R ≤ dist (H q) c := by
      by_contra! hlt
      exact hq (hRJ (mem_closedBall.mpr hlt.le))
    rw [hG,hOut (H q) hDist,ψ.one]
  · intro q hq
    exact hq _

end CannasHarness.Chapter28OriginalBandGaugePatching
