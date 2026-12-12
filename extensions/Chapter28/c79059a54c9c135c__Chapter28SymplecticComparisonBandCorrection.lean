import CannasHarness.Chapter28OriginalBandGaugePatching

/-! ACTUAL correction of a genuine LOCAL comparison map, not just a
formal scalar gauge. A global compact-band gauge is postcomposed with the
actual local comparison, preserving its literal open source, native
smooth inverse, full moment, equivariance and full native two-form. It
implements a prescribed actual overlap phase on a smaller whole band
and leaves the comparison unchanged away from that overlap band.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28SymplecticComparisonBandCorrection
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter28OriginalBandGaugePatching
local notation "MI" => 𝓘(ℝ,ℂ)
local notation "RI" => 𝓘(ℝ,ℝ)
local notation "CI" => 𝓘(ℝ,CircleModel)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold MI ∞ N]

/-- Actual native two-form preservation under postcomposition of a local
smooth comparison by a global symplectic diffeomorphism. This is a native
chain-rule calculation, not a formal pullback composition assumption. -/
theorem postcompose_symplectic_comparison (η : SymplecticForm ℂ M) (θ : SymplecticForm ℂ N)
    (e : OpenPartialHomeomorph M N) (he : ContMDiffOn MI MI ∞ e e.source)
    (heForm : ∀ q ∈ e.source, Form.pullback e θ.form q = η.form q)
    (G : N ≃ₘ⟮MI,MI⟯ N) (hGForm : Form.pullback G θ.form = θ.form) :
    ∀ q ∈ e.source, Form.pullback (e.transHomeomorph G.toHomeomorph) θ.form q = η.form q := by
  intro q hq
  have heAt := (he q hq).contMDiffAt (e.open_source.mem_nhds hq)
  have hd := mfderiv_comp q (G.contMDiff.mdifferentiableAt (by simp)) (heAt.mdifferentiableAt (by simp))
  have hpres := congrFun hGForm (e q)
  change (θ.form (G (e q))).compContinuousLinearMap
    (mfderiv MI MI G (e q)) = θ.form (e q) at hpres
  change (θ.form (G (e q))).compContinuousLinearMap
    (mfderiv MI MI ((G : N → N) ∘ (e : M → N)) q) = η.form q
  rw [hd]
  change ((θ.form (G (e q))).compContinuousLinearMap
    (mfderiv MI MI G (e q))).compContinuousLinearMap (mfderiv MI MI e q) = η.form q
  rw [hpres]
  exact heForm q hq

/-- A prescribed ACTUAL smooth local overlap phase produces an ACTUAL
adjusted local comparison. No extended phase, correction map, inverse,
pullback law or matching on the smaller band is supplied. The original
local comparison is natural input, not an assumed global classification.
-/
theorem exists_actual_comparison_band_correction
    (ψ : SmoothAction CircleModel Circle ℂ M) (χ : SmoothAction CircleModel Circle ℂ N)
    (η : SymplecticForm ℂ M) (θ : SymplecticForm ℂ N)
    (μ : M → CircleModel →L[ℝ] ℝ) (ν : N → CircleModel →L[ℝ] ℝ)
    (hn : IsMomentMap χ θ ν) (hθ : χ.IsSymplectic θ)
    (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn MI MI ∞ e e.source) (hi : ContMDiffOn MI MI ∞ e.symm e.target)
    (heForm : ∀ q ∈ e.source, Form.pullback e θ.form q = η.form q)
    (heMom : ∀ q ∈ e.source, ν (e q) = μ q)
    (heEq : ∀ (u : Circle) (q : M), q ∈ e.source → e (ψ.action u q) = χ.action u (e q))
    (h : ℝ → Circle) (J : Set ℝ) (hJ : IsOpen J) (hh : ContMDiffOn RI CI ∞ h J)
    (c : ℝ) (hc : c ∈ J) :
    ∃ (r R : ℝ), 0 < r ∧ r < R ∧ closedBall c R ⊆ J ∧
      ∃ e' : OpenPartialHomeomorph M N, e'.source = e.source ∧
        ContMDiffOn MI MI ∞ e' e'.source ∧ ContMDiffOn MI MI ∞ e'.symm e'.target ∧
        (∀ q ∈ e'.source, ν (e' q) = μ q) ∧
        (∀ (u : Circle) (q : M), q ∈ e'.source → e' (ψ.action u q) = χ.action u (e' q)) ∧
        (∀ q ∈ e'.source, Form.pullback e' θ.form q = η.form q) ∧
        (∀ q ∈ e.source, μ q generatorModel ∈ closedBall c r →
          e' q = χ.action (h (μ q generatorModel)) (e q)) ∧
        ∀ q ∈ e.source, R ≤ dist (μ q generatorModel) c → e' q = e q := by
  obtain ⟨r,R,hr,hrR,hRJ,G,hGMom,hGEq,hGForm,hGBand,hGOut,_hGJ,_hGFixed⟩ :=
    exists_original_smooth_symplectic_band_correction χ θ ν hn hθ h J hJ hh c hc
  let e' := e.transHomeomorph G.toHomeomorph
  have hSource : e'.source = e.source := rfl
  have heF : ContMDiffOn MI MI ∞ e' e'.source := G.contMDiff.comp_contMDiffOn he
  have hiF : ContMDiffOn MI MI ∞ e'.symm e'.target :=
    hi.comp G.symm.contMDiff.contMDiffOn (fun _ hx ↦ hx)
  refine ⟨r,R,hr,hrR,hRJ,e',hSource,heF,hiF,?_,?_,?_,?_,?_⟩
  · intro q hq
    exact (hGMom (e q)).trans (heMom q hq)
  · intro u q hq
    change G (e (ψ.action u q)) = χ.action u (G (e q))
    rw [heEq u q hq,hGEq]
  · exact postcompose_symplectic_comparison η θ e he heForm G hGForm
  · intro q hq hBand
    change G (e q) = χ.action (h (μ q generatorModel)) (e q)
    have hRead : ν (e q) generatorModel = μ q generatorModel :=
      congrArg (fun ξ : CircleModel →L[ℝ] ℝ ↦ ξ generatorModel) (heMom q hq)
    rw [← hRead]
    exact hGBand (e q) (hRead.symm ▸ hBand)
  · intro q hq hBand
    change G (e q) = e q
    apply hGOut
    rw [heMom q hq]
    exact hBand

end CannasHarness.Chapter28SymplecticComparisonBandCorrection
