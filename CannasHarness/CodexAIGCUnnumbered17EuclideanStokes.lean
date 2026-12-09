import CannasHarness.CodexAIGCUnnumbered17LocalStokes

/-! Matching the coordinate Stokes theorem with the standard Euclidean
inner-product model and its canonical Mathlib measure normalization. -/
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Module
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch17EuclideanStokes

open Ch17TopFormChartIntegral Ch17TopFormPartition Ch17HodgeOverlap Ch17LocalStokes
open CompactEuclideanStokes

abbrev L2Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))
abbrev l2Frame (n : ℕ) :=
  (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis

theorem integral_extDeriv_eq_zero_l2 {n : ℕ}
    (A : L2Coordinates n → L2Coordinates n [⋀^Fin n]→L[ℝ] ℝ)
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) :
    (∫ x : L2Coordinates n, extDeriv A x (l2Frame n)) = 0 := by
  let e : Coordinates n ≃L[ℝ] L2Coordinates n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).symm
  let L : (L2Coordinates n [⋀^Fin n]→L[ℝ] ℝ) →L[ℝ]
      (Coordinates n [⋀^Fin n]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM e.toContinuousLinearMap
  let B : Coordinates n → Coordinates n [⋀^Fin n]→L[ℝ] ℝ :=
    fun x => (A (e x)).compContinuousLinearMap e.toContinuousLinearMap
  have hB : ContDiff ℝ ∞ B := L.contDiff.comp (hA.comp e.contDiff)
  have hBc : HasCompactSupport B := (hc.comp_homeomorph e.toHomeomorph).comp_left L.map_zero
  have heder (x : Coordinates n) : fderiv ℝ e x = e.toContinuousLinearMap :=
    e.toContinuousLinearMap.fderiv
  have hEq (x : Coordinates n) :
      extDeriv B x (coordinateFrame n) = extDeriv A (e x) (l2Frame n) := by
    unfold B
    have h2 : minSmoothness ℝ 2 ≤ ∞ := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top)
    have h := extDeriv_pullback (x := x) (hA.differentiable (by simp) (e x))
      (e.contDiff.contDiffAt : ContDiffAt ℝ ∞ e x) h2
    simp only [heder] at h
    rw [h]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
    congr 1
    funext i
    simp [e, coordinateFrame, l2Frame, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have h0 := integral_extDeriv_eq_zero B hB hBc
  simp only [hEq] at h0
  have hm : MeasurePreserving e := PiLp.volume_preserving_toLp _
  have hme : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [← hm.integral_comp hme]
  exact h0

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (L2Coordinates n) M] [IsManifold 𝓘(ℝ,L2Coordinates n) ∞ M]

theorem chartIntegral_exteriorDerivative_eq_zero_l2 (A : Form (L2Coordinates n) M n)
    (hA : A.IsSmooth) (p : M) {K : Set M}
    (hc : IsCompact K) (hs : K ⊆ (chartAt (L2Coordinates n) p).source)
    (hz : ∀ x ∉ K, A x = 0) :
    topFormChartIntegral volume (l2Frame n) A.exteriorDerivative p
      (chartAt (L2Coordinates n) p).target = 0 := by
  let e := chartAt (L2Coordinates n) p
  let F : L2Coordinates n → ℝ := fun y => extDeriv (zeroExtendChart A p) y (l2Frame n)
  have hF : ∀ y ∉ e.target, F y = 0 := by
    intro y hy
    have hny : y ∉ e '' K := by
      rintro ⟨x,hx,rfl⟩
      exact hy (e.map_source (hs hx))
    dsimp [F]
    rw [extDeriv_zeroExtendChart_eq_zero_of_notMem A p hc hs hz hny]
    rfl
  have he : EqOn (topFormCoefficient (l2Frame n) A.exteriorDerivative p)
      F e.target := by
    intro y hy
    have h := inChart_exteriorDerivative_zeroExtendChart A hA p hy
    unfold topFormCoefficient F
    rw [h]
  unfold topFormChartIntegral
  rw [setIntegral_congr_fun e.open_target.measurableSet he,
    setIntegral_eq_integral_of_forall_compl_eq_zero hF]
  exact integral_extDeriv_eq_zero_l2 _ (zeroExtendChart_contDiff A hA p hc hs hz)
    (zeroExtendChart_hasCompactSupport A p hc hs hz)

variable [T2Space M] {ι : Type*} [Fintype ι]

theorem finiteTopIntegral_exteriorDerivative_singleChart_eq_zero_l2
    (ho : PositiveAtlas (l2Frame n) M)
    (A : Form (L2Coordinates n) M n) (hA : A.IsSmooth)
    (P : FiniteChartCutoffs ι (L2Coordinates n) M) (p : M) {K : Set M}
    (hc : IsCompact K) (hs : K ⊆ (chartAt (L2Coordinates n) p).source)
    (hz : ∀ x ∉ K, A x = 0) :
    finiteTopIntegral volume (l2Frame n) A.exteriorDerivative P = 0 := by
  rw [finiteTopIntegral_singleChart volume _ ho _ (realExteriorDerivative_isSmooth A hA)
    P p hc hs (fun _ hx => exteriorDerivative_eq_zero_off_closed A hc.isClosed hz hx)]
  exact chartIntegral_exteriorDerivative_eq_zero_l2 A hA p hc hs hz

#print axioms integral_extDeriv_eq_zero_l2
#print axioms chartIntegral_exteriorDerivative_eq_zero_l2
#print axioms finiteTopIntegral_exteriorDerivative_singleChart_eq_zero_l2

end CannasHarness.Smooth.Ch17EuclideanStokes
