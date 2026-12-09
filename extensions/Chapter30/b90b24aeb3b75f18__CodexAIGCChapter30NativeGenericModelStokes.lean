import CannasHarness.CodexAIGCChapter30NativeStokesClosed
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Compact ordinary Stokes with the actual chosen model space, ordered
frame, and its additive Haar measure. Only the underlying true Euclidean
divergence theorem and the previously proved chart partition are reused. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000

noncomputable section
open scoped ContDiff Manifold BigOperators Topology
open Module Set Filter MeasureTheory
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.CompactEuclideanStokes

namespace CannasHarness.Smooth.NativeOrientedIntegration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem basisCoordinates_frame (b : Basis (Fin (n+1)) ℝ E) (i : Fin (n+1)) :
    b.equivFun.symm.toContinuousLinearEquiv (coordinateFrame n i) = b i := by
  change b.equivFun.symm (Pi.single i 1) = b i
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  rw [b.equivFun_self]
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

/-- An actual smooth compactly supported form on the linear model has
zero integral of its exterior derivative in the specified ordered frame,
for the actual Haar normalization used by the manifold integral. -/
theorem integral_extDeriv_basis_eq_zero
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin (n+1)) ℝ E)
    (A : E → E [⋀^Fin n]→L[ℝ] ℝ) (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) :
    (∫ x, extDeriv A x b ∂μ) = 0 := by
  let L := b.equivFun.symm.toContinuousLinearEquiv
  let ν : Measure E := Measure.map L.toHomeomorph volume
  letI : ν.IsAddHaarMeasure := L.isAddHaarMeasure_map volume
  let P : Coordinates n → Coordinates n [⋀^Fin n]→L[ℝ] ℝ :=
    fun y => (A (L y)).compContinuousLinearMap L.toContinuousLinearMap
  let T : (E [⋀^Fin n]→L[ℝ] ℝ) →L[ℝ] (Coordinates n [⋀^Fin n]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM L.toContinuousLinearMap
  have hP : ContDiff ℝ ∞ P := T.contDiff.comp (hA.comp L.contDiff)
  have hPs : HasCompactSupport P := (hc.comp_homeomorph L.toHomeomorph).comp_left T.map_zero
  have hder (x : Coordinates n) : fderiv ℝ L x = L.toContinuousLinearMap :=
    L.toContinuousLinearMap.fderiv
  have hd (y : Coordinates n) :
      extDeriv P y (coordinateFrame n) = extDeriv A (L y) b := by
    unfold P
    have h2 : minSmoothness ℝ 2 ≤ ∞ := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top)
    have H := extDeriv_pullback (x := y) (hA.differentiable (by simp) (L y))
      (L.contDiff.contDiffAt : ContDiffAt ℝ ∞ L y) h2
    simp only [hder] at H
    rw [H]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
    congr 1
    funext i
    exact basisCoordinates_frame b i
  have hcoord := integral_extDeriv_eq_zero P hP hPs
  have hzero : (∫ x, extDeriv A x b ∂ν) = 0 := by
    rw [show ν = Measure.map L.toHomeomorph volume by rfl,
      L.toHomeomorph.measurableEmbedding.integral_map]
    change (∫ x : Coordinates n, extDeriv A (L x) b) = 0
    simpa only [hd] using hcoord
  have hμ := Measure.isAddLeftInvariant_eq_smul μ ν
  rw [hμ, integral_smul_nnreal_measure, hzero, smul_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A real chart integral, supported on an actual compact subset of its
source, satisfies Stokes in the same chosen basis and Haar normalization. -/
theorem chartIntegral_exteriorDerivative_basis_eq_zero
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin (n+1)) ℝ E)
    (A : Form E M n) (hA : A.IsSmooth) (p : M) {K : Set M}
    (hc : IsCompact K) (hs : K ⊆ (chartAt E p).source) (hz : ∀ x ∉ K, A x = 0) :
    topFormChartIntegral μ b A.exteriorDerivative p (chartAt E p).target = 0 := by
  let e := chartAt E p
  let F : E → ℝ := fun y => extDeriv (zeroExtendChart A p) y b
  have hF : ∀ y ∉ e.target, F y = 0 := by
    intro y hy
    have hny : y ∉ e '' K := by
      rintro ⟨x,hx,rfl⟩
      exact hy (e.map_source (hs hx))
    dsimp [F]
    rw [extDeriv_zeroExtendChart_eq_zero_of_notMem A p hc hs hz hny]
    rfl
  have he : EqOn (topFormCoefficient b A.exteriorDerivative p) F e.target := by
    intro y hy
    unfold topFormCoefficient F
    rw [inChart_exteriorDerivative_zeroExtendChart A hA p hy]
  unfold topFormChartIntegral
  rw [setIntegral_congr_fun e.open_target.measurableSet he,
    setIntegral_eq_integral_of_forall_compl_eq_zero hF]
  exact integral_extDeriv_basis_eq_zero μ b _ (zeroExtendChart_contDiff A hA p hc hs hz)
    (zeroExtendChart_hasCompactSupport A p hc hs hz)

variable [T2Space M] [CompactSpace M]

/-- True compact boundaryless Stokes with the same manifold carrier,
orientation, ordered frame and additive Haar measure as excision. -/
theorem compactTopIntegral_exteriorDerivative_basis_eq_zero
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin (n+1)) ℝ E)
    (ho : PositiveAtlas b M) (A : Form E M n) (hA : A.IsSmooth) :
    compactTopIntegral μ b A.exteriorDerivative = 0 := by
  let P := (compactChartCutoffs (E := E) (M := M)).2
  have hsum := compactTopIntegral_derivative_sum_weighted μ b
    (rfl : n+1=n+1) P (⟨A, hA⟩ : SmoothForms n)
  change compactTopIntegral μ b A.exteriorDerivative =
    ∑ i, compactTopIntegral μ b (weightForm (P.weight i) A).exteriorDerivative at hsum
  rw [hsum]
  apply Finset.sum_eq_zero
  intro i _
  let η := weightForm (P.weight i) A
  have hη : η.IsSmooth := weightForm_isSmooth _ (P.smooth i) A hA
  have hz : ∀ x ∉ tsupport (P.weight i), η x = 0 := by
    intro x hx
    have h0 : P.weight i x = 0 := by
      by_contra h
      exact hx (subset_tsupport (P.weight i) h)
    simp [η, weightForm, h0]
  rw [compactTopIntegral_eq_singleChart μ b ho _ (nativeExteriorDerivative_isSmooth _ hη)
    (P.center i) (P.compact i) (P.subordinate i)
    (fun _ hx => exteriorDerivative_eq_zero_off_closed η isClosed_closure hz hx)]
  exact chartIntegral_exteriorDerivative_basis_eq_zero μ b η hη (P.center i)
    (P.compact i) (P.subordinate i) hz

end CannasHarness.Smooth.NativeOrientedIntegration
