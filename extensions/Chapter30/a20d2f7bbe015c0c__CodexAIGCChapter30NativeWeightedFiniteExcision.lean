import CannasHarness.CodexAIGCChapter30NativeWeightedShellChartTransfer
import CannasHarness.CodexAIGCChapter30NativeCutoffFiniteLimit

/-! Genuine finite signed shell excision under explicitly supplied
disjoint compatible charts and a common smooth cutoff profile family.
Neither the integral identity nor its numerical local limit is an input. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6200000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped Manifold ContDiff Topology BigOperators Interval
open Metric Set Filter MeasureTheory Module
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeCartanBoundary
open CannasHarness.Smooth.NativeOrientedIntegration
open CannasHarness.Smooth.NativeCutoffStokes

namespace CannasHarness.Smooth.NativeCartanExcision

variable {m : ℕ}

theorem flatShellCoeff_zero_off_closedBall {ε : ℝ} (hε : 0 < ε)
    (A : Form (Model (m+1)) (Model (m+1)) (m*2+1)) {z : Model (m+1)}
    (hz : z ∉ closedBall (0 : Model (m+1)) (2*ε)) :
    squaredRadialCorrectionCoeff (flatSquaredScaledCutoff ε) A z = 0 := by
  have hz' : 2*ε < ‖z‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hz
  have he : flatWeightedShellCutoff (m := m) ε =ᶠ[𝓝 z] fun _ => (1:ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz'] with y hy
    exact flatWeightedShellCutoff_one hε y hy.le
  let B : NativeAlt (Model (m+1)) (m*2+1) := A z
  unfold squaredRadialCorrectionCoeff
  change wedgeCovector (fderiv ℝ (flatWeightedShellCutoff (m := m) ε) z) B
    (sphereAmbientBasis m) = 0
  rw [he.fderiv_eq]
  change wedgeCovector (fderiv ℝ (Function.const (Model (m+1)) (1:ℝ)) z) B (sphereAmbientBasis m) = 0
  rw [fderiv_const]
  have h0 : wedgeCovector (0 : Model (m+1) →L[ℝ] ℝ) B = 0 :=
    (wedgeCovector_leftLinear B).map_zero
  change wedgeCovector (0 : Model (m+1) →L[ℝ] ℝ) B (sphereAmbientBasis m) = 0
  rw [h0]
  rfl

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Fintype ι]
  [ChartedSpace (ConePi m) M] [IsManifold 𝓘(ℝ,ConePi m) ∞ M]

/-- Actual closed-ball shell carrier inside the compact manifold. -/
def excisionChartCore (p : M) (ε : ℝ) : Set M :=
  (chartAt (ConePi m) p).symm ''
    (blockCoordinatesEquiv m '' closedBall (0 : Model (m+1)) (2*ε))

/-- A genuine compatibility interface for a family of positive charts
and flat squared-radius cutoffs. It does not assert existence of
equivariant linearizing charts or a family of smooth cutoffs. -/
structure WeightedExcisionCutoffData (U : TopologicalSpace.Opens M) (p : ι → M)
    (V : ι → TopologicalSpace.Opens M) where
  χ : ℝ → M → ℝ
  smooth : ∀ ε, ContMDiff 𝓘(ℝ,ConePi m) 𝓘(ℝ,ℝ) ∞ (χ ε)
  support : ∀ ε, tsupport (χ ε) ⊆ U
  bounds : ∀ ε x, χ ε x ∈ Icc (0:ℝ) 1
  eventually_one : ∀ x ∈ U, ∀ᶠ ε : ℝ in 𝓝[>] 0, χ ε x = 1
  compatibility : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    (∀ i, blockCoordinatesEquiv m '' closedBall (0 : Model (m+1)) (2*ε) ⊆
        (chartAt (ConePi m) (p i)).target ∧ excisionChartCore (m := m) (p i) ε ⊆ V i) ∧
    (∀ i x, x ∈ V i → χ ε x = flatWeightedShellCutoff ε
        ((blockCoordinatesEquiv m).symm (chartAt (ConePi m) (p i) x))) ∧
    (∀ x ∉ ⋃ i, excisionChartCore (m := m) (p i) ε, ∀ᶠ y in 𝓝 x, χ ε y = 1)

/-- Finite oriented excision by actual compact cutoff Stokes, the
positive chart integral, and the true local signed annulus limit.
The compatible charts, matched original primitive and matched cutoff
profiles are explicit. No linearization theorem is asserted. -/
theorem nativeWeightedExcision_suppliedCompatibleCharts
    (ho : PositiveAtlas (Pi.basisFun ℝ (Fin ((m*2+1)+1))) M)
    (U : TopologicalSpace.Opens M) (p : ι → M) (V : ι → TopologicalSpace.Opens M)
    (hfixed : (U : Set M)ᶜ = range p)
    (hV : ∀ i, (V i : Set M) ⊆ (chartAt (ConePi m) (p i)).source)
    (hdisj : Pairwise (fun i j => Disjoint (V i : Set M) (V j : Set M)))
    (P : WeightedExcisionCutoffData (m := m) U p V)
    (α : Form (ConePi m) M ((m*2+1)+1)) (hα : α.IsSmooth)
    (β : Form (ConePi m) U (m*2+1)) (hβ : β.IsSmooth)
    (hd : β.exteriorDerivative = Form.pullback (E := ConePi m) (Subtype.val : U → M) α)
    (w : ι → Fin (m+1) → ℤ) (hw : ∀ i j, w i j ≠ 0)
    (A : ∀ i, NativeEvenInvariantForms (blockAction (w i)))
    (hA : ∀ i, NativeEvenCartanEquations (blockAction (w i)) (m+1) (A i))
    (hmodel : ∀ i y, y ∈ (chartAt (ConePi m) (p i)).target →
      (chartAt (ConePi m) (p i)).symm y ∈ V i →
      Form.inChart (nativeOpenFormExtend U β) (p i) y =
        actualWeightedChartTensor (nativeOpenFormExtend (Moving (w i))
          (actualWeightedPrimitive (w i) (hw i) (A i))) y) :
    compactTopIntegral volume (Pi.basisFun ℝ (Fin ((m*2+1)+1))) α =
      ∑ i, ambientZeroCoeff (fun k => ((A i) k).val) *
        ((2*Real.pi)^(m+1) / ∏ j, (w i j : ℝ)) := by
  classical
  let b := Pi.basisFun ℝ (Fin ((m*2+1)+1))
  let L := blockCoordinatesEquiv m
  let Z := fun i => nativeOpenFormExtend (Moving (w i)) (actualWeightedPrimitive (w i) (hw i) (A i))
  let F := fun ε => compactTopIntegral volume b (weightForm (P.χ ε) α)
  let J := fun ε i => ∫ z : Model (m+1), squaredRadialCorrectionCoeff (flatSquaredScaledCutoff ε) (Z i) z
  have hF : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (compactTopIntegral volume b α)) := by
    have hfinite : ((U : Set M)ᶜ).Finite := hfixed.symm ▸ finite_range p
    exact nativeFiniteCutoff_compactTopIntegral_tendsto U hfinite P.χ P.smooth
      P.bounds P.eventually_one α hα
  have hmatch : F =ᶠ[𝓝[>] (0:ℝ)] (fun ε => -(∑ i, J ε i)) := by
    filter_upwards [P.compatibility,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with ε he he'
    have hε : 0 < ε := he'
    obtain ⟨hK,hcut,hoff⟩ := he
    let K := fun i => excisionChartCore (m := m) (p i) ε
    let C := nativeCutoffCorrection U (P.χ ε) β
    have hC : C.IsSmooth := nativeCutoffCorrection_isSmooth U _ (P.smooth ε) (P.support ε) β hβ α hα hd
    have hKc (i : ι) : IsCompact (K i) :=
      ((isCompact_closedBall (0 : Model (m+1)) (2*ε)).image L.continuous).image_of_continuousOn
        ((chartAt (ConePi m) (p i)).continuousOn_symm.mono (hK i).1)
    have hC0 : ∀ x ∉ ⋃ i, K i, C x = 0 := by
      intro x hx
      exact nativeCutoffCorrection_zero_of_eventually_constant U (P.smooth ε) β (hoff x hx)
    obtain ⟨B,hB,hBz,hBV,_,hInt⟩ := compactTopIntegral_disjointChartSplit volume b ho
      C hC p V K (fun i => (hKc i).isClosed) (fun i => (hK i).2) hV hdisj hC0
    have hterm (i : ι) : topFormChartIntegral volume b (B i) (p i)
        (chartAt (ConePi m) (p i)).target = J ε i := by
      let e := chartAt (ConePi m) (p i)
      apply weightedShell_chartIntegral_transfer (B i) (p i) (flatSquaredScaledCutoff ε) (Z i)
      · intro y hy
        by_cases hx : e.symm y ∈ K i
        · have hXV : e.symm y ∈ V i := (hK i).2 hx
          have hBC : Form.inChart (B i) (p i) y = Form.inChart C (p i) y := by
            unfold Form.inChart Form.pullback
            change (B i (e.symm y)).compContinuousLinearMap _ =
              (C (e.symm y)).compContinuousLinearMap _
            rw [hBV i _ hXV]
          unfold topFormCoefficient
          rw [hBC]
          change topFormCoefficient b C (p i) y = _
          apply weightedShell_chartCoeff_matches U β _ (P.smooth ε) (p i) hy _
            (flatSquaredScaledCutoff_smooth ε) (Z i) _ (hmodel i y hy hXV)
          filter_upwards [e.open_target.mem_nhds hy,
            (e.continuousAt_symm hy).eventually ((V i).isOpen.mem_nhds hXV)] with z hz hVZ
          change P.χ ε (e.symm z) = flatWeightedShellCutoff ε (L.symm z)
          rw [hcut i _ hVZ]
          change flatWeightedShellCutoff ε (L.symm (e (e.symm z))) = _
          rw [e.right_inv hz]
        · have hY : L.symm y ∉ closedBall (0 : Model (m+1)) (2*ε) := by
            intro hY
            exact hx ⟨y,⟨L.symm y,hY,L.apply_symm_apply y⟩,rfl⟩
          unfold topFormCoefficient
          rw [inChart_eq_zero (B i) (p i) (hBz i _ hx),flatShellCoeff_zero_off_closedBall hε (Z i) hY]
          rfl
      · intro y hy
        apply flatShellCoeff_zero_off_closedBall hε
        intro hz
        exact hy ((hK i).1 ⟨L.symm y,hz,L.apply_symm_apply y⟩)
    have hStokes := nativeCutoff_stokesIntegral ho U (P.χ ε) (P.smooth ε) (P.support ε)
      β hβ α hα hd
    change F ε = -(∑ i, J ε i)
    rw [show F ε = -compactTopIntegral volume b C from hStokes,hInt]
    simp_rw [hterm]
  have hJ := (tendsto_finsetSum Finset.univ fun i _ =>
    actualWeightedCorrection_integral_tendsto (w i) (hw i) (A i) (hA i)).neg
  have hEq := tendsto_nhds_unique (hF.congr' hmatch) hJ
  simpa only [← Finset.sum_neg_distrib,neg_mul,neg_neg] using hEq

end CannasHarness.Smooth.NativeCartanExcision
