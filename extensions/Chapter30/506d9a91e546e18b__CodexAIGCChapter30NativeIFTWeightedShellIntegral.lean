import CannasHarness.CodexAIGCChapter30NativeIFTWeightedChartIntegral
import CannasHarness.CodexAIGCChapter30NativeWeightedFiniteExcision

/-! Actual cutoff correction and its exact weighted shell integral in
the newly constructed IFT chart, with the old radial normalization. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7400000

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Function Module MeasureTheory Metric
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeOrientedIntegration
open CannasHarness.Smooth.NativeCutoffStokes

namespace CannasHarness.Smooth.NativeCartanExcision

section PullbackCutoff
variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The literal derivative of the scalar function pulled back along
the actual smooth inverse. No choice of a global atlas chart is made. -/
theorem nativeCutoffDifferential_euclideanPullback {f : F → M} {z : F}
    (hf : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f z)
    (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ) :
    nativeOneCovector (show NativeAlt F 1 from Form.pullback (E := F) f (nativeCutoffDifferential (E := E) χ) z) =
      fderiv ℝ (χ ∘ f) z := by
  have h := mfderiv_comp z ((hχ (f z)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  apply ContinuousLinearMap.ext
  intro v
  rw [nativeOneCovector_apply]
  let D : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) f z
  change (nativeCutoffDifferential (E := E) χ (f z))
    (fun i => D (![v] i)) = (fderiv ℝ (χ ∘ f) z) v
  have hv : (fun i => D (![v] i)) = ![D v] := by
    funext i
    fin_cases i
    rfl
  rw [hv]
  change Form.eval₁ (nativeCutoffDifferential (E := E) χ) (f z) (D v) = _
  rw [nativeFunctionForm_derivative_eval χ hχ]
  exact (DFunLike.congr_fun h v).symm

/-- The actual cutoff correction pulled back through any genuine
smooth local inverse in a Euclidean model. -/
theorem nativeCutoffCorrection_euclideanPullback {f : F → M} {z : F}
    (hf : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f z)
    (U : TopologicalSpace.Opens M) {k : ℕ} (β : Form E U k)
    (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ) :
    Form.pullback (E := F) f (nativeCutoffCorrection U χ β) z =
      wedgeCovector (fderiv ℝ (χ ∘ f) z)
        (show NativeAlt F k from Form.pullback (E := F) f (nativeOpenFormExtend U β) z) := by
  rw [nativeCutoffCorrection_eq_wedgeExtend U χ hχ,nativeWedgeOne_pullback]
  change wedgeCovector
      (nativeOneCovector (show NativeAlt F 1 from Form.pullback (E := F) f (nativeCutoffDifferential (E := E) χ) z))
      (show NativeAlt F k from Form.pullback (E := F) f (nativeOpenFormExtend U β) z) = _
  rw [nativeCutoffDifferential_euclideanPullback hf χ hχ]

end PullbackCutoff

namespace NativePositiveWeightedIFTChart

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {a : NativeCircleAction E M} {p : M} {m : ℕ}
  {b₀ : Basis (Fin (m+1) × Fin 2) ℝ E}
  (C : NativePositiveWeightedIFTChart a p b₀)

def weightedShellIndex (m : ℕ) : (Fin (m+1) × Fin 2) ≃ Fin ((m*2+1)+1) :=
  (finProdFinEquiv : (Fin (m+1) × Fin 2) ≃ Fin ((m+1)*2)).trans (finCongr (by omega))

theorem weightedShellIndex_modelBasis (m : ℕ) :
    indexedWeightedModelBasis (weightedShellIndex m) = sphereAmbientBasis m := by
  unfold indexedWeightedModelBasis weightedShellIndex sphereAmbientBasis blockBasis
  apply DFunLike.ext
  intro i
  simp only [Basis.reindex_apply]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Once the original cutoff agrees in the genuine chart, its
actual derivative agrees as a germ there, not just at a point. -/
theorem weightedFlatProfile_germ (ε : ℝ) (χ : M → ℝ)
    (hcut : ∀ x ∈ C.chart.source, χ x = flatWeightedShellCutoff ε (C.chart x))
    {z : Model (m+1)} (hz : z ∈ C.chart.target) :
    χ ∘ C.chart.symm =ᶠ[𝓝 z] flatWeightedShellCutoff ε := by
  filter_upwards [C.chart.open_target.mem_nhds hz] with y hy
  change χ (C.chart.symm y) = flatWeightedShellCutoff ε y
  rw [hcut _ (C.chart.map_target hy),C.chart.right_inv hy]

/-- The new chart gives exactly the weighted shell correction
coefficient from genuine primitive tensor and cutoff matching. -/
theorem weightedShellCoefficient_match
    (U : TopologicalSpace.Opens M) (β : Form E U (m*2+1)) (ε : ℝ)
    (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ)
    (B : Form E M ((m*2+1)+1))
    (hB : ∀ x ∈ C.chart.source, B x = nativeCutoffCorrection U χ β x)
    (hcut : ∀ x ∈ C.chart.source, χ x = flatWeightedShellCutoff ε (C.chart x))
    (A : Form (Model (m+1)) (Model (m+1)) (m*2+1))
    {z : Model (m+1)} (hz : z ∈ C.chart.target)
    (hprim : Form.pullback (E := Model (m+1)) C.chart.symm (nativeOpenFormExtend U β) z = A z) :
    Form.pullback (E := Model (m+1)) C.chart.symm B z (sphereAmbientBasis m) =
      squaredRadialCorrectionCoeff (flatSquaredScaledCutoff ε) A z := by
  have h := hB _ (C.chart.map_target hz)
  have hB' : Form.pullback (E := Model (m+1)) C.chart.symm B z =
      Form.pullback (E := Model (m+1)) C.chart.symm (nativeCutoffCorrection U χ β) z := by
    unfold Form.pullback
    rw [h]
  rw [hB',nativeCutoffCorrection_euclideanPullback
    ((C.smooth_inv z hz).contMDiffAt (C.chart.open_target.mem_nhds hz)) U β χ hχ,
    (C.weightedFlatProfile_germ ε χ hcut hz).fderiv_eq,hprim]
  rfl

variable [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An independently constructed positive IFT weighted chart can
be used for one compact term in the old finite excision integration.
The resulting shell integral is the existing literal Euclidean one,
under the reference Haar normalization, with no ambient closure input. -/
theorem compactTopIntegral_weightedShell
    (ho : PositiveAtlas (b₀.reindex (weightedShellIndex m)) M)
    (U : TopologicalSpace.Opens M) (β : Form E U (m*2+1)) {ε : ℝ} (hε : 0 < ε)
    (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ)
    (B : Form E M ((m*2+1)+1)) (hBs : B.IsSmooth)
    (hB : ∀ x ∈ C.chart.source, B x = nativeCutoffCorrection U χ β x)
    (hcut : ∀ x ∈ C.chart.source, χ x = flatWeightedShellCutoff ε (C.chart x))
    (hball : closedBall (0 : Model (m+1)) (2*ε) ⊆ C.chart.target)
    (hB0 : ∀ x ∉ C.chart.symm '' closedBall (0 : Model (m+1)) (2*ε), B x = 0)
    (A : Form (Model (m+1)) (Model (m+1)) (m*2+1))
    (hprim : ∀ z ∈ C.chart.target,
      Form.pullback (E := Model (m+1)) C.chart.symm (nativeOpenFormExtend U β) z = A z) :
    compactTopIntegral (weightedReferenceMeasure b₀) (b₀.reindex (weightedShellIndex m)) B =
      ∫ z : Model (m+1), squaredRadialCorrectionCoeff (flatSquaredScaledCutoff ε) A z := by
  let K := C.chart.symm '' closedBall (0 : Model (m+1)) (2*ε)
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (C.chart.continuousOn_symm.mono hball)
  have hKC : K ⊆ C.chart.source := by
    intro x hx
    obtain ⟨z,hz,he⟩ := hx
    rw [← he]
    exact C.chart.map_target (hball hz)
  rw [C.compactTopIntegral_weightedChart _ ho B hBs hK hKC hB0,weightedShellIndex_modelBasis]
  rw [setIntegral_congr_fun C.chart.open_target.measurableSet (fun z hz =>
    C.weightedShellCoefficient_match U β ε χ hχ B hB hcut A hz (hprim z hz))]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  exact fun z hz => flatShellCoeff_zero_off_closedBall hε A (fun h => hz (hball h))

end NativePositiveWeightedIFTChart
end CannasHarness.Smooth.NativeCartanExcision
