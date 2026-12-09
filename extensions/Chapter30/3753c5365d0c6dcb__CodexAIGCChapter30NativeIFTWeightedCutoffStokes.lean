import CannasHarness.CodexAIGCChapter30NativeGenericModelStokes
import CannasHarness.CodexAIGCChapter30NativeIFTWeightedFiniteShells

/-! The true local cutoff equation, then the exact finite shell
comparison on native centered weighted charts. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000

noncomputable section
open scoped ContDiff Manifold BigOperators Topology
open Module Set Filter MeasureTheory Metric
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeOrientedIntegration
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeCartanBoundary

namespace CannasHarness.Smooth.NativeCutoffStokes

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] {n : ℕ}

/-- The real cutoff Stokes identity on the literal compact manifold carrier.
Its measure and orientation are precisely those in the same chart integral. -/
theorem nativeCutoff_stokesIntegral_basis
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin (n+1)) ℝ E)
    (ho : PositiveAtlas b M)
    (U : TopologicalSpace.Opens M) (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ)
    (hU : tsupport χ ⊆ U) (β : Form E U n) (hβ : β.IsSmooth)
    (α : Form E M (n+1)) (hα : α.IsSmooth)
    (hd : β.exteriorDerivative = Form.pullback (E := E) (Subtype.val : U → M) α) :
    compactTopIntegral μ b (weightForm χ α) =
      -compactTopIntegral μ b (nativeCutoffCorrection U χ β) := by
  let B := nativeCutoffExtend U χ β
  let C := nativeCutoffCorrection U χ β
  let W := weightForm χ α
  have hB : B.IsSmooth := nativeCutoffExtend_isSmooth U χ hχ hU β hβ
  have hD : B.exteriorDerivative.IsSmooth := nativeExteriorDerivative_isSmooth _ hB
  have hC : C.IsSmooth := nativeCutoffCorrection_isSmooth_from_support U χ hχ hU β hβ
  have hW : W.IsSmooth := weightForm_isSmooth χ hχ α hα
  have hEq : (⟨B.exteriorDerivative,hD⟩ : SmoothForms (E := E) (M := M) (n+1)) =
      ⟨C,hC⟩ + ⟨W,hW⟩ := Subtype.ext
    (nativeCutoffExtend_exteriorDerivative U χ hχ hU β hβ α hd)
  let I := compactTopIntegralLinear (M := M) μ b
  have H := congrArg I hEq
  rw [map_add] at H
  change compactTopIntegral μ b B.exteriorDerivative =
    compactTopIntegral μ b C + compactTopIntegral μ b W at H
  rw [compactTopIntegral_exteriorDerivative_basis_eq_zero μ b ho B hB] at H
  exact eq_neg_of_add_eq_zero_right H.symm

end CannasHarness.Smooth.NativeCutoffStokes

namespace CannasHarness.Smooth.NativeCartanExcision

open CannasHarness.Smooth.NativeCutoffStokes
open NativePositiveWeightedIFTChart

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype ι]
  {a : NativeCircleAction E M} {p : ι → M} {m : ℕ}
  {b₀ : Basis (Fin (m+1) × Fin 2) ℝ E}

/-- The true weighted compact integral of the cutoff top form equals
minus the sum of the actual Euclidean shell integrals, here with the
model primitive defined by literal pullback rather than supplied data. -/
theorem compactTopIntegral_genuineWeightedCutoff
    (C : ∀ i, NativePositiveWeightedIFTChart a (p i) b₀)
    (ho : PositiveAtlas (b₀.reindex (weightedShellIndex m)) M)
    (U : TopologicalSpace.Opens M) (β : Form E U (m*2+1)) (hβ : β.IsSmooth)
    (α : Form E M ((m*2+1)+1)) (hα : α.IsSmooth)
    (hd : β.exteriorDerivative = Form.pullback (E := E) (Subtype.val : U → M) α)
    {ε : ℝ} (hε : 0 < ε)
    (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ) (hχU : tsupport χ ⊆ U)
    (hdisj : Pairwise (fun i j => Disjoint (C i).chart.source (C j).chart.source))
    (hball : ∀ i, closedBall (0 : Model (m+1)) (2*ε) ⊆ (C i).chart.target)
    (hcut : ∀ i x, x ∈ (C i).chart.source → χ x = flatWeightedShellCutoff ε ((C i).chart x))
    (hoff : ∀ x ∉ ⋃ i, (C i).chart.symm '' closedBall (0 : Model (m+1)) (2*ε),
      ∀ᶠ y in 𝓝 x, χ y = (1 : ℝ)) :
    compactTopIntegral (weightedReferenceMeasure b₀) (b₀.reindex (weightedShellIndex m))
      (weightForm χ α) =
      -(∑ i, ∫ z : Model (m+1), squaredRadialCorrectionCoeff (flatSquaredScaledCutoff ε)
        (Form.pullback (E := Model (m+1)) (C i).chart.symm (nativeOpenFormExtend U β)) z) := by
  rw [nativeCutoff_stokesIntegral_basis (weightedReferenceMeasure b₀) _ ho U χ hχ hχU β hβ α hα hd]
  rw [compactTopIntegral_genuineWeightedFiniteShells C ho U β hβ hε χ hχ hχU
    hdisj hball hcut hoff _ (fun _ _ _ => rfl)]

end CannasHarness.Smooth.NativeCartanExcision
