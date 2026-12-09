import CannasHarness.CodexAIGCChapter23FiberTangentMap
import CannasHarness.CodexAIGCChapter23ZeroLevelTangent

/-! Cannas da Silva §23.2 physical PDF150:b005: a genuine closed
smooth embedded regular level, including the actual moment-zero tangent
orthocomplements. No stabilizer subgroup tangent identification is used. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth.Ch23MomentImage
open Ch27RegularMomentKernel

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (f : M → F) (y : F)
local notation "Z" => {x : M // f x = y}
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ F))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The actual level inclusion is closed for the inherited topology. -/
theorem fiber_isClosedEmbedding (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) :
    Topology.IsClosedEmbedding (Subtype.val : Z → M) := by
  have hc : IsClosed (f ⁻¹' ({y} : Set F)) := isClosed_singleton.preimage hf.continuous
  exact hc.isClosedEmbedding_subtypeVal

/-- The exact project definition of a proper injective smooth immersion. -/
theorem regularFiber_isClosedSmoothEmbedding
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.val)) :
    letI := regularFiberChartedSpace (E := E) f y hf hr
    letI := regularFiberIsManifold (E := E) f y hf hr
    IsClosedSmoothEmbedding (E := E) (F := Q) (Subtype.val : Z → M) := by
  letI := regularFiberChartedSpace (E := E) f y hf hr
  letI := regularFiberIsManifold (E := E) f y hf hr
  exact ⟨⟨regularFiberInclusion_contMDiff (E := E) f y hf hr,
    regularFiberInclusion_mfderiv_injective (E := E) f y hf hr⟩,
    Subtype.val_injective, fun K hK ↦
      (fiber_isClosedEmbedding f y hf).isCompact_preimage hK⟩

/-- The literal regular level as a bundled closed submanifold, with
model dimension exactly dim E minus dim F. -/
def regularFiberClosedSubmanifold
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.val)) :
    letI := regularFiberChartedSpace (E := E) f y hf hr
    letI := regularFiberIsManifold (E := E) f y hf hr
    ClosedSubmanifold Q Z E M := by
  letI := regularFiberChartedSpace (E := E) f y hf hr
  letI := regularFiberIsManifold (E := E) f y hf hr
  exact ⟨Subtype.val, regularFiber_isClosedSmoothEmbedding (E := E) f y hf hr⟩

/-- For the literal embedded zero level, its actual tangent image and
the infinitesimal orbit image are symplectic orthocomplements. -/
theorem moment_zero_tangent_orthocomplements
    {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [Group G] [TopologicalSpace G] [ChartedSpace D G]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (h : IsMomentMap ψ w μ)
    (hr : ∀ p : {x : M // μ x = 0},
      Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : {x : M // μ x = 0}) :
    let Q₀ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (D →L[ℝ] ℝ)))
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    let T := (mfderiv 𝓘(ℝ,Q₀) 𝓘(ℝ,E)
      (Subtype.val : {x : M // μ x = 0} → M) p).range
    let O := (orbitLinear ψ p.val).range
    T = Linear.orthogonal (nativeBilin w p.val) O ∧
      O = Linear.orthogonal (nativeBilin w p.val) T := by
  dsimp only
  rw [regularFiberInclusion_mfderiv_range μ 0 h.smooth hr p]
  exact moment_kernel_orthogonal_pair ψ w μ h p.val

#print axioms fiber_isClosedEmbedding
#print axioms regularFiber_isClosedSmoothEmbedding
#print axioms regularFiberClosedSubmanifold
#print axioms moment_zero_tangent_orthocomplements
end CannasHarness.Smooth.Ch23MomentImage
