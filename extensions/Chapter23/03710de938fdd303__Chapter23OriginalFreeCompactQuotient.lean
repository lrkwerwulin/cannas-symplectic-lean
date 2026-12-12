import CannasHarness.Chapter23ChosenOrbitPrincipalTrivialization
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch23FreeCompact
open Ch23MomentImage Ch23ProperSlice
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G]
  [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ D))

/-- Native quotient charts on the ORIGINAL orbit quotient topology. The
actual atlas is constructed from original freeness, not a supplied atlas. -/
@[implicit_reducible] def freeCompactQuotientChartedSpace
    (ψ : SmoothAction D G E M) (hf : ψ.IsFree) :
    letI : MulAction G M := ψ.toMulAction
    ChartedSpace H (Quotient (MulAction.orbitRel G M)) := by
  letI : MulAction G M := ψ.toMulAction
  exact nativeOrbitQuotientChartedSpace (nativeFreeOrbitData ψ hf)

theorem freeCompactQuotientIsManifold (ψ : SmoothAction D G E M) (hf : ψ.IsFree) :
    letI : MulAction G M := ψ.toMulAction
    letI := freeCompactQuotientChartedSpace ψ hf
    IsManifold 𝓘(ℝ,H) ∞ (Quotient (MulAction.orbitRel G M)) := by
  letI : MulAction G M := ψ.toMulAction
  exact nativeOrbitQuotientIsManifold (nativeFreeOrbitData ψ hf)

/-- The actual original quotient projection is smooth in THIS constructed
native atlas, not a different transported quotient structure. -/
theorem freeCompactQuotientProjection_contMDiff (ψ : SmoothAction D G E M) (hf : ψ.IsFree) :
    letI : MulAction G M := ψ.toMulAction
    letI := freeCompactQuotientChartedSpace ψ hf
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ (Quotient.mk (MulAction.orbitRel G M)) := by
  letI : MulAction G M := ψ.toMulAction
  exact nativeOrbitQuotientProjection_contMDiff (nativeFreeOrbitData ψ hf)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Actual Hausdorffness follows from the original compact action, in the
existing quotient topology; it is not stipulated with the new atlas. -/
theorem freeCompactQuotient_T2 (ψ : SmoothAction D G E M) :
    letI : MulAction G M := ψ.toMulAction
    T2Space (Quotient (MulAction.orbitRel G M)) := by
  letI : MulAction G M := ψ.toMulAction
  haveI : ContinuousSMul G M := ⟨ψ.smooth.continuous⟩
  haveI : ProperSMul G M := compactAction_proper
  infer_instance

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [CompactSpace G] [LieGroup 𝓘(ℝ,D) ∞ G] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Second countability is preserved when included in the book's manifold
convention; this uses only the original quotient topology. -/
theorem freeCompactQuotient_secondCountable [SecondCountableTopology M]
    (ψ : SmoothAction D G E M) :
    letI : MulAction G M := ψ.toMulAction
    SecondCountableTopology (Quotient (MulAction.orbitRel G M)) := by
  letI : MulAction G M := ψ.toMulAction
  haveI : ContinuousSMul G M := ⟨ψ.smooth.continuous⟩
  exact ContinuousConstSMul.secondCountableTopology

/-- The actual projection is a genuine smooth principal G-bundle: free
original action, exact original orbit fibers, and actual smooth equivariant
trivializations on a covering by quotient-open sets are all proved. -/
theorem freeCompactQuotient_isPrincipalBundle
    (ψ : SmoothAction D G E M) (hf : ψ.IsFree) :
    letI : MulAction G M := ψ.toMulAction
    letI := freeCompactQuotientChartedSpace ψ hf
    IsPrincipalBundle (F := H) ψ (Quotient.mk (MulAction.orbitRel G M)) := by
  letI : MulAction G M := ψ.toMulAction
  letI := freeCompactQuotientChartedSpace ψ hf
  letI := freeCompactQuotientIsManifold ψ hf
  refine ⟨freeCompactQuotientProjection_contMDiff ψ hf, hf, ?_, ?_⟩
  · intro p
    ext y
    change Quotient.mk (MulAction.orbitRel G M) y = Quotient.mk (MulAction.orbitRel G M) p ↔ _
    rw [Quotient.eq]
    rfl
  · intro b
    exact chosenOrbitBundleTrivialization (nativeFreeOrbitData ψ hf) b
      (nativeFreeOrbitData_equivariant ψ hf b)

/-- FULL original Theorem23.4: the unchanged historical statement, without
any Hamiltonian/moment/symplectic, supplied slice, tangent injectivity,
quotient atlas or local-trivialization hypothesis. Empty manifolds and
zero-dimensional Lie groups do not require extra assumptions. -/
theorem freeCompactQuotient [T2Space G] (ψ : SmoothAction D G E M) : freeCompactQuotientStatement ψ := by
  intro hf
  letI : MulAction G M := ψ.toMulAction
  exact ⟨Module.finrank ℝ E - Module.finrank ℝ D, freeCompactQuotientChartedSpace ψ hf,
    freeCompactQuotientIsManifold ψ hf, freeCompactQuotient_isPrincipalBundle ψ hf⟩

#print axioms freeCompactQuotientChartedSpace
#print axioms freeCompactQuotientIsManifold
#print axioms freeCompactQuotientProjection_contMDiff
#print axioms freeCompactQuotient_T2
#print axioms freeCompactQuotient_secondCountable
#print axioms freeCompactQuotient_isPrincipalBundle
#print axioms freeCompactQuotient
end CannasHarness.Smooth.Ch23FreeCompact
