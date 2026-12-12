import CannasHarness.Chapter09OpenTangentTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NonproperProperReduction
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

def ambientOpen (i : N→M) (hi : IsSmoothEmbedding (E := E) (F := F) i) : TopologicalSpace.Opens M :=
  ⟨coborder (range i),(Ch09EmbeddedLocallyClosed.native_embedding_locallyClosed i hi).isOpen_coborder⟩

def lift (i : N→M) (hi : IsSmoothEmbedding (E := E) (F := F) i) : N→ambientOpen i hi :=
  fun p=>⟨i p,subset_coborder (mem_range_self p)⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem lift_smooth (i : N→M) (hi : IsSmoothEmbedding (E := E) (F := F) i) :
    ContMDiff IF IE ∞ (lift i hi) :=
  (ContMDiff.subtypeVal_comp_iff (ambientOpen i hi) (lift i hi)).mp hi.1.1

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem lift_derivative_original (i : N→M) (hi : IsSmoothEmbedding (E := E) (F := F) i) (p : N) :
    (mfderiv IF IE (lift i hi) p : F→L[ℝ]E)=mfderiv IF IE i p :=
  Ch09OpenAmbientDerivative.lift_mfderiv_eq (ambientOpen i hi) i
    (fun p=>subset_coborder (mem_range_self p)) hi.1.1 p

/-- Actual original smooth embedding becomes properly embedded in a
constructed genuine ambient OPEN. No locally-closed/properness witness,
chart flattening, tube, or derivative equation is supplied. -/
def properModel (i : N→M) (hi : IsSmoothEmbedding (E := E) (F := F) i) :
    ClosedSubmanifold F N E (ambientOpen i hi) := by
  letI : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional IF
  exact { inclusion := lift i hi, closedEmbedding :=
    ⟨⟨lift_smooth i hi,fun p=>by
      rw [lift_derivative_original i hi p]
      exact hi.1.2 p⟩,
      (Ch09EmbeddedLocallyClosed.lift_isClosedEmbedding i hi.2).injective,
      fun _ hK=>(Ch09EmbeddedLocallyClosed.lift_isProper i hi.2).isCompact_preimage hK⟩ }

omit [FiniteDimensional ℝ E] in
theorem properModel_original (i : N→M) (hi : IsSmoothEmbedding (E := E) (F := F) i) :
    (Subtype.val : ambientOpen i hi→M) ∘ (properModel i hi).inclusion=i := rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem ambientOpen_sigmaCompact [SigmaCompactSpace M]
    (i : N→M) (hi : IsSmoothEmbedding (E := E) (F := F) i) :
    SigmaCompactSpace (ambientOpen i hi) := by
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  letI : LocallyCompactSpace (ambientOpen i hi) :=
    Manifold.locallyCompact_of_finiteDimensional IE
  infer_instance

#print axioms lift_smooth
#print axioms lift_derivative_original
#print axioms properModel
#print axioms properModel_original
#print axioms ambientOpen_sigmaCompact
end CannasHarness.Smooth.Ch09NonproperProperReduction
