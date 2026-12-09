import CannasHarness.CodexAIGCChapter24NativeCommonOrbitRefinement
import Mathlib.Topology.Bases

/-! Global separation and countability for the actual quotient topology
used by the regular disk charts. Countability requires the stated
ambient second-countability hypothesis. -/

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Topology
open CannasHarness.Smooth.Ch24FiniteStabilizer

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ}

local notation "F" => (D →L[ℝ] ℝ)

theorem nativeMomentLevel_continuousSMul (hμ : IsMomentMap ψ η μ) (ξ : F) :
    letI := commMomentLevelAction ψ η μ hμ ξ
    ContinuousSMul G (NativeMomentLevel μ ξ) := by
  letI := commMomentLevelAction ψ η μ hμ ξ
  let X := NativeMomentLevel μ ξ
  refine ⟨?_⟩
  change Continuous (fun z : G × X ↦ (⟨ψ.action z.1 z.2.val,_⟩ : X))
  exact (ψ.smooth.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem isOpenQuotientMap_nativeLiteralMomentClass (hμ : IsMomentMap ψ η μ) (ξ : F) :
    IsOpenQuotientMap (nativeLiteralMomentClass hμ ξ) := by
  letI := commMomentLevelAction ψ η μ hμ ξ
  letI := nativeMomentLevel_continuousSMul hμ ξ
  exact MulAction.isOpenQuotientMap_quotientMk

/-- Compactness makes the transporter relation closed, and the true
open quotient map transports this to Hausdorff separation. -/
theorem nativeLiteralMomentOrbit_t2 [CompactSpace G] [T2Space M]
    (hμ : IsMomentMap ψ η μ) (ξ : F) :
    T2Space (nativeLiteralMomentOrbit hμ ξ) := by
  let X := NativeMomentLevel μ ξ
  letI := commMomentLevelAction ψ η μ hμ ξ
  letI := nativeMomentLevel_continuousSMul hμ ξ
  let f : G × X → X := fun z ↦ z.1 • z.2
  let π := nativeLiteralMomentClass hμ ξ
  apply (t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_nativeLiteralMomentClass hμ ξ)).mpr
  have he : {q : X × X | π q.1 = π q.2} =
      {q : X × X | ∃ g ∈ (univ : Set G), f (g,q.1) = q.2} := by
    ext q
    constructor
    · intro h
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp
        (MulAction.orbitRel_apply.mp (Quotient.exact h.symm))
      exact ⟨g,mem_univ _,hg⟩
    · rintro ⟨g,_,hg⟩
      exact (Quotient.sound (MulAction.orbitRel_apply.mpr
        (MulAction.mem_orbit_iff.mpr ⟨g,hg⟩))).symm
  rw [show {q : X × X | nativeLiteralMomentClass hμ ξ q.1 =
      nativeLiteralMomentClass hμ ξ q.2} =
      {q : X × X | ∃ g ∈ (univ : Set G), f (g,q.1) = q.2} from he]
  exact isClosed_transporter_of_isClosed f (continuous_fst.smul continuous_snd) univ isClosed_univ

/-- The original quotient is second countable when the ambient
manifold is; it does not require a separate countable-atlas axiom. -/
theorem nativeLiteralMomentOrbit_secondCountable [SecondCountableTopology M]
    (hμ : IsMomentMap ψ η μ) (ξ : F) :
    SecondCountableTopology (nativeLiteralMomentOrbit hμ ξ) := by
  letI : SecondCountableTopology (NativeMomentLevel μ ξ) :=
    (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : NativeMomentLevel μ ξ → M)).secondCountableTopology
  have hπ := isOpenQuotientMap_nativeLiteralMomentClass hμ ξ
  exact hπ.isQuotientMap.secondCountableTopology hπ.isOpenMap

end CannasHarness.Smooth.Ch24FiniteSlice
