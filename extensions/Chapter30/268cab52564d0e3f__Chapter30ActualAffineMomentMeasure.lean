import CannasHarness.Chapter30ActualMomentAffineAnnihilator
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Exact whole affine-space factorization and singularity for the
original moment pushforward. No presumed stabilizer-free stratum,
regular value, RN derivative or data-supported affine subspace. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory
open scoped ContDiff Manifold MeasureTheory ENNReal
namespace CannasHarness.Smooth.Ch30ActualAffineSupport
variable {D M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
local notation "TD" => (D→L[ℝ]ℝ)

def actualMomentAffineCorestriction (μ : M→TD) : M→actualMomentAffineSpan μ :=
  fun p => ⟨μ p,actual_moment_mem_affineSpan μ p⟩

variable [TopologicalSpace M]
theorem actual_moment_affine_corestriction_continuous (μ : M→TD) (hμ : Continuous μ) :
    Continuous (actualMomentAffineCorestriction μ) :=
  hμ.subtype_mk (actual_moment_mem_affineSpan μ)

/-- Properness of the actual moment is preserved in its
own affine support, not inferred from compact domain. -/
theorem actual_moment_affine_corestriction_proper (μ : M→TD) (hμ : IsProperMap μ) :
    IsProperMap (actualMomentAffineCorestriction μ) := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨actual_moment_affine_corestriction_continuous μ hμ.continuous,?_,?_⟩
  · intro s hs
    have hSet : actualMomentAffineCorestriction μ '' s=
        (Subtype.val : actualMomentAffineSpan μ→TD) ⁻¹' (μ '' s) := by
      ext a
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨p,hp,rfl⟩
      · rintro ⟨p,hp,he⟩
        exact ⟨p,hp,Subtype.ext he⟩
    rw [hSet]
    exact (hμ.isClosedMap s hs).preimage continuous_subtype_val
  · intro a
    have hSet : actualMomentAffineCorestriction μ ⁻¹' {a}=μ ⁻¹' {a.val} := by
      ext p
      change actualMomentAffineCorestriction μ p=a ↔ μ p=a.val
      exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    rw [hSet]
    exact hμ.isCompact_preimage isCompact_singleton

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace (D →L[ℝ] ℝ)] [BorelSpace (D →L[ℝ] ℝ)]

/-- The actual original DH-style pushforward is exactly the image
of the intrinsic pushforward onto its unique minimal affine
support under the actual inclusion. The source measure is
unchanged, and can in particular be the original Liouville measure. -/
theorem actual_affine_moment_pushforward_factor (μ : M→TD) (hμ : Continuous μ)
    (η : Measure M) :
    Measure.map μ η=
      Measure.map (Subtype.val : actualMomentAffineSpan μ→TD)
        (Measure.map (actualMomentAffineCorestriction μ) η) := by
  rw [Measure.map_map measurable_subtype_coe (actual_moment_affine_corestriction_continuous μ hμ).measurable]
  rfl

variable [FiniteDimensional ℝ D]
omit [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (D →L[ℝ] ℝ)] [BorelSpace (D →L[ℝ] ℝ)] in
theorem actual_moment_affineSpan_closed (μ : M→TD) :
    IsClosed (actualMomentAffineSpan μ : Set TD) :=
  AffineSubspace.closed_of_finiteDimensional _

/-- The complement of the actual affine support has zero
pushforward mass, without assumptions on the source density. -/
theorem actual_affine_moment_pushforward_complement_zero (μ : M→TD)
    (hμ : Continuous μ) (η : Measure M) :
    (Measure.map μ η) (actualMomentAffineSpan μ : Set TD)ᶜ=0 := by
  rw [Measure.map_apply hμ.measurable (actual_moment_affineSpan_closed μ).measurableSet.compl]
  have hEmpty : μ ⁻¹' (actualMomentAffineSpan μ : Set TD)ᶜ=∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun p h => h (actual_moment_mem_affineSpan μ p))
  rw [hEmpty,measure_empty]

/-- Any strict affine span forces singularity of the whole
pushforward against full-dimensional Euclidean Haar. -/
theorem actual_moment_pushforward_singular_of_proper_affine_span
    (μ : M→TD) (hμ : Continuous μ) (η : Measure M)
    (lam : Measure TD) [Measure.IsAddHaarMeasure lam] (h : actualMomentAffineSpan μ≠⊤) :
    Measure.map μ η ⟂ₘ lam := by
  refine ⟨(actualMomentAffineSpan μ : Set TD)ᶜ,
    (actual_moment_affineSpan_closed μ).measurableSet.compl,
    actual_affine_moment_pushforward_complement_zero μ hμ η,?_⟩
  rw [compl_compl]
  exact Measure.addHaar_affineSubspace lam _ h

variable {G E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [PreconnectedSpace M] [Nonempty M]

/-- A positive-dimensional common infinitesimal stabilizer
forces the entire original native Hamiltonian pushforward to
be singular. The criterion is not a freeness assertion. -/
theorem actual_hamiltonian_moment_pushforward_singular_of_invisible
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (η : Measure M) (lam : Measure TD) [Measure.IsAddHaarMeasure lam]
    (h : actualCommonInfinitesimalStabilizer ψ≠⊥) :
    Measure.map μ η ⟂ₘ lam :=
  actual_moment_pushforward_singular_of_proper_affine_span μ hμ.smooth.continuous η lam
    (fun he => h ((actual_moment_full_affine_span_iff ψ w μ hμ).mp he))

/-- Necessity of an infinitesimally effective connected component
for the printed full-dimensional ambient formula, with the
actual pushforward and an explicit nonzero source measure. -/
theorem actual_hamiltonian_ambient_ac_requires_infinitesimal_effectivity
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (η : Measure M)
    (hη : η≠0) (lam : Measure TD) [Measure.IsAddHaarMeasure lam]
    (hAC : Measure.map μ η ≪ lam) :
    actualCommonInfinitesimalStabilizer ψ=⊥ := by
  by_contra h
  have hs := actual_hamiltonian_moment_pushforward_singular_of_invisible ψ w μ hμ η lam h
  have hz := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hAC hs
  apply hη
  apply Measure.measure_univ_eq_zero.mp
  have hc := congrArg (fun m : Measure TD => m univ) hz
  rw [Measure.map_apply hμ.smooth.continuous.measurable MeasurableSet.univ,preimage_univ] at hc
  simpa using hc

/-- In particular the literal ambient Radon–Nikodym formula
cannot hold with any real nonnegative density in this case. -/
theorem actual_hamiltonian_no_ambient_density_of_invisible
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (η : Measure M)
    (hη : η≠0) (lam : Measure TD) [Measure.IsAddHaarMeasure lam]
    (h : actualCommonInfinitesimalStabilizer ψ≠⊥) :
    ¬∃ ρ : TD→ℝ, Measure.map μ η=lam.withDensity (fun a => ENNReal.ofReal (ρ a)) := by
  rintro ⟨ρ,hρ⟩
  apply h (actual_hamiltonian_ambient_ac_requires_infinitesimal_effectivity ψ w μ hμ η hη lam ?_)
  rw [hρ]
  exact withDensity_absolutelyContinuous _ _

/-- Every measurable region of ambient regular values gets zero
physical mass in this deficient case. Such regions can contain
unattained values, so regularity is deliberately stated by its
actual surjective differential at preimages. -/
theorem actual_hamiltonian_regular_borel_test_zero_of_invisible
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (η : Measure M)
    (h : actualCommonInfinitesimalStabilizer ψ≠⊥)
    (U : Set TD) (hU : MeasurableSet U)
    (hReg : ∀ p,μ p∈U→Surjective (show E→L[ℝ]TD from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,TD) μ p)) :
    (Measure.map μ η) U=0 := by
  rw [Measure.map_apply hμ.smooth.continuous.measurable hU]
  have he : μ ⁻¹' U=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun p hp =>
    actual_moment_no_surjective_derivative_of_invisible ψ w μ hμ h p (hReg p hp))
  rw [he,measure_empty]

#print axioms actual_moment_affine_corestriction_proper
#print axioms actual_affine_moment_pushforward_factor
#print axioms actual_affine_moment_pushforward_complement_zero
#print axioms actual_moment_pushforward_singular_of_proper_affine_span
#print axioms actual_hamiltonian_moment_pushforward_singular_of_invisible
#print axioms actual_hamiltonian_ambient_ac_requires_infinitesimal_effectivity
#print axioms actual_hamiltonian_no_ambient_density_of_invisible
#print axioms actual_hamiltonian_regular_borel_test_zero_of_invisible
end CannasHarness.Smooth.Ch30ActualAffineSupport
