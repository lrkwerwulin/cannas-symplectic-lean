import CannasHarness.Chapter30ActualAffineMomentMeasure
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory
open scoped ContDiff Manifold MeasureTheory ENNReal
namespace CannasHarness.Smooth.Ch30ActualAffineSupport.RawOriginalSupport

variable {D E G M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [PreconnectedSpace M] [Nonempty M]
local notation "TD" => (D→L[ℝ]ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "ITD" => 𝓘(ℝ,TD)

/-- A covector lies in the direction precisely when it kills
every direction vanishing under the literal native fundamental
vector field, with no latent predicate about affine spans. -/
theorem raw_literal_affine_direction_and_canonical_dimension
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (h : IsMomentMap ψ w μ) (a : TD) :
    (a∈(affineSpan ℝ (range μ)).direction ↔
      ∀ X : D,(∀ p,ψ.fundamental X p=0) → a X=0) ∧
    Module.finrank ℝ (actualCommonInfinitesimalStabilizer ψ) +
      Module.finrank ℝ (affineSpan ℝ (range μ)).direction=Module.finrank ℝ D := by
  let P := (actualMomentAffineSpan μ).direction
  let C := actualMomentAlgebraicDual (D:=D)
  have hA : P.map C.toLinearMap=(actualCommonInfinitesimalStabilizer ψ).dualAnnihilator :=
    actual_moment_affine_direction_eq_annihilator ψ w μ h
  refine ⟨?_,actual_moment_affine_dimension_add_invisible ψ w μ h⟩
  change a∈P ↔ _
  constructor
  · intro ha X hx
    have hB : C a∈(actualCommonInfinitesimalStabilizer ψ).dualAnnihilator :=
      hA ▸ Submodule.mem_map_of_mem ha
    exact ((Submodule.mem_dualAnnihilator _).mp hB) X ((actual_mem_common_infinitesimal_stabilizer ψ X).mpr hx)
  · intro ha
    have hB : C a∈P.map C.toLinearMap := by
      rw [hA]
      rw [Submodule.mem_dualAnnihilator]
      intro X hx
      exact ha X ((actual_mem_common_infinitesimal_stabilizer ψ X).mp hx)
    obtain ⟨b,hb,he⟩ := hB
    exact (C.injective he) ▸ hb

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace (D →L[ℝ] ℝ)] [BorelSpace (D →L[ℝ] ℝ)]

/-- The literal pushforward preserves the actual source's
total mass on a Haar-null affine subspace and has no ordinary
full-ambient real density, for any nonzero invisible Lie direction. -/
theorem raw_actual_nonzero_invisible_direction_forces_no_ambient_density
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (h : IsMomentMap ψ w μ)
    (η : Measure M) (hη : η≠0) (lam : Measure TD) [Measure.IsAddHaarMeasure lam]
    (X : D) (hX : X≠0) (hx : ∀ p,ψ.fundamental X p=0) :
    let A := affineSpan ℝ (range μ)
    lam A=0 ∧ (Measure.map μ η) A=η univ ∧
      Measure.map μ η ⟂ₘ lam ∧
      (¬∃ ρ : TD→ℝ, Measure.map μ η=lam.withDensity (fun a => ENNReal.ofReal (ρ a))) ∧
      ∀ p,¬Surjective (show E→L[ℝ]TD from mfderiv IE ITD μ p) := by
  have hk : actualCommonInfinitesimalStabilizer ψ≠⊥ := by
    intro he
    have hM := (actual_mem_common_infinitesimal_stabilizer ψ X).mpr hx
    rw [he,Submodule.mem_bot] at hM
    exact hX hM
  have hn : actualMomentAffineSpan μ≠⊤ :=
    fun ht => hk ((actual_moment_full_affine_span_iff ψ w μ h).mp ht)
  refine ⟨Measure.addHaar_affineSubspace lam _ hn, ?_,
    actual_hamiltonian_moment_pushforward_singular_of_invisible ψ w μ h η lam hk,
    actual_hamiltonian_no_ambient_density_of_invisible ψ w μ h η hη lam hk,
    actual_moment_no_surjective_derivative_of_invisible ψ w μ h hk⟩
  change (Measure.map μ η) (actualMomentAffineSpan μ : Set TD)=η univ
  rw [Measure.map_apply h.smooth.continuous.measurable (actual_moment_affineSpan_closed μ).measurableSet]
  have hPre : μ ⁻¹' (actualMomentAffineSpan μ : Set TD)=univ :=
    eq_univ_of_forall (fun p => actual_moment_mem_affineSpan μ p)
  rw [hPre]

omit [FiniteDimensional ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [ChartedSpace E M] [IsManifold IE ∞ M]
  [PreconnectedSpace M] [Nonempty M] in
/-- The actual proper moment is still proper in its minimal
image affine span, and the full measure factors exactly. -/
theorem raw_original_proper_measure_factors_into_actual_affine_span
    (μ : M→TD) (hμ : IsProperMap μ) (η : Measure M) :
    ∃ m : M→affineSpan ℝ (range μ), IsProperMap m ∧ (∀ p,(m p : TD)=μ p) ∧
      Measure.map μ η=Measure.map Subtype.val (Measure.map m η) :=
  ⟨actualMomentAffineCorestriction μ,actual_moment_affine_corestriction_proper μ hμ,
    fun _ => rfl,actual_affine_moment_pushforward_factor μ hμ.continuous η⟩

#print axioms raw_literal_affine_direction_and_canonical_dimension
#print axioms raw_actual_nonzero_invisible_direction_forces_no_ambient_density
#print axioms raw_original_proper_measure_factors_into_actual_affine_span
end CannasHarness.Smooth.Ch30ActualAffineSupport.RawOriginalSupport
