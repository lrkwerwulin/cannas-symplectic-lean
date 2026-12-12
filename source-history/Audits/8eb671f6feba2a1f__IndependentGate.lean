import CannasHarness.Chapter27ActualCircleMomentHull
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27Raw
open Ch27GeneralConvexity
section Restriction
variable {D G D' H E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup D'] [NormedSpace ℝ D']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [CommGroup H] [TopologicalSpace H] [ChartedSpace D' H]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
  (ρ : H →* G) (hρ : ContMDiff 𝓘(ℝ,D') 𝓘(ℝ,D) ∞ ρ)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem raw_restricted_smooth :
    ContMDiff (𝓘(ℝ,D').prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun z : H × M => (restrictedAction ψ ρ hρ).action z.1 z.2) :=
  (restrictedAction ψ ρ hρ).smooth

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem raw_restricted_field (X : D') (p : M) :
    (restrictedAction ψ ρ hρ).fundamental X p =
      ψ.fundamental (restrictionDerivative (D := D) (D' := D') ρ X) p :=
  restricted_fundamental ψ ρ hρ X p

theorem raw_restricted_moment (hμ : IsMomentMap ψ w μ) :
    IsMomentMap (restrictedAction ψ ρ hρ) w (restrictedMoment (D' := D') μ ρ) :=
  restricted_isMomentMap ψ ρ hρ w μ hμ

omit [TopologicalSpace M] in
theorem raw_exact_fiber (p : M) :
    (restrictedMoment (D' := D') μ ρ) ⁻¹' {restrictedMoment (D' := D') μ ρ p} =
      {q | (μ q - μ p).comp (restrictionDerivative (D := D) (D' := D') ρ) = 0} :=
  restricted_fiber μ ρ p

theorem raw_actual_symplectic (hψ : ψ.IsSymplectic w) :
    (restrictedAction ψ ρ hρ).IsSymplectic w := restricted_symplectic ψ ρ hρ w hψ
end Restriction
section Components
variable {D G E M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
  (hμ : IsMomentMap ψ w μ)
include w hμ

theorem raw_native_critical (X : D) (p : M) :
    (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p) = 0 ↔
      ψ.fundamental X p = 0 := moment_component_critical_iff ψ w μ hμ X p

theorem raw_critical_locus (X : D) :
    {p | (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p) = 0} =
      {p | ψ.fundamental X p = 0} := moment_component_critical_set ψ w μ hμ X

theorem raw_local_max (X : D) (p : M) (hp : IsLocalMax (fun q => μ q X) p) :
    ψ.fundamental X p = 0 := moment_component_local_max_zero ψ w μ hμ X p hp

theorem raw_compact_extremum [CompactSpace M] [Nonempty M] (X : D) :
    ∃ p : M, (∀ q : M, μ q X ≤ μ p X) ∧ ψ.fundamental X p = 0 :=
  moment_component_attains_max_zero ψ w μ hμ X

theorem raw_scalar_B1 [PreconnectedSpace M] (X : D) :
    Convex ℝ (range (fun p => μ p X)) := moment_component_image_convex ψ w μ hμ X
end Components
section Fixed
variable {D G E M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G] [PreconnectedSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
  (hμ : IsMomentMap ψ w μ) (hdim : Module.finrank ℝ D = 1)

omit [FiniteDimensional ℝ E] in
theorem raw_infinitesimal_fix (p : M) (hp : ∀ X : D, ψ.fundamental X p = 0) :
    ∀ g : G, ψ.action g p = p := fixed_of_all_fundamental_zero ψ p hp

include w hμ hdim
theorem raw_circle_critical_fixed (X : D) (hX : X ≠ 0) (p : M) :
    (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p) = 0 ↔
      ∀ g : G, ψ.action g p = p := one_dimensional_critical_iff_fixed ψ w μ hμ hdim X hX p

theorem raw_fixed_extrema [CompactSpace M] [Nonempty M] (X : D) (hX : X ≠ 0) :
    ∃ pLo pHi : M, (∀ g : G, ψ.action g pLo = pLo) ∧
      (∀ g : G, ψ.action g pHi = pHi) ∧ ∀ q : M, μ pLo X ≤ μ q X ∧ μ q X ≤ μ pHi X :=
  one_dimensional_fixed_extrema ψ w μ hμ hdim X hX

omit [LieGroup 𝓘(ℝ,D) ∞ G] [PreconnectedSpace G] in
theorem raw_whole_dual_B1 [PreconnectedSpace M] (X : D) (hX : X ≠ 0) :
    Convex ℝ (range μ) := one_dimensional_image_convex ψ w μ hμ hdim X hX

theorem raw_actual_fixed_hull [CompactSpace M] [ConnectedSpace M] (X : D) (hX : X ≠ 0) :
    range μ = convexHull ℝ (μ '' {p : M | ∀ g : G, ψ.action g p = p}) :=
  one_dimensional_image_eq_fixed_convexHull ψ w μ hμ hdim X hX

theorem raw_no_generator [CompactSpace M] [ConnectedSpace M] :
    Convex ℝ (range μ) ∧ range μ = convexHull ℝ (μ '' {p : M | ∀ g : G, ψ.action g p = p}) :=
  one_dimensional_convexity_and_fixed_hull ψ w μ hμ hdim

/-- Dimension4 is a genuine non-toric admissible scope for a one-dimensional
group: the proof has NO half-dimensional or effective-action premise. -/
theorem raw_not_restricted_to_toric [CompactSpace M] [ConnectedSpace M]
    (hE : Module.finrank ℝ E = 4) :
    Module.finrank ℝ E = 4 ∧ Convex ℝ (range μ) ∧
      range μ = convexHull ℝ (μ '' {p : M | ∀ g : G, ψ.action g p = p}) :=
  ⟨hE,one_dimensional_convexity_and_fixed_hull ψ w μ hμ hdim⟩

theorem raw_original_symplectic_inputs [CompactSpace M] [ConnectedSpace M]
    (hψ : ψ.IsSymplectic w) : ψ.IsSymplectic w ∧ Convex ℝ (range μ) ∧
      range μ = convexHull ℝ (μ '' {p : M | ∀ g : G, ψ.action g p = p}) :=
  ⟨hψ,one_dimensional_convexity_and_fixed_hull ψ w μ hμ hdim⟩
end Fixed
#print axioms raw_restricted_smooth
#print axioms raw_restricted_field
#print axioms raw_restricted_moment
#print axioms raw_exact_fiber
#print axioms raw_actual_symplectic
#print axioms raw_native_critical
#print axioms raw_critical_locus
#print axioms raw_local_max
#print axioms raw_compact_extremum
#print axioms raw_scalar_B1
#print axioms raw_infinitesimal_fix
#print axioms raw_circle_critical_fixed
#print axioms raw_fixed_extrema
#print axioms raw_whole_dual_B1
#print axioms raw_actual_fixed_hull
#print axioms raw_no_generator
#print axioms raw_not_restricted_to_toric
#print axioms raw_original_symplectic_inputs
end CannasHarness.Smooth.Ch27Raw
