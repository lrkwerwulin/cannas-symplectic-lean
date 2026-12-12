import CannasHarness.Chapter30ActualCompactFixedLiouvilleNull
import CannasHarness.Chapter27ActualEffectiveTorusFullRank

/-! The true rank-deficient SOURCE of the original compact torus
moment is genuinely Liouville-null, even with a finite kernel.
Rank loss produces a true nonzero integer circle, whose actual
original fixed set has measure zero. No Sard transfer. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
noncomputable section
open Set Function Topology MeasureTheory Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch27MorseFixed Ch27HigherRank Ch27IntegerSubtorus Ch27ActualLatticeCensor
open Ch27NativeMomentRegularity Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold

variable {n : ℕ} {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "E" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,E)
local notation "TD" => (CircleProductModel I →L[ℝ] ℝ)

theorem actual_original_torus_critical_source_liouville_null_of_no_global_lattice_circle :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I→Circle) E M)
      (w : SymplecticForm E M) (η : LiouvilleMeasure (n:=n) w)
      (μ : M→TD), IsMomentMap ψ w μ →
      (∀ k : I→ℤ, k≠0 → ∃ (p : M) (z : Fin 1→Circle),
        ψ.action (integerTorusHom (integerCircleColumn k) z) p≠p) →
      η.measure {p | ¬Surjective (mfderiv IE 𝓘(ℝ,TD) μ p)}=0 := by
  letI := standardCircleProductChartedSpace I
  letI := standardCircleProductChartedSpace (Fin 1)
  letI : LieGroup 𝓘(ℝ,CircleProductModel (Fin 1)) ∞ (Fin 1→Circle) :=
    standardCircleProductLieGroup (Fin 1)
  intro ψ w η μ hμ hMove
  let K := {k : I→ℤ // k≠0}
  let ρ (k : K) := restrictedAction ψ (integerTorusHom (integerCircleColumn k.1))
    (integerTorusHom_smooth (integerCircleColumn k.1))
  have hNull (k : K) : η.measure (originalFixedSet (ρ k))=0 :=
    actual_compact_nontrivial_fixed_liouville_null (ρ k) w η (hMove k.1 k.2)
  apply measure_mono_null _ (measure_iUnion_null hNull)
  intro p hp
  obtain ⟨k,hk,hC⟩ := actual_singular_moment_point_is_critical_for_integer_height ψ w μ hμ p hp
  exact mem_iUnion.mpr ⟨⟨k,hk⟩,(original_lattice_critical_iff_actual_integer_circle_fixed k ψ w μ hμ p).mp hC⟩

theorem actual_effective_original_torus_critical_source_liouville_null :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I→Circle) E M)
      (w : SymplecticForm E M) (η : LiouvilleMeasure (n:=n) w)
      (μ : M→TD), IsMomentMap ψ w μ →
      (∀ g : I→Circle, (∀ p : M, ψ.action g p=p) → g=1) →
      η.measure {p | ¬Surjective (mfderiv IE 𝓘(ℝ,TD) μ p)}=0 := by
  letI := standardCircleProductChartedSpace I
  intro ψ w η μ hμ hEff
  exact actual_original_torus_critical_source_liouville_null_of_no_global_lattice_circle ψ w η μ hμ
    (actual_effective_action_no_globally_trivial_integer_circle ψ hEff)

#print axioms actual_original_torus_critical_source_liouville_null_of_no_global_lattice_circle
#print axioms actual_effective_original_torus_critical_source_liouville_null
end CannasHarness.Smooth.Ch30BookCircle
