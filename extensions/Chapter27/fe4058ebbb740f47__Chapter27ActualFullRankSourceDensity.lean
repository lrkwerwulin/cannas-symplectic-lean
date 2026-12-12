import CannasHarness.Chapter27ActualCompactFixedInteriorClopen
import CannasHarness.Chapter27ActualNativeMomentRegularValues
import Mathlib.Topology.Baire.CompleteMetrizable

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10500000

noncomputable section
open Set Function Topology ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HigherRank
open Ch27MorseFixed Ch27NativeMomentRegularity Ch27ActualLatticeCensor
open Ch27IntegerSubtorus Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold

section LocalBaire
variable {N : Type*} [TopologicalSpace N]

/-- A genuinely charted space inherits local Baire geometry from the
open chart targets. No global metrizability or extra cache is needed. -/
theorem actual_charted_baire_space (E : Type*) [TopologicalSpace E] [BaireSpace E] [ChartedSpace E N] : BaireSpace N := by
  constructor
  intro O hOpen hD
  apply dense_iff_inter_open.mpr
  intro U hU hUn
  obtain ⟨p,hp⟩ := hUn
  let e := chartAt E p
  letI : BaireSpace e.source :=
    (e.open_target.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.isOpenEmbedding).baireSpace
  let W (n : ℕ) := (Subtype.val : e.source → N) ⁻¹' O n
  have hWOpen (n : ℕ) : IsOpen (W n) := (hOpen n).preimage continuous_subtype_val
  have hWDense (n : ℕ) : Dense (W n) :=
    (hD n).preimage e.open_source.isOpenEmbedding_subtypeVal.isOpenMap
  have hWU : Dense (⋂ n, W n) := dense_iInter_of_isOpen_nat hWOpen hWDense
  obtain ⟨q,hqU,hqW⟩ := hWU.inter_open_nonempty ((Subtype.val : e.source → N) ⁻¹' U)
    (hU.preimage continuous_subtype_val) ⟨⟨p,mem_chart_source E p⟩,hp⟩
  exact ⟨q,hqU,mem_iInter.mpr (fun n => mem_iInter.mp hqW n)⟩

end LocalBaire

variable {I M : Type*} [Fintype I] [DecidableEq I] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [ConnectedSpace M]

/-- Density of actual full-rank SOURCE points, not merely density of
regular target values. The condition allows any finite ineffective
kernel; it excludes just an integer circle fixing all of M. -/
theorem actual_original_full_rank_source_dense_of_no_global_lattice_circle :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      (∀ k : I → ℤ, k≠0 →
        ∃ (p : M) (z : Fin 1 → Circle), ψ.action (integerTorusHom (integerCircleColumn k) z) p≠p) →
      Dense {p : M | Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel I →L[ℝ] ℝ) μ p)} := by
  letI := standardCircleProductChartedSpace I
  letI := standardCircleProductChartedSpace (Fin 1)
  letI : LieGroup 𝓘(ℝ,CircleProductModel (Fin 1)) ∞ (Fin 1 → Circle) :=
    standardCircleProductLieGroup (Fin 1)
  intro ψ w μ hμ hK
  let J := {k : I → ℤ // k≠0}
  let ρ (k : J) := restrictedAction ψ (integerTorusHom (integerCircleColumn k.1))
    (integerTorusHom_smooth (integerCircleColumn k.1))
  let O (k : J) := (originalFixedSet (ρ k))ᶜ
  have hO (k : J) : IsOpen (O k) ∧ Dense (O k) := by
    obtain ⟨hC,hI⟩ := actual_proper_compact_fixed_closed_empty_interior (ρ k) (hK k.1 k.2)
    exact ⟨hC.isOpen_compl,interior_eq_empty_iff_dense_compl.mp hI⟩
  letI : BaireSpace M := actual_charted_baire_space E
  have hDense : Dense (⋂ k, O k) :=
    dense_iInter_of_isOpen (fun k => (hO k).1) (fun k => (hO k).2)
  apply hDense.mono
  intro p hp
  by_contra hN
  obtain ⟨k,hk,hC⟩ := actual_singular_moment_point_is_critical_for_integer_height ψ w μ hμ p hN
  exact (mem_iInter.mp hp ⟨k,hk⟩)
    ((original_lattice_critical_iff_actual_integer_circle_fixed k ψ w μ hμ p).mp hC)

#print axioms actual_charted_baire_space
#print axioms actual_original_full_rank_source_dense_of_no_global_lattice_circle
end CannasHarness.Smooth.Ch27HigherRank
