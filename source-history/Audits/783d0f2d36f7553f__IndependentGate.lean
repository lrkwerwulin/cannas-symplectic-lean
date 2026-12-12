import CannasHarness.Chapter27ActualNativeTorusConvexityFull

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14200000

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HigherRank.Raw
open Ch27ClosedLiftLattice Ch27ActualLatticeCensor
open CannasHarness.Chapter29StandardCircleProductManifold

universe u
section Native
variable {E : Type} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- All three literal ORIGINAL conclusions, true all-rank native
action and no effectivity. The actual fixed points are spelled out. -/
theorem literal_printed_27_1_all_three (I : Type u) [Fintype I] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      (∀ ξ ∈ range μ, IsConnected (μ ⁻¹' ({ξ} : Set _))) ∧ Convex ℝ (range μ) ∧
      range μ = convexHull ℝ (μ '' {p : M | ∀ g : I → Circle, ψ.action g p=p}) :=
  actual_original_native_torus_convexity_theorem_27_1 I

/-- Genuinely higher rank: all actual rank-two covectors lie in the
convex hull of the actual ORIGINAL full-torus fixed points. -/
theorem original_two_torus_pointwise_fixed_hull :
    letI := standardCircleProductChartedSpace (Fin 2)
    ∀ (ψ : SmoothAction (CircleProductModel (Fin 2)) (Fin 2 → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel (Fin 2) →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ q : M,
      μ q ∈ convexHull ℝ (μ '' {p : M | ∀ g : Fin 2 → Circle, ψ.action g p=p}) := by
  letI := standardCircleProductChartedSpace (Fin 2)
  intro ψ w μ hμ q
  exact (literal_printed_27_1_all_three (Fin 2) ψ w μ hμ).2.2 ▸ mem_range_self q

omit [ConnectedSpace M] in
/-- True finite fixed image requires no supplied fixed list or
application of the already concluded convexity theorem. -/
theorem literal_original_finite_fixed_image (I : Type u) [Fintype I] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → (μ '' {p : M | ∀ g : I → Circle, ψ.action g p=p}).Finite := by
  classical
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ
  exact actual_original_full_fixed_moment_image_finite ψ w μ hμ

end Native

/-- Every genuinely nonempty open window of directions contains a
direction whose original full one-parameter trajectory is dense. -/
theorem original_full_real_flow_exists_in_every_open_window (I : Type u) [Fintype I]
    (U : Set (I → ℝ)) (hU : IsOpen U) (hN : U.Nonempty) :
    ∃ x∈U, Dense (range (fun t : ℝ => actualTorusPeriodization (t • x))) := by
  classical
  obtain ⟨x,hx,hEq⟩ := (actual_lattice_independent_torus_directions_dense (I := I)).inter_open_nonempty U hU hN
  exact ⟨x,hx,actual_lattice_independent_real_flow_dense x hEq⟩

/-- The actual nonzero row annihilator can be read as a literal
integer equation after casts. -/
theorem original_proper_real_span_has_an_integral_witness {I J : Type*} [Fintype I]
    (k : J → I → ℤ) (h : Submodule.span ℝ (range (fun j i => (k j i : ℝ))) ≠ ⊤) :
    ∃ z : I → ℤ, z≠0 ∧ ∀ j : J, ∑ i : I, z i*k j i=0 := by
  classical
  obtain ⟨z,hz,hEq⟩ := actual_integer_columns_proper_span_has_integer_annihilator k h
  exact ⟨z,hz,fun j => by exact_mod_cast hEq j⟩

#print axioms literal_printed_27_1_all_three
#print axioms original_two_torus_pointwise_fixed_hull
#print axioms literal_original_finite_fixed_image
#print axioms original_full_real_flow_exists_in_every_open_window
#print axioms original_proper_real_span_has_an_integral_witness
end CannasHarness.Smooth.Ch27HigherRank.Raw
