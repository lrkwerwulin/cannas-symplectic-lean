import CannasHarness.Chapter30ActualFiniteDiagonalSliceCover

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1850000
noncomputable section
open Set Function Topology MeasureTheory
open scoped ContDiff Manifold ENNReal
open CannasHarness
open CannasHarness.Smooth CannasHarness.Smooth.Ch30FiniteCoverVolume
namespace ActualFiniteCoverDHAudit

section MeasureTests
variable {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates 4) M]
  [IsManifold 𝓘(ℝ,RealCoordinates 4) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace N] [ChartedSpace (RealCoordinates 4) N]
  [IsManifold 𝓘(ℝ,RealCoordinates 4) ∞ N] [MeasurableSpace N] [BorelSpace N]
  [LindelofSpace N]
local notation "ES" => RealCoordinates 4
local notation "IE" => 𝓘(ℝ,ES)

/-- Literal volume counts all three sheets, using the actual
upstairs and downstairs symplectic forms and measures. -/
theorem raw_three_sheet_actual_liouville
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (η : LiouvilleMeasure (n := 2) w) (ν : LiouvilleMeasure (n := 2) v)
    (q : M→N) (hq : ContMDiff IE IE ∞ q) (hF : Form.pullback q v.form=w.form)
    (hC : IsCoveringMap q) (hCard : ∀ y : N,Nonempty ((q ⁻¹' {y}) ≃ Fin 3))
    (A : Set N) (hA : MeasurableSet A) :
    η.measure (q ⁻¹' A)=3 * ν.measure A := by
  have h := actual_finite_symplectic_cover_liouville_map_eq (n := 2) w v η ν q hq hF hC 3 hCard
  have he := congrArg (fun m : Measure N => m A) h
  rwa [Measure.map_apply hq.continuous.measurable hA,Measure.smul_apply,smul_eq_mul] at he

variable {K : Type*} [Group K] [Fintype K] [T2Space M]
  [MulAction K M] [ContinuousConstSMul K M] [IsCancelSMul K M]

/-- The reciprocal is on the actual real-moment Borel integral.
No density renormalization of ambient Liouville is allowed. -/
theorem raw_original_real_moment_quotient_density
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (η : LiouvilleMeasure (n := 2) w) (ν : LiouvilleMeasure (n := 2) v)
    (q : M→N) (hq : ContMDiff IE IE ∞ q) (hF : Form.pullback q v.form=w.form)
    (hQ : IsQuotientMap q) (hOrb : ∀ {x y : M},q x=q y ↔ x∈MulAction.orbit K y)
    (μ : N→ℝ) (hμ : Measurable μ)
    (U : Set ℝ) (r : ℝ→ℝ≥0∞)
    (hLaw : (Measure.map (μ ∘ q) η.measure).restrict U=((volume : Measure ℝ).restrict U).withDensity r)
    (A : Set ℝ) (hA : MeasurableSet A) (hAU : A⊆U) :
    ν.measure (μ ⁻¹' A)=∫⁻ t in A,r t/(Fintype.card K:ℝ≥0∞) ∂volume := by
  have h := actual_finite_symplectic_quotient_DH_density_div_card (n := 2)
    w v η ν q hq hF hQ hOrb μ hμ volume U r hLaw
  change (Measure.map μ ν.measure).restrict U=_ at h
  calc
    ν.measure (μ ⁻¹' A)=((Measure.map μ ν.measure).restrict U) A := by
      rw [Measure.restrict_apply hA,inter_eq_left.mpr hAU,Measure.map_apply hμ hA]
    _ = _ := by rw [h,withDensity_apply _ hA,Measure.restrict_restrict_of_subset hAU]
end MeasureTests

section DiagonalTests
variable {G S : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace S]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [LocallyCompactSpace S] [T2Space G] [T2Space S]
  (H : Subgroup G) [Fintype H] [MulAction H S] [ContinuousConstSMul H S]

theorem raw_literal_diagonal_projection_cover :
    IsCoveringMap (fun z : G×S => (Quotient.mk (actualDiagonalSliceOrbitRel H) z)) := by
  letI := actualDiagonalSliceAction (S:=S) H
  exact (actual_diagonal_slice_projection_quotient_covering (S:=S) H).isCoveringMap

theorem raw_literal_diagonal_projection_exact_degree (g : G) (s : S) :
    Nonempty ((actualDiagonalSliceProjection H ⁻¹' {Quotient.mk (actualDiagonalSliceOrbitRel H) (g,s)}) ≃
      Fin (Fintype.card H)) :=
  actual_diagonal_slice_projection_degree H _
theorem raw_actual_inverse_phase_translation_same_quotient (g : G) (s : S) (a : H) :
    actualDiagonalSliceProjection H (g*((a⁻¹:H):G),a • s)=
      actualDiagonalSliceProjection H (g,s) := by
  letI := actualDiagonalSliceAction (S:=S) H
  exact (actual_diagonal_slice_projection_quotient_covering (S:=S) H).map_smul (e := (g,s)) a

end DiagonalTests

#print axioms raw_three_sheet_actual_liouville
#print axioms raw_original_real_moment_quotient_density
#print axioms raw_literal_diagonal_projection_cover
#print axioms raw_literal_diagonal_projection_exact_degree
#print axioms raw_actual_inverse_phase_translation_same_quotient
end ActualFiniteCoverDHAudit
