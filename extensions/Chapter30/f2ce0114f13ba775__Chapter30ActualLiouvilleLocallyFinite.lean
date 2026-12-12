import CannasHarness.CodexAIGCVolume
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-! Genuine local finiteness of the actual Definition 30.1 carrier
from the native smooth form. This is not supplied separately
when constructing the proper pushforward's original density. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
noncomputable section
open Set Function Topology MeasureTheory Manifold
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "E" => RealCoordinates (2*n)

omit [MeasurableSpace M] in
theorem actual_book_liouville_density_continuousOn_original_target
    (w : SymplecticForm E M) (p : M) :
    ContinuousOn (liouvilleDensity (n:=n) w p) (chartAt E p).target := by
  let c := chartAt E p
  let A : E→Matrix (Fin (2*n)) (Fin (2*n)) ℝ := fun y i j =>
    Form.inChart w.form p y ![EuclideanSpace.single i 1,EuclideanSpace.single j 1]
  have hA : ContinuousOn A c.target := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (continuous_eval_const
      ![EuclideanSpace.single i 1,EuclideanSpace.single j 1]).comp_continuousOn
        (w.isSymplectic.1 p).continuousOn
  change ContinuousOn (fun y => Real.sqrt (A y).det) c.target
  exact Real.continuous_sqrt.comp_continuousOn
    (continuous_id.matrix_det.comp_continuousOn hA)

theorem actual_book_liouvilleMeasure_locallyFinite
    (w : SymplecticForm E M) (η : LiouvilleMeasure (n:=n) w) :
    IsLocallyFiniteMeasure η.measure := by
  refine ⟨fun p => ?_⟩
  let c := chartAt E p
  let x := c p
  have hp : p∈c.source := mem_chart_source E p
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source hp))
  let C := Metric.closedBall x (δ/2)
  let O := Metric.ball x (δ/2)
  have hOC : O⊆C := Metric.ball_subset_closedBall
  have hCsub : C⊆c.target :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hδsub
  have hCompact : IsCompact C := isCompact_closedBall _ _
  have hCm : MeasurableSet C := hCompact.isClosed.measurableSet
  let f := liouvilleDensity w p
  have hf : ContinuousOn f C := (actual_book_liouville_density_continuousOn_original_target w p).mono hCsub
  obtain ⟨b,hb⟩ := hCompact.bddAbove_image hf
  have hBound : ∀ᵐ y ∂(volume : Measure E).restrict C, ENNReal.ofReal (f y)≤ENNReal.ofReal b :=
    (ae_restrict_iff' hCm).2 (Filter.Eventually.of_forall (fun y hy =>
      ENNReal.ofReal_le_ofReal (hb (mem_image_of_mem f hy))))
  have hVol : (volume:Measure E) C<⊤ := hCompact.measure_lt_top
  have hF : η.measure (c.symm '' C)<⊤ := by
    rw [η.local_density p C hCm hCsub]
    refine (lintegral_mono_ae hBound).trans_lt ?_
    rw [lintegral_const,Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hVol
  let U := c.source∩c ⁻¹' O
  have hU : IsOpen U := c.isOpen_inter_preimage Metric.isOpen_ball
  have hpU : p∈U := ⟨hp,Metric.mem_ball_self (half_pos hδ)⟩
  refine ⟨U,hU.mem_nhds hpU,(measure_mono ?_).trans_lt hF⟩
  intro q hq
  exact ⟨c q,hOC hq.2,c.left_inv hq.1⟩

#print axioms actual_book_liouville_density_continuousOn_original_target
#print axioms actual_book_liouvilleMeasure_locallyFinite
end CannasHarness.Smooth.Ch30BookCircle
