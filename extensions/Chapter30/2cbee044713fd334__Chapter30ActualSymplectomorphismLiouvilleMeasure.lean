import CannasHarness.Chapter30ActualLiouvilleBorelChangeOfVariables
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Topology.Compactness.Lindelof

/-! The actual whole original Liouville measures, not only chartwise
comparison: the pushforward of the source measure by an original
native symplectomorphism equals the target measure, and conversely.
No extra volume normalization, measure-zero, or openness premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
noncomputable section
open Set Function Filter Module Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualTopWedge

variable {n : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace N] [ChartedSpace (RealCoordinates (2*n)) N]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ N] [MeasurableSpace N] [BorelSpace N]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)

theorem actual_symplectomorphism_liouville_eq_on_paired_Borel_subset
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (η : LiouvilleMeasure w) (ν : LiouvilleMeasure v)
    (φ : M ≃ₘ⟮IE,IE⟯ N) (hφ : IsSymplectomorphism w v φ)
    (p : M) (q : N) (A : Set N) (hA : MeasurableSet A)
    (hSub : A⊆(chartAt ES q).source ∩ (φ.symm : N→M) ⁻¹' (chartAt ES p).source) :
    (Measure.map φ η.measure) A=ν.measure A := by
  classical
  let c := chartAt ES p
  let B := (φ : M→N) ⁻¹' A
  let U : Set ES := c.target ∩ (c.symm : ES→M) ⁻¹' B
  let e : ES→N := φ ∘ c.symm
  have hB : MeasurableSet B := φ.continuous.measurable hA
  let g : ES→M := c.target.piecewise (c.symm : ES→M) (fun _ => p)
  have hg : Measurable g :=
    c.symm.continuousOn.measurable_piecewise continuousOn_const c.open_target.measurableSet
  have hUeq : U=c.target ∩ g ⁻¹' B := by
    ext y
    by_cases h : y∈c.target
    · simp [U,g,h]
    · simp [U,h]
  have hU : MeasurableSet U := hUeq ▸ c.open_target.measurableSet.inter (hg hB)
  have hUT : U⊆c.target := fun _ hy => hy.1
  have hUTgt : U⊆e ⁻¹' (chartAt ES q).source := fun _ hy => (hSub hy.2).1
  have hS : c.symm '' U=B := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy.2
    · intro hx
      have hc : x∈c.source := by
        have h := (hSub hx).2
        change φ.symm (φ x) ∈ c.source at h
        rwa [φ.symm_apply_apply] at h
      refine ⟨c x,⟨c.map_source hc,?_⟩,c.left_inv hc⟩
      change c.symm (c x)∈B
      rwa [c.left_inv hc]
  have hF : e '' U=A := by
    change (fun y : ES => φ (c.symm y)) '' U=A
    rw [←Set.image_image (φ : M→N) (c.symm : ES→M) U,hS]
    exact φ.surjective.image_preimage A
  have hEq := actual_symplectomorphism_liouville_image_of_chart_piece w v η ν φ hφ p q U hU hUT hUTgt
  change ν.measure (e '' U)=η.measure (c.symm '' U) at hEq
  rw [hF,hS] at hEq
  rw [Measure.map_apply φ.continuous.measurable hA]
  exact hEq.symm

/-- Every Borel set is handled. Take a countable cover of the target
by true paired chart overlaps, then glue equality of restrictions.
Only the target needs the Lindelöf hypothesis. -/
theorem actual_original_symplectomorphism_liouville_map_eq [LindelofSpace N]
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (η : LiouvilleMeasure w) (ν : LiouvilleMeasure v)
    (φ : M ≃ₘ⟮IE,IE⟯ N) (hφ : IsSymplectomorphism w v φ) :
    Measure.map φ η.measure=ν.measure := by
  let W (q : N) : Set N := (chartAt ES q).source ∩
    (φ.symm : N→M) ⁻¹' (chartAt ES (φ.symm q)).source
  have hOpen (q : N) : IsOpen (W q) :=
    (chartAt ES q).open_source.inter ((chartAt ES (φ.symm q)).open_source.preimage φ.symm.continuous)
  have hCover : (univ : Set N)⊆⋃ q : N,W q := fun q _ =>
    mem_iUnion.mpr ⟨q,mem_chart_source ES q,mem_chart_source ES (φ.symm q)⟩
  obtain ⟨C,hCount,hC⟩ := isLindelof_univ.elim_countable_subcover W hOpen hCover
  apply Measure.ext_of_biUnion_eq_univ hCount (eq_univ_of_univ_subset hC)
  intro q _
  ext A hA
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA]
  exact actual_symplectomorphism_liouville_eq_on_paired_Borel_subset
    w v η ν φ hφ (φ.symm q) q (A∩W q) (hA.inter (hOpen q).measurableSet) inter_subset_right

theorem actual_original_symplectomorphism_liouville_measurePreserving_pair [LindelofSpace N]
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (η : LiouvilleMeasure w) (ν : LiouvilleMeasure v)
    (φ : M ≃ₘ⟮IE,IE⟯ N) (hφ : IsSymplectomorphism w v φ) :
    MeasurePreserving (φ : M→N) η.measure ν.measure ∧
      MeasurePreserving (φ.symm : N→M) ν.measure η.measure := by
  have hp : Measure.map φ η.measure=ν.measure :=
    actual_original_symplectomorphism_liouville_map_eq w v η ν φ hφ
  have hφm : Measurable (φ : M→N) := φ.continuous.measurable
  have hψm : Measurable (φ.symm : N→M) := φ.symm.continuous.measurable
  refine ⟨⟨hφm,hp⟩,⟨hψm,?_⟩⟩
  rw [←hp,Measure.map_map hψm hφm,
    show (φ.symm : N→M) ∘ (φ : M→N)=id from funext φ.symm_apply_apply,Measure.map_id]

#print axioms actual_symplectomorphism_liouville_eq_on_paired_Borel_subset
#print axioms actual_original_symplectomorphism_liouville_map_eq
#print axioms actual_original_symplectomorphism_liouville_measurePreserving_pair
end CannasHarness.Smooth.Ch30ActualTopWedge
