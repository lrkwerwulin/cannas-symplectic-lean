import CannasHarness.CodexAIGCUnnumbered29SliceCoordinates
import CannasHarness.CodexAIGCUnnumbered29QuotientMoment
import CannasHarness.CodexAIGCUnnumbered30LocalMeasure
import Mathlib.Data.Int.Order.Units

/-! The actual retained normal coordinates have unimodular Lebesgue normalization. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace CannasHarness.Delzant

variable {d n : ℕ}

/-- The chosen integral basis records the exact determinant normalization
of the original real pairing, not merely its bijectivity. -/
theorem ch30VertexNormalPairing_abs_det_eq_one
    (v : Fin d → Fin n → ℤ) (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i) :
    |LinearMap.det (ch29VertexNormalPairing v face)| = 1 := by
  let F := ch29VertexNormalPairing v face
  let G := (ch28EdgeEvaluation b).toLinearMap
  have hMat : LinearMap.toMatrix' F = (LinearMap.toMatrix' G).map (Int.castRingHom ℝ) := by
    ext i j
    rw [Matrix.map_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
    change dualProjection v (Pi.single j 1) (face i) =
      ((ch28EdgeEvaluation b (Pi.single j 1) i : ℤ) : ℝ)
    rw [ch28EdgeEvaluation_apply]
    simp only [dualProjection, hb, Int.cast_sum, Int.cast_mul]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : k = j <;> simp [Pi.single_apply, h, eq_comm]
  have hdet : LinearMap.det F = ((LinearMap.det G : ℤ) : ℝ) := by
    rw [← LinearMap.det_toMatrix' F, ← LinearMap.det_toMatrix' G, hMat]
    exact ((Int.castRingHom ℝ).map_det _).symm
  have hunit : IsUnit (LinearMap.det G) := (ch28EdgeEvaluation b).isUnit_det'
  rw [hdet, ← Int.cast_abs, Int.isUnit_iff_abs_eq.mp hunit, Int.cast_one]

theorem ch30VertexNormalPairing_measurePreserving
    (v : Fin d → Fin n → ℤ) (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i) :
    MeasurePreserving (ch29VertexNormalPairing v face)
      (volume : Measure (Fin n → ℝ)) volume := by
  let F := ch29VertexNormalPairing v face
  have h := ch30VertexNormalPairing_abs_det_eq_one v face b hb
  have hn : LinearMap.det F ≠ 0 := by intro hz; simp [F, hz] at h
  refine ⟨(LinearMap.continuous_on_pi F).measurable, ?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hn, abs_inv, h, inv_one,
    ENNReal.ofReal_one, one_smul]

/-- Actual affine retained slack coordinates x ↦ λ_I - ⟨x,v_I⟩. -/
def ch30VertexSlackMeasurableEquiv
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i) :
    (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := by
  let e := LinearEquiv.ofBijective _ (ch29VertexNormalPairing_bijective v face b hb)
  let c : Fin n → ℝ := fun i => bounds (face i)
  refine {
    toFun := fun x => c - e x
    invFun := fun y => e.symm (c - y)
    left_inv := ?_
    right_inv := ?_
    measurable_toFun := ?_
    measurable_invFun := ?_ }
  · intro x
    change e.symm (c - (c - e x)) = x
    rw [sub_sub_cancel, e.symm_apply_apply]
  · intro y
    change c - e (e.symm (c - y)) = y
    rw [e.apply_symm_apply, sub_sub_cancel]
  · exact (continuous_const.sub (LinearMap.continuous_on_pi e.toLinearMap)).measurable
  · exact ((LinearMap.continuous_on_pi e.symm.toLinearMap).comp
      (continuous_const.sub continuous_id)).measurable

theorem ch30VertexSlackMeasurableEquiv_apply
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i)
    (x : Fin n → ℝ) (i : Fin n) :
    ch30VertexSlackMeasurableEquiv v bounds face b hb x i =
      bounds (face i) - dualProjection v x (face i) := rfl

theorem ch30VertexSlackMeasurableEquiv_measurePreserving
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i) :
    MeasurePreserving (ch30VertexSlackMeasurableEquiv v bounds face b hb)
      (volume : Measure (Fin n → ℝ)) volume :=
  (Measure.measurePreserving_sub_left volume (fun i => bounds (face i))).comp
    (ch30VertexNormalPairing_measurePreserving v face b hb)

/-- The chart is the part of the actual polytope with strict omitted slacks.
It includes retained zero radii (the retained facets). -/
def ch30VertexMomentDomain (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) : Set (Fin n → ℝ) :=
  {x | x ∈ halfspacePolytope v bounds ∧ ∀ j ∉ range face, dualProjection v x j < bounds j}

private theorem ch30DualProjection_coordinate_continuous
    (v : Fin d → Fin n → ℤ) (j : Fin d) :
    Continuous (fun x : Fin n → ℝ => dualProjection v x j) := by
  change Continuous (fun x : Fin n → ℝ => ∑ i, x i * (v j i : ℝ))
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const

theorem ch30VertexMomentDomain_measurableSet (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) : MeasurableSet (ch30VertexMomentDomain v bounds face) := by
  let A := fun j : Fin d => {x : Fin n → ℝ | dualProjection v x j ≤ bounds j}
  let B := fun j : {j : Fin d // j ∉ range face} =>
    {x : Fin n → ℝ | dualProjection v x j.1 < bounds j.1}
  have he : ch30VertexMomentDomain v bounds face = (⋂ j, A j) ∩ ⋂ j, B j := by
    ext x
    simp only [ch30VertexMomentDomain, halfspacePolytope, mem_setOf_eq, mem_inter_iff, mem_iInter, A, B]
    exact and_congr_right' ⟨fun h j => h j.1 j.2, fun h j hj => h ⟨j,hj⟩⟩
  rw [he]
  exact (MeasurableSet.iInter fun j =>
    measurableSet_le (ch30DualProjection_coordinate_continuous v j).measurable measurable_const).inter
      (MeasurableSet.iInter fun j =>
        measurableSet_lt (ch30DualProjection_coordinate_continuous v j).measurable measurable_const)

section Chart
variable (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (face : Fin n ↪ Fin d)
  (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i)
local notation "m" => ch29SliceMomentPoint v bounds face b hb
local notation "S" => ch30VertexSlackMeasurableEquiv v bounds face b hb
local notation "P" => ch30VertexMomentDomain v bounds face
local notation "q" => (fun w : Fin n → ℂ => fun i => ch30PeriodOneRadius (w i))
private def ch30ClosedOrthant (n : ℕ) : Set (Fin n → ℝ) := {s | ∀ i, 0 ≤ s i}
local notation "Orth" => ch30ClosedOrthant n

/-- The original chart moment is inverse selected slack composed with
the literal period-one squared radii. -/
theorem ch30SliceMomentPoint_eq_slackInv :
    m = (S).symm ∘ q := by
  funext w
  apply (S).injective
  rw [Function.comp_apply, (S).apply_symm_apply]
  funext i
  rw [ch30VertexSlackMeasurableEquiv_apply, ch29SliceMomentPoint_spec]
  exact sub_sub_cancel _ _

/-- The selected strict chart domain is exactly the inverse image of
its boundary-aware moment window. -/
theorem ch30SliceCoordinateDomain_eq_preimage :
    ch29SliceCoordinateDomain v bounds face b hb = m ⁻¹' P := by
  ext w
  change (∀ j ∉ range face, dualProjection v (m w) j < bounds j) ↔
    (m w ∈ halfspacePolytope v bounds ∧ ∀ j ∉ range face, dualProjection v (m w) j < bounds j)
  refine ⟨fun hw => ⟨?_,hw⟩, And.right⟩
  intro j
  change dualProjection v (m w) j ≤ bounds j
  by_cases hj : j ∈ range face
  · obtain ⟨i,rfl⟩ := hj
    rw [ch29SliceMomentPoint_spec]
    exact sub_le_self _ (by positivity)
  · exact (hw j hj).le

/-- Literal Lebesgue on the retained complex chart plane pushes forward
to literal Lebesgue on its moment window. No global Liouville measure
or global gluing is an input. -/
theorem ch30SliceMomentPoint_map_chart_volume :
    Measure.map m ((volume : Measure (Fin n → ℂ)).restrict
      (ch29SliceCoordinateDomain v bounds face b hb)) =
      (volume : Measure (Fin n → ℝ)).restrict P := by
  have hqc : Continuous q := continuous_pi fun i =>
    ch30PeriodOneRadius_continuous.comp (continuous_apply i)
  have hq : Measurable q := hqc.measurable
  have hp := ch30VertexSlackMeasurableEquiv_measurePreserving v bounds face b hb
  have hp' := MeasurePreserving.symm S hp
  have hm : Measurable m := by rw [ch30SliceMomentPoint_eq_slackInv]; exact hp'.measurable.comp hq
  have hP : MeasurableSet P := ch30VertexMomentDomain_measurableSet v bounds face
  let Q : Set (Fin n → ℝ) := S ⁻¹' Orth
  have hOrth : MeasurableSet Orth := by
    have hset : Orth = Set.univ.pi (fun _ => Ici 0) := by
      ext x; simp only [ch30ClosedOrthant, Set.mem_univ_pi, mem_Ici, mem_setOf_eq]
    rw [hset]
    exact MeasurableSet.univ_pi (fun _ => measurableSet_Ici)
  have hQ : MeasurableSet Q := hp.measurable hOrth
  have hpre : (S).symm ⁻¹' Q = Orth := by
    ext y
    change ((S ((S).symm y)) ∈ Orth) ↔ y ∈ Orth
    rw [(S).apply_symm_apply]
  have hSub : P ⊆ Q := by
    intro x hx i
    rw [ch30VertexSlackMeasurableEquiv_apply]
    exact sub_nonneg.mpr (hx.1 (face i))
  have hmap : Measure.map m (volume : Measure (Fin n → ℂ)) =
      (volume : Measure (Fin n → ℝ)).restrict Q := by
    rw [ch30SliceMomentPoint_eq_slackInv, ← Measure.map_map hp'.measurable hq,
      ch30PeriodOneRadius_product_map_volume]
    change Measure.map (S).symm ((volume : Measure (Fin n → ℝ)).restrict Orth) =
      (volume : Measure (Fin n → ℝ)).restrict Q
    rw [← hpre, ← Measure.restrict_map hp'.measurable hQ, hp'.map_eq]
  rw [ch30SliceCoordinateDomain_eq_preimage, ← Measure.restrict_map hm hP,
    hmap, Measure.restrict_restrict hP, inter_eq_left.mpr hSub]

/-- The chart-plane moment appearing in the pushforward is exactly the
already-descended moment on the actual quotient class of the filled point. -/
theorem ch30SliceMomentPoint_eq_quotientMoment
    (hs : Function.Surjective (ch28RealProjection v)) (w : Fin n → ℂ)
    (hw : w ∈ ch29SliceCoordinateDomain v bounds face b hb) :
    ch29OrbitQuotientMoment v bounds hs
      (Quotient.mk (ch29KernelOrbitSetoid v bounds)
        ⟨ch29FillSlice v bounds face b hb w,
          (ch29FillSlice_positiveLevel v bounds face b hb w hw).1⟩) = m w := by
  apply ch29DualProjection_injective v hs
  rw [show ch29OrbitQuotientMoment v bounds hs
      (Quotient.mk (ch29KernelOrbitSetoid v bounds)
        ⟨ch29FillSlice v bounds face b hb w,
          (ch29FillSlice_positiveLevel v bounds face b hb w hw).1⟩) =
      ch29MomentRepresentative v bounds
        ⟨ch29FillSlice v bounds face b hb w,
          (ch29FillSlice_positiveLevel v bounds face b hb w hw).1⟩ from rfl,
    ch29MomentRepresentative_spec, ch29FillSlice_ambientMoment v bounds face b hb w hw]

end Chart

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch30VertexNormalPairing_abs_det_eq_one
#print axioms CannasHarness.Delzant.ch30VertexNormalPairing_measurePreserving
#print axioms CannasHarness.Delzant.ch30SliceMomentPoint_map_chart_volume
#print axioms CannasHarness.Delzant.ch30VertexSlackMeasurableEquiv_apply
#print axioms CannasHarness.Delzant.ch30VertexSlackMeasurableEquiv_measurePreserving
#print axioms CannasHarness.Delzant.ch30VertexMomentDomain_measurableSet
#print axioms CannasHarness.Delzant.ch30SliceMomentPoint_eq_slackInv
#print axioms CannasHarness.Delzant.ch30SliceCoordinateDomain_eq_preimage
#print axioms CannasHarness.Delzant.ch30SliceMomentPoint_eq_quotientMoment
