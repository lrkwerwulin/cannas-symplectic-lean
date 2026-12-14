import CannasHarness.Chapter24ActualTeardropFlatCone

/-! The exact flat slice metric induces the original quotient topology. No
Riemannian metric on the weighted ellipsoid is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace CannasHarness.Chapter24ActualTeardropFlatConeTopology
open Set Topology
open Chapter24WeightedSupportCircle Chapter24WeightedActualProjectivization
  Chapter24WeightedNegativeLevelSlice Chapter24WeightedRealSliceQuotient
  Chapter24ActualTeardropFlatCone

abbrev Patch (k : ℕ) (ξ : ℝ) := realLevelPatch (wts k) 0 ξ
def disk (ξ : ℝ) : Set ℂ := {z | ‖z‖^2 < -2*ξ}

theorem disk_isOpen (ξ : ℝ) : IsOpen (disk ξ) :=
  isOpen_lt (continuous_norm.pow 2) continuous_const

private theorem index_val_eq_one (j : {j : Fin 2 // j ≠ 0}) : j.val = 1 := by
  apply Fin.ext
  change j.val.val = 1
  have hn : j.val.val ≠ 0 := fun h => j.property (Fin.ext h)
  have hlt := j.val.isLt
  omega

private theorem coord_continuous (k : ℕ) (ξ : ℝ) : Continuous (coord k ξ) :=
  (continuous_apply (1 : Fin 2)).comp (continuous_subtype_val.comp continuous_subtype_val)

def sliceToDisk (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (x : ActualSlice k ξ) : disk ξ :=
  ⟨coord k ξ x, (exists_slice_coord k ξ hk _).1 ⟨x,rfl⟩⟩

/-- On the unchanged positive-pivot level slice, the surviving coordinate is a
homeomorphism to the literal complex disk, not just a bijective parameter. -/
def actualSliceDiskHomeomorph (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0) :
    ActualSlice k ξ ≃ₜ disk ξ := by
  let e : ActualSlice k ξ ≃ disk ξ :=
    Equiv.ofBijective (sliceToDisk k ξ hk) ⟨fun _ _ h => coord_injective k ξ hk (congrArg Subtype.val h),by
      intro z
      obtain ⟨x,hx⟩ := (exists_slice_coord k ξ hk z.val).2 z.property
      exact ⟨x,Subtype.ext hx⟩⟩
  have he : ∀ z : disk ξ, coord k ξ (e.symm z) = z.val := fun z =>
    congrArg Subtype.val (e.apply_symm_apply z)
  let m := openEllipsoidHomeomorphSlice (wts k) 0 ξ hp
  have hg : Continuous (fun z : disk ξ => (m.symm (e.symm z)).val) := by
    apply continuous_pi
    intro j
    have ht : (fun z : disk ξ => (m.symm (e.symm z)).val j) = fun z => z.val := by
      funext z
      change (e.symm z).val.val j.val = z.val
      rw [index_val_eq_one j]
      exact he z
    rw [ht]
    exact continuous_subtype_val
  have h' : Continuous (m.symm ∘ e.symm) :=
    hg.subtype_mk (fun z => (m.symm (e.symm z)).property)
  refine ⟨e, (coord_continuous k ξ).subtype_mk _,?_⟩
  have hh : Continuous (m ∘ (m.symm ∘ e.symm)) := m.continuous.comp h'
  change Continuous (e.symm : disk ξ → ActualSlice k ξ)
  simpa only [Function.comp_def,Homeomorph.apply_symm_apply] using hh

theorem actualSliceDiskHomeomorph_value (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (x : ActualSlice k ξ) :
    (actualSliceDiskHomeomorph k ξ hk hp x).val = coord k ξ x := rfl

/-- The slice maps onto the actual open subset of the original orbit quotient;
its topology is the quotient topology of this very map. -/
theorem actualSliceProjection_quotient (k : ℕ) (ξ : ℝ) (hp : 0 < wts k 0) :
    IsQuotientMap (slicePointInPatch (wts k) 0 ξ) := by
  letI := residualSliceAction (wts k) 0 ξ hp
  have h : IsQuotientMap (sliceQuotientMk (wts k) 0 ξ hp) := isQuotientMap_quot_mk
  exact (realSliceQuotientChart (wts k) 0 ξ hp).isQuotientMap.comp h

private theorem rotation_coordinate (k : ℕ) (ξ : ℝ) (hp : 0 < wts k 0)
    (g : H k) (y : ActualSlice k ξ) :
    coord k ξ (residualMotion (wts k) 0 ξ hp g y) = phaseOf k g * coord k ξ y := by
  unfold coord
  rw [residualMotion_original]
  change circlePhase (wts k 1 • Multiplicative.toAdd g.val) * y.val.val 1 = _
  rw [show wts k 1 = 1 by simp [wts], one_nsmul]
  rfl

/-- All actual residual rotations, indexed by the finite set of k radian roots. -/
def actualFiniteRotation (k : ℕ) (hp : 0 < wts k 0) (m : Fin k) : H k := by
  let t : ℝ := (m.val : ℝ)/(wts k 0 : ℝ)*(2*Real.pi)
  let g : RadianGroup := Multiplicative.ofAdd (t : Radian)
  refine ⟨g,(mem_realResidual_iff_angles (wts k) 0 hp g).2 ⟨m.val, ?_,rfl⟩⟩
  change m.val < k
  exact m.isLt

theorem actualFiniteRotation_surjective (k : ℕ) (hp : 0 < wts k 0) :
    Function.Surjective (actualFiniteRotation k hp) := by
  intro g
  obtain ⟨m,hm,he⟩ := (mem_realResidual_iff_angles (wts k) 0 hp g.val).1 g.property
  let j : Fin k := ⟨m,by simpa [wts] using hm⟩
  exact ⟨j,Subtype.ext (Multiplicative.toAdd.injective he)⟩

def flatBall (k : ℕ) (ξ : ℝ) (hp : 0 < wts k 0) (q : Patch k ξ) (r : ℝ) :
    Set (Patch k ξ) := {y | actualFlatDistance k ξ hp q y < r}

/-- Exact description of the preimage of an open flat-distance ball as a finite
union of actual rotated Euclidean balls, restricted to the original slice. -/
theorem actualFlatBall_preimage (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (x : ActualSlice k ξ) (r : ℝ) :
    (slicePointInPatch (wts k) 0 ξ) ⁻¹' flatBall k ξ hp (slicePointInPatch (wts k) 0 ξ x) r =
      ⋃ m : Fin k, (fun y : ActualSlice k ξ =>
        phaseOf k (actualFiniteRotation k hp m) * coord k ξ y) ⁻¹' Metric.ball (coord k ξ x) r := by
  ext y
  simp only [Set.mem_preimage,flatBall,Set.mem_setOf_eq,Set.mem_iUnion,Metric.mem_ball,
    actualFlatDistance_representatives k ξ hk hp]
  have h := sliceDistance_isLeast k ξ hk hp x y
  constructor
  · intro hy
    obtain ⟨g,hg⟩ := h.1
    obtain ⟨m,rfl⟩ := actualFiniteRotation_surjective k hp g
    use m
    rw [← rotation_coordinate k ξ hp,dist_comm]
    change dist (coord k ξ x)
      (coord k ξ (residualMotion (wts k) 0 ξ hp (actualFiniteRotation k hp m) y)) =
        sliceDistance k ξ hp x y at hg
    rwa [hg]
  · rintro ⟨m,hm⟩
    rw [← rotation_coordinate k ξ hp,dist_comm] at hm
    exact (h.2 ⟨actualFiniteRotation k hp m,rfl⟩).trans_lt hm

theorem actualFlatBall_isOpen (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (q : Patch k ξ) (r : ℝ) : IsOpen (flatBall k ξ hp q r) := by
  have hQ := actualSliceProjection_quotient k ξ hp
  obtain ⟨x,rfl⟩ := hQ.surjective q
  apply hQ.isCoinducing.isOpen_preimage.mp
  rw [actualFlatBall_preimage k ξ hk hp]
  apply isOpen_iUnion
  intro m
  apply Metric.isOpen_ball.preimage
  exact continuous_const.mul (coord_continuous k ξ)

private theorem flat_self (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (p : Patch k ξ) : actualFlatDistance k ξ hp p p = 0 :=
  (actualFlatDistance_metric k ξ hk hp p p p).2.1.mpr rfl

theorem original_open_iff_flatBall (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (U : Set (Patch k ξ)) :
    IsOpen U ↔ ∀ p ∈ U, ∃ r > 0, ∀ q, actualFlatDistance k ξ hp p q < r → q ∈ U := by
  have hQ := actualSliceProjection_quotient k ξ hp
  let e := actualSliceDiskHomeomorph k ξ hk hp
  let π := slicePointInPatch (wts k) 0 ξ
  constructor
  · intro hU p hpU
    obtain ⟨x,hx⟩ := hQ.surjective p
    have hV : IsOpen (e.symm ⁻¹' (π ⁻¹' U)) := (hU.preimage hQ.continuous).preimage e.symm.continuous
    have hxV : e x ∈ e.symm ⁻¹' (π ⁻¹' U) := by
      change π (e.symm (e x)) ∈ U
      rw [e.symm_apply_apply]
      change slicePointInPatch (wts k) 0 ξ x ∈ U
      rwa [hx]
    obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.1 hV (e x) hxV
    refine ⟨r,hr,?_⟩
    intro q hq
    obtain ⟨y,hy⟩ := hQ.surjective q
    rw [← hx,← hy,actualFlatDistance_representatives k ξ hk hp] at hq
    obtain ⟨g,hg⟩ := (sliceDistance_isLeast k ξ hk hp x y).1
    let yy := residualMotion (wts k) 0 ξ hp g y
    have hyy : π yy = q := ((slicePointInPatch_eq_iff (wts k) 0 ξ hp yy y).2 ⟨g,rfl⟩).trans hy
    have ht : e yy ∈ Metric.ball (e x) r := by
      rw [Metric.mem_ball]
      change dist (e yy).val (e x).val < r
      rw [show (e yy).val = coord k ξ yy from actualSliceDiskHomeomorph_value k ξ hk hp yy,
        show (e x).val = coord k ξ x from actualSliceDiskHomeomorph_value k ξ hk hp x,dist_comm]
      change dist (coord k ξ x) (coord k ξ yy) = sliceDistance k ξ hp x y at hg
      rw [hg]
      exact hq
    have hh := hB ht
    change π (e.symm (e yy)) ∈ U at hh
    rwa [e.symm_apply_apply,hyy] at hh
  · intro h
    rw [isOpen_iff_mem_nhds]
    intro p hpU
    obtain ⟨r,hr,hrU⟩ := h p hpU
    refine Filter.mem_of_superset ((actualFlatBall_isOpen k ξ hk hp p r).mem_nhds ?_) ?_
    · change actualFlatDistance k ξ hp p p < r
      rwa [flat_self k ξ hk hp]
    · exact fun q hq => hrU q hq

/-- A genuine metric structure on the exact original open quotient patch. Its
topological-space field is definitionally the pre-existing quotient topology. -/
@[implicit_reducible] def actualFlatMetricSpace (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0) :
    MetricSpace (Patch k ξ) :=
  MetricSpace.ofDistTopology (actualFlatDistance k ξ hp) (flat_self k ξ hk hp)
    (fun p q => (actualFlatDistance_metric k ξ hk hp p q p).2.2.1)
    (fun p q z => (actualFlatDistance_metric k ξ hk hp p q z).2.2.2)
    (original_open_iff_flatBall k ξ hk hp)
    (fun p q => (actualFlatDistance_metric k ξ hk hp p q p).2.1.mp)

theorem actualFlatMetricSpace_topology (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0) :
    (actualFlatMetricSpace k ξ hk hp).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Patch k ξ)) := rfl

theorem actualFlatMetricSpace_distance (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (p q : Patch k ξ) :
    letI := actualFlatMetricSpace k ξ hk hp
    dist p q = actualFlatDistance k ξ hp p q := rfl

#print axioms actualSliceDiskHomeomorph
#print axioms actualSliceProjection_quotient
#print axioms actualFiniteRotation_surjective
#print axioms actualFlatBall_preimage
#print axioms actualFlatBall_isOpen
#print axioms original_open_iff_flatBall
#print axioms actualFlatMetricSpace
#print axioms actualFlatMetricSpace_topology
#print axioms actualFlatMetricSpace_distance
end CannasHarness.Chapter24ActualTeardropFlatConeTopology
