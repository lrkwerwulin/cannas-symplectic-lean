import CannasHarness.Chapter30ActualLiouvillePatchMeasure
import Mathlib.Topology.Compactness.Lindelof

/-! A genuine native Definition 30.1 measure from no previous
carrier, using the newly reproducible patch compatibility. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Module MeasureTheory Manifold
open scoped Manifold ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

variable {m : ℕ} {M : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (RealCoordinates (2*m)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*m)) ∞ M]
local notation "V" => RealCoordinates (2*m)
local notation "IV" => 𝓘(ℝ,V)
/-- Patch compatibility and a true countable chart cover produce a
bundled Liouville measure. The union is made disjoint, not normalized
by an assumed partition of unity. -/
theorem actual_book_liouville_measure_of_countable_charts (w : SymplecticForm V M)
    (p : ℕ → M) (hcover : (⋃ j, (chartAt V (p j)).source) = univ) :
    Nonempty (LiouvilleMeasure (n := m) w) := by
  classical
  let U : ℕ → Set M := fun j => (chartAt V (p j)).source
  let D := disjointed U
  let μ : Measure M := Measure.sum (fun j => (actualBookLocalLiouvilleChartMeasure w (p j)).restrict (D j))
  have hU (j : ℕ) : MeasurableSet (U j) := (chartAt V (p j)).open_source.measurableSet
  have hD : ∀ j, MeasurableSet (D j) := MeasurableSet.disjointed hU
  have hUnion : (⋃ j, D j) = univ := iUnion_disjointed.trans hcover
  have hAgree (q : M) (S : Set M) (hS : MeasurableSet S)
      (hSq : S ⊆ (chartAt V q).source) :
      μ S = actualBookLocalLiouvilleChartMeasure w q S := by
    unfold μ
    rw [Measure.sum_apply _ hS]
    have hParts : (⋃ j, S ∩ D j) = S := by rw [← inter_iUnion,hUnion,inter_univ]
    have hsum : actualBookLocalLiouvilleChartMeasure w q S =
        ∑' j, actualBookLocalLiouvilleChartMeasure w q (S ∩ D j) :=
      (congrArg (actualBookLocalLiouvilleChartMeasure w q) hParts.symm).trans
        (measure_iUnion (pairwise_disjoint_mono (disjoint_disjointed U)
          (fun j => inter_subset_right)) (fun j => hS.inter (hD j)))
    rw [hsum]
    apply tsum_congr
    intro j
    rw [Measure.restrict_apply hS]
    exact actual_book_liouville_chart_measure_overlap w (p j) q _ (hS.inter (hD j))
      (inter_subset_right.trans (disjointed_le U j)) (inter_subset_left.trans hSq)
  refine ⟨⟨μ,fun q T hT ht => ?_⟩⟩
  let c := chartAt V q
  let S := c.symm '' T
  have hSq : S ⊆ c.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact c.map_target (ht hy)
  have hImage : c '' S = T := by
    ext y
    constructor
    · rintro ⟨_,⟨t,hT',rfl⟩,rfl⟩
      simpa only [c.right_inv (ht hT')] using hT'
    · intro hy
      exact ⟨c.symm y,⟨y,hy,rfl⟩,c.right_inv (ht hy)⟩
  have hS : MeasurableSet S := by
    let f : M → V := c.source.piecewise c (fun _ => 0)
    have hf : Measurable f := c.continuousOn.measurable_piecewise
      continuous_const.continuousOn c.open_source.measurableSet
    have he : S = f ⁻¹' T ∩ c.source := by
      ext y
      constructor
      · rintro ⟨t,ht',rfl⟩
        have hy := c.map_target (ht ht')
        refine ⟨?_,hy⟩
        change f (c.symm t) ∈ T
        rw [show f (c.symm t) = c (c.symm t) from piecewise_eq_of_mem _ _ _ hy,
          c.right_inv (ht ht')]
        exact ht'
      · rintro ⟨hy,hsrc⟩
        change f y ∈ T at hy
        rw [show f y = c y from piecewise_eq_of_mem _ _ _ hsrc] at hy
        exact ⟨c y,hy,c.left_inv hsrc⟩
    rw [he]
    exact (hf hT).inter c.open_source.measurableSet
  rw [hAgree q S hS hSq,actualBookLocalLiouvilleChartMeasure_apply w q S hS hSq,hImage]
  
/-- Actual existence of the textbook carrier for a Lindelöf
Euclidean-model symplectic manifold. No prior carrier is a premise. -/
theorem actual_book_liouville_measure_exists_lindelof [LindelofSpace M]
    (w : SymplecticForm V M) : Nonempty (LiouvilleMeasure (n := m) w) := by
  cases isEmpty_or_nonempty M with
  | inl h =>
      letI := h
      exact ⟨⟨0,fun p => isEmptyElim p⟩⟩
  | inr h =>
      letI := h
      let c : M → Set M := fun q => (chartAt V q).source
      have hc : (univ : Set M) ⊆ ⋃ q, c q :=
        fun q _ => mem_iUnion.mpr ⟨q,mem_chart_source V q⟩
      obtain ⟨p,hp⟩ := isLindelof_univ.indexed_countable_subcover c
        (fun q => (chartAt V q).open_source) hc
      exact actual_book_liouville_measure_of_countable_charts w p (eq_univ_of_univ_subset hp)


/-- A chosen genuine carrier from that construction, valid
for the actual compact quotient or any Lindelöf ambient atlas. -/
def actualBookNativeLiouvilleMeasure [LindelofSpace M] (w : SymplecticForm V M) :
    LiouvilleMeasure (n:=m) w :=
  Classical.choice (actual_book_liouville_measure_exists_lindelof w)

#print axioms actual_book_liouville_measure_of_countable_charts
#print axioms actual_book_liouville_measure_exists_lindelof
#print axioms actualBookNativeLiouvilleMeasure
end CannasHarness.Smooth.Ch30BookCircle
