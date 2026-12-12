import CannasHarness.Chapter30ActualRegularScalarLiouvilleNull
import Mathlib.Topology.Compactness.Lindelof

/-! Genuine absolute continuity of the native Liouville
pushforward on any measurable region of scalar regular
values. Neither a free action nor locally trivial reduction,
finite stabilizer model, compactness, or polynomial is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
noncomputable section
open Set Topology MeasureTheory Manifold
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "E" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem actual_book_DH_absolutelyContinuous_on_regular_region
    (w : SymplecticForm E M) (η : LiouvilleMeasure (n:=n) w)
    (f : M→ℝ) (hf : ContMDiff IE IR ∞ f)
    (U : Set ℝ) (hU : MeasurableSet U)
    (hReg : ∀ p : M, f p∈U → mfderiv IE IR f p≠0) :
    (duistermaatHeckmanMeasure η f).restrict U ≪ (volume : Measure ℝ) := by
  classical
  intro N hN
  let A : Set ℝ := toMeasurable (volume : Measure ℝ) N
  have hNA : N⊆A := subset_toMeasurable _ _
  have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
  have hA0 : (volume:Measure ℝ) A=0 := (measure_toMeasurable N).trans hN
  apply measure_mono_null hNA
  change ((Measure.map f η.measure).restrict U) A=0
  rw [Measure.restrict_apply hAm,Measure.map_apply hf.continuous.measurable (hAm.inter hU)]
  let R := f ⁻¹' U
  by_cases hn : R.Nonempty
  · letI : Nonempty R := nonempty_subtype.mpr hn
    have hLoc (x : R) := actual_regular_scalar_liouville_preimage_null_locally w η f hf x.1 (hReg x.1 x.2)
    choose W hW hIn hNull using hLoc
    have hCov : R ⊆ ⋃ x : R, W x :=
      fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hIn ⟨x,hx⟩⟩
    obtain ⟨g,hg⟩ := (HereditarilyLindelofSpace.isLindelof R).indexed_countable_subcover W hW hCov
    have hSub : f ⁻¹' (A∩U)⊆⋃ i,W (g i)∩f ⁻¹' A := by
      rintro x ⟨hxA,hxU⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hg hxU)
      exact mem_iUnion.mpr ⟨i,hi,hxA⟩
    exact measure_mono_null hSub (measure_iUnion_null (fun i => hNull (g i) A hAm hA0))
  · have he : f ⁻¹' (A∩U)=∅ := eq_empty_of_subset_empty fun x hx =>
      (hn ⟨x,hx.2⟩).elim
    rw [he,measure_empty]

#print axioms actual_book_DH_absolutelyContinuous_on_regular_region
end CannasHarness.Smooth.Ch30BookCircle
