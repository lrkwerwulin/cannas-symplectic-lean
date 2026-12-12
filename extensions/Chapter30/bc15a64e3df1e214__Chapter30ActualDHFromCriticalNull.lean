import CannasHarness.Chapter30ActualRegularScalarLiouvilleNull
import Mathlib.Topology.Compactness.Lindelof

/-! The whole real pushforward is absolutely continuous once the
actual critical SOURCE set is null. Regular points on a critical
value are handled directly rather than by target Sard. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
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

theorem actual_book_DH_absolutelyContinuous_of_critical_source_null
    (w : SymplecticForm E M) (η : LiouvilleMeasure (n:=n) w)
    (f : M→ℝ) (hf : ContMDiff IE IR ∞ f)
    (hCrit : η.measure {p | mfderiv IE IR f p=0}=0) :
    duistermaatHeckmanMeasure η f ≪ (volume : Measure ℝ) := by
  classical
  intro N hN
  let A : Set ℝ := toMeasurable (volume : Measure ℝ) N
  have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
  have hA0 : (volume:Measure ℝ) A=0 := (measure_toMeasurable N).trans hN
  apply measure_mono_null (subset_toMeasurable _ _)
  change Measure.map f η.measure A=0
  rw [Measure.map_apply hf.continuous.measurable hAm]
  let C : Set M := {p | mfderiv IE IR f p=0}
  let R : Set M := Cᶜ
  by_cases hn : R.Nonempty
  · letI : Nonempty R := nonempty_subtype.mpr hn
    have hLoc (p : R) := actual_regular_scalar_liouville_preimage_null_locally w η f hf p.1 p.2
    choose U hU hmem hnull using hLoc
    have hCover : R ⊆ ⋃ p : R,U p :=
      fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hmem ⟨p,hp⟩⟩
    obtain ⟨g,hg⟩ := (HereditarilyLindelofSpace.isLindelof R).indexed_countable_subcover U hU hCover
    apply measure_mono_null _ (measure_union_null hCrit
      (measure_iUnion_null (fun i => hnull (g i) A hAm hA0)))
    intro p hp
    by_cases hpc : p∈C
    · exact Or.inl hpc
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hg (show p∈R from hpc))
      exact Or.inr (mem_iUnion.mpr ⟨i,hi,hp⟩)
  · exact measure_mono_null (fun p _hp => by
      by_contra hpc
      exact hn ⟨p,show p∈R from hpc⟩) hCrit

#print axioms actual_book_DH_absolutelyContinuous_of_critical_source_null
end CannasHarness.Smooth.Ch30BookCircle
