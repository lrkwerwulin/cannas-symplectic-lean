import CannasHarness.Chapter30ActualSubmersionLiouvilleNull
import Mathlib.Topology.Compactness.Lindelof

/-! Actual countable regular-source cover plus a null genuine
rank-deficient source gives a whole finite-target DH pushforward. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open Set Function Topology MeasureTheory Manifold
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

variable {n : ℕ} {M F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [TopologicalSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "E" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

theorem actual_book_DH_absolutelyContinuous_of_rank_deficient_source_null
    (w : SymplecticForm E M) (η : LiouvilleMeasure (n:=n) w)
    (ν : Measure F) [Measure.IsAddHaarMeasure ν]
    (f : M→F) (hf : ContMDiff IE IF ∞ f)
    (hCrit : η.measure {p | ¬Surjective (mfderiv IE IF f p)}=0) :
    duistermaatHeckmanMeasure η f ≪ ν := by
  classical
  intro N hN
  let A : Set F := toMeasurable ν N
  have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
  have hA0 : ν A=0 := (measure_toMeasurable N).trans hN
  apply measure_mono_null (subset_toMeasurable _ _)
  change Measure.map f η.measure A=0
  rw [Measure.map_apply hf.continuous.measurable hAm]
  let C : Set M := {p | ¬Surjective (mfderiv IE IF f p)}
  let R : Set M := Cᶜ
  by_cases hn : R.Nonempty
  · letI : Nonempty R := nonempty_subtype.mpr hn
    have hLoc (p : R) := actual_submersion_liouville_preimage_haar_null_locally w η ν f hf p.1 (not_not.mp p.2)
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

#print axioms actual_book_DH_absolutelyContinuous_of_rank_deficient_source_null
end CannasHarness.Smooth.Ch30BookCircle
