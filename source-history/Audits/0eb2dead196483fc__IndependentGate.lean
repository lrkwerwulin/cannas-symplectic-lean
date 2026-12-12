import CannasHarness.Chapter30ActualCechSmoothWeights
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern.RawRecovery
variable {B E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B] [T2Space B] [CompactSpace B]

/-- No supplied partition or real overlap lift; the actual smooth
subordinate weights and the original triple equation give both. -/
theorem raw_actual_smooth_lift_of_real_cocycle
    (U : ι→Set B) (hU : ∀ i,IsOpen (U i)) (hCov : ∀ x,∃ i,x∈U i)
    (n : ι→ι→ι→B→ℝ)
    (hn : ∀ i j k,ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (n i j k) (U i∩U j∩U k))
    (h : ∀ i j k l x,x∈U i → x∈U j → x∈U k → x∈U l →
      n j k l x-n i k l x+n i j l x-n i j k x=0) :
    ∃ g : ι→ι→B→ℝ,
      (∀ i j,ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (g i j) (U i∩U j)) ∧
      (∀ i j k x,x∈U i → x∈U j → x∈U k → g j k x-g i k x+g i j x=n i j k x) := by
  obtain ⟨w⟩ := exists_book_native_cech_smooth_weights (E:=E) U hU hCov
  refine ⟨bookCechWeightTwo w.toBookFiniteCechWeights n,
    book_native_cech_weight_two_smoothOn w hU n hn,?_⟩
  exact book_cech_delta_weight_two_of_cocycle w.toBookFiniteCechWeights n h

/-- The same actual supported finite partition solves the genuine
two-overlap equation for every smooth real 1-cocycle. -/
theorem raw_actual_smooth_primitive_of_real_one_cocycle
    (U : ι→Set B) (hU : ∀ i,IsOpen (U i)) (hCov : ∀ x,∃ i,x∈U i)
    (g : ι→ι→B→ℝ)
    (hg : ∀ i j,ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (g i j) (U i∩U j))
    (h : ∀ i j k x,x∈U i → x∈U j → x∈U k → g j k x-g i k x+g i j x=0) :
    ∃ a : ι→B→ℝ, (∀ i,ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (a i) (U i)) ∧
      (∀ i j x,x∈U i → x∈U j → a j x-a i x=g i j x) := by
  obtain ⟨w⟩ := exists_book_native_cech_smooth_weights (E:=E) U hU hCov
  exact ⟨bookCechWeightOne w.toBookFiniteCechWeights g,
    book_native_cech_weight_one_smoothOn w hU g hg,
    book_cech_delta_weight_one_of_cocycle w.toBookFiniteCechWeights g h⟩

#print axioms raw_actual_smooth_lift_of_real_cocycle
#print axioms raw_actual_smooth_primitive_of_real_one_cocycle
end CannasHarness.Smooth.Ch30NativeChern.RawRecovery
