import CannasHarness.Chapter11HoferNativeBishopActualAllOrderSignedRows
import CannasHarness.Chapter11HoferNativeBishopWordForceOrderSeparation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace ActualHoferFarAffineAllOrderedWords
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
theorem original_true_equation_every_ordered_row_word
    {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η) :
    let A := nativeBishopActualChartCylindricalJ α X J W.chart
    let f := fun n y=>W.chart (a n y,u n y)
    ∀ᶠ n in atTop,∀ w : NativeBishopCRWord,∀ z∈ball x B.domainRadius,
      let q := nativeBishopCRWordJet (fun y=>W.chart (a n y,u n y)) w
      fderiv ℝ q z domainT-A (f n z) (fderiv ℝ q z domainS)=
        ((nativeBishopCRWordForceTerms w).map (fun t=>t.eval A (f n) z)).sum := by
  intro A f
  filter_upwards [B.same_actual_all_order_signed_rows] with n hn w z hz
  exact (hn w).2 z hz

theorem actual_finite_force_table_only_one_higher_slot
    (w : NativeBishopCRWord) (h : 4≤w.length)
    {t : NativeBishopCRForceTerm} (ht : t∈nativeBishopCRWordForceTerms w) :
    (∀ i,0<(t.allWords i).length ∧ (t.allWords i).length≤w.length) ∧
      ∀ ⦃i j⦄,i≠j→(t.allWords i).length≤w.length-2 ∨ (t.allWords j).length≤w.length-2 :=
  t.profile_separates_high_orders w.length h (native_bishop_CR_word_force_term_profile w ht)

#print axioms original_true_equation_every_ordered_row_word
#print axioms actual_finite_force_table_only_one_higher_slot
end ActualHoferFarAffineAllOrderedWords
