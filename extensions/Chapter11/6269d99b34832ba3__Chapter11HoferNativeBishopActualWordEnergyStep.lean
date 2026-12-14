import CannasHarness.Chapter11HoferNativeBishopAllWordSourceL2

/-! Genuine higher-order native elliptic step on the same original
chart and original sequence. Previous L² and lower-order pointwise
budgets imply one more true derivative in L² on a common smaller
window, by the verified signed source and frozen cutoff estimate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20700000
set_option synthInstance.maxHeartbeats 1230000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology MeasureTheory
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel

def NativeBishopCRWordUniformJetBudget
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℕ→P→F) (p : P) (r : ℝ) (m : ℕ) : Prop :=
  ∃ H M : ℝ,0≤H ∧ 1≤M ∧
    ∀ᶠ n in atTop,
      (∀ w : NativeBishopCRWord,0<w.length→w.length≤m→
        nativeBishopCRLocalSquareIntegral (nativeBishopCRWordJet (f n) w) p r≤H) ∧
      ∀ w : NativeBishopCRWord,0<w.length→w.length≤m-2→
        ∀ z∈closedBall p r,‖nativeBishopCRWordJet (f n) w z‖≤M

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E

theorem NativeBishopActualSmallSignedCRWindow.actual_word_uniform_higher_energy
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0))
    (m : ℕ) (hm : 4≤m) (r b : ℝ) (hr : 0<r) (hrb : r<b) (hbR : b<B.domainRadius)
    (hBudget : NativeBishopCRWordUniformJetBudget (fun n z=>W.chart (a n z,u n z)) x b m) :
    let f := fun n z=>W.chart (a n z,u n z)
    ∃ H' : ℝ,0≤H' ∧ ∀ᶠ n in atTop,∀ w : NativeBishopCRWord,0<w.length→w.length≤m+1→
      nativeBishopCRLocalSquareIntegral (nativeBishopCRWordJet (f n) w) x r≤H' := by
  intro f
  let A := nativeBishopActualChartCylindricalJ α X J W.chart
  let K := A 0
  let C₀ := ‖K‖+nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F) K
  let T := closedBall (0:F) B.targetRadius
  have hIn : closedBall x b⊆ball x B.domainRadius := closedBall_subset_ball hbR
  have hrR : r<B.domainRadius := hrb.trans hbR
  have hTs (y : F) (hy : y∈T) : ContDiffAt ℝ ∞ A y := by
    have hY := B.target_actual hy
    exact (B.coefficient_smooth _ hY).contDiffAt
      (((nativeHoferTargetExit (E:=E) (W.v x)).trans W.chart).open_target.mem_nhds hY)
  obtain ⟨C,hC₀,hC⟩ := native_bishop_CR_actual_compact_coefficient_order_cap A T
    (isCompact_closedBall _ _) hTs m
  obtain ⟨H,G,hH,hG,hBud⟩ := hBudget
  obtain ⟨χ,D,hCut⟩ := native_bishop_CR_interior_smooth_cut_exists x r b hr hrb
  let Q := nativeBishopCRAllWordSourceBudget x b m C G H
  let S := nativeBishopCRHigherCutoffBudget (Module.finBasis ℝ F) K D C₀ H Q
  refine ⟨max H S,hH.trans (le_max_left _ _),?_⟩
  have hK : ∀ v : F,K (K v)=-v := B.center_square
  filter_upwards [B.same_actual_rows,B.same_actual_all_order_signed_rows,hBud] with n hn hAll hB
  let Cn := A∘f n
  have hTarget (z : P) (hz : z∈closedBall x b) : f n z∈T :=
    closedBall_subset_closedBall (half_le_self B.target_pos.le)
      (hn.2.1 z (ball_subset_closedBall (hIn hz))).2
  have hNear (z : P) (hz : z∈closedBall x b) : ‖Cn z-K‖≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F) K :=
    ((hn.2.2.2 z (hIn hz)).2.2.le).trans hη
  have hOp (z : P) (hz : z∈closedBall x b) : ‖Cn z‖≤C₀ := by
    calc
      ‖Cn z‖=‖(Cn z-K)+K‖ := by rw [sub_add_cancel]
      _≤‖Cn z-K‖+‖K‖ := norm_add_le _ _
      _≤C₀ := by dsimp [C₀]; rw [add_comm]; exact add_le_add_right (hNear z hz) _
  have hCn : ContinuousOn Cn (closedBall x b) := by
    intro z hz
    have hAz := hTs (f n z) (hTarget z hz)
    have hfz : ContinuousAt (f n) z := (hn.2.2.1.continuousOn z (hIn hz)).continuousAt
      (isOpen_ball.mem_nhds (hIn hz))
    exact (hAz.continuousAt.comp hfz).continuousWithinAt
  intro w hw hwm
  by_cases hw₀ : w.length≤m
  · have hq := (hAll w).1.continuousOn.mono hIn
    have hI := native_bishop_CR_local_square_integrable (nativeBishopCRWordJet (f n) w) x b hq
    exact ((native_bishop_CR_local_square_integral_mono _ x hrb.le hI).trans (hB.1 w hw hw₀)).trans
      (le_max_left _ _)
  · cases w with
    | nil => simp at hw
    | cons e w =>
      have hw' : w.length=m := by simp only [List.length_cons] at hwm hw₀; omega
      let q := nativeBishopCRWordJet (f n) w
      let Fₘ := nativeBishopCRWordForce A (f n) w
      have hq : ContDiffOn ℝ ∞ q (ball x B.domainRadius) := (hAll w).1
      have hForcing := native_bishop_CR_actual_all_word_force_L2 A (f n) x b B.domainRadius m hm hbR
        hn.2.2.1 (fun z hz=>hTs _ (hTarget z hz)) C G H hC₀ hG hH
        (fun k hk z hz=>hC k hk _ (hTarget z hz)) hB.2 hB.1 w hw'
      have hE := native_bishop_CR_interior_L2_source_cutoff (Module.finBasis ℝ F) K hK
        Cn q Fₘ x B.domainRadius r b hr hrb hbR hq hCn hNear
        (fun z hz=>(hAll w).2 z (hIn hz)) χ D C₀ hCut hOp
      have hEst : nativeBishopCRTrueInteriorJetEnergy q x r≤S :=
        hE.trans (native_bishop_CR_higher_cutoff_budget_mono _ K D C₀
          (hB.1 w (by omega) hw'.le) hForcing.2)
      exact ((native_bishop_CR_one_axis_integral_le_jet_energy q x r B.domainRadius hrR hq
        (nativeBishopCRWordDirection e) (native_bishop_CR_word_direction_cases e)).trans hEst).trans
          (le_max_right _ _)

#print axioms NativeBishopActualSmallSignedCRWindow.actual_word_uniform_higher_energy
end CannasHarness.Smooth.Ch11HoferNativeBubble
