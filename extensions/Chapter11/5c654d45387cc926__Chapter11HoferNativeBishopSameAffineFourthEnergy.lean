import CannasHarness.Chapter11HoferNativeBishopActualThirdForceL2

/-! True fourth derivative energy for the same original rows. Apply
the existing genuine local signed CR cutoff estimate to their real
third jets and their now controlled literal third forcing. No
equicontinuity/extraction or regularity of the limit is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20100000
set_option synthInstance.maxHeartbeats 1210000
noncomputable section
open Set Filter Function Metric Manifold Bundle MeasureTheory Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E

theorem NativeBishopActualSmallSignedCRWindow.same_actual_local_fourth_energy
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    let A := nativeBishopActualChartCylindricalJ α X J W.chart
    let K := A 0
    let C := ‖K‖+nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F) K
    let G := ‖(ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection‖*4
    let f := fun n z=>W.chart (a n z,u n z)
    let r := B.domainRadius/256
    let b := B.domainRadius/64
    ∃ M₂ M₃ H₂ H₃ H₂₂ D : ℝ,0≤M₂ ∧ 0≤M₃ ∧ 0≤D ∧
      ∀ᶠ n in atTop,∀ e v w : P,‖e‖≤1→(v=domainS ∨ v=domainT)→(w=domainS ∨ w=domainT)→
        let q := nativeBishopCRThirdJet (f n) e v w
        nativeBishopCRTrueInteriorJetEnergy q x r≤
          nativeBishopCRHigherCutoffBudget (Module.finBasis ℝ F) K D C H₃
            (nativeBishopCRThirdForceL2Budget x b B.coeffOneCap M₂ M₃ G H₂ H₃ H₂₂) := by
  intro A K C G f r b
  have hr : 0<r := div_pos B.domain_pos (by norm_num)
  have hrb : r<b := by dsimp [r,b]; linarith [B.domain_pos]
  have hbR : b<B.domainRadius := by dsimp [b]; linarith [B.domain_pos]
  have hInside : closedBall x b⊆ball x B.domainRadius := closedBall_subset_ball hbR
  obtain ⟨χ,D,hCut⟩ := native_bishop_CR_interior_smooth_cut_exists x r b hr hrb
  obtain ⟨M₂,M₃,H₂,H₃,H₂₂,hM₂,hM₃,hForcing⟩ := B.same_actual_third_force_L2 hη
  refine ⟨M₂,M₃,H₂,H₃,H₂₂,D,hM₂,hM₃,hCut.d_nonneg,?_⟩
  have hK : ∀ v : F,K (K v)=-v := B.center_square
  filter_upwards [B.same_actual_rows,B.same_actual_thrice_linearized_rows,hForcing]
    with n hn hThird hF
  intro e v w he hv hw q
  let Cn := A∘f n
  let F₃ := nativeBishopCRThriceLinearizedForce A (f n) e v w
  have hNear (z : P) (hz : z∈closedBall x b) : ‖Cn z-K‖≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F) K :=
    ((hn.2.2.2 z (hInside hz)).2.2.le).trans hη
  have hOp (z : P) (hz : z∈closedBall x b) : ‖Cn z‖≤C := by
    calc
      ‖Cn z‖=‖(Cn z-K)+K‖ := by rw [sub_add_cancel]
      _≤‖Cn z-K‖+‖K‖ := norm_add_le _ _
      _≤C := by dsimp [C]; rw [add_comm]; exact add_le_add_right (hNear z hz) _
  have hCn : ContinuousOn Cn (closedBall x b) := by
    intro z hz
    have hModel := closedBall_subset_closedBall (half_le_self B.target_pos.le)
      (hn.2.1 z (ball_subset_closedBall (hInside hz))).2
    have hY := B.target_actual hModel
    have hAz : ContinuousAt A (f n z) := (B.coefficient_smooth.continuousOn _ hY).continuousAt
      (((nativeHoferTargetExit (E:=E) (W.v x)).trans W.chart).open_target.mem_nhds hY)
    have hfz : ContinuousAt (f n) z := (hn.2.2.1.continuousOn z (hInside hz)).continuousAt
      (isOpen_ball.mem_nhds (hInside hz))
    exact (hAz.comp hfz).continuousWithinAt
  have hq : ContDiffOn ℝ ∞ q (ball x B.domainRadius) := (hThird e v w he).1
  have hEq (z : P) (hz : z∈closedBall x b) :
      fderiv ℝ q z domainT-Cn z (fderiv ℝ q z domainS)=F₃ z :=
    (hThird e v w he).2 z (hInside hz)
  have hE := native_bishop_CR_interior_L2_source_cutoff (Module.finBasis ℝ F) K hK
    Cn q F₃ x B.domainRadius r b hr hrb hbR hq hCn hNear hEq χ D C hCut hOp
  exact hE.trans (native_bishop_CR_higher_cutoff_budget_mono _ K D C
    (hF e v w he hv hw).1 (hF e v w he hv hw).2.2)

#print axioms NativeBishopActualSmallSignedCRWindow.same_actual_local_fourth_energy
end CannasHarness.Smooth.Ch11HoferNativeBubble
