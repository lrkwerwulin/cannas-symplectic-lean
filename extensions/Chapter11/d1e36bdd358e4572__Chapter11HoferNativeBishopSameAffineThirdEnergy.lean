import CannasHarness.Chapter11HoferNativeBishopInteriorL2SourceCutoff

/-! On a smaller original common interior window, uniform third
derivative energy for the same smooth normalized affine rows.
Both the lower-order jet and real signed forcing are controlled
in L² on the earlier window; no C¹ extraction is asserted here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 1120000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E

theorem NativeBishopActualSmallSignedCRWindow.same_actual_local_third_energy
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
    let r := B.domainRadius/4
    ∃ D₀ D₁ : ℝ,0≤D₀ ∧ 0≤D₁ ∧
      let H := nativeBishopCRInteriorCutoffCap (Module.finBasis ℝ F) K (B.domainRadius/2)
        D₀ C G (B.coeffOneCap*G^2)
      let S := nativeBishopCRSecondForceBudget r B.coeffOneCap B.coeffTwoCap G H
      ∀ᶠ n in atTop,∀ e v : P,‖e‖≤1→(v=domainS ∨ v=domainT)→
        let q := nativeBishopCRSecondJet (f n) e v
        let F₂ := nativeBishopCRTwiceLinearizedForce A (f n) e v
        (Integrable (fun z=>‖q z‖^2) ((ν).restrict (ball x r))) ∧
        nativeBishopCRLocalSquareIntegral q x r≤H ∧
        (Integrable (fun z=>‖F₂ z‖^2) ((ν).restrict (ball x r))) ∧
        nativeBishopCRLocalSquareIntegral F₂ x r≤S ∧
        nativeBishopCRTrueInteriorJetEnergy q x (B.domainRadius/16)≤
          nativeBishopCRHigherCutoffBudget (Module.finBasis ℝ F) K D₁ C H S := by
  intro A K C G f r
  obtain ⟨D₀,hD₀,hEn⟩ := B.same_actual_local_hessian_energy hη
  let s := B.domainRadius/16
  let b := B.domainRadius/8
  have hs : 0<s := div_pos B.domain_pos (by norm_num)
  have hsr : s<b := by dsimp [s,b]; linarith [B.domain_pos]
  have hbr : b<r := by dsimp [b,r]; linarith [B.domain_pos]
  have hr : 0<r := div_pos B.domain_pos (by norm_num)
  have hrR : r<B.domainRadius := by dsimp [r]; linarith [B.domain_pos]
  have hbR := hbr.trans hrR
  obtain ⟨χ,D₁,hCut⟩ := native_bishop_CR_interior_smooth_cut_exists x s b hs hsr
  refine ⟨D₀,D₁,hD₀,hCut.d_nonneg,?_⟩
  intro H S
  have hK : ∀ v : F,K (K v)=-v := B.center_square
  filter_upwards [B.same_actual_rows,B.same_actual_twice_linearized_rows,hEn] with n hn hSecond hHess
  intro e v he hv q F₂
  let Cn := A∘f n
  have hB : closedBall x r⊆ball x B.domainRadius := closedBall_subset_ball hrR
  have hB' : closedBall x b⊆closedBall x r := closedBall_subset_closedBall hbr.le
  have hModel (z : P) (hz : z∈closedBall x r) : f n z∈closedBall (0:F) B.targetRadius :=
    closedBall_subset_closedBall (half_le_self B.target_pos.le)
      (hn.2.1 z (ball_subset_closedBall (hB hz))).2
  have hNear (z : P) (hz : z∈closedBall x r) : ‖Cn z-K‖≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F) K :=
    ((hn.2.2.2 z (hB hz)).2.2.le).trans hη
  have hOp (z : P) (hz : z∈closedBall x r) : ‖Cn z‖≤C := by
    calc
      ‖Cn z‖=‖(Cn z-K)+K‖ := by rw [sub_add_cancel]
      _≤‖Cn z-K‖+‖K‖ := norm_add_le _ _
      _≤C := by dsimp [C]; rw [add_comm]; exact add_le_add_right (hNear z hz) _
  have hCont : ContinuousOn Cn (closedBall x r) := by
    intro z hz
    have hY := B.target_actual (hModel z hz)
    have hAz : ContinuousAt A (f n z) := (B.coefficient_smooth.continuousOn _ hY).continuousAt
      (((nativeHoferTargetExit (E:=E) (W.v x)).trans W.chart).open_target.mem_nhds hY)
    have hfz : ContinuousAt (f n) z := (hn.2.2.1.continuousOn z (hB hz)).continuousAt
      (isOpen_ball.mem_nhds (hB hz))
    exact (hAz.comp hfz).continuousWithinAt
  have hq : ContDiffOn ℝ ∞ q (ball x B.domainRadius) := (hSecond e v he).1
  have hEq (z : P) (hz : z∈closedBall x r) :
      fderiv ℝ q z domainT-Cn z (fderiv ℝ q z domainS)=F₂ z := (hSecond e v he).2 z (hB hz)
  have hF := native_bishop_CR_residual_continuous_on_subwindow Cn q F₂ x B.domainRadius r hrR hq hCont hEq
  have hCap (z : P) (hz : z∈closedBall x r) :
      ‖fderiv ℝ (f n) z‖≤G ∧ ‖fderiv ℝ A (f n z)‖≤B.coeffOneCap ∧
        ‖iteratedFDeriv ℝ 2 A (f n z)‖≤B.coeffTwoCap :=
    ⟨(hn.2.2.2 z (hB hz)).1,(B.uniform_target_coeff _ (hModel z hz)).2⟩
  have hS := native_bishop_CR_twice_force_L2_from_actual_hessian A (f n) x e v r B.domainRadius
    B.coeffOneCap B.coeffTwoCap G H hr hrR B.coeffOne_nonneg B.coeffTwo_nonneg he hv hn.2.2.1
    hF hCap (hHess e he) (hHess domainS native_bishop_CR_euclidean_axis_norms.1.le)
  have hQI := native_bishop_CR_local_square_integrable q x r (hq.continuousOn.mono hB)
  have hQ := (native_bishop_CR_one_axis_integral_le_jet_energy (nativeBishopCRJet (f n) e)
    x r B.domainRadius hrR (native_bishop_actual_CR_jet_smoothOn isOpen_ball hn.2.2.1 e) v hv).trans (hHess e he)
  have hCutEst := native_bishop_CR_interior_L2_source_cutoff (Module.finBasis ℝ F) K hK Cn q F₂ x
    B.domainRadius s b hs hsr hbR hq (hCont.mono hB') (fun z hz=>hNear z (hB' hz))
    (fun z hz=>hEq z (hB' hz)) χ D₁ C hCut (fun z hz=>hOp z (hB' hz))
  exact ⟨hQI,hQ,hS.1,hS.2,hCutEst.trans (native_bishop_CR_higher_cutoff_budget_mono _ K D₁ C
    ((native_bishop_CR_local_square_integral_mono q x hbr.le hQI).trans hQ)
    ((native_bishop_CR_local_square_integral_mono F₂ x hbr.le hS.1).trans hS.2))⟩

#print axioms NativeBishopActualSmallSignedCRWindow.same_actual_local_third_energy
end CannasHarness.Smooth.Ch11HoferNativeBubble
