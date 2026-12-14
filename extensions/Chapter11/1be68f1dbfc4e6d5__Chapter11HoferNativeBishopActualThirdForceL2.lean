import CannasHarness.Chapter11HoferNativeThirdForceExactL2
import CannasHarness.Chapter11HoferNativeBishopSameAffineThirdEnergy
import CannasHarness.Chapter11HoferNativeBishopSameAffineVectorHessianProducts

/-! Derive the common true source budget on the actual R₀/64 ball,
along exactly the same eventual original rows/chart/coefficient.
The second and third coefficient caps come from compactness of
the original closed target ball, not from supplied jet constants. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20500000
set_option synthInstance.maxHeartbeats 1230000
set_option synthInstance.maxSize 768
noncomputable section
open Set Filter Function Metric Manifold Bundle MeasureTheory Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

section CompactCoefficient
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "L₁" => F→L[ℝ]F
local notation "L₂" => F→L[ℝ]L₁
local notation "L₃" => F→L[ℝ]L₂
local notation "L₄" => F→L[ℝ]L₃
local instance compactNormOne : NormedAddCommGroup L₁ := ContinuousLinearMap.toNormedAddCommGroup
local instance compactSpaceOne : NormedSpace ℝ L₁ := inferInstance
local instance compactNormTwo : NormedAddCommGroup L₂ := ContinuousLinearMap.toNormedAddCommGroup
local instance compactSpaceTwo : NormedSpace ℝ L₂ := inferInstance
local instance compactNormThree : NormedAddCommGroup L₃ := ContinuousLinearMap.toNormedAddCommGroup
local instance compactSpaceThree : NormedSpace ℝ L₃ := inferInstance
local instance compactNormFour : NormedAddCommGroup L₄ := ContinuousLinearMap.toNormedAddCommGroup

theorem native_bishop_CR_nested_higher_coefficient_caps
    (A : F→L₁) (S : Set F) (hS : IsCompact S) (hA : ∀ y∈S,ContDiffAt ℝ ∞ A y) :
    ∃ M₂ M₃ : ℝ, 0≤M₂ ∧ 0≤M₃ ∧
      ∀ y∈S,‖fderiv ℝ (fderiv ℝ A) y‖≤M₂ ∧ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ A)) y‖≤M₃ := by
  let D₂ : F→L₃ := fderiv ℝ (fderiv ℝ A)
  let D₃ : F→L₄ := fderiv ℝ (fderiv ℝ (fderiv ℝ A))
  have hD₂ : ContinuousOn D₂ S := fun y hy=>
    (native_bishop_CR_nested_operator_derivatives_continuousAt A y (hA y hy)).2.1.continuousWithinAt
  have hD₃ : ContinuousOn D₃ S := fun y hy=>
    (native_bishop_CR_nested_operator_derivatives_continuousAt A y (hA y hy)).2.2.continuousWithinAt
  obtain ⟨M₂,hM₂⟩ := hS.bddAbove_image hD₂.norm
  obtain ⟨M₃,hM₃⟩ := hS.bddAbove_image hD₃.norm
  exact ⟨max 0 M₂,max 0 M₃,le_max_left _ _,le_max_left _ _,fun y hy=>
    ⟨(hM₂ (mem_image_of_mem _ hy)).trans (le_max_right _ _),
      (hM₃ (mem_image_of_mem _ hy)).trans (le_max_right _ _)⟩⟩
end CompactCoefficient

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E
local notation "L₁" => F→L[ℝ]F
local notation "L₂" => F→L[ℝ]L₁
local notation "L₃" => F→L[ℝ]L₂
local notation "L₄" => F→L[ℝ]L₃
local instance rowNormOne : NormedAddCommGroup L₁ := ContinuousLinearMap.toNormedAddCommGroup
local instance rowSpaceOne : NormedSpace ℝ L₁ := inferInstance
local instance rowNormTwo : NormedAddCommGroup L₂ := ContinuousLinearMap.toNormedAddCommGroup
local instance rowSpaceTwo : NormedSpace ℝ L₂ := inferInstance
local instance rowNormThree : NormedAddCommGroup L₃ := ContinuousLinearMap.toNormedAddCommGroup
local instance rowSpaceThree : NormedSpace ℝ L₃ := inferInstance
local instance rowNormFour : NormedAddCommGroup L₄ := ContinuousLinearMap.toNormedAddCommGroup

theorem NativeBishopActualSmallSignedCRWindow.same_actual_third_force_L2
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    let A := nativeBishopActualChartCylindricalJ α X J W.chart
    let G := ‖(ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection‖*4
    let f := fun n z=>W.chart (a n z,u n z)
    let r := B.domainRadius/64
    ∃ M₂ M₃ H₂ H₃ H₂₂ : ℝ,0≤M₂ ∧ 0≤M₃ ∧
      ∀ᶠ n in atTop,∀ e v w : P,‖e‖≤1→(v=domainS ∨ v=domainT)→(w=domainS ∨ w=domainT)→
        let q := nativeBishopCRThirdJet (f n) e v w
        let F₃ := nativeBishopCRThriceLinearizedForce A (f n) e v w
        nativeBishopCRLocalSquareIntegral q x r≤H₃ ∧
        Integrable (fun z=>‖F₃ z‖^2) (Measure.restrict ν (ball x r)) ∧
        nativeBishopCRLocalSquareIntegral F₃ x r≤
          nativeBishopCRThirdForceL2Budget x r B.coeffOneCap M₂ M₃ G H₂ H₃ H₂₂ := by
  intro A G f r
  let K := A 0
  let C₀ := ‖K‖+nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F) K
  let r₄ := B.domainRadius/4
  let r₁₆ := B.domainRadius/16
  have hrR : r<B.domainRadius := by dsimp [r]; linarith [B.domain_pos]
  have hr₄ : r≤r₄ := by dsimp [r,r₄]; linarith [B.domain_pos]
  have hr₁₆ : r≤r₁₆ := by dsimp [r,r₁₆]; linarith [B.domain_pos]
  have hr₁₆R : r₁₆<B.domainRadius := by dsimp [r₁₆]; linarith [B.domain_pos]
  have hInside : closedBall x r⊆ball x B.domainRadius := closedBall_subset_ball hrR
  let L := closedBall (0:F) B.targetRadius
  have hA (y : F) (hy : y∈L) : ContDiffAt ℝ ∞ A y := by
    have hY := B.target_actual hy
    exact (B.coefficient_smooth _ hY).contDiffAt
      (((nativeHoferTargetExit (E:=E) (W.v x)).trans W.chart).open_target.mem_nhds hY)
  obtain ⟨M₂,M₃,hM₂,hM₃,hHigher⟩ := native_bishop_CR_nested_higher_coefficient_caps
    A L (isCompact_closedBall _ _) hA
  obtain ⟨D₀,D₁,_,_,hEn⟩ := B.same_actual_local_third_energy hη
  obtain ⟨C₁,C₂,C₃,_,_,_,hProd⟩ := B.same_actual_vector_hessian_L4_and_products hη
  let H₂ := nativeBishopCRInteriorCutoffCap (Module.finBasis ℝ F) K (B.domainRadius/2)
    D₀ C₀ G (B.coeffOneCap*G^2)
  let S := nativeBishopCRSecondForceBudget r₄ B.coeffOneCap B.coeffTwoCap G H₂
  let H₃ := nativeBishopCRHigherCutoffBudget (Module.finBasis ℝ F) K D₁ C₀ H₂ S
  let H' := nativeBishopCRInteriorCutoffCap (Module.finBasis ℝ F) K (B.domainRadius/2)
    C₁ C₀ G (B.coeffOneCap*G^2)
  let S' := nativeBishopCRSecondForceBudget r₄ B.coeffOneCap B.coeffTwoCap G H'
  let T' := nativeBishopCRHigherCutoffBudget (Module.finBasis ℝ F) K C₂ C₀ H' S'
  let Z := nativeBishopCRVectorFourthScale (Module.finBasis ℝ F) K*((1+2*C₃^2)*H'+2*T')^2
  refine ⟨M₂,M₃,H₂,H₃,B.coeffOneCap^2*Z,hM₂,hM₃,?_⟩
  filter_upwards [B.same_actual_rows,B.same_actual_thrice_linearized_rows,hEn,hProd]
    with n hn hThird hEns hPr
  have hTarget (z : P) (hz : z∈closedBall x r) : f n z∈L :=
    closedBall_subset_closedBall (half_le_self B.target_pos.le)
      (hn.2.1 z (ball_subset_closedBall (hInside hz))).2
  have hH₂ (e v : P) (he : ‖e‖≤1) (hv : v=domainS ∨ v=domainT) :
      nativeBishopCRLocalSquareIntegral (nativeBishopCRSecondJet (f n) e v) x r≤H₂ :=
    (native_bishop_CR_local_square_integral_mono _ x hr₄ (hEns e v he hv).1).trans (hEns e v he hv).2.1
  have hH₃ (e v w : P) (he : ‖e‖≤1) (hv : v=domainS ∨ v=domainT) (hw : w=domainS ∨ w=domainT) :
      nativeBishopCRLocalSquareIntegral (nativeBishopCRThirdJet (f n) e v w) x r≤H₃ := by
    let T := nativeBishopCRThirdJet (f n) e v w
    let H := nativeBishopCRSecondJet (f n) e v
    have hTI := native_bishop_CR_local_square_integrable T x r₁₆
      ((hThird e v w he).1.continuousOn.mono (closedBall_subset_ball hr₁₆R))
    have hHs : ContDiffOn ℝ ∞ H (ball x B.domainRadius) :=
      native_bishop_actual_CR_jet_smoothOn isOpen_ball
        (native_bishop_actual_CR_jet_smoothOn isOpen_ball hn.2.2.1 e) v
    exact (native_bishop_CR_local_square_integral_mono T x hr₁₆ hTI).trans
      ((native_bishop_CR_one_axis_integral_le_jet_energy H x r₁₆ B.domainRadius hr₁₆R
        hHs w hw).trans (hEns e v he hv).2.2.2.2)
  intro e v w he hv hw q F₃
  refine ⟨hH₃ e v w he hv hw,?_⟩
  exact native_bishop_CR_actual_third_force_L2_of_jet_budgets A (f n) x r B.domainRadius
    B.coeffOneCap M₂ M₃ G H₂ H₃ (B.coeffOneCap^2*Z) hrR hn.2.2.1
    (fun z hz=>hA _ (hTarget z hz))
    (fun z hz=>⟨(hn.2.2.2 z (hInside hz)).1,
      (B.uniform_target_coeff _ (hTarget z hz)).2.1,hHigher _ (hTarget z hz)⟩)
    hH₂ hH₃ (fun e' v' e'' v'' he' hv' he'' hv''=>(hPr.2 e' v' e'' v'' he' hv' he'' hv'').2)
    e v w he hv hw

#print axioms native_bishop_CR_nested_higher_coefficient_caps
#print axioms NativeBishopActualSmallSignedCRWindow.same_actual_third_force_L2
end CannasHarness.Smooth.Ch11HoferNativeBubble
