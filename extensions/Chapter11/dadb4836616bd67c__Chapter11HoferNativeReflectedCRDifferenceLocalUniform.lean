import CannasHarness.Chapter11HoferNativeCRDifferenceCutoffUniform

/-! For the same actual reflected coefficient and given native C¹
solution, select one common convex axis neighborhood with a
coefficient Lipschitz bound, quarter-closeness, and the actual
first derivative bound. This supplies the step-uniform cutoff
energy without giving a second derivative or a family compactness. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 720000
noncomputable section
open Set Metric MeasureTheory Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

theorem actual_native_hofer_reflected_CR_vector_difference_uniform_energy_near_axis
    (C : W→W→L[ℝ]W) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (hCR : ∀ z∈U,fderiv ℝ (nativeHoferEvenOddExtension v) z domainT=
      nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension v) z domainS))
    (p : P) (hp : p∈U) (hp₀ : p.1=0) :
    let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
    let f := nativeHoferEvenOddExtension v
    ∃ ρ>0,ball p ρ⊆U ∧
      ∀ (a b c d : ℝ),nativeHoferCRClosedRectangle a b c d⊆ball p ρ→
        ∀ (χ : P→ℝ),ContDiff ℝ 1 χ→tsupport χ⊆Ioo a b×ˢIoo c d→
          ∀ e : P,NativeHoferCRUniformDifferenceCutoffEnergy A χ f e a b c d := by
  let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
  let f := nativeHoferEvenOddExtension v
  have hL := actual_native_hofer_reflected_coefficient_lipschitz C v hU hC hStd hTrace hF hIm
  obtain ⟨δ,hδ,K,hBall,hLip,_hB⟩ := hL.commonLocalBound p hp
  obtain ⟨η,hη,_hBall',hNear,_hPrior⟩ :=
    actual_native_hofer_reflected_coefficient_near_axis_test_L2 C v hU hC hStd hTrace hF hIm p hp hp₀
  let ρ := min δ η / 2
  have hm : 0<min δ η := lt_min hδ hη
  have hρ : 0<ρ := half_pos hm
  have hρδ : ρ<δ := (half_lt_self hm).trans_le (min_le_left _ _)
  have hρη : ρ<η := (half_lt_self hm).trans_le (min_le_right _ _)
  have hClosed : closedBall p ρ⊆U := by
    intro z hz
    exact hBall (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hρδ))
  have hOpen : ball p ρ⊆U := ball_subset_closedBall.trans hClosed
  have hD : ContinuousOn (fderiv ℝ f) U := hF.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨m,hm'⟩ := (isCompact_closedBall p ρ).bddAbove_image ((hD.mono hClosed).norm)
  let M : ℝ := max m 0
  have hM : 0≤M := le_max_right _ _
  have hDB (z : P) (hz : z∈ball p ρ) : ‖fderiv ℝ f z‖≤M :=
    (hm' (mem_image_of_mem _ (ball_subset_closedBall hz))).trans (le_max_left _ _)
  have hLip' : LipschitzOnWith K A (ball p ρ) := hLip.mono (ball_subset_ball hρδ.le)
  have hBound (z : P) (hz : z∈ball p ρ) : ‖A z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ) :=
    hNear z (ball_subset_ball hρη.le hz)
  refine ⟨ρ,hρ,hOpen,?_⟩
  intro a b c d hRect χ hχ hS e
  exact actual_native_hofer_CR_uniform_difference_cutoff_energy A χ f isOpen_ball (convex_ball p ρ)
    hχ (hF.mono hOpen) hLip' hM hDB (fun z hz=>hCR z (hOpen hz)) a b c d hRect hS
    (fun z hz=>hBound z (hRect hz)) e

#print axioms actual_native_hofer_reflected_CR_vector_difference_uniform_energy_near_axis
end CannasHarness.Smooth.Ch11HoferNativeBoundary
