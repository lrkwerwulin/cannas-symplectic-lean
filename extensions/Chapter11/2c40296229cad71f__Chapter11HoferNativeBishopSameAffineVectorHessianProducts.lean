import CannasHarness.Chapter11HoferNativeFourthActualBilinearProduct

/-! Same source indices, same common window and same original signed
coefficient: the vector Hessian L⁴ and the quadratic Hessian terms
with the actual first derivative of the chart coefficient are L².
No estimate for a new derivative order is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19900000
set_option synthInstance.maxHeartbeats 1230000
noncomputable section
open Set Filter Metric Function Manifold Bundle MeasureTheory Topology
open scoped BigOperators ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E

theorem NativeBishopActualSmallSignedCRWindow.same_actual_vector_hessian_L4_and_products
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
    let r := B.domainRadius/64
    ∃ D₀ D₁ D₂ : ℝ,0≤D₀ ∧ 0≤D₁ ∧ 0≤D₂ ∧
      let H := nativeBishopCRInteriorCutoffCap (Module.finBasis ℝ F) K (B.domainRadius/2)
        D₀ C G (B.coeffOneCap*G^2)
      let S := nativeBishopCRSecondForceBudget (B.domainRadius/4) B.coeffOneCap B.coeffTwoCap G H
      let T := nativeBishopCRHigherCutoffBudget (Module.finBasis ℝ F) K D₁ C H S
      let Z := nativeBishopCRVectorFourthScale (Module.finBasis ℝ F) K*((1+2*D₂^2)*H+2*T)^2
      ∀ᶠ n in atTop,
        (∀ e v : P,‖e‖≤1→(v=domainS ∨ v=domainT)→
          nativeBishopCRVectorFourthIntegral (nativeBishopCRSecondJet (f n) e v) x r≤Z) ∧
        ∀ e v e' v' : P,‖e‖≤1→(v=domainS ∨ v=domainT)→‖e'‖≤1→(v'=domainS ∨ v'=domainT)→
          let Q := fun z=>fderiv ℝ A (f n z)
            (nativeBishopCRSecondJet (f n) e v z) (nativeBishopCRSecondJet (f n) e' v' z)
          Integrable (fun z=>‖Q z‖^2) (Measure.restrict ν (ball x r)) ∧
            nativeBishopCRLocalSquareIntegral Q x r≤B.coeffOneCap^2*Z := by
  intro A K C G f r
  obtain ⟨D₀,D₁,D₂,hD₀,hD₁,hD₂,hOld⟩ := B.same_actual_scalar_hessian_local_L4 hη
  refine ⟨D₀,D₁,D₂,hD₀,hD₁,hD₂,?_⟩
  intro H S T Z
  let Zs := (1+2*D₂^2)*H+2*T
  have hr : r<B.domainRadius := by dsimp [r]; linarith [B.domain_pos]
  have hInside : closedBall x r⊆ball x B.domainRadius := closedBall_subset_ball hr
  filter_upwards [hOld,B.same_actual_rows,B.same_actual_twice_linearized_rows] with n hOldn hn hSecond
  have hTarget (z : P) (hz : z∈closedBall x r) : f n z∈closedBall (0:F) B.targetRadius :=
    closedBall_subset_closedBall (half_le_self B.target_pos.le)
      (hn.2.1 z (ball_subset_closedBall (hInside hz))).2
  have hQ (e v : P) (he : ‖e‖≤1) :
      ContinuousOn (nativeBishopCRSecondJet (f n) e v) (closedBall x r) :=
    (hSecond e v he).1.continuousOn.mono hInside
  have hLin (e v : P) (he : ‖e‖≤1) (hv : v=domainS ∨ v=domainT) :
      nativeBishopCRVectorFourthIntegral (nativeBishopCRSecondJet (f n) e v) x r≤Z :=
    native_bishop_CR_actual_vector_L4_from_component_caps (Module.finBasis ℝ F) K
      (nativeBishopCRSecondJet (f n) e v) x r Zs (hQ e v he) (hOldn e v he hv)
  refine ⟨hLin,?_⟩
  intro e v e' v' he hv he' hv' Q
  let Λ := fun z=>fderiv ℝ A (f n z)
  have hΛ : ContinuousOn Λ (closedBall x r) := by
    intro z hz
    have hY := B.target_actual (hTarget z hz)
    have hA₀ : ContDiffAt ℝ ∞ A (f n z) :=
      (B.coefficient_smooth _ hY).contDiffAt
        (((nativeHoferTargetExit (E:=E) (W.v x)).trans W.chart).open_target.mem_nhds hY)
    have hf₀ : ContinuousAt (f n) z := (hn.2.2.1.continuousOn z (hInside hz)).continuousAt
      (isOpen_ball.mem_nhds (hInside hz))
    exact (((hA₀.continuousAt_fderiv (by simp)).comp hf₀).continuousWithinAt)
  have hD (z : P) (hz : z∈closedBall x r) : ‖Λ z‖≤B.coeffOneCap :=
    (B.uniform_target_coeff _ (hTarget z hz)).2.1
  obtain ⟨hI,hF⟩ := native_bishop_CR_actual_bilinear_jet_L2_bound Λ
    (nativeBishopCRSecondJet (f n) e v) (nativeBishopCRSecondJet (f n) e' v') x r B.coeffOneCap
    hΛ (hQ e v he) (hQ e' v' he') hD
  refine ⟨hI,hF.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add (hLin e v he hv) (hLin e' v' he' hv'))
      (by positivity)).trans_eq (by ring)

#print axioms NativeBishopActualSmallSignedCRWindow.same_actual_vector_hessian_L4_and_products
end CannasHarness.Smooth.Ch11HoferNativeBubble
