import CannasHarness.Chapter11HoferNativeBishopTrueInteriorJetHolder

/-! The stable third-energy window of the same original rows does
give a common genuine first-derivative modulus on R/32. This is
still a prelimit estimate; no subsequence or orbit is claimed. -/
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

theorem NativeBishopActualSmallSignedCRWindow.same_actual_derivative_holder
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    let f := fun n z=>W.chart (a n z,u n z)
    ∃ L : ℝ,0≤L ∧ ∀ᶠ n in atTop,∀ z w : P,
      z∈closedBall x (B.domainRadius/32)→w∈closedBall x (B.domainRadius/32)→
      ‖fderiv ℝ (f n) z-fderiv ℝ (f n) w‖≤L*Real.sqrt (dist z w) := by
  intro f
  let A := nativeBishopActualChartCylindricalJ α X J W.chart
  let K := A 0
  let C := ‖K‖+nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F) K
  let G := ‖(ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection‖*4
  let r := B.domainRadius/4
  let s := B.domainRadius/16
  let γ := B.domainRadius/32
  have hγ : 0<γ := div_pos B.domain_pos (by norm_num)
  have hγs : γ<s := by dsimp [γ,s]; linarith [B.domain_pos]
  have hγr : γ<r := by dsimp [γ,r]; linarith [B.domain_pos]
  have hsR : s<B.domainRadius := by dsimp [s]; linarith [B.domain_pos]
  obtain ⟨D₀,D₁,_,_,hThird⟩ := B.same_actual_local_third_energy hη
  let H := nativeBishopCRInteriorCutoffCap (Module.finBasis ℝ F) K (B.domainRadius/2)
    D₀ C G (B.coeffOneCap*G^2)
  let S := nativeBishopCRSecondForceBudget r B.coeffOneCap B.coeffTwoCap G H
  let T := nativeBishopCRHigherCutoffBudget (Module.finBasis ℝ F) K D₁ C H S
  let k := nativeHoferCRJetEnergyBudget γ (max 0 H) (max 0 T)
  refine ⟨4*Real.sqrt k,by positivity,?_⟩
  filter_upwards [B.same_actual_rows,hThird] with n hn hEn
  intro z w hz hw
  have hCol (e : P) (he : ‖e‖≤1) :
      ‖nativeBishopCRJet (f n) e z-nativeBishopCRJet (f n) e w‖≤(2*Real.sqrt k)*Real.sqrt (dist z w) := by
    let q := nativeBishopCRJet (f n) e
    have hQ := native_bishop_actual_CR_jet_smoothOn isOpen_ball hn.2.2.1 e
    have hOne (v : P) (hv : v=domainS ∨ v=domainT) :
        nativeBishopCRLocalSquareIntegral (nativeBishopCRJet q v) x γ≤max 0 H := by
      have hV := hEn e v he hv
      exact ((native_bishop_CR_local_square_integral_mono _ x hγr.le hV.1).trans hV.2.1).trans (le_max_right _ _)
    let qₛ := nativeBishopCRSecondJet (f n) e domainS
    have hQS := native_bishop_actual_CR_jet_smoothOn isOpen_ball hQ domainS
    have hHI : Integrable (fun y=>‖nativeBishopCRJet qₛ domainT y‖^2) ((ν).restrict (ball x s)) :=
      native_bishop_CR_local_square_integrable _ x s
        ((native_bishop_actual_CR_jet_smoothOn isOpen_ball hQS domainT).continuousOn.mono (closedBall_subset_ball hsR))
    have hMix : nativeBishopCRLocalSquareIntegral (nativeBishopCRSecondJet q domainS domainT) x γ≤max 0 T :=
      ((native_bishop_CR_local_square_integral_mono _ x hγs.le hHI).trans
        ((native_bishop_CR_one_axis_integral_le_jet_energy qₛ x s B.domainRadius hsR hQS domainT
          (Or.inr rfl)).trans (hEn e domainS he (Or.inl rfl)).2.2.2.2)).trans (le_max_right _ _)
    exact native_bishop_CR_true_local_norm_holder_of_column_energies q x γ B.domainRadius (max 0 H)
      (max 0 T) hγ (hγs.trans hsR) hQ (le_max_left _ _) (le_max_left _ _)
      (hOne domainS (Or.inl rfl)) (hOne domainT (Or.inr rfl)) hMix z w hz hw
  have h := native_bishop_CR_actual_operator_norm_pair_columns
    (fderiv ℝ (f n) z-fderiv ℝ (f n) w)
  have hb := h.trans (add_le_add (hCol domainS native_bishop_CR_euclidean_axis_norms.1.le)
    (hCol domainT native_bishop_CR_euclidean_axis_norms.2.le))
  exact hb.trans_eq (by ring)

#print axioms NativeBishopActualSmallSignedCRWindow.same_actual_derivative_holder
end CannasHarness.Smooth.Ch11HoferNativeBubble
