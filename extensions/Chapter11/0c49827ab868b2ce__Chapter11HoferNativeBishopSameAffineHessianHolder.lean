import CannasHarness.Chapter11HoferNativeBishopInteriorHolderSquareSup

/-! For the actual same original rows, apply the genuine interior
rectangle modulus to the true second jets. This uses real first
and mixed derivatives of those jets from the verified third and
fourth energies. The uniform size bound is deduced separately. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19900000
set_option synthInstance.maxHeartbeats 1220000
noncomputable section
open Set Filter Function Metric Manifold Bundle MeasureTheory Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E

theorem NativeBishopActualSmallSignedCRWindow.same_actual_hessian_holder_and_bound
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    let f := fun n z=>W.chart (a n z,u n z)
    let r := B.domainRadius/512
    ∃ L Gₕ : ℝ,0≤L ∧ 0≤Gₕ ∧
      ∀ᶠ n in atTop,∀ e v : P,‖e‖≤1→(v=domainS ∨ v=domainT)→
        let q := nativeBishopCRSecondJet (f n) e v
        (∀ z∈closedBall x r,‖q z‖≤Gₕ) ∧
        ∀ z w : P,z∈closedBall x r→w∈closedBall x r→‖q z-q w‖≤L*Real.sqrt (dist z w) := by
  intro f r
  let A := nativeBishopActualChartCylindricalJ α X J W.chart
  let K := A 0
  let C := ‖K‖+nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F) K
  let G := ‖(ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection‖*4
  let r₂ := B.domainRadius/4
  let r₃ := B.domainRadius/64
  let r₄ := B.domainRadius/256
  have hr : 0<r := div_pos B.domain_pos (by norm_num)
  have hr₂ : r≤r₂ := by dsimp [r,r₂]; linarith [B.domain_pos]
  have hr₃ : r≤r₃ := by dsimp [r,r₃]; linarith [B.domain_pos]
  have hr₄ : r≤r₄ := by dsimp [r,r₄]; linarith [B.domain_pos]
  have hr₃R : r₃<B.domainRadius := by dsimp [r₃]; linarith [B.domain_pos]
  have hr₄R : r₄<B.domainRadius := by dsimp [r₄]; linarith [B.domain_pos]
  have hrR : r<B.domainRadius := hr₄.trans_lt hr₄R
  obtain ⟨D₀,_,_,_,hH₂⟩ := B.same_actual_local_third_energy hη
  obtain ⟨_,_,_,H₃,_,_,_,hH₃⟩ := B.same_actual_third_force_L2 hη
  obtain ⟨M₂,M₃,H₂',H₃',H₂₂,D,_,_,_,hH₄⟩ := B.same_actual_local_fourth_energy hη
  let H₂ := nativeBishopCRInteriorCutoffCap (Module.finBasis ℝ F) K (B.domainRadius/2)
    D₀ C G (B.coeffOneCap*G^2)
  let H₄ := nativeBishopCRHigherCutoffBudget (Module.finBasis ℝ F) K D C H₃'
    (nativeBishopCRThirdForceL2Budget x r₃ B.coeffOneCap M₂ M₃ G H₂' H₃' H₂₂)
  let L := 2*Real.sqrt (nativeHoferCRJetEnergyBudget r (max 0 H₃) (max 0 H₄))
  refine ⟨L,nativeBishopCRHolderEnergySup r L (max 0 H₂),by dsimp [L]; positivity,
    Real.sqrt_nonneg _,?_⟩
  filter_upwards [B.same_actual_rows,B.same_actual_thrice_linearized_rows,hH₂,hH₃,hH₄]
    with n hn hSame hH₂n hH₃n hH₄n
  intro e v he hv q
  have hQs : ContDiffOn ℝ ∞ q (ball x B.domainRadius) :=
    native_bishop_actual_CR_jet_smoothOn isOpen_ball
      (native_bishop_actual_CR_jet_smoothOn isOpen_ball hn.2.2.1 e) v
  have h₁ (d : P) (hd : d=domainS ∨ d=domainT) :
      nativeBishopCRLocalSquareIntegral (nativeBishopCRJet q d) x r≤max 0 H₃ := by
    have hI := native_bishop_CR_local_square_integrable (nativeBishopCRJet q d) x r₃
      ((hSame e v d he).1.continuousOn.mono (closedBall_subset_ball hr₃R))
    exact ((native_bishop_CR_local_square_integral_mono _ x hr₃ hI).trans (hH₃n e v d he hv hd).1).trans
      (le_max_right _ _)
  let T := nativeBishopCRThirdJet (f n) e v domainS
  have hTs : ContDiffOn ℝ ∞ T (ball x B.domainRadius) := (hSame e v domainS he).1
  have hI := native_bishop_CR_local_square_integrable (nativeBishopCRJet T domainT) x r₄
    ((native_bishop_actual_CR_jet_smoothOn isOpen_ball hTs domainT).continuousOn.mono
      (closedBall_subset_ball hr₄R))
  have h₂ : nativeBishopCRLocalSquareIntegral (nativeBishopCRSecondJet q domainS domainT) x r≤max 0 H₄ :=
    ((native_bishop_CR_local_square_integral_mono _ x hr₄ hI).trans
      ((native_bishop_CR_one_axis_integral_le_jet_energy T x r₄ B.domainRadius hr₄R hTs domainT
        (Or.inr rfl)).trans (hH₄n e v domainS he hv (Or.inl rfl)))).trans (le_max_right _ _)
  have hMod := native_bishop_CR_true_local_norm_holder_of_column_energies q x r B.domainRadius
    (max 0 H₃) (max 0 H₄) hr hrR hQs (le_max_left _ _) (le_max_left _ _)
    (h₁ domainS (Or.inl rfl)) (h₁ domainT (Or.inr rfl)) h₂
  have h₂int : nativeBishopCRLocalSquareIntegral q x r≤max 0 H₂ :=
    ((native_bishop_CR_local_square_integral_mono _ x hr₂ (hH₂n e v he hv).1).trans
      (hH₂n e v he hv).2.1).trans (le_max_right _ _)
  exact ⟨native_bishop_CR_true_local_holder_sup_of_square_integral q x r L (max 0 H₂) hr
    (by dsimp [L]; positivity) (le_max_left _ _)
    (hQs.continuousOn.mono (closedBall_subset_ball hrR)) h₂int hMod,hMod⟩

#print axioms NativeBishopActualSmallSignedCRWindow.same_actual_hessian_holder_and_bound
end CannasHarness.Smooth.Ch11HoferNativeBubble
