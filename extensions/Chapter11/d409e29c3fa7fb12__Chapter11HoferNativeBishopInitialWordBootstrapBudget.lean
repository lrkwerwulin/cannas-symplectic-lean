import CannasHarness.Chapter11HoferNativeBishopWordEnergyPointwise

/-! Instantiate the finite bootstrapping base from the exact same
original jets already checked: first jets are bounded pointwise,
second jets have the real Hölder/size bounds, and all ordered
directions up to fourth have literal integral bounds. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20700000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology MeasureTheory
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E

theorem NativeBishopActualSmallSignedCRWindow.initial_actual_fourth_word_budget
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    NativeBishopCRWordUniformJetBudget (fun n z=>W.chart (a n z,u n z)) x (B.domainRadius/512) 4 := by
  let f := fun n z=>W.chart (a n z,u n z)
  let r := B.domainRadius/512
  let r₂ := B.domainRadius/4
  let r₃ := B.domainRadius/64
  let r₄ := B.domainRadius/256
  let A := nativeBishopActualChartCylindricalJ α X J W.chart
  let K := A 0
  let C := ‖K‖+nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F) K
  let G := ‖(ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection‖*4
  have hr₂ : r≤r₂ := by dsimp [r,r₂]; linarith [B.domain_pos]
  have hr₃ : r≤r₃ := by dsimp [r,r₃]; linarith [B.domain_pos]
  have hr₄ : r≤r₄ := by dsimp [r,r₄]; linarith [B.domain_pos]
  have hr₃R : r₃<B.domainRadius := by dsimp [r₃]; linarith [B.domain_pos]
  have hr₄R : r₄<B.domainRadius := by dsimp [r₄]; linarith [B.domain_pos]
  have hrR : r<B.domainRadius := hr₄.trans_lt hr₄R
  obtain ⟨D₀,_,_,_,hE₂⟩ := B.same_actual_local_third_energy hη
  obtain ⟨_,_,_,H₃,_,_,_,hE₃⟩ := B.same_actual_third_force_L2 hη
  obtain ⟨M₂,M₃,H₂',H₃',H₂₂,D,_,_,_,hE₄⟩ := B.same_actual_local_fourth_energy hη
  obtain ⟨_,G₂,_,_,hSup₂⟩ := B.same_actual_hessian_holder_and_bound hη
  let H₁ := G^2*(∫ _ in ball x r,(1:ℝ) ∂ν)
  let H₂ := nativeBishopCRInteriorCutoffCap (Module.finBasis ℝ F) K (B.domainRadius/2)
    D₀ C G (B.coeffOneCap*G^2)
  let H₄ := nativeBishopCRHigherCutoffBudget (Module.finBasis ℝ F) K D C H₃'
    (nativeBishopCRThirdForceL2Budget x r₃ B.coeffOneCap M₂ M₃ G H₂' H₃' H₂₂)
  let H := max 0 (max H₁ (max H₂ (max H₃ H₄)))
  let G' := max 1 (max G G₂)
  refine ⟨H,G',le_max_left _ _,le_max_left _ _,?_⟩
  have h₁H : H₁≤H := (le_max_left _ _).trans (le_max_right _ _)
  have h₂H : H₂≤H := (le_max_left _ _).trans ((le_max_right H₁ _).trans (le_max_right _ _))
  have h₃H : H₃≤H := (le_max_left _ _).trans
    ((le_max_right H₂ _).trans ((le_max_right H₁ _).trans (le_max_right _ _)))
  have h₄H : H₄≤H := (le_max_right H₃ _).trans
    ((le_max_right H₂ _).trans ((le_max_right H₁ _).trans (le_max_right _ _)))
  filter_upwards [B.same_actual_rows,B.same_actual_thrice_linearized_rows,hE₂,hE₃,hE₄,hSup₂]
    with n hn hThird h₂ h₃ h₄ hSup
  let d := nativeBishopCRWordDirection
  have hFirst (e : NativeBishopCRAxis) (z : P) (hz : z∈closedBall x r) :
      ‖nativeBishopCRWordJet (f n) [e] z‖≤G := by
    change ‖fderiv ℝ (f n) z (d e)‖≤G
    exact ((fderiv ℝ (f n) z).le_opNorm_of_le (native_bishop_CR_word_direction_norm_le e)).trans
      (by rw [mul_one]; exact (hn.2.2.2 z (closedBall_subset_ball hrR hz)).1)
  have hE₁' (e : NativeBishopCRAxis) :
      nativeBishopCRLocalSquareIntegral (nativeBishopCRWordJet (f n) [e]) x r≤H₁ :=
    native_bishop_CR_local_square_integral_le_const_norm _ x r G
      ((native_bishop_CR_word_jet_smooth_on (f n) isOpen_ball hn.2.2.1 [e]).continuousOn.mono
        (closedBall_subset_ball hrR)) (hFirst e)
  have hE₂' (v e : NativeBishopCRAxis) :
      nativeBishopCRLocalSquareIntegral (nativeBishopCRWordJet (f n) [v,e]) x r≤H₂ := by
    have hb := h₂ (d e) (d v) (native_bishop_CR_word_direction_norm_le e)
      (native_bishop_CR_word_direction_cases v)
    exact (native_bishop_CR_local_square_integral_mono _ x hr₂ hb.1).trans hb.2.1
  have hE₃' (w v e : NativeBishopCRAxis) :
      nativeBishopCRLocalSquareIntegral (nativeBishopCRWordJet (f n) [w,v,e]) x r≤H₃ := by
    have hb := h₃ (d e) (d v) (d w) (native_bishop_CR_word_direction_norm_le e)
      (native_bishop_CR_word_direction_cases v) (native_bishop_CR_word_direction_cases w)
    have hc := (hThird (d e) (d v) (d w) (native_bishop_CR_word_direction_norm_le e)).1.continuousOn.mono
      (closedBall_subset_ball hr₃R)
    have hi := native_bishop_CR_local_square_integrable (nativeBishopCRThirdJet (f n) (d e) (d v) (d w)) x r₃ hc
    exact (native_bishop_CR_local_square_integral_mono _ x hr₃ hi).trans hb.1
  have hE₄' (q w v e : NativeBishopCRAxis) :
      nativeBishopCRLocalSquareIntegral (nativeBishopCRWordJet (f n) [q,w,v,e]) x r≤H₄ := by
    let T := nativeBishopCRThirdJet (f n) (d e) (d v) (d w)
    have hT : ContDiffOn ℝ ∞ T (ball x B.domainRadius) :=
      (hThird (d e) (d v) (d w) (native_bishop_CR_word_direction_norm_le e)).1
    have hI := native_bishop_CR_local_square_integrable (nativeBishopCRJet T (d q)) x r₄
      ((native_bishop_actual_CR_jet_smoothOn isOpen_ball hT (d q)).continuousOn.mono
        (closedBall_subset_ball hr₄R))
    have hb := h₄ (d e) (d v) (d w) (native_bishop_CR_word_direction_norm_le e)
      (native_bishop_CR_word_direction_cases v) (native_bishop_CR_word_direction_cases w)
    exact (native_bishop_CR_local_square_integral_mono _ x hr₄ hI).trans
      ((native_bishop_CR_one_axis_integral_le_jet_energy T x r₄ B.domainRadius hr₄R hT (d q)
        (native_bishop_CR_word_direction_cases q)).trans hb)
  have hSecond (v e : NativeBishopCRAxis) (z : P) (hz : z∈closedBall x r) :
      ‖nativeBishopCRWordJet (f n) [v,e] z‖≤G₂ :=
    (hSup (d e) (d v) (native_bishop_CR_word_direction_norm_le e)
      (native_bishop_CR_word_direction_cases v)).1 z hz
  constructor
  · intro w hw hm
    match w with
    | [] => simp at hw
    | [e] => exact (hE₁' e).trans h₁H
    | [v,e] => exact (hE₂' v e).trans h₂H
    | [q,v,e] => exact (hE₃' q v e).trans h₃H
    | [s,q,v,e] => exact (hE₄' s q v e).trans h₄H
    | _::_::_::_::_::_ => simp only [List.length_cons] at hm; omega
  · intro w hw hm z hz
    match w with
    | [] => simp at hw
    | [e] => exact (hFirst e z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
    | [v,e] => exact (hSecond v e z hz).trans ((le_max_right _ _).trans (le_max_right _ _))
    | _::_::_::_ => simp only [List.length_cons] at hm; omega

theorem NativeBishopActualSmallSignedCRWindow.actual_word_budgets_all_finite_orders
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0))
    (m : ℕ) (hm : 4≤m) :
    ∃ r : ℝ,0<r ∧ r<B.domainRadius ∧
      NativeBishopCRWordUniformJetBudget (fun n z=>W.chart (a n z,u n z)) x r m := by
  induction m,hm using Nat.le_induction with
  | base =>
    exact ⟨B.domainRadius/512,div_pos B.domain_pos (by norm_num),
      (by linarith [B.domain_pos]),B.initial_actual_fourth_word_budget hη⟩
  | succ m hm ih =>
    obtain ⟨r,hr,hR,hBud⟩ := ih
    have hhalf : r/2<r := half_lt_self hr
    exact ⟨r/2,half_pos hr,hhalf.trans hR,
      B.propagate_actual_word_uniform_jet_budget hη m hm (r/2) r (half_pos hr) hhalf hR hBud⟩

#print axioms NativeBishopActualSmallSignedCRWindow.initial_actual_fourth_word_budget
#print axioms NativeBishopActualSmallSignedCRWindow.actual_word_budgets_all_finite_orders
end CannasHarness.Smooth.Ch11HoferNativeBubble
