import CannasHarness.Chapter11HoferNativeBishopInitialWordBootstrapBudget
import CannasHarness.Chapter11HoferNativeBishopWordRegularityClosure
import CannasHarness.Chapter11HoferNativeBishopLocalFullOperatorUniqueness

/-! The already fixed original values determine each genuine
higher derivative limit on a smaller window. The second-order
linearization is not substituted for convergence: for each word
the actual operator family is uniformly bounded and equicontinuous
by the independently proved arbitrary-order jet energy. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20700000
set_option synthInstance.maxHeartbeats 1260000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology MeasureTheory
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E

theorem NativeBishopActualSmallSignedCRWindow.actual_same_word_limit_gains_C1_and_children
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0))
    (w : NativeBishopCRWord)
    (hConv : ∃ b : ℝ,0<b ∧
      TendstoUniformlyOn (fun n=>nativeBishopCRWordJet (fun z=>W.chart (a n z,u n z)) w)
        (nativeBishopCRWordJet (fun z=>W.chart ((g z).1,W.v z)) w) atTop (closedBall x b)) :
    let f := fun n z=>W.chart (a n z,u n z)
    let f₀ := fun z=>W.chart ((g z).1,W.v z)
    ∃ r : ℝ,0<r ∧ ContDiffOn ℝ 1 (nativeBishopCRWordJet f₀ w) (ball x r) ∧
      ∀ e : NativeBishopCRAxis,TendstoUniformlyOn (fun n=>nativeBishopCRWordJet (f n) (e::w))
        (nativeBishopCRWordJet f₀ (e::w)) atTop (closedBall x (r/2)) := by
  intro f f₀
  let m := w.length+4
  have hm : 4≤m := by dsimp [m]; omega
  obtain ⟨b,hb,hbB,hBudget⟩ := B.actual_word_budgets_all_finite_orders hη m hm
  obtain ⟨H,_,hH,_,hB⟩ := hBudget
  obtain ⟨c,hc,hOld⟩ := hConv
  let r := min b c
  have hr : 0<r := lt_min hb hc
  have hrb : r≤b := min_le_left _ _
  have hrc : r≤c := min_le_right _ _
  have hrR : r<B.domainRadius := hrb.trans_lt hbB
  have hIn : closedBall x r⊆ball x B.domainRadius := closedBall_subset_ball hrR
  let q := fun n=>nativeBishopCRWordJet (f n) w
  let q₀ := nativeBishopCRWordJet f₀ w
  let L := 2*Real.sqrt (nativeHoferCRJetEnergyBudget r H H)
  let G := nativeBishopCRHolderEnergySup r L H
  have hC₀ : TendstoUniformlyOn q q₀ atTop (closedBall x r) := hOld.mono (closedBall_subset_closedBall hrc)
  have hLate : ∀ᶠ n in atTop,
      ContinuousOn (fderiv ℝ (q n)) (closedBall x r) ∧
      (∀ z∈closedBall x r,DifferentiableAt ℝ (q n) z ∧ ‖fderiv ℝ (q n) z‖≤2*G) ∧
      ∀ z y : P,z∈closedBall x r→y∈closedBall x r→
        ‖fderiv ℝ (q n) z-fderiv ℝ (q n) y‖≤(2*L)*Real.sqrt (dist z y) := by
    filter_upwards [B.same_actual_rows,hB] with n hn hEn
    have hq : ContDiffOn ℝ ∞ (q n) (ball x B.domainRadius) :=
      native_bishop_CR_word_jet_smooth_on (f n) isOpen_ball hn.2.2.1 w
    have hE (w' : NativeBishopCRWord) (hpos : 0<w'.length) (hlen : w'.length≤(m-1)+1) :
        nativeBishopCRLocalSquareIntegral (nativeBishopCRWordJet (f n) w') x r≤H := by
      let P₀ := nativeBishopCRWordJet (f n) w'
      have hC := (native_bishop_CR_word_jet_smooth_on (f n) isOpen_ball hn.2.2.1 w').continuousOn
        |>.mono (closedBall_subset_ball hbB)
      have hI := native_bishop_CR_local_square_integrable P₀ x b hC
      exact (native_bishop_CR_local_square_integral_mono _ x hrb hI).trans (hEn.1 w' hpos (by omega))
    have hData := native_bishop_CR_actual_word_energy_gives_uniform_low_size_modulus
      (f n) x r B.domainRadius H hr hrR hH hn.2.2.1 (m-1) hE
    have hLow (e : NativeBishopCRAxis) :
        (∀ z∈closedBall x r,‖fderiv ℝ (q n) z (nativeBishopCRWordDirection e)‖≤G) ∧
        ∀ z y : P,z∈closedBall x r→y∈closedBall x r→
        ‖fderiv ℝ (q n) z (nativeBishopCRWordDirection e)-
          fderiv ℝ (q n) y (nativeBishopCRWordDirection e)‖≤L*Real.sqrt (dist z y) :=
      hData (e::w) (by simp) (by dsimp [m]; omega)
    have hS := hLow 0
    have hT := hLow 1
    simp only [native_bishop_CR_word_direction_zero] at hS
    simp only [native_bishop_CR_word_direction_one] at hT
    refine ⟨(hq.fderiv_of_isOpen (m:=∞) isOpen_ball (by simp)).continuousOn.mono hIn,?_,?_⟩
    · intro z hz
      refine ⟨((hq z (hIn hz)).contDiffAt (isOpen_ball.mem_nhds (hIn hz))).differentiableAt (by simp),
        (native_bishop_CR_actual_operator_norm_pair_columns _).trans ?_⟩
      exact (add_le_add (hS.1 z hz) (hT.1 z hz)).trans_eq (by ring)
    · intro z y hz hy
      refine (native_bishop_CR_actual_operator_norm_pair_columns _).trans ?_
      simp only [sub_apply]
      exact (add_le_add (hS.2 z y hz hy) (hT.2 z y hz hy)).trans_eq (by ring)
  obtain ⟨hC₁,hLim⟩ := native_bishop_CR_all_actual_operator_convergence_on_smaller
    x r q q₀ (2*G) (2*L) hC₀ hLate
  refine ⟨r,hr,hC₁,?_⟩
  intro e
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let d := nativeBishopCRWordDirection e
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hLim (r/2) (half_lt_self hr)) ε hε]
    with n hn z hz
  have h := hn z hz
  change dist (fderiv ℝ q₀ z d) (fderiv ℝ (q n) z d)<ε
  rw [dist_eq_norm,←sub_apply]
  exact (((fderiv ℝ q₀ z-fderiv ℝ (q n) z).le_opNorm_of_le
    (native_bishop_CR_word_direction_norm_le e)).trans_eq (mul_one _)).trans_lt (by
      rwa [dist_eq_norm] at h)

theorem NativeBishopActualSmallSignedCRWindow.actual_same_chart_limit_smooth_at_center
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    ContDiffAt ℝ ∞ (fun z=>W.chart ((g z).1,W.v z)) x := by
  let f := fun n z=>W.chart (a n z,u n z)
  let f₀ := fun z=>W.chart ((g z).1,W.v z)
  have hConv (w : NativeBishopCRWord) : ∃ b : ℝ,0<b ∧
      TendstoUniformlyOn (fun n=>nativeBishopCRWordJet (f n) w) (nativeBishopCRWordJet f₀ w)
        atTop (closedBall x b) := by
    induction w with
    | nil => exact ⟨B.domainRadius,B.domain_pos,B.coordinate_C0⟩
    | cons e w h =>
      obtain ⟨r,hr,_,hChild⟩ := B.actual_same_word_limit_gains_C1_and_children hη w h
      exact ⟨r/2,half_pos hr,hChild e⟩
  apply native_bishop_CR_all_words_C1_near_center_imply_true_smooth_at f₀ x
  intro w
  obtain ⟨r,hr,hC,_⟩ := B.actual_same_word_limit_gains_C1_and_children hη w (hConv w)
  exact ⟨r,hr,hC⟩

#print axioms NativeBishopActualSmallSignedCRWindow.actual_same_word_limit_gains_C1_and_children
#print axioms NativeBishopActualSmallSignedCRWindow.actual_same_chart_limit_smooth_at_center
end CannasHarness.Smooth.Ch11HoferNativeBubble
