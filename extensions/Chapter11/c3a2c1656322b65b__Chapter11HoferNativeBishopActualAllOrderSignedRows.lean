import CannasHarness.Chapter11HoferNativeBishopActualWordForceSum

/-! The genuine signed original local equation differentiates in
every ordered coordinate word, with the explicit finite source
sum. All geometry stays on the same actual target chart and open
source. This proves a precise differentiated equation, not yet
regularity of an extracted limit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem native_bishop_CR_actual_signed_word_equation_on
    (A : F→F→L[ℝ]F) (f : P→F) {U : Set P} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hA : ∀ z∈U,ContDiffAt ℝ ∞ A (f z))
    (hEq : ∀ z∈U,fderiv ℝ f z domainT=A (f z) (fderiv ℝ f z domainS))
    (w : NativeBishopCRWord) :
    ∀ z∈U,fderiv ℝ (nativeBishopCRWordJet f w) z domainT-
      A (f z) (fderiv ℝ (nativeBishopCRWordJet f w) z domainS)=nativeBishopCRWordForce A f w z := by
  induction w with
  | nil =>
    intro z hz
    exact sub_eq_zero.mpr (hEq z hz)
  | cons e w hw =>
    intro z hz
    let q := nativeBishopCRWordJet f w
    let C := A∘f
    let F₀ := nativeBishopCRWordForce A f w
    let d := nativeBishopCRWordDirection e
    have hq : ContDiffAt ℝ ∞ q z :=
      ((native_bishop_CR_word_jet_smooth_on f hU hf w) z hz).contDiffAt (hU.mem_nhds hz)
    have hfs := (hf z hz).contDiffAt (hU.mem_nhds hz)
    have hc := ((hA z hz).differentiableAt (by simp)).hasFDerivAt.comp z
      (hfs.differentiableAt (by simp)).hasFDerivAt
    have hF := native_bishop_CR_actual_force_sum_directional_derivative A f
      (nativeBishopCRWordForceTerms w) z e (hA z hz) hfs
    have hOld : nativeBishopCRJet q domainT =ᶠ[𝓝 z]
        fun y=>C y (nativeBishopCRJet q domainS y)+F₀ y := by
      filter_upwards [hU.mem_nhds hz] with y hy
      change fderiv ℝ q y domainT=A (f y) (fderiv ℝ q y domainS)+F₀ y
      exact (sub_eq_iff_eq_add.mp (hw y hy)).trans (add_comm _ _)
    have h := native_bishop_CR_signed_inhomogeneous_jet C q F₀ z d
      hq hc.differentiableAt hF.1 hOld
    change fderiv ℝ (nativeBishopCRWordJet f (e::w)) z domainT-
      A (f z) (fderiv ℝ (nativeBishopCRWordJet f (e::w)) z domainS)=
      fderiv ℝ (A∘f) z d (fderiv ℝ q z domainS)+fderiv ℝ F₀ z d at h
    rw [hc.fderiv,ContinuousLinearMap.comp_apply] at h
    rw [h]
    change fderiv ℝ A (f z) (fderiv ℝ f z d) (fderiv ℝ q z domainS)+
      fderiv ℝ (nativeBishopCRForceSum A f (nativeBishopCRWordForceTerms w)) z d=
      (NativeBishopCRForceTerm.operatorTerm e w).eval A f z+
        nativeBishopCRForceSum A f ((nativeBishopCRWordForceTerms w).flatMap (fun t=>t.variationTerms e)) z
    rw [hF.2,NativeBishopCRForceTerm.eval_operatorTerm]

theorem NativeBishopActualSmallSignedCRWindow.same_actual_all_order_signed_rows
    {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η) :
    let A := nativeBishopActualChartCylindricalJ α X J W.chart
    let f := fun n y=>W.chart (a n y,u n y)
    ∀ᶠ n in atTop,∀ w : NativeBishopCRWord,
      let q := nativeBishopCRWordJet (f n) w
      ContDiffOn ℝ ∞ q (ball x B.domainRadius) ∧
      ∀ z∈ball x B.domainRadius,fderiv ℝ q z domainT-A (f n z) (fderiv ℝ q z domainS)=
        nativeBishopCRWordForce A (f n) w z := by
  intro A f
  filter_upwards [B.same_actual_rows] with n hn
  intro w q
  have hA (z : P) (hz : z∈ball x B.domainRadius) : ContDiffAt ℝ ∞ A (f n z) := by
    have hY := B.target_actual (closedBall_subset_closedBall (half_le_self B.target_pos.le)
      (hn.2.1 z (ball_subset_closedBall hz)).2)
    exact (B.coefficient_smooth _ hY).contDiffAt
      (((nativeHoferTargetExit (E:=E) (W.v x)).trans W.chart).open_target.mem_nhds hY)
  exact ⟨native_bishop_CR_word_jet_smooth_on (f n) isOpen_ball hn.2.2.1 w,
    native_bishop_CR_actual_signed_word_equation_on A (f n) isOpen_ball hn.2.2.1 hA
      (fun z hz=>(hn.2.2.2 z hz).2.1) w⟩

#print axioms native_bishop_CR_actual_signed_word_equation_on
#print axioms NativeBishopActualSmallSignedCRWindow.same_actual_all_order_signed_rows
end CannasHarness.Smooth.Ch11HoferNativeBubble
