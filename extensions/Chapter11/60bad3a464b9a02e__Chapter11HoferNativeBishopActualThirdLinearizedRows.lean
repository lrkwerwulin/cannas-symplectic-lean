import CannasHarness.Chapter11HoferNativeThirdSignedForceFormula

/-! Third actual signed linearization on the same original native
chart and original rows, with the true source including the original
coefficient derivative times the original s-direction third jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20200000
set_option synthInstance.maxHeartbeats 1290000
noncomputable section
open Set Filter Function Metric Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def nativeBishopCRThriceLinearizedForce
    (A : F→F→L[ℝ]F) (f : P→F) (e v w z : P) : F :=
  fderiv ℝ A (f z) (nativeBishopCRJet f w z)
      (nativeBishopCRThirdJet f e v domainS z)+nativeBishopCRTwiceForceVariation A f e v w z

theorem native_bishop_CR_actual_thrice_linearized
    (A : F→F→L[ℝ]F) (f : P→F) (z e v w : P)
    (hf : ContDiffAt ℝ ∞ f z) (hq : ContDiffAt ℝ ∞ (nativeBishopCRSecondJet f e v) z)
    (hA : ContDiffAt ℝ ∞ A (f z))
    (hSecond : ∀ᶠ y in 𝓝 z,fderiv ℝ (nativeBishopCRSecondJet f e v) y domainT-
      A (f y) (fderiv ℝ (nativeBishopCRSecondJet f e v) y domainS)=nativeBishopCRTwiceLinearizedForce A f e v y) :
    fderiv ℝ (nativeBishopCRThirdJet f e v w) z domainT-
      A (f z) (fderiv ℝ (nativeBishopCRThirdJet f e v w) z domainS)=
        nativeBishopCRThriceLinearizedForce A f e v w z := by
  have hV := native_bishop_CR_true_twice_force_variation A f z e v w hf hA
  have hCoef := (hA.differentiableAt (by simp)).hasFDerivAt.comp z
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hEq : nativeBishopCRJet (nativeBishopCRSecondJet f e v) domainT =ᶠ[𝓝 z]
      fun y=>A (f y) (nativeBishopCRJet (nativeBishopCRSecondJet f e v) domainS y)+
        nativeBishopCRTwiceLinearizedForce A f e v y := by
    filter_upwards [hSecond] with y hy
    have ht := sub_eq_iff_eq_add.mp hy
    change fderiv ℝ (nativeBishopCRSecondJet f e v) y domainT =
      A (f y) (fderiv ℝ (nativeBishopCRSecondJet f e v) y domainS)+
        nativeBishopCRTwiceLinearizedForce A f e v y
    rw [ht,add_comm]
  have h := native_bishop_CR_signed_inhomogeneous_jet (A∘f) (nativeBishopCRSecondJet f e v)
    (nativeBishopCRTwiceLinearizedForce A f e v) z w hq hCoef.differentiableAt hV.1 hEq
  change fderiv ℝ (nativeBishopCRThirdJet f e v w) z domainT-
    A (f z) (fderiv ℝ (nativeBishopCRThirdJet f e v w) z domainS)=
        fderiv ℝ (A∘f) z w (nativeBishopCRThirdJet f e v domainS z)+
          fderiv ℝ (nativeBishopCRTwiceLinearizedForce A f e v) z w at h
  rw [hCoef.fderiv,hV.2] at h
  exact h

theorem NativeBishopActualSmallSignedCRWindow.same_actual_thrice_linearized_rows
    {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η) :
    let A := nativeBishopActualChartCylindricalJ α X J W.chart
    let f := fun n y=>W.chart (a n y,u n y)
    ∀ᶠ n in atTop,∀ e v w : P,‖e‖≤1→
      ContDiffOn ℝ ∞ (nativeBishopCRThirdJet (f n) e v w) (ball x B.domainRadius) ∧
      ∀ z∈ball x B.domainRadius,
        fderiv ℝ (nativeBishopCRThirdJet (f n) e v w) z domainT-
          A (f n z) (fderiv ℝ (nativeBishopCRThirdJet (f n) e v w) z domainS)=
            nativeBishopCRThriceLinearizedForce A (f n) e v w z := by
  intro A f
  filter_upwards [B.same_actual_rows,B.same_actual_twice_linearized_rows] with n hn hSecond
  intro e v w he
  have hQ := (hSecond e v he).1
  refine ⟨native_bishop_actual_CR_jet_smoothOn isOpen_ball hQ w,?_⟩
  intro z hz
  have hY := B.target_actual (closedBall_subset_closedBall (half_le_self B.target_pos.le)
    (hn.2.1 z (ball_subset_closedBall hz)).2)
  have hA : ContDiffAt ℝ ∞ A (f n z) := (B.coefficient_smooth _ hY).contDiffAt
    (((nativeHoferTargetExit (E:=E) (W.v x)).trans W.chart).open_target.mem_nhds hY)
  exact native_bishop_CR_actual_thrice_linearized A (f n) z e v w
    ((hn.2.2.1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)) ((hQ z hz).contDiffAt (isOpen_ball.mem_nhds hz))
    hA (by filter_upwards [isOpen_ball.mem_nhds hz] with y hy; exact (hSecond e v he).2 y hy)

#print axioms native_bishop_CR_actual_thrice_linearized
#print axioms NativeBishopActualSmallSignedCRWindow.same_actual_thrice_linearized_rows
end CannasHarness.Smooth.Ch11HoferNativeBubble
