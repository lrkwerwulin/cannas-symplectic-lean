import CannasHarness.Chapter11HoferNativeBishopSameAffineSmallSignedWindow

/-! Linearize the actual signed interior equation, without replacing
the original row or its nonconstant operator by a constant one. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def nativeBishopCRJet (f : P→F) (e : P) (z : P) : F := fderiv ℝ f z e

def nativeBishopCRLinearizedForce (A : F→F→L[ℝ]F) (f : P→F) (e z : P) : F :=
  fderiv ℝ A (f z) (fderiv ℝ f z e) (fderiv ℝ f z domainS)

theorem native_bishop_actual_CR_jet_derivative {f : P→F} {z : P}
    (hf : ContDiffAt ℝ ∞ f z) (e : P) :
    HasFDerivAt (nativeBishopCRJet f e)
      ((ContinuousLinearMap.apply ℝ F e).comp (fderiv ℝ (fderiv ℝ f) z)) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m:=1) (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ F e).hasFDerivAt.comp z hd.hasFDerivAt

theorem native_bishop_actual_CR_jet_smoothOn {f : P→F} {U : Set P}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (e : P) :
    ContDiffOn ℝ ∞ (nativeBishopCRJet f e) U := by
  intro z hz
  have hf₁ : ContDiffAt ℝ ∞ (fderiv ℝ f) z :=
    ((hf z hz).contDiffAt (hU.mem_nhds hz)).fderiv_right (by simp)
  exact ((ContinuousLinearMap.apply ℝ F e).contDiff.contDiffAt.comp z hf₁).contDiffWithinAt

theorem native_bishop_actual_CR_linearized_signed
    (A : F→F→L[ℝ]F) (f : P→F) {z : P} (e : P)
    (hf : ContDiffAt ℝ ∞ f z) (hA : DifferentiableAt ℝ A (f z))
    (hCR : nativeBishopCRJet f domainT =ᶠ[𝓝 z]
      fun y=>A (f y) (nativeBishopCRJet f domainS y)) :
    fderiv ℝ (nativeBishopCRJet f e) z domainT -
      A (f z) (fderiv ℝ (nativeBishopCRJet f e) z domainS)
        = nativeBishopCRLinearizedForce A f e z := by
  have hfD := (hf.differentiableAt (by simp)).hasFDerivAt
  have hAF := hA.hasFDerivAt.comp z hfD
  have hS := native_bishop_actual_CR_jet_derivative hf domainS
  have hT := (hAF.clm_apply hS).congr_of_eventuallyEq hCR
  have he := native_bishop_actual_CR_jet_derivative hf e
  have hSym : IsSymmSndFDerivAt ℝ f z := hf.isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  rw [he.fderiv]
  change fderiv ℝ (fderiv ℝ f) z domainT e -
    A (f z) (fderiv ℝ (fderiv ℝ f) z domainS e) = _
  rw [hSym.eq domainT e,hSym.eq domainS e]
  have hTe := congrArg (fun L : P→L[ℝ]F=>L e)
    ((native_bishop_actual_CR_jet_derivative hf domainT).fderiv.symm.trans hT.fderiv)
  change fderiv ℝ (fderiv ℝ f) z e domainT =
    A (f z) (fderiv ℝ (fderiv ℝ f) z e domainS)+nativeBishopCRLinearizedForce A f e z at hTe
  rw [hTe,add_sub_cancel_left]

theorem native_bishop_actual_CR_linearized_force_norm
    (A : F→F→L[ℝ]F) (f : P→F) (e z : P) (M G : ℝ) (hM : 0≤M)
    (he : ‖e‖≤1) (hG : ‖fderiv ℝ f z‖≤G) (hA : ‖fderiv ℝ A (f z)‖≤M) :
    ‖nativeBishopCRLinearizedForce A f e z‖≤M*G^2 := by
  let B := fderiv ℝ A (f z)
  let L := fderiv ℝ f z
  have hS : ‖domainS‖=1 := by norm_num [domainS,Prod.norm_mk]
  have hG₀ : 0≤G := (norm_nonneg _).trans hG
  have hp : ‖L e‖≤G :=
    (L.le_opNorm e).trans ((mul_le_mul hG he (norm_nonneg _) hG₀).trans (by simp))
  have hs : ‖L domainS‖≤G := (L.le_opNorm _).trans (by rw [hS,mul_one]; exact hG)
  have hB : ‖B (L e)‖≤M*G := (B.le_opNorm _).trans (mul_le_mul hA hp (norm_nonneg _) hM)
  change ‖B (L e) (L domainS)‖≤_
  calc
    _ ≤ ‖B (L e)‖*‖L domainS‖ := (B (L e)).le_opNorm _
    _ ≤ (M*G)*G := mul_le_mul hB hs (norm_nonneg _) (mul_nonneg hM hG₀)
    _ = M*G^2 := by ring

theorem NativeBishopActualSmallSignedCRWindow.same_actual_linearized_rows
    {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η) :
    let A := nativeBishopActualChartCylindricalJ α X J W.chart
    let D := (ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection
    let f := fun n q=>W.chart (a n q,u n q)
    ∀ᶠ n in atTop,∀ e : P,‖e‖≤1→
      ContDiffOn ℝ ∞ (nativeBishopCRJet (f n) e) (ball x B.domainRadius) ∧
      ∀ z∈ball x B.domainRadius,
        fderiv ℝ (nativeBishopCRJet (f n) e) z domainT -
          A (f n z) (fderiv ℝ (nativeBishopCRJet (f n) e) z domainS)
            = nativeBishopCRLinearizedForce A (f n) e z ∧
        ‖nativeBishopCRLinearizedForce A (f n) e z‖≤B.coeffOneCap*(‖D‖*4)^2 := by
  intro A D f
  filter_upwards [B.same_actual_rows] with n hn
  intro e he
  refine ⟨native_bishop_actual_CR_jet_smoothOn isOpen_ball hn.2.2.1 e,?_⟩
  intro z hz
  have hY := (hn.2.1 z (ball_subset_closedBall hz)).2
  have hY' := closedBall_subset_closedBall (half_le_self B.target_pos.le) hY
  have hT := B.target_actual hY'
  have hA : DifferentiableAt ℝ A (f n z) :=
    ((B.coefficient_smooth _ hT).contDiffAt
      (((nativeHoferTargetExit (E:=E) (W.v x)).trans W.chart).open_target.mem_nhds hT)).differentiableAt (by simp)
  have hf : ContDiffAt ℝ ∞ (f n) z := (hn.2.2.1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)
  have hCR : nativeBishopCRJet (f n) domainT =ᶠ[𝓝 z]
      fun q=>A (f n q) (nativeBishopCRJet (f n) domainS q) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact (hn.2.2.2 y hy).2.1
  exact ⟨native_bishop_actual_CR_linearized_signed A (f n) e hf hA hCR,
    native_bishop_actual_CR_linearized_force_norm A (f n) e z B.coeffOneCap (‖D‖*4)
      B.coeffOne_nonneg he (hn.2.2.2 z hz).1 (B.uniform_target_coeff _ hY').2.1⟩

#print axioms native_bishop_actual_CR_linearized_signed
#print axioms native_bishop_actual_CR_linearized_force_norm
#print axioms NativeBishopActualSmallSignedCRWindow.same_actual_linearized_rows
end CannasHarness.Smooth.Ch11HoferNativeBubble
