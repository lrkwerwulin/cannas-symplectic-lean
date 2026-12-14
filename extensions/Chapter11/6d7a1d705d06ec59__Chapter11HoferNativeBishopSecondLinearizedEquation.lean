import CannasHarness.Chapter11HoferNativeBishopSameAffineInteriorHessian

/-! The second differentiated signed CR equation uses the same
actual chart coefficient and the genuine second target derivative.
All four force terms are established by the Fréchet product rule. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1180000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def nativeBishopCRSecondJet (f : P→F) (e v : P) : P→F :=
  nativeBishopCRJet (nativeBishopCRJet f e) v

def nativeBishopCRTwiceLinearizedForce (A : F→F→L[ℝ]F) (f : P→F) (e v z : P) : F :=
  let D := fderiv ℝ A (f z)
  let q := fun d=>nativeBishopCRJet f d z
  D (q v) (nativeBishopCRSecondJet f e domainS z) +
    iteratedFDeriv ℝ 2 A (f z) ![q v,q e] (q domainS) +
    D (nativeBishopCRSecondJet f e v z) (q domainS) +
    D (q e) (nativeBishopCRSecondJet f domainS v z)

theorem native_bishop_CR_signed_inhomogeneous_jet
    (C : P→F→L[ℝ]F) (q F₀ : P→F) (z v : P)
    (hq : ContDiffAt ℝ ∞ q z) (hC : DifferentiableAt ℝ C z) (hF : DifferentiableAt ℝ F₀ z)
    (hCR : nativeBishopCRJet q domainT =ᶠ[𝓝 z]
      fun y=>C y (nativeBishopCRJet q domainS y)+F₀ y) :
    fderiv ℝ (nativeBishopCRJet q v) z domainT-
      C z (fderiv ℝ (nativeBishopCRJet q v) z domainS)=
        fderiv ℝ C z v (nativeBishopCRJet q domainS z)+fderiv ℝ F₀ z v := by
  have hS := native_bishop_actual_CR_jet_derivative hq domainS
  have hT := ((hC.hasFDerivAt.clm_apply hS).add hF.hasFDerivAt).congr_of_eventuallyEq hCR
  have hdv := native_bishop_actual_CR_jet_derivative hq v
  have hSym : IsSymmSndFDerivAt ℝ q z := hq.isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  rw [hdv.fderiv]
  change fderiv ℝ (fderiv ℝ q) z domainT v -
    C z (fderiv ℝ (fderiv ℝ q) z domainS v) = _
  rw [hSym.eq domainT v,hSym.eq domainS v]
  have ht := congrArg (fun L : P→L[ℝ]F=>L v)
    ((native_bishop_actual_CR_jet_derivative hq domainT).fderiv.symm.trans hT.fderiv)
  change fderiv ℝ (fderiv ℝ q) z v domainT=
    C z (fderiv ℝ (fderiv ℝ q) z v domainS)+
      fderiv ℝ C z v (nativeBishopCRJet q domainS z)+fderiv ℝ F₀ z v at ht
  rw [ht]
  abel

theorem native_bishop_CR_true_first_force_derivative
    (A : F→F→L[ℝ]F) (f : P→F) (z e v : P)
    (hf : ContDiffAt ℝ ∞ f z) (hA : ContDiffAt ℝ ∞ A (f z)) :
    DifferentiableAt ℝ (nativeBishopCRLinearizedForce A f e) z ∧
    fderiv ℝ (nativeBishopCRLinearizedForce A f e) z v=
      iteratedFDeriv ℝ 2 A (f z) ![nativeBishopCRJet f v z,nativeBishopCRJet f e z]
        (nativeBishopCRJet f domainS z) +
      fderiv ℝ A (f z) (nativeBishopCRSecondJet f e v z) (nativeBishopCRJet f domainS z) +
      fderiv ℝ A (f z) (nativeBishopCRJet f e z) (nativeBishopCRSecondJet f domainS v z) := by
  have hdA : DifferentiableAt ℝ (fderiv ℝ A) (f z) :=
    (hA.fderiv_right (m:=1) (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))).differentiableAt one_ne_zero
  have hDf : HasFDerivAt f (fderiv ℝ f z) z := (hf.differentiableAt (by simp)).hasFDerivAt
  have hComp : HasFDerivAt (fderiv ℝ A∘f) ((fderiv ℝ (fderiv ℝ A) (f z)).comp (fderiv ℝ f z)) z :=
    HasFDerivAt.comp z (f:=f) (g:=fderiv ℝ A) hdA.hasFDerivAt hDf
  have hApply := (hComp.clm_apply (native_bishop_actual_CR_jet_derivative hf e)).clm_apply
    (native_bishop_actual_CR_jet_derivative hf domainS)
  change HasFDerivAt (nativeBishopCRLinearizedForce A f e) _ z at hApply
  refine ⟨hApply.differentiableAt,?_⟩
  rw [hApply.fderiv,iteratedFDeriv_two_apply]
  simp only [nativeBishopCRSecondJet,nativeBishopCRJet]
  rw [(native_bishop_actual_CR_jet_derivative hf e).fderiv,
    (native_bishop_actual_CR_jet_derivative hf domainS).fderiv]
  simp
  abel

theorem native_bishop_CR_actual_twice_linearized
    (A : F→F→L[ℝ]F) (f : P→F) (z e v : P)
    (hf : ContDiffAt ℝ ∞ f z) (hq : ContDiffAt ℝ ∞ (nativeBishopCRJet f e) z)
    (hA : ContDiffAt ℝ ∞ A (f z))
    (hLinear : ∀ᶠ y in 𝓝 z,fderiv ℝ (nativeBishopCRJet f e) y domainT-
      A (f y) (fderiv ℝ (nativeBishopCRJet f e) y domainS)=nativeBishopCRLinearizedForce A f e y) :
    fderiv ℝ (nativeBishopCRSecondJet f e v) z domainT-
      A (f z) (fderiv ℝ (nativeBishopCRSecondJet f e v) z domainS)=
        nativeBishopCRTwiceLinearizedForce A f e v z := by
  have hProd := native_bishop_CR_true_first_force_derivative A f z e v hf hA
  have hCoef := (hA.differentiableAt (by simp)).hasFDerivAt.comp z
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hLin : nativeBishopCRJet (nativeBishopCRJet f e) domainT =ᶠ[𝓝 z]
      fun y=>A (f y) (nativeBishopCRJet (nativeBishopCRJet f e) domainS y)+nativeBishopCRLinearizedForce A f e y := by
    filter_upwards [hLinear] with y hy
    have h := sub_eq_iff_eq_add.mp hy
    change fderiv ℝ (nativeBishopCRJet f e) y domainT =
      A (f y) (fderiv ℝ (nativeBishopCRJet f e) y domainS)+nativeBishopCRLinearizedForce A f e y
    rw [h,add_comm]
  have h := native_bishop_CR_signed_inhomogeneous_jet (A∘f) (nativeBishopCRJet f e)
    (nativeBishopCRLinearizedForce A f e) z v hq hCoef.differentiableAt hProd.1 hLin
  change fderiv ℝ (nativeBishopCRSecondJet f e v) z domainT-
    A (f z) (fderiv ℝ (nativeBishopCRSecondJet f e v) z domainS)=
        fderiv ℝ (A∘f) z v (nativeBishopCRSecondJet f e domainS z)+
          fderiv ℝ (nativeBishopCRLinearizedForce A f e) z v at h
  rw [hCoef.fderiv,hProd.2] at h
  rw [h]
  unfold nativeBishopCRTwiceLinearizedForce nativeBishopCRJet
  simp only [ContinuousLinearMap.comp_apply]
  abel

theorem NativeBishopActualSmallSignedCRWindow.same_actual_twice_linearized_rows
    {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η) :
    let A := nativeBishopActualChartCylindricalJ α X J W.chart
    let f := fun n q=>W.chart (a n q,u n q)
    ∀ᶠ n in atTop,∀ e v : P,‖e‖≤1→
      ContDiffOn ℝ ∞ (nativeBishopCRSecondJet (f n) e v) (ball x B.domainRadius) ∧
      ∀ z∈ball x B.domainRadius,
        fderiv ℝ (nativeBishopCRSecondJet (f n) e v) z domainT-
          A (f n z) (fderiv ℝ (nativeBishopCRSecondJet (f n) e v) z domainS)=
            nativeBishopCRTwiceLinearizedForce A (f n) e v z := by
  intro A f
  filter_upwards [B.same_actual_rows,B.same_actual_linearized_rows] with n hn hlin
  intro e v he
  have hQ := (hlin e he).1
  refine ⟨native_bishop_actual_CR_jet_smoothOn isOpen_ball hQ v,?_⟩
  intro z hz
  have hzY := B.target_actual (closedBall_subset_closedBall (half_le_self B.target_pos.le)
    (hn.2.1 z (ball_subset_closedBall hz)).2)
  have hA : ContDiffAt ℝ ∞ A (f n z) := (B.coefficient_smooth _ hzY).contDiffAt
    (((nativeHoferTargetExit (E:=E) (W.v x)).trans W.chart).open_target.mem_nhds hzY)
  exact native_bishop_CR_actual_twice_linearized A (f n) z e v
    ((hn.2.2.1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)) ((hQ z hz).contDiffAt (isOpen_ball.mem_nhds hz))
    hA (by filter_upwards [isOpen_ball.mem_nhds hz] with y hy; exact ((hlin e he).2 y hy).1)

#print axioms native_bishop_CR_true_first_force_derivative
#print axioms native_bishop_CR_actual_twice_linearized
#print axioms NativeBishopActualSmallSignedCRWindow.same_actual_twice_linearized_rows
end CannasHarness.Smooth.Ch11HoferNativeBubble
