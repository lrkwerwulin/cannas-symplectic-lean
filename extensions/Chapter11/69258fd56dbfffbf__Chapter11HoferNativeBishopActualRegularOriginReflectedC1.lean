import CannasHarness.Chapter11HoferNativeBishopActualRegularOriginReflectedRows

/-! Use the actual compact target buffer for the two coefficient
derivative bounds, then the verified reflected elliptic/Ascoli chain
on the original late rows with the same fixed cylindrical coefficient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24500000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Filter Function Manifold Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "D" => W→L[ℝ]O
local notation "D₂L" => W→L[ℝ]D
local instance originCoefficientNorm : NormedAddCommGroup O := ContinuousLinearMap.toNormedAddCommGroup
local instance originCoefficientSpace : NormedSpace ℝ O := inferInstance
local instance originJacobianNorm : NormedAddCommGroup D := ContinuousLinearMap.toNormedAddCommGroup
local instance originJacobianSpace : NormedSpace ℝ D := inferInstance
local instance originSecondJacobianNorm : NormedAddCommGroup D₂L := ContinuousLinearMap.toNormedAddCommGroup
local instance originSecondJacobianSpace : NormedSpace ℝ D₂L := inferInstance

theorem native_bishop_actual_compact_reflected_target_side_bounds
    (C : W→O) (δ s : ℝ) (hδs : δ<s) (hC : ContDiffOn ℝ ∞ C (ball (0:W) s)) :
    ∃ M D₂ : NNReal,∀ b y,y∈ball (0:W) δ→
      ‖fderiv ℝ (nativeHoferCRTargetSide C b) y‖≤(M:ℝ) ∧
      ∀ w : W,‖fderiv ℝ (fderiv ℝ (nativeHoferCRTargetSide C b)) y w‖≤(D₂:ℝ)*‖w‖ := by
  let K := closedBall (0:W) δ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKS : K⊆ball (0:W) s := closedBall_subset_ball hδs
  have hCap (b : Bool) :
      ∃ a d : ℝ,∀ y∈K,‖fderiv ℝ (nativeHoferCRTargetSide C b) y‖≤a ∧
        ‖fderiv ℝ (fderiv ℝ (nativeHoferCRTargetSide C b)) y‖≤d := by
    let Cb := nativeHoferCRTargetSide C b
    have hCb : ContDiffOn ℝ 2 Cb (ball (0:W) s) :=
      native_hofer_CR_target_side_C2 C s b (hC.of_le
        (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤)))
    have hD₁ : ContDiffOn ℝ 1 (fderiv ℝ Cb) (ball (0:W) s) :=
      hCb.fderiv_of_isOpen isOpen_ball (by norm_num)
    have hD₂ : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ Cb)) (ball (0:W) s) :=
      hD₁.fderiv_of_isOpen isOpen_ball (by norm_num : (0:ℕ∞ω)+1≤1)
    obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn (hD₁.continuousOn.mono hKS)
    obtain ⟨d,hd⟩ := hK.exists_bound_of_continuousOn (hD₂.continuousOn.mono hKS)
    exact ⟨a,d,fun y hy=>⟨ha y hy,hd y hy⟩⟩
  obtain ⟨a₀,d₀,h₀⟩ := hCap false
  obtain ⟨a₁,d₁,h₁⟩ := hCap true
  let M : NNReal := ⟨max 0 (max a₀ a₁),le_max_left _ _⟩
  let D₂ : NNReal := ⟨max 0 (max d₀ d₁),le_max_left _ _⟩
  refine ⟨M,D₂,?_⟩
  intro b y hy
  have hY : y∈K := ball_subset_closedBall hy
  have hRaw : ‖fderiv ℝ (nativeHoferCRTargetSide C b) y‖≤(M:ℝ) ∧
      ‖fderiv ℝ (fderiv ℝ (nativeHoferCRTargetSide C b)) y‖≤(D₂:ℝ) := by
    cases b
    · exact ⟨((h₀ y hY).1.trans (le_max_left _ _)).trans (le_max_right _ _),
        ((h₀ y hY).2.trans (le_max_left _ _)).trans (le_max_right _ _)⟩
    · exact ⟨((h₁ y hY).1.trans (le_max_right _ _)).trans (le_max_right _ _),
        ((h₁ y hY).2.trans (le_max_right _ _)).trans (le_max_right _ _)⟩
  exact ⟨hRaw.1,fun w=>((fderiv ℝ (fderiv ℝ (nativeHoferCRTargetSide C b)) y).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right hRaw.2 (norm_nonneg _))⟩

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}
namespace NativeBishopActualRegularOriginWindow

theorem actual_true_origin_reflected_C1_subsequence
    (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w) :
    ∃ R>0, R<B.R ∧ ∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g : P→W) (Dg : P→P→L[ℝ]W),
      NativeHoferCRFixedWindowC1Limit (0:P) (R/128) (closedBall (0:W) B.δ) B.speed.toNNReal
        (fun n=>nativeHoferEvenOddExtension (B.originCoordinates (n+n₀))) ψ g Dg ∧
      (∀ z∈closedBall (0:P) (R/128),z.1=0→(g z).2=0) ∧
      ∀ z∈ball (0:P) (R/128),fderiv ℝ g z domainT=
        nativeHoferCRSharedReflectedCoefficient B.originCoefficient g z (fderiv ℝ g z domainS) := by
  let C := B.originCoefficient
  let N := B.speed.toNNReal
  have hN : (N:ℝ)=B.speed := Real.coe_toNNReal _ B.speed_pos.le
  have hC : ContDiffOn ℝ ∞ C (ball (0:W) B.δ) :=
    B.operator_smooth.mono (ball_subset_ball B.δ_lt.le)
  have hStd : ∀ w∈ball (0:W) B.δ,w.2=0→C w=nativeHoferBoundaryStandardJ :=
    fun w hw=>B.operator_real w (ball_subset_ball B.δ_lt.le hw)
  obtain ⟨M,D₂,hTarget⟩ := native_bishop_actual_compact_reflected_target_side_bounds
    C B.δ B.s B.δ_lt B.operator_smooth
  let κ := (M:ℝ)*(N:ℝ)
  have hκ : 0≤κ := by dsimp [κ]; positivity
  let R := min (B.R/2) ((1/4:ℝ)/(κ+1))
  have hR : 0<R := lt_min (half_pos B.R_pos) (div_pos (by norm_num) (by positivity))
  have hRB : R<B.R := (min_le_left _ _).trans_lt (half_lt_self B.R_pos)
  have hSize : (M:ℝ)*(N:ℝ)*R≤(1/4:ℝ) := by
    change κ*R≤_
    calc
      κ*R≤κ*((1/4:ℝ)/(κ+1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hκ
      _≤(κ+1)*((1/4:ℝ)/(κ+1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _=1/4 := by field_simp
  have hWin : ball (0:P) R⊆ball (0:P) B.R := ball_subset_ball hRB.le
  have hSmall : closedBall (0:P) (R/128)⊆ball (0:P) R := closedBall_subset_ball (by linarith)
  obtain ⟨n₀,hLate⟩ := eventually_atTop.mp (B.eventual_actual_true_origin_reflection hr hX hJ hJJ)
  let v := fun n=>B.originCoordinates (n+n₀)
  let f := fun n=>nativeHoferEvenOddExtension (v n)
  have hEach (n : ℕ) : B.ActualReflectedRow (n+n₀) := hLate _ (Nat.le_add_left _ _)
  have hGrad (n : ℕ) (z : P) (hz : z∈ball (0:P) R) : ‖fderiv ℝ (f n) z‖≤(N:ℝ) :=
    hN.symm ▸ (hEach n).grad z (hWin hz)
  have hEquation (n : ℕ) (z : P) (hz : z∈ball (0:P) R) :
      fderiv ℝ (f n) z domainT=nativeHoferCRSharedReflectedCoefficient C (v n) z
        (fderiv ℝ (f n) z domainS) := (hEach n).equation z (hWin hz)
  obtain ⟨ψ,g,Dg,hG⟩ := actual_native_hofer_CR_pointwise_family_chart_bound_C1_extraction
    (0:P) rfl R hR (fun _=>C) v isOpen_ball hWin B.δ (fun _=>hC) (fun _=>hStd)
    (fun n=>(hEach n).trace) (fun n=>(hEach n).smooth) (fun n=>(hEach n).range)
    M N D₂ hSize hGrad (fun _=>hTarget) hEquation
  have hK : closedBall (0:W) B.δ⊆ball (0:W) B.s := closedBall_subset_ball B.δ_lt
  have hImages (n : ℕ) : MapsTo (f n) (closedBall (0:P) (R/128)) (closedBall (0:W) B.δ) :=
    fun z hz=>ball_subset_closedBall ((hEach n).range (hWin (hSmall hz)))
  have hSmall₂ : ball (0:P) (R/128)⊆ball (0:P) R :=
    ball_subset_closedBall.trans hSmall
  have hTrace := (hG.actual_reflection_and_real_trace rfl
    (fun n z hz=> (hEach n).trace z (hWin (hSmall hz)))).1
  have hEq := hG.original_CR_of_fixed_target_coefficient rfl hImages C isOpen_ball hK
    B.operator_smooth.continuousOn (fun n z hz=>hEquation n z (hSmall₂ hz))
  exact ⟨R,hR,hRB,n₀,ψ,g,Dg,hG,hTrace,hEq⟩

end NativeBishopActualRegularOriginWindow
#print axioms native_bishop_actual_compact_reflected_target_side_bounds
#print axioms NativeBishopActualRegularOriginWindow.actual_true_origin_reflected_C1_subsequence
end CannasHarness.Smooth.Ch11HoferNativeBubble
