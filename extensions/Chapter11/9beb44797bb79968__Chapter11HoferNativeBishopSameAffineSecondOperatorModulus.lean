import CannasHarness.Chapter11HoferNativeBishopSameAffineHessianHolder

/-! The four actual ordered axis jets are exactly evaluations of
the true second Fréchet derivative. Their uniform controls give
the actual operator-valued Hessian controls, not an independent
matrix field or a separately selected sequence. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19800000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Filter Function Metric Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem native_bishop_CR_actual_second_fderiv_eval
    (f : P→F) (z e v : P) (hf : DifferentiableAt ℝ (fderiv ℝ f) z) :
    fderiv ℝ (fderiv ℝ f) z v e=nativeBishopCRSecondJet f e v z := by
  have hC : HasFDerivAt (nativeBishopCRJet f e)
      ((ContinuousLinearMap.apply ℝ F e).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ F e).hasFDerivAt.comp z hf.hasFDerivAt
  change fderiv ℝ (fderiv ℝ f) z v e=fderiv ℝ (nativeBishopCRJet f e) z v
  rw [hC.fderiv]
  rfl

theorem native_bishop_CR_second_operator_norm_four_columns (D : P→L[ℝ](P→L[ℝ]F)) :
    ‖D‖≤(‖D domainS domainS‖+‖D domainS domainT‖)+(‖D domainT domainS‖+‖D domainT domainT‖) :=
  (native_bishop_CR_actual_operator_norm_pair_columns D).trans
    (add_le_add (native_bishop_CR_actual_operator_norm_pair_columns (D domainS))
      (native_bishop_CR_actual_operator_norm_pair_columns (D domainT)))

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W₀" => ℝ×E

theorem NativeBishopActualSmallSignedCRWindow.same_actual_second_operator_modulus
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ W₀)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    let f := fun n z=>W.chart (a n z,u n z)
    let r := B.domainRadius/512
    ∃ (G₂ L₂ : ℝ),0≤G₂ ∧ 0≤L₂ ∧
      ∀ᶠ n in atTop,
      let D := fderiv ℝ (f n)
      ContinuousOn (fderiv ℝ D) (closedBall x r) ∧
      (∀ z∈closedBall x r,DifferentiableAt ℝ D z ∧ ‖fderiv ℝ D z‖≤G₂) ∧
      ∀ z w : P,z∈closedBall x r→w∈closedBall x r→
        ‖fderiv ℝ D z-fderiv ℝ D w‖≤L₂*Real.sqrt (dist z w) := by
  intro f r
  have hrR : r<B.domainRadius := by dsimp [r]; linarith [B.domain_pos]
  have hSub : closedBall x r⊆ball x B.domainRadius := closedBall_subset_ball hrR
  obtain ⟨L,H,hL,hH,hJ⟩ := B.same_actual_hessian_holder_and_bound hη
  refine ⟨4*H,4*L,by positivity,by positivity,?_⟩
  filter_upwards [B.same_actual_rows,hJ] with n hn hJₙ
  intro D
  have hD : ContDiffOn ℝ ∞ D (ball x B.domainRadius) :=
    hn.2.2.1.fderiv_of_isOpen isOpen_ball (by simp)
  have hSm : ContinuousOn (fderiv ℝ D) (closedBall x r) :=
    (hD.fderiv_of_isOpen (m:=∞) isOpen_ball (by simp)).continuousOn.mono hSub
  have hDiff (z : P) (hz : z∈closedBall x r) : DifferentiableAt ℝ D z :=
    ((hD z (hSub hz)).contDiffAt (isOpen_ball.mem_nhds (hSub hz))).differentiableAt (by simp)
  have he₁ (e : P) (he : e=domainS ∨ e=domainT) : ‖e‖≤1 := by
    rcases he with rfl|rfl
    · exact native_bishop_CR_euclidean_axis_norms.1.le
    · exact native_bishop_CR_euclidean_axis_norms.2.le
  have hs : domainS=domainS ∨ domainS=domainT := Or.inl rfl
  have ht : domainT=domainS ∨ domainT=domainT := Or.inr rfl
  have hC (v e z : P) (hv : v=domainS ∨ v=domainT) (he : e=domainS ∨ e=domainT)
      (hz : z∈closedBall x r) : ‖fderiv ℝ D z v e‖≤H := by
    rw [native_bishop_CR_actual_second_fderiv_eval (f n) z e v (hDiff z hz)]
    exact (hJₙ e v (he₁ e he) hv).1 z hz
  have hM (v e z w : P) (hv : v=domainS ∨ v=domainT) (he : e=domainS ∨ e=domainT)
      (hz : z∈closedBall x r) (hw : w∈closedBall x r) :
      ‖(fderiv ℝ D z-fderiv ℝ D w) v e‖≤L*Real.sqrt (dist z w) := by
    simp only [sub_apply]
    rw [native_bishop_CR_actual_second_fderiv_eval (f n) z e v (hDiff z hz),
      native_bishop_CR_actual_second_fderiv_eval (f n) w e v (hDiff w hw)]
    exact (hJₙ e v (he₁ e he) hv).2 z w hz hw
  refine ⟨hSm,?_,?_⟩
  · intro z hz
    refine ⟨hDiff z hz,(native_bishop_CR_second_operator_norm_four_columns _).trans ?_⟩
    exact (add_le_add (add_le_add (hC _ _ _ hs hs hz) (hC _ _ _ hs ht hz))
      (add_le_add (hC _ _ _ ht hs hz) (hC _ _ _ ht ht hz))).trans_eq (by ring)
  · intro z w hz hw
    refine (native_bishop_CR_second_operator_norm_four_columns _).trans ?_
    exact (add_le_add (add_le_add (hM _ _ _ _ hs hs hz hw) (hM _ _ _ _ hs ht hz hw))
      (add_le_add (hM _ _ _ _ ht hs hz hw) (hM _ _ _ _ ht ht hz hw))).trans_eq (by ring)

#print axioms native_bishop_CR_actual_second_fderiv_eval
#print axioms native_bishop_CR_second_operator_norm_four_columns
#print axioms NativeBishopActualSmallSignedCRWindow.same_actual_second_operator_modulus
end CannasHarness.Smooth.Ch11HoferNativeBubble
