import CannasHarness.Chapter11HoferNativeBishopNormingFunctionalJetHolder

/-! The rectangular line estimate applies to the original local
jet because a genuine smooth cutoff is identically one on a
buffer around the entire tested square. Test norms do not change
the original vector derivative or its mixed derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Metric Filter Function MeasureTheory
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem native_bishop_CR_true_local_norm_holder_of_column_energies
    (q : P→F) (p : P) (γ R H T : ℝ) (hγ : 0<γ) (hγR : γ<R)
    (hq : ContDiffOn ℝ ∞ q (ball p R)) (hH : 0≤H) (hT : 0≤T)
    (hS : nativeBishopCRLocalSquareIntegral (nativeBishopCRJet q domainS) p γ≤H)
    (hDt : nativeBishopCRLocalSquareIntegral (nativeBishopCRJet q domainT) p γ≤H)
    (hMix : nativeBishopCRLocalSquareIntegral (nativeBishopCRSecondJet q domainS domainT) p γ≤T)
    (z w : P) (hz : z∈closedBall p γ) (hw : w∈closedBall p γ) :
    ‖q z-q w‖≤(2*Real.sqrt (nativeHoferCRJetEnergyBudget γ H T))*Real.sqrt (dist z w) := by
  let r := (γ+R)/2
  have hγr : γ<r := by dsimp [r]; linarith
  have hrR : r<R := by dsimp [r]; linarith
  obtain ⟨χ,D,hχ⟩ := native_bishop_CR_interior_smooth_cut_exists p r R (hγ.trans hγr) hrR
  let v := fun y=>χ y • q y
  have hv : ContDiff ℝ ∞ v := native_bishop_CR_interior_cutoff_extension χ q isOpen_ball hχ.smooth hq hχ.support
  have hV : EqOn v q (ball p r) := by
    intro y hy
    change χ y • q y=q y
    rw [hχ.plateau hy,one_smul]
  have hQ (e : P) : EqOn (nativeBishopCRJet v e) (nativeBishopCRJet q e) (ball p r) := by
    intro y hy
    have hY := ball_subset_ball hrR.le hy
    have hqd := ((hq y hY).contDiffAt (isOpen_ball.mem_nhds hY)).differentiableAt (by simp)
    have hEv : v =ᶠ[𝓝 y] q := by
      filter_upwards [isOpen_ball.mem_nhds hy] with t ht
      exact hV ht
    exact congrArg (fun L : P→L[ℝ]F=>L e) (hqd.hasFDerivAt.congr_of_eventuallyEq hEv).fderiv
  have hHess (e w : P) : EqOn (nativeBishopCRSecondJet v e w) (nativeBishopCRSecondJet q e w) (ball p r) := by
    intro y hy
    have hY := ball_subset_ball hrR.le hy
    have hS₁ := native_bishop_actual_CR_jet_smoothOn isOpen_ball hq e
    have hqd := ((hS₁ y hY).contDiffAt (isOpen_ball.mem_nhds hY)).differentiableAt (by simp)
    have hEv : nativeBishopCRJet v e =ᶠ[𝓝 y] nativeBishopCRJet q e := by
      filter_upwards [isOpen_ball.mem_nhds hy] with t ht
      exact hQ e ht
    exact congrArg (fun L : P→L[ℝ]F=>L w) (hqd.hasFDerivAt.congr_of_eventuallyEq hEv).fderiv
  have hInt (f g : P→F) (he : EqOn f g (ball p r)) :
      nativeBishopCRLocalSquareIntegral f p γ=nativeBishopCRLocalSquareIntegral g p γ := by
    unfold nativeBishopCRLocalSquareIntegral
    exact setIntegral_congr_fun measurableSet_ball (fun y hy=>by rw [he (ball_subset_ball hγr.le hy)])
  have hmod := native_bishop_CR_global_true_norm_holder_of_column_energies v hv p γ H T hγ hH hT
    ((hInt _ _ (hQ domainS)).trans_le hS) ((hInt _ _ (hQ domainT)).trans_le hDt)
      ((hInt _ _ (hHess domainS domainT)).trans_le hMix) z w hz hw
  rw [hV (closedBall_subset_ball hγr hz),hV (closedBall_subset_ball hγr hw)] at hmod
  exact hmod

theorem native_bishop_CR_actual_operator_norm_pair_columns (D : P→L[ℝ]F) :
    ‖D‖≤‖D domainS‖+‖D domainT‖ := by
  apply ContinuousLinearMap.opNorm_le_bound D (by positivity)
  intro z
  have hZ : z.1 • domainS+z.2 • domainT=z := by
    ext <;> simp [domainS,domainT]
  calc
    ‖D z‖=‖z.1 • D domainS+z.2 • D domainT‖ := by rw [←D.map_smul,←D.map_smul,←D.map_add,hZ]
    _≤‖z.1‖*‖D domainS‖+‖z.2‖*‖D domainT‖ := by
      simpa only [norm_smul] using norm_add_le (z.1 • D domainS) (z.2 • D domainT)
    _≤‖z‖*‖D domainS‖+‖z‖*‖D domainT‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le z) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (norm_snd_le z) (norm_nonneg _))
    _=(‖D domainS‖+‖D domainT‖)*‖z‖ := by ring

#print axioms native_bishop_CR_true_local_norm_holder_of_column_energies
#print axioms native_bishop_CR_actual_operator_norm_pair_columns
end CannasHarness.Smooth.Ch11HoferNativeBubble
