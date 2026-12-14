import CannasHarness.Chapter11HoferNativeBishopSameAffineThirdEnergy
import CannasHarness.Chapter11HoferNativeCRJetCommonWindowModulus

/-! Apply the existing literal planar line-energy estimate to a
norming real functional, so the resulting norm modulus is for the
true target space, not just four-dimensional coordinate charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18500000
set_option synthInstance.maxHeartbeats 1120000
noncomputable section
open Set Metric MeasureTheory Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "Y" => P×P
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def nativeBishopCRScalarTest (ℓ : F→L[ℝ]ℝ) : F→L[ℝ]Y :=
  (ℓ.prod (0:F→L[ℝ]ℝ)).prod (0:F→L[ℝ]P)

theorem native_bishop_CR_scalar_test_norm (ℓ : F→L[ℝ]ℝ) (v : F) :
    ‖nativeBishopCRScalarTest ℓ v‖=‖ℓ v‖ := by
  change ‖(((ℓ v,0),(0,0)):Y)‖=‖ℓ v‖
  simp [Prod.norm_mk]

theorem native_bishop_CR_linear_test_jet (L : F→L[ℝ]Y) (q : P→F)
    (hq : ∀ z,DifferentiableAt ℝ q z) (e : P) :
    nativeBishopCRJet (L∘q) e=L∘nativeBishopCRJet q e := by
  funext z
  exact congrArg (fun D : P→L[ℝ]Y=>D e) (L.hasFDerivAt.comp z (hq z).hasFDerivAt).fderiv

theorem native_bishop_CR_global_jet_smooth (q : P→F) (hq : ContDiff ℝ ∞ q) (e : P) :
    ContDiff ℝ ∞ (nativeBishopCRJet q e) :=
  (ContinuousLinearMap.apply ℝ F e).contDiff.comp (hq.fderiv_right (by simp))

theorem native_bishop_CR_global_test_second (L : F→L[ℝ]Y) (q : P→F)
    (hq : ContDiff ℝ ∞ q) (e w : P) :
    nativeBishopCRSecondJet (L∘q) e w=L∘nativeBishopCRSecondJet q e w := by
  unfold nativeBishopCRSecondJet
  rw [native_bishop_CR_linear_test_jet _ _ (hq.differentiable (by simp)),
    native_bishop_CR_linear_test_jet _ _ ((native_bishop_CR_global_jet_smooth q hq e).differentiable (by simp))]

theorem native_bishop_CR_scalar_test_energy_mono
    (ℓ : F→L[ℝ]ℝ) (hℓ : ‖ℓ‖≤1) (q : P→F) (p : P) (γ : ℝ)
    (hq : ContinuousOn q (closedBall p γ)) :
    nativeHoferCRJetEnergy p γ (nativeBishopCRScalarTest ℓ∘q)≤nativeBishopCRLocalSquareIntegral q p γ := by
  have hS : ContinuousOn (nativeBishopCRScalarTest ℓ∘q) (closedBall p γ) :=
    (nativeBishopCRScalarTest ℓ).continuous.comp_continuousOn hq
  apply integral_mono_ae (native_bishop_CR_local_square_integrable _ p γ hS)
    (native_bishop_CR_local_square_integrable q p γ hq)
  apply ae_of_all
  intro z
  change ‖nativeBishopCRScalarTest ℓ (q z)‖^2≤‖q z‖^2
  rw [native_bishop_CR_scalar_test_norm]
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc
    ‖ℓ (q z)‖≤‖ℓ‖*‖q z‖ := ℓ.le_opNorm (q z)
    _≤1*‖q z‖ := mul_le_mul_of_nonneg_right hℓ (norm_nonneg (q z))
    _=‖q z‖ := one_mul _

theorem native_bishop_CR_global_true_norm_holder_of_column_energies
    (q : P→F) (hq : ContDiff ℝ ∞ q) (p : P) (γ H T : ℝ) (hγ : 0<γ) (hH : 0≤H) (hT : 0≤T)
    (hS : nativeBishopCRLocalSquareIntegral (nativeBishopCRJet q domainS) p γ≤H)
    (hDt : nativeBishopCRLocalSquareIntegral (nativeBishopCRJet q domainT) p γ≤H)
    (hMix : nativeBishopCRLocalSquareIntegral (nativeBishopCRSecondJet q domainS domainT) p γ≤T)
    (z w : P) (hz : z∈closedBall p γ) (hw : w∈closedBall p γ) :
    ‖q z-q w‖≤(2*Real.sqrt (nativeHoferCRJetEnergyBudget γ H T))*Real.sqrt (dist z w) := by
  obtain ⟨ℓ,hℓ,hNorming⟩ := exists_dual_vector'' ℝ (q z-q w)
  let L := nativeBishopCRScalarTest ℓ
  let v := L∘q
  let B := nativeHoferCRJetEnergyBudget γ H T
  have hv : ContDiff ℝ ∞ v := L.contDiff.comp hq
  have hB : 0≤B := by dsimp [B,nativeHoferCRJetEnergyBudget]; positivity
  have hEq (e : P) : nativeBishopCRJet v e=L∘nativeBishopCRJet q e :=
    native_bishop_CR_linear_test_jet L q (hq.differentiable (by simp)) e
  have hEq2 : nativeBishopCRSecondJet v domainS domainT=L∘nativeBishopCRSecondJet q domainS domainT :=
    native_bishop_CR_global_test_second L q hq domainS domainT
  have hBound (a b : ℝ) (ha : a≤H) (hb : b≤T) :
      nativeHoferCRJetEnergyBudget γ a b≤B := by
    change (2/(2*γ))*a+2*(2*γ)*b≤(2/(2*γ))*H+2*(2*γ)*T
    exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
      (mul_le_mul_of_nonneg_left hb (by positivity))
  have hSS : nativeHoferCRJetEnergy p γ (nativeHoferCRWeakFirst v 0)≤H := by
    change nativeHoferCRJetEnergy p γ (nativeBishopCRJet v domainS)≤H
    rw [hEq domainS]
    exact (native_bishop_CR_scalar_test_energy_mono ℓ hℓ _ p γ
      (native_bishop_CR_global_jet_smooth q hq domainS).continuous.continuousOn).trans hS
  have hST : nativeHoferCRJetEnergy p γ (nativeHoferCRWeakFirst v 1)≤H := by
    change nativeHoferCRJetEnergy p γ (nativeBishopCRJet v domainT)≤H
    rw [hEq domainT]
    exact (native_bishop_CR_scalar_test_energy_mono ℓ hℓ _ p γ
      (native_bishop_CR_global_jet_smooth q hq domainT).continuous.continuousOn).trans hDt
  have hSM : nativeHoferCRJetEnergy p γ (nativeHoferCRClassicalSecond v 0 1)≤T := by
    change nativeHoferCRJetEnergy p γ (nativeBishopCRSecondJet v domainS domainT)≤T
    rw [hEq2]
    exact (native_bishop_CR_scalar_test_energy_mono ℓ hℓ _ p γ
      (native_bishop_CR_global_jet_smooth _ (native_bishop_CR_global_jet_smooth q hq domainS)
        domainT).continuous.continuousOn).trans hMix
  have hMod : NativeHoferCRJetCoordinateModulus p γ v B B :=
    (native_hofer_CR_smooth_square_two_coordinate_moduli v hv p γ hγ).mono
      (hBound _ _ hSS hSM) (hBound _ _ hST hSM)
  have hSabs : |z.1-w.1|≤dist z w := by
    rw [dist_eq_norm,←Real.norm_eq_abs]
    exact norm_fst_le (z-w)
  have hTabs : |z.2-w.2|≤dist z w := by
    rw [dist_eq_norm,←Real.norm_eq_abs]
    exact norm_snd_le (z-w)
  have hNorm : ‖v z-v w‖=‖q z-q w‖ := by
    change ‖L (q z)-L (q w)‖=_
    rw [←map_sub,native_bishop_CR_scalar_test_norm]
    change ℓ (q z-q w)=(‖q z-q w‖:ℝ) at hNorming
    rw [hNorming]
    exact Real.norm_of_nonneg (norm_nonneg (q z-q w))
  calc
    ‖q z-q w‖=‖v z-v w‖ := hNorm.symm
    _≤(Real.sqrt |z.1-w.1|)*Real.sqrt B+(Real.sqrt |z.2-w.2|)*Real.sqrt B :=
      native_hofer_CR_closed_rectangle_first_jet_joint_sqrt p γ v B B hB hB hMod z w hz hw
    _≤Real.sqrt (dist z w)*Real.sqrt B+Real.sqrt (dist z w)*Real.sqrt B :=
      add_le_add (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hSabs) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hTabs) (Real.sqrt_nonneg _))
    _=_ := by ring

#print axioms native_bishop_CR_global_true_norm_holder_of_column_energies
end CannasHarness.Smooth.Ch11HoferNativeBubble
