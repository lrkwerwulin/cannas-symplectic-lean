import CannasHarness.Chapter11HoferNativeCRActualFamilyHessianAndEnergyFromPointwise
import CannasHarness.Chapter11HoferNativeCRJetCommonWindowModulus

/-! The true mixed energies bound the two columns of the real
Fréchet derivative on one common closed inner square, and hence
bound its operator-norm oscillation, including across the seam. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "L" => P→L[ℝ]W
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_actual_operator_norm_le_two_columns (D : L) :
    ‖D‖≤‖D domainS‖+‖D domainT‖ := by
  apply ContinuousLinearMap.opNorm_le_bound D (by positivity)
  intro z
  have hZ : z.1 • domainS+z.2 • domainT=z := by
    ext <;> simp [domainS,domainT]
  calc
    ‖D z‖=‖z.1 • D domainS+z.2 • D domainT‖ := by rw [←D.map_smul,←D.map_smul,←D.map_add,hZ]
    _≤‖z.1‖*‖D domainS‖+‖z.2‖*‖D domainT‖ := by simpa only [norm_smul] using norm_add_le (z.1 • D domainS) (z.2 • D domainT)
    _≤‖z‖*‖D domainS‖+‖z‖*‖D domainT‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le z) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (norm_snd_le z) (norm_nonneg _))
    _=(‖D domainS‖+‖D domainT‖)*‖z‖ := by ring

theorem native_hofer_CR_actual_two_column_moduli_bound_derivative
    (p : P) (γ : ℝ) (f : P→W) (K : ℝ) (hK : 0≤K)
    (hq : ∀ i,NativeHoferCRJetCoordinateModulus p γ (nativeHoferCRWeakFirst f i) K K)
    (z w : P) (hz : z∈closedBall p γ) (hw : w∈closedBall p γ) :
    ‖fderiv ℝ f z-fderiv ℝ f w‖≤(4*Real.sqrt K)*Real.sqrt (dist z w) := by
  let q := nativeHoferCRWeakFirst f
  have hs : |z.1-w.1|≤dist z w := by
    rw [dist_eq_norm,←Real.norm_eq_abs]
    exact norm_fst_le (z-w)
  have ht : |z.2-w.2|≤dist z w := by
    rw [dist_eq_norm,←Real.norm_eq_abs]
    exact norm_snd_le (z-w)
  have hq' (i : Fin 2) : ‖q i z-q i w‖≤Real.sqrt (dist z w)*Real.sqrt K+Real.sqrt (dist z w)*Real.sqrt K := by
    refine (native_hofer_CR_closed_rectangle_first_jet_joint_sqrt p γ (q i) K K hK hK (hq i) z w hz hw).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht) (Real.sqrt_nonneg _))
  have h := native_hofer_CR_actual_operator_norm_le_two_columns (fderiv ℝ f z-fderiv ℝ f w)
  have he : ‖fderiv ℝ f z-fderiv ℝ f w‖≤‖q 0 z-q 0 w‖+‖q 1 z-q 1 w‖ := by
    simpa only [q,nativeHoferCRWeakFirst,nativeHoferCRWeakAxis,Matrix.cons_val_zero,Matrix.cons_val_one,
      sub_apply] using h
  exact (he.trans (add_le_add (hq' 0) (hq' 1))).trans_eq (by ring)

theorem native_hofer_CR_original_family_energy_supplies_closed_derivative_modulus
    {I : Type*} (p : P) (ρ : ℝ) (hρ : 0<ρ) (C : I→W→O) (v : I→P→W)
    (H : I→Fin 2→Fin 2→P→W) (EH EG : ℝ)
    (hQ : ∀ k i,ContinuousOn (nativeHoferCRSharedFirstJet (v k) i) (closedBall p (ρ/32)))
    (hH : ∀ k,NativeHoferCRCommonOriginalHessian p ρ (C k) (v k) (H k))
    (hE : NativeHoferCRActualFamilyEnergy p ρ H EH EG) :
    ∃ L₁ : ℝ,0≤L₁ ∧ ∀ k z,z∈closedBall p (ρ/64)→∀ w,w∈closedBall p (ρ/64)→
      ‖fderiv ℝ (nativeHoferEvenOddExtension (v k)) z-fderiv ℝ (nativeHoferEvenOddExtension (v k)) w‖
        ≤L₁*Real.sqrt (dist z w) := by
  let ε := ρ/32
  let γ := ρ/64
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hγε : γ<ε := by dsimp [γ,ε]; linarith
  have hS : ball p ε⊆ball p ρ := ball_subset_ball (by dsimp [ε]; linarith)
  obtain ⟨G,hG⟩ := hE.mixed
  let K := nativeHoferCRJetEnergyBudget γ (max 0 EH) (max 0 EG)
  have hK : 0≤K := by dsimp [K,nativeHoferCRJetEnergyBudget]; positivity
  have hMod := native_hofer_CR_actual_reflected_family_uniform_jet_coordinate_modulus v p ε γ hγ hγε
    H (fun k i=>G k i 0) (fun _ _=>max 0 EH) (fun _=>max 0 EG) hQ
    (fun k i j=>((hH k).l2 i j).mono_measure (Measure.restrict_mono_set ν hS))
    (fun k i=>(hG k).l2 i 0)
    (fun k i j φ hc hφ=>native_hofer_CR_weak_test_nested_restriction ν hS _ _ φ _ hφ
      ((hH k).tests i j φ hc (hφ.trans hS)))
    (fun k i φ hc hφ=>(hG k).tangent_tests i 0 φ hc hφ)
    (fun k i j=> (native_hofer_CR_shared_energy_le_of_radius_le p (r:=γ) (b:=ρ/2) (by dsimp [γ]; linarith)
      (H k i j) (((hH k).l2 i j).mono_measure (Measure.restrict_mono_set ν (ball_subset_ball (half_lt_self hρ).le)))).trans
      ((native_hofer_CR_shared_energy_bound_each p (ρ/2) (H k i) EH (hE.hessian k i) j).trans (le_max_right _ _)))
    (fun k i=> (native_hofer_CR_shared_energy_le_of_radius_le p hγε.le (G k i 0) ((hG k).l2 i 0)).trans ((hG k).energy i 0 |>.trans (le_max_right _ _)))
  refine ⟨4*Real.sqrt K,by positivity,?_⟩
  intro k z hz w hw
  exact native_hofer_CR_actual_two_column_moduli_bound_derivative p γ _ K hK (hMod k) z w hz hw

#print axioms native_hofer_CR_actual_operator_norm_le_two_columns
#print axioms native_hofer_CR_actual_two_column_moduli_bound_derivative
#print axioms native_hofer_CR_original_family_energy_supplies_closed_derivative_modulus
end CannasHarness.Smooth.Ch11HoferNativeBoundary
