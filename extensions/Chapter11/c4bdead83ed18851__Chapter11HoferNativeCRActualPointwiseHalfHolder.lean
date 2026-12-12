import CannasHarness.Chapter11HoferNativeFixedTargetCompactJetCaps

/-! Read a modulus for the derivatives of the original maps, not a
modulus only of some chosen subsequence. Actual pointwise reflected
CR, chart coefficients and speed supply the two common weak energies. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14500000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Metric
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W

theorem actual_native_hofer_CR_fixed_pointwise_family_has_original_half_holder
    (p : P) (hp₀ : p.1=0) (R : ℝ) (hR : 0<R)
    (B : W→O) (v : ℕ→P→W) (d : ℝ)
    (hB : ContDiffOn ℝ ∞ B (ball (0:W) d))
    (hStd : ∀ y,y∈ball (0:W) d→y.2=0→B y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ k z,z∈ball p R→z.1=0→(v k z).2=0)
    (hf : ∀ k,ContDiffOn ℝ 1 (nativeHoferEvenOddExtension (v k)) (ball p R))
    (hIm : ∀ k,MapsTo (nativeHoferEvenOddExtension (v k)) (ball p R) (ball (0:W) d))
    (M N D₂ : NNReal) (hSize : (M:ℝ)*(N:ℝ)*R≤(1/4:ℝ))
    (hGrad : ∀ k z,z∈ball p R→‖fderiv ℝ (nativeHoferEvenOddExtension (v k)) z‖≤(N:ℝ))
    (hTarget : ∀ (b : Bool) y,y∈ball (0:W) d→
      ‖fderiv ℝ (nativeHoferCRTargetSide B b) y‖≤(M:ℝ) ∧
      ∀ w : W,‖fderiv ℝ (fderiv ℝ (nativeHoferCRTargetSide B b)) y w‖≤(D₂:ℝ)*‖w‖)
    (hCR : ∀ k z,z∈ball p R→fderiv ℝ (nativeHoferEvenOddExtension (v k)) z domainT=
      nativeHoferCRSharedReflectedCoefficient B (v k) z
        (fderiv ℝ (nativeHoferEvenOddExtension (v k)) z domainS)) :
    ∃ A : ℝ,0≤A ∧ ∀ k z,z∈closedBall p (R/128)→∀ w,w∈closedBall p (R/128)→
      ‖fderiv ℝ (nativeHoferEvenOddExtension (v k)) z-
        fderiv ℝ (nativeHoferEvenOddExtension (v k)) w‖≤A*Real.sqrt (dist z w) := by
  let ρ := R/2
  have hρ : 0<ρ := half_pos hR
  have hComp : ρ/64=R/128 := by dsimp [ρ]; ring
  have hClose : closedBall p (ρ/32)⊆ball p R := closedBall_subset_ball (by dsimp [ρ]; linarith)
  have hQ (k : ℕ) (i : Fin 2) :
      ContinuousOn (nativeHoferCRSharedFirstJet (v k) i) (closedBall p (ρ/32)) := by
    unfold nativeHoferCRSharedFirstJet nativeHoferCRWeakFirst
    exact (((hf k).continuousOn_fderiv_of_isOpen isOpen_ball (by rfl)).mono hClose).clm_apply continuousOn_const
  obtain ⟨_χ₀,_χ₁,_χ₂,_m₀,_s₀,_t₀,_m₁,_s₁,_t₁,_m₂,_s₂,_t₂,_h₀,_h₁,_h₂,H,hH,hE⟩ :=
    actual_native_hofer_CR_original_pointwise_family_has_shared_Hessian_and_mixed_energy
      p hp₀ R hR (fun _=>B) v isOpen_ball Subset.rfl d (fun _=>hB) (fun _=>hStd)
      hTrace hf hIm M N D₂ hSize hGrad (fun _=>hTarget) hCR
  obtain ⟨A,hA,hMod⟩ := native_hofer_CR_original_family_energy_supplies_closed_derivative_modulus
    p ρ hρ (fun _=>B) v H _ _ hQ hH hE
  rw [hComp] at hMod
  exact ⟨A,hA,hMod⟩

#print axioms actual_native_hofer_CR_fixed_pointwise_family_has_original_half_holder
end CannasHarness.Smooth.Ch11HoferNativeBoundary
