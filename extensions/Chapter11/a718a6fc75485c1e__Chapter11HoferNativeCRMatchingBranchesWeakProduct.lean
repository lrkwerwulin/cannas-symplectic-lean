import CannasHarness.Chapter11HoferNativeCRMatchingBranchApproximation
import CannasHarness.Chapter11HoferNativeCRWeakOperatorProductLimit

/-! The actual matching branches give the signed weak product on
the original product-Lebesgue ball. Only the codimension-one seam
is discarded for the convergence of classical jets. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14500000
set_option synthInstance.maxHeartbeats 690000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

/-- The exact cross-axis seam is null for the product Lebesgue
measure; it remains null after restriction to the same ball. -/
theorem native_hofer_CR_cross_axis_seam_ae_off_ball (p : P) (ε : ℝ) :
    ∀ᵐ z ∂(Measure.restrict ν (ball p ε)),z.1≠0 := by
  have hh : ∀ᵐ z ∂ν,z.1≠0 := by
    rw [ae_iff]
    have he : {z : P | ¬z.1≠0}=({0}:Set ℝ)×ˢ(univ:Set ℝ) := by
      ext z
      simp
    rw [he,Measure.prod_prod]
    simp
  exact ae_restrict_of_ae hh

theorem native_hofer_CR_matching_branches_weak_product_on_ball
    (p : P) (ε K : ℝ) (hε : 0<ε) (hp : p.1=0) (hK : 0≤K)
    (A L R : P→O)
    (hL : ContDiffOn ℝ 1 L (ball p ε)) (hR : ContDiffOn ℝ 1 R (ball p ε))
    (hLeft : ∀ z∈ball p ε,z.1≤0→A z=L z)
    (hRight : ∀ z∈ball p ε,0≤z.1→A z=R z)
    (hJ : ∀ z∈ball p ε,‖fderiv ℝ L z‖≤K ∧ ‖fderiv ℝ R z‖≤K)
    (q H : P→W) (e : P) :
    let μ := Measure.restrict ν (ball p ε)
    MemLp q 2 μ→MemLp H 2 μ→
    (∀ ψ : P→ℝ,ContDiff ℝ 1 ψ→tsupport ψ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ q H ψ e)→
    ∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ (fun z=>A z (q z))
        (fun z=>A z (H z)+(nativeHoferCRPiecewisePartial L R e z) (q z)) φ e := by
  dsimp only
  intro hq hH hWeak φ hφ hS
  let μ := Measure.restrict ν (ball p ε)
  let B := nativeHoferCRSmoothBranchMix L R
  let G := nativeHoferCRPiecewisePartial L R e
  have hTrace (z : P) (hz : z∈ball p ε) (h₀ : z.1=0) : L z=R z :=
    (hLeft z hz h₀.le).symm.trans (hRight z hz h₀.ge)
  obtain ⟨M,_hM,hBd⟩ := native_hofer_CR_smooth_matching_mix_uniform L R p ε K hε hp hK hL hR hTrace hJ
  have hBd' (n : ℕ) (z : P) (hz : z∈ball p ε) :
      ‖B n z‖≤max M (M*‖e‖) ∧ ‖fderiv ℝ (B n) z e‖≤max M (M*‖e‖) :=
    ⟨((hBd n z hz).1).trans (le_max_left _ _),((hBd n z hz).2 e).trans (le_max_right _ _)⟩
  have hLimit : ∀ᵐ z ∂μ,∀ᶠ n : ℕ in atTop,B n z=A z ∧ fderiv ℝ (B n) z e=G z := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      native_hofer_CR_cross_axis_seam_ae_off_ball p ε] with z hz h₀
    have hEv := native_hofer_CR_smooth_mix_eventually_branch L R z h₀
    filter_upwards [hEv] with n hn
    have hE := hn.self_of_nhds
    have hD := congrArg (fun D : P→L[ℝ]O=>D e) (hn.fderiv_eq (𝕜:=ℝ))
    by_cases h : z.1≤0
    · rw [if_pos h] at hE hD
      exact ⟨hE.trans (hLeft z hz h).symm,
        hD.trans (if_pos h : G z=fderiv ℝ L z e).symm⟩
    · rw [if_neg h] at hE hD
      exact ⟨hE.trans (hRight z hz (le_of_lt (not_le.mp h))).symm,
        hD.trans (if_neg h : G z=fderiv ℝ R z e).symm⟩
  exact native_hofer_CR_weak_operator_product_limit_on_ball p ε B A G q H e
    (native_hofer_CR_smooth_branch_mix_C1 L R hL hR) _ hBd' hLimit hq hH hWeak φ hφ hS

#print axioms native_hofer_CR_cross_axis_seam_ae_off_ball
#print axioms native_hofer_CR_matching_branches_weak_product_on_ball
end CannasHarness.Smooth.Ch11HoferNativeBoundary
