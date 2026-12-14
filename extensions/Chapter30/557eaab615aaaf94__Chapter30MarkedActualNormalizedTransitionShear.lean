import CannasHarness.Chapter30MarkedActualNormalizedTransitionDomains

/-! For genuine normalized product charts the true native ambient
transition has the signed block shear derivative at the common
center. On the actual zero slice its derivative is identity,
without pretending that the coordinate transition is itself identity. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function Filter
open scoped ContDiff Topology

variable {V F K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]

variable {μ : V → F} {q : V} {j : K →L[ℝ] V}
variable {a₀ a₁ : OpenPartialHomeomorph V (F × K)} {R₀ R₁ : F →L[ℝ] V}

/-- The derivative of the actual centered ambient transition, not
an abstract coordinate change, is the signed shear. Its lift
difference is R₀ minus R₁ in the literal kernel. -/
theorem marked_actual_normalized_transition_hasFDerivAt
    (C₀ : MarkedNormalizedActualMomentChart μ q a₀ R₀ j)
    (C₁ : MarkedNormalizedActualMomentChart μ q a₁ R₁ j)
    (Δ : F →L[ℝ] K) (hΔ : ∀ w, j (Δ w) = R₀ w-R₁ w) :
    HasFDerivAt (a₀.symm.trans a₁) (markedMomentKernelShear Δ).toContinuousLinearMap (0,0) := by
  let I₀ := fderiv ℝ a₀.symm (0,0)
  let J₁ := fderiv ℝ a₁ q
  have hq : a₀.symm (0,0) = q := by
    rw [← C₀.centerValue,a₀.left_inv C₀.centerMem]
  have hm : (0,0) ∈ a₀.target := C₀.centerValue ▸ a₀.map_source C₀.centerMem
  have hI : HasFDerivAt a₀.symm I₀ (0,0) :=
    (((C₀.inverseSmooth _ hm).contDiffAt (a₀.open_target.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
  have hJ : HasFDerivAt a₁ J₁ q :=
    (((C₁.forwardSmooth _ C₁.centerMem).contDiffAt (a₁.open_source.mem_nhds C₁.centerMem)).differentiableAt
      (by simp)).hasFDerivAt
  have hJ' : HasFDerivAt a₁ J₁ (a₀.symm (0,0)) :=
    Eq.mpr (congrArg (fun z : V => HasFDerivAt a₁ J₁ z) hq) hJ
  have hProduct : J₁.comp I₀ = (markedMomentKernelShear Δ).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    rintro ⟨w,k⟩
    change J₁ (I₀ (w,k)) = (w,k+Δ w)
    have hIw : I₀ (w,k) = R₀ w+j k :=
      marked_actual_normalized_moment_chart_inverse_jet a₀ (μ q) C₀.momentCoordinate
        C₀.forwardSmooth C₀.inverseSmooth C₀.centerMem C₀.centerValue R₀ j C₀.verticalJet C₀.rightLiftJet w k
    have hRel : R₀ w+j k = R₁ w+j (k+Δ w) := by
      calc
        R₀ w+j k = R₁ w+(j k+(R₀ w-R₁ w)) := by abel
        _ = R₁ w+(j k+j (Δ w)) := congrArg (fun z : V => R₁ w+(j k+z)) (hΔ w).symm
        _ = R₁ w+j (k+Δ w) := congrArg (fun z : V => R₁ w+z) (map_add j k (Δ w)).symm
    calc
      J₁ (I₀ (w,k)) = J₁ (R₁ w+j (k+Δ w)) := congrArg J₁ (hIw.trans hRel)
      _ = J₁ (R₁ w)+J₁ (j (k+Δ w)) := map_add J₁ _ _
      _ = (w,0)+(0,k+Δ w) := congrArg₂ (·+·) (C₁.rightLiftJet w) (C₁.verticalJet (k+Δ w))
      _ = (w,k+Δ w) := Prod.ext (add_zero _) (zero_add _)
  exact hProduct ▸ hJ'.comp (0,0) hI

/-- The actual inverse transition has the opposite shear. -/
theorem marked_actual_normalized_transition_inverse_hasFDerivAt
    (C₀ : MarkedNormalizedActualMomentChart μ q a₀ R₀ j)
    (C₁ : MarkedNormalizedActualMomentChart μ q a₁ R₁ j)
    (Δ : F →L[ℝ] K) (hΔ : ∀ w, j (Δ w) = R₀ w-R₁ w) :
    HasFDerivAt (a₀.symm.trans a₁).symm (markedMomentKernelShear Δ).symm.toContinuousLinearMap (0,0) := by
  have hNeg (w : F) : j ((-Δ) w) = R₁ w-R₀ w := by
    rw [neg_apply,map_neg,hΔ,neg_sub]
  have h := marked_actual_normalized_transition_hasFDerivAt C₁ C₀ (-Δ) hNeg
  rw [marked_moment_kernel_shear_reverse] at h
  exact h

end Cannas.ActualCoisotropicAffine
