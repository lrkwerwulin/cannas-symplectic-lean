import CannasHarness.Chapter24ActualCyclicReconstruction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff

namespace CannasHarness.Chapter24ActualCyclicReconstructionRaw

open Cannas.ActualCoisotropicAffine
open Chapter24ActualDarbouxReductionRows Chapter24ActualCyclicReconstruction

theorem original_signed_time_reconstruction_raw {n : ℕ} {J : Set ℝ} {U : Set (Full n)}
    {O : Set (Reduced n × ℝ)} (hJ : IsCompact J) (hcv : Convex ℝ J)
    (hU : IsOpen U) (hO : IsOpen O)
    (H : Full n → ℝ) (K : Reduced n × ℝ → ℝ) (hK : ContDiffOn ℝ 1 K O)
    (hMap : ∀ z ∈ U, ((z.1.1,z.2.1),z.2.2) ∈ O)
    (hF : ∀ z ∈ U, H z = K ((z.1.1,z.2.1),z.2.2))
    (r Y : ℝ → Reduced n) (hr : ∀ t ∈ J, HasDerivWithinAt r (Y t) J t)
    (c t₀ a₀ : ℝ) (ht₀ : t₀ ∈ J) (hPath : ∀ t ∈ J, (r t,c) ∈ O)
    (hY : ∀ t ∈ J, ∀ v, reducedDarboux (Y t) v = fderiv ℝ (fun p => K (p,c)) (r t) v) :
    let a : ℝ → ℝ := fun t => a₀ + markedEndpointIntegral
      (fun s => fderiv ℝ K (r s,c) ((0 : Reduced n),1)) t₀ t
    let γ : ℝ → Full n := fun t => (((r t).1,a t),((r t).2,c))
    a t₀ = a₀ ∧ ∀ t ∈ J, γ t ∈ U → ∃ X : Full n,
      HasDerivWithinAt γ X J t ∧
        (∀ w, fullDarboux X w = fderiv ℝ H (γ t) w) ∧
        X.1.2 = fderiv ℝ H (γ t) (((0 : N n),0),((0 : N n),1)) ∧ X.2.2 = 0 := by
  let ν := fun s => actualDiscardedSpeed K c (r s)
  refine ⟨reconstructedPosition_initial ν t₀ a₀,?_⟩
  intro t ht hU'
  refine ⟨reconstructedVelocity (Y t) (ν t),?_⟩
  let F : CyclicFactorWindow H K U O := ⟨hU,hO,hMap,hK,hF⟩
  obtain ⟨hγ,hX⟩ := reconstructedCyclicLift_actualHamilton hJ hcv H K F
    r Y hr c t₀ a₀ ht₀ hPath hY ht hU'
  exact ⟨hγ,hX,(actual_last_Darboux_tangent_rows _ _ hX).1,rfl⟩

theorem original_same_retained_curve_lift_unique_raw {n : ℕ} {J : Set ℝ} {U : Set (Full n)}
    {O : Set (Reduced n × ℝ)} (hJ : IsCompact J) (hcv : Convex ℝ J)
    (hU : IsOpen U) (hO : IsOpen O)
    (H : Full n → ℝ) (K : Reduced n × ℝ → ℝ) (hK : ContDiffOn ℝ 1 K O)
    (hMap : ∀ z ∈ U, ((z.1.1,z.2.1),z.2.2) ∈ O)
    (hF : ∀ z ∈ U, H z = K ((z.1.1,z.2.1),z.2.2))
    (r : ℝ → Reduced n) (hr : ContinuousOn r J)
    (c t₀ a₀ : ℝ) (ht₀ : t₀ ∈ J) (B : ℝ → ℝ) (h₀ : B t₀ = a₀)
    (hB : ∀ t ∈ J, (((r t).1,B t),((r t).2,c)) ∈ U)
    (hBH : ∀ t ∈ J, ∃ X : Full n,
      HasDerivWithinAt (fun s => (((r s).1,B s),((r s).2,c))) X J t ∧
        ∀ w, fullDarboux X w = fderiv ℝ H (((r t).1,B t),((r t).2,c)) w) :
    ∀ t ∈ J, B t = a₀ + markedEndpointIntegral
      (fun s => fderiv ℝ K (r s,c) ((0 : Reduced n),1)) t₀ t := by
  intro t ht
  let F : CyclicFactorWindow H K U O := ⟨hU,hO,hMap,hK,hF⟩
  have h := reconstructedCyclicLift_unique hJ hcv H K F r hr c t₀ a₀ ht₀ B h₀ hB hBH ht
  exact congrArg (fun z : Full n => z.1.2) h

#print axioms original_signed_time_reconstruction_raw
#print axioms original_same_retained_curve_lift_unique_raw
end CannasHarness.Chapter24ActualCyclicReconstructionRaw
