import CannasHarness.Chapter24ActualCyclicRectangleReconstruction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff

namespace CannasHarness.Chapter24ActualCyclicRectangleReconstructionRaw
open Chapter24ActualDarbouxReductionRows Chapter24ActualCyclicRectangleFactor
  Chapter24ActualCyclicReconstruction Chapter24ActualCyclicRectangleReconstruction
  Cannas.ActualCoisotropicAffine

theorem original_rectangle_reconstruction_from_vanishing_partial_raw {n : ℕ}
    {J : Set ℝ} (hJ : IsCompact J) (hcv : Convex ℝ J)
    {O : Set (Reduced n × ℝ)} (hO : IsOpen O)
    {l u a : ℝ} (ha : a ∈ Ioo l u) (H : Full n → ℝ)
    (hH : ContDiffOn ℝ ∞ H
      {z | ((z.1.1,z.2.1),z.2.2) ∈ O ∧ l < z.1.2 ∧ z.1.2 < u})
    (hzero : ∀ z ∈ {z : Full n | ((z.1.1,z.2.1),z.2.2) ∈ O ∧
      l < z.1.2 ∧ z.1.2 < u}, fderiv ℝ H z (((0 : N n),1),((0 : N n),0)) = 0)
    (c : ℝ) (r Y : ℝ → Reduced n) (hr : ∀ t ∈ J, HasDerivWithinAt r (Y t) J t)
    (hPath : ∀ t ∈ J, (r t,c) ∈ O) (t₀ b₀ : ℝ) (ht₀ : t₀ ∈ J)
    (hY : ∀ t ∈ J, ∀ v, reducedDarboux (Y t) v =
      fderiv ℝ (fun p : Reduced n => H ((p.1,a),(p.2,c))) (r t) v) :
    let ν := fun t => fderiv ℝ H (((r t).1,a),((r t).2,c)) (((0 : N n),0),((0 : N n),1))
    let b := fun t => b₀ + markedEndpointIntegral ν t₀ t
    let γ : ℝ → Full n := fun t => (((r t).1,b t),((r t).2,c))
    ∀ t ∈ J, (((r t,c) ∈ O) ∧ l < b t ∧ b t < u) →
      HasDerivWithinAt γ (((Y t).1,ν t),((Y t).2,0)) J t ∧
      ∀ w, fullDarboux (((Y t).1,ν t),((Y t).2,0)) w = fderiv ℝ H (γ t) w := by
  dsimp only
  intro t ht hW
  exact anchorTimeLift_actualHamilton hJ hcv hO ha H hH hzero c r Y hr hPath t₀ b₀ ht₀ hY ht hW

#print axioms original_rectangle_reconstruction_from_vanishing_partial_raw
end CannasHarness.Chapter24ActualCyclicRectangleReconstructionRaw
