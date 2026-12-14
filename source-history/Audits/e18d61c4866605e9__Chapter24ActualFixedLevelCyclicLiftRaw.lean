import CannasHarness.Chapter24ActualFixedLevelCyclicLift

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Cannas.ActualCoisotropicAffine
open scoped ContDiff Topology

namespace CannasHarness.Chapter24ActualFixedLevelCyclicLiftRaw
open Chapter24ActualDarbouxReductionRows Chapter24ActualFixedLevelCyclicLift

theorem original_fixed_level_time_reconstruction_on_actual_open_patch_raw {n : ℕ}
    (J : Set ℝ) (hJ : IsCompact J) (hconv : Convex ℝ J)
    (U : Set (Full n)) (hU : IsOpen U) (H : Full n → ℝ) (hH : ContDiffOn ℝ ∞ H U)
    (hzero : ∀ z ∈ U, fderiv ℝ H z (((0 : N n),1),((0 : N n),0)) = 0)
    (c : ℝ) (K : Reduced n → ℝ)
    (hK : ∀ (q : Reduced n) (a : ℝ), ((q.1,a),(q.2,c)) ∈ U → K q = H ((q.1,a),(q.2,c)))
    (hconn : ∀ q : Reduced n, IsPreconnected {a : ℝ | ((q.1,a),(q.2,c)) ∈ U})
    (r Y : ℝ → Reduced n) (hr : ∀ t ∈ J, HasDerivWithinAt r (Y t) J t)
    (hPath : ∀ t ∈ J, ∃ a : ℝ, (((r t).1,a),((r t).2,c)) ∈ U)
    (hY : ∀ t ∈ J, ∀ w, reducedDarboux (Y t) w = fderiv ℝ K (r t) w)
    (t₀ a₀ : ℝ) (ht₀ : t₀ ∈ J) :
    let Ured : Set (Reduced n) := {q | ∃ a : ℝ, ((q.1,a),(q.2,c)) ∈ U}
    ∃ V : Reduced n → ℝ, ContDiffOn ℝ ∞ V Ured ∧
      (∀ (q : Reduced n) (a : ℝ), ((q.1,a),(q.2,c)) ∈ U →
        V q = fderiv ℝ H ((q.1,a),(q.2,c)) (((0 : N n),0),((0 : N n),1))) ∧
      let γ : ℝ → Full n := fun t =>
        (((r t).1,a₀ + markedEndpointIntegral (fun s => V (r s)) t₀ t),((r t).2,c))
      γ t₀ = (((r t₀).1,a₀),((r t₀).2,c)) ∧
      (∀ t ∈ J, let X : Full n := (((Y t).1,V (r t)),((Y t).2,0))
        HasDerivWithinAt γ X J t ∧
        (γ t ∈ U → ∀ w, fullDarboux X w = fderiv ℝ H (γ t) w)) ∧
      ((((r t₀).1,a₀),((r t₀).2,c)) ∈ U → ∀ᶠ t in 𝓝[J] t₀, γ t ∈ U) := by
  exact actual_fixed_level_reconstruction_from_retained hJ hconv hU H hH hzero K c
    hK hconn r Y hr hPath hY t₀ a₀ ht₀

#print axioms original_fixed_level_time_reconstruction_on_actual_open_patch_raw
end CannasHarness.Chapter24ActualFixedLevelCyclicLiftRaw
