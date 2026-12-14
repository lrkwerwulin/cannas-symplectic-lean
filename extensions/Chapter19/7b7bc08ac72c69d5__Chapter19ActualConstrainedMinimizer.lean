import CannasHarness.Chapter19ActualConstrainedResidual
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The valid direction of the original rigid-constraint variational
assertion: an actual minimizing constrained path satisfies the tangent
Newton balance. No assertion that every physical path minimizes. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology Interval
namespace CannasHarness.Ch19ActualConstraint
open Ch19ActualFamily

variable {n : ℕ}

def ActualConstrainedMinimizing (S : Set (Config n)) (m : Fin n → ℝ) (V : Config n → ℝ)
    (q : ℝ → Config n) (a b : ℝ) : Prop :=
  ∀ η : ℝ → Config n, ContDiffOn ℝ ∞ η (window a b) →
    MapsTo η (window a b) S → η a = q a → η b = q b →
    actualParticleAction m V q a b ≤ actualParticleAction m V η a b

theorem actual_particle_action_congr_closed (m : Fin n → ℝ) (V : Config n → ℝ)
    {q η : ℝ → Config n} {a b : ℝ} (hab : a ≤ b) (he : EqOn q η (window a b)) :
    actualParticleAction m V q a b = actualParticleAction m V η a b := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro t ht
  change particleMechanicalLagrangian m V (q t, derivWithin q (window a b) t) =
    particleMechanicalLagrangian m V (η t, derivWithin η (window a b) t)
  rw [he ht, derivWithin_congr he (he ht)]

theorem actual_constrained_minimizer_stationary (S : Set (Config n)) (m : Fin n → ℝ)
    (V : Config n → ℝ) (q : ℝ → Config n) (a b : ℝ) (hab : a < b)
    (hV : ContDiff ℝ ∞ V) (hmin : ActualConstrainedMinimizing S m V q a b) :
    ActualConstrainedStationary S m V q a b := by
  intro r G hr hG hmaps hbase hfix
  have hs : Icc (-r) r ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hr
  have hb := actual_particle_action_congr_closed m V hab.le hbase
  have hloc : IsLocalMin (fun e => actualParticleAction m V (fun t => G (e,t)) a b) 0 := by
    filter_upwards [hs] with e he
    have hη : ContDiffOn ℝ ∞ (fun t => G (e,t)) (window a b) := family_slice_smooth hG he
    have hηmaps : MapsTo (fun t => G (e,t)) (window a b) S := fun t ht => hmaps ⟨he, ht⟩
    have h := hmin (fun t => G (e,t)) hη hηmaps
      ((hfix e he).1.trans (hbase (left_mem_Icc.mpr hab.le)))
      ((hfix e he).2.trans (hbase (right_mem_Icc.mpr hab.le)))
    change actualParticleAction m V (fun t => G (0,t)) a b ≤ _
    rwa [hb]
  have hD := actual_particle_nonaffine_variational_identity m V G r a b hr hab hV hG hfix
  exact hD.congr_deriv (hloc.hasDerivAt_eq_zero hD)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {S : Set (Config n)} [ChartedSpace H S] [IsManifold 𝓘(ℝ, H) ∞ S]

theorem actual_constrained_minimizer_tangent_residual_zero (q : ℝ → S)
    (m : Fin n → ℝ) (V : Config n → ℝ) (a b : ℝ) (hab : a < b)
    (hV : ContDiff ℝ ∞ V)
    (hS : ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, Config n) ∞ (Subtype.val : S → Config n))
    (hq : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, H) ∞ q (window a b))
    (hmin : ActualConstrainedMinimizing S m V (fun t => (q t).val) a b)
    (t : ℝ) (ht : t ∈ window a b) :
    (particleNewtonResidual m V (fun s => (q s).val) a b t).comp (tangentInclusion (H := H) (q t)) = 0 :=
  actual_constrained_stationary_tangent_residual_zero q m V a b hab hV hS hq
    (actual_constrained_minimizer_stationary S m V (fun s => (q s).val) a b hab hV hmin) t ht

#print axioms actual_particle_action_congr_closed
#print axioms actual_constrained_minimizer_stationary
#print axioms actual_constrained_minimizer_tangent_residual_zero

end CannasHarness.Ch19ActualConstraint
