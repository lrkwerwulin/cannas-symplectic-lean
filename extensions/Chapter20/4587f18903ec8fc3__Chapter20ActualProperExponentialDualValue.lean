import CannasHarness.Chapter20ActualProperExponentialLegendre
import CannasHarness.Chapter20ActualHW15NonstableExponentialGraph

/-! Actual negative attained minimum and its differential for the
printed exponential-linear Legendre example. At the endpoint there
is a finite unattained infimum, below it there is no finite infimum. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace CannasHarness.Legendre.Ch20
open CannasHarness.Smooth.HW15Scalar

/-- The literal negative infimum. It is the book's dual only on the
stability domain, where the infimum is attained. -/
def bookExponentialDual (a ξ : ℝ) : ℝ :=
  -sInf (Set.range (bookExponentialPerturbation a ξ))

theorem bookExponentialPerturbation_unique_min {a ξ : ℝ} (hξ : a < ξ) :
    IsMinOn (bookExponentialPerturbation a ξ) univ (Real.log (ξ-a)) ∧
      ∀ x, IsMinOn (bookExponentialPerturbation a ξ) univ x → x = Real.log (ξ-a) := by
  have hdiff : Differentiable ℝ (bookExponentialPerturbation a ξ) :=
    fun x => (bookExponentialPerturbation_hasDerivAt a ξ x).differentiableAt
  have hstrict (x : ℝ) : 0 < deriv (deriv (bookExponentialPerturbation a ξ)) x := by
    rw [bookExponentialPerturbation_second_deriv]
    exact Real.exp_pos x
  apply actual_scalar_critical_unique_global_min hdiff hstrict
  rw [(bookExponentialPerturbation_hasDerivAt a ξ _).deriv, Real.exp_log (sub_pos.mpr hξ)]
  ring

theorem bookExponentialPerturbation_hasMin_iff (a ξ : ℝ) :
    (∃ x, IsMinOn (bookExponentialPerturbation a ξ) univ x) ↔ a < ξ := by
  constructor
  · rintro ⟨x, hx⟩
    have hdiff : Differentiable ℝ (bookExponentialPerturbation a ξ) :=
      fun y => (bookExponentialPerturbation_hasDerivAt a ξ y).differentiableAt
    have hcrit := actual_scalar_local_min_deriv_zero hdiff (hx.isLocalMin univ_mem)
    exact (bookExponentialPerturbation_critical_iff a ξ).1 ⟨x, hcrit⟩
  · intro hξ
    exact ⟨_, (bookExponentialPerturbation_unique_min hξ).1⟩

theorem bookExponentialDual_value {a ξ : ℝ} (hξ : a < ξ) :
    bookExponentialDual a ξ = (ξ-a)*Real.log (ξ-a)-(ξ-a) := by
  let g := bookExponentialPerturbation a ξ
  let x₀ := Real.log (ξ-a)
  have hmin : IsMinOn g univ x₀ := (bookExponentialPerturbation_unique_min hξ).1
  have hlb : ∀ r ∈ Set.range g, g x₀ ≤ r := by
    rintro _ ⟨y,rfl⟩
    exact hmin (mem_univ y)
  have hs : sInf (Set.range g) = g x₀ :=
    le_antisymm (csInf_le ⟨g x₀, hlb⟩ ⟨x₀,rfl⟩) (le_csInf ⟨g x₀, x₀, rfl⟩ hlb)
  change -sInf (Set.range g) = _
  rw [hs]
  dsimp [g, x₀, bookExponentialPerturbation, bookExponential]
  rw [Real.exp_log (sub_pos.mpr hξ)]
  ring

theorem bookExponentialDual_smooth (a : ℝ) :
    ContDiffOn ℝ ∞ (bookExponentialDual a) (bookExponentialStabilityDomain a) := by
  rw [bookExponentialStabilityDomain_eq]
  have h₁ : ContDiffOn ℝ ∞ (fun ξ : ℝ => ξ-a) (Ioi a) :=
    (contDiff_id.sub contDiff_const).contDiffOn
  refine ((h₁.mul (bookExponentialLog_smooth a)).sub h₁).congr ?_
  intro ξ hξ
  exact bookExponentialDual_value hξ

theorem bookExponentialDual_hasDerivAt {a ξ : ℝ} (hξ : a < ξ) :
    HasDerivAt (bookExponentialDual a) (Real.log (ξ-a)) ξ := by
  have h0 := (sub_pos.mpr hξ).ne'
  have hnear : (bookExponentialDual a) =ᶠ[𝓝 ξ]
      (fun η => (η-a)*Real.log (η-a)-(η-a)) := by
    filter_upwards [Ioi_mem_nhds hξ] with η hη
    exact bookExponentialDual_value hη
  have hd : HasDerivAt (fun η : ℝ => η-a) 1 ξ := (hasDerivAt_id ξ).sub_const a
  have hlog := (Real.hasDerivAt_log h0).comp ξ hd
  have hh := (hd.mul hlog).sub hd
  have val : 1 * Real.log (ξ-a) + (ξ-a) * ((ξ-a)⁻¹ * 1) - 1 = Real.log (ξ-a) := by
    simp [h0]
  exact (hh.congr_deriv val).congr_of_eventuallyEq hnear

theorem bookExponentialDual_hasSecondDerivAt {a ξ : ℝ} (hξ : a < ξ) :
    HasDerivAt (deriv (bookExponentialDual a)) (ξ-a)⁻¹ ξ := by
  have hnear : deriv (bookExponentialDual a) =ᶠ[𝓝 ξ]
      (fun η => Real.log (η-a)) := by
    filter_upwards [Ioi_mem_nhds hξ] with η hη
    exact (bookExponentialDual_hasDerivAt hη).deriv
  have hd : HasDerivAt (fun η : ℝ => η-a) 1 ξ := (hasDerivAt_id ξ).sub_const a
  have hh := ((Real.hasDerivAt_log (sub_pos.mpr hξ).ne').comp ξ hd).congr_of_eventuallyEq hnear
  simpa only [mul_one] using hh

theorem bookExponentialDual_derivative_is_actual_inverse {a ξ : ℝ}
    (hξ : ξ ∈ bookExponentialStabilityDomain a) :
    deriv (bookExponentialDual a) ξ = (bookExponentialLegendreDiffeomorph a).symm ξ := by
  rw [bookExponentialStabilityDomain_eq] at hξ
  exact (bookExponentialDual_hasDerivAt hξ).deriv

theorem bookExponentialPerturbation_boundary_unattained (a : ℝ) :
    sInf (Set.range (bookExponentialPerturbation a a)) = 0 ∧
      ¬ ∃ x, IsMinOn (bookExponentialPerturbation a a) univ x := by
  refine ⟨?_, fun h => (lt_irrefl a) ((bookExponentialPerturbation_hasMin_iff a a).1 h)⟩
  have h : bookExponentialPerturbation a a = Real.exp := by
    rw [bookExponentialPerturbation_eq, sub_self]
    funext x
    simp [bookExponential]
  rw [h, Real.range_exp, csInf_Ioi]

theorem bookExponentialPerturbation_below_domain_no_lower_bound {a ξ : ℝ} (hξ : ξ < a) :
    ¬ BddBelow (Set.range (bookExponentialPerturbation a ξ)) := by
  have hr : Set.range (bookExponentialPerturbation a ξ) = univ := by
    rw [bookExponentialPerturbation_eq]
    exact homework15_exp_plus_positive_linear_range (sub_pos.mpr hξ)
  rw [hr]
  rintro ⟨p, hp⟩
  have h := hp (show p-1 ∈ (univ : Set ℝ) from mem_univ _)
  exact (show ¬ p ≤ p-1 by linarith) h

#print axioms bookExponentialPerturbation_unique_min
#print axioms bookExponentialPerturbation_hasMin_iff
#print axioms bookExponentialDual_value
#print axioms bookExponentialDual_smooth
#print axioms bookExponentialDual_hasDerivAt
#print axioms bookExponentialDual_hasSecondDerivAt
#print axioms bookExponentialDual_derivative_is_actual_inverse
#print axioms bookExponentialPerturbation_boundary_unattained
#print axioms bookExponentialPerturbation_below_domain_no_lower_bound
end CannasHarness.Legendre.Ch20
