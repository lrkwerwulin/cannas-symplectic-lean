import CannasHarness.Chapter30MarkedInvariantCurveControl

/-! Conditional stability and independence of a choice of actual
candidate curves. Initial sets need not be open. The maps are
evaluations of the supplied family only; no off-mark flow is
constructed or inferred from the estimates. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set

variable {G X : Type*} [Group G] [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "I" => (Icc (0:ℝ) 1)

theorem marked_chosen_evaluation_two_sided_stability
    {R : G →* X ≃L[ℝ] X} {c : X} {r : ℝ} {F : X × ℝ → X} {D : Set (X × ℝ)}
    (H : MarkedInvariantUnitCurveControl R c r F D)
    {S : Set X} {γ : X → ℝ → X} (hS : S ⊆ markedInvariantCurveEntry R c r)
    (hγ : ∀ p ∈ S, markedUnitCurveSolves F (γ p))
    (hStart : ∀ p ∈ S, γ p 0 = p) :
    ∀ t ∈ I, ∀ p ∈ S, ∀ q ∈ S,
      ‖γ p t-γ q t‖ ≤ (4/3:ℝ)*‖p-q‖ ∧
      ‖p-q‖ ≤ (4/3:ℝ)*‖γ p t-γ q t‖ := by
  intro t ht p hp q hq
  have hp₀ : γ p 0 ∈ markedInvariantCurveEntry R c r := by rw [hStart p hp]; exact hS hp
  have hq₀ : γ q 0 ∈ markedInvariantCurveEntry R c r := by rw [hStart q hq]; exact hS hq
  have hC := H.comparison (γ p) (γ q) (hγ p hp) (hγ q hq) hp₀ hq₀
  refine ⟨?_,?_⟩
  · simpa only [hStart p hp,hStart q hq] using hC 0 (by norm_num) t ht
  · simpa only [hStart p hp,hStart q hq] using hC t ht 0 (by norm_num)

theorem marked_chosen_evaluation_injectiveOn
    {R : G →* X ≃L[ℝ] X} {c : X} {r : ℝ} {F : X × ℝ → X} {D : Set (X × ℝ)}
    (H : MarkedInvariantUnitCurveControl R c r F D)
    {S : Set X} {γ : X → ℝ → X} (hS : S ⊆ markedInvariantCurveEntry R c r)
    (hγ : ∀ p ∈ S, markedUnitCurveSolves F (γ p))
    (hStart : ∀ p ∈ S, γ p 0 = p) {t : ℝ} (ht : t ∈ I) :
    InjOn (fun p => γ p t) S := by
  intro p hp q hq heq
  have he : γ p t = γ q t := heq
  have hh := (marked_chosen_evaluation_two_sided_stability H hS hγ hStart t ht p hp q hq).2
  rw [he,sub_self,norm_zero,mul_zero] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

theorem marked_chosen_evaluation_independent
    {R : G →* X ≃L[ℝ] X} {c : X} {r : ℝ} {F : X × ℝ → X} {D : Set (X × ℝ)}
    (H : MarkedInvariantUnitCurveControl R c r F D)
    {S : Set X} {γ η : X → ℝ → X} (hS : S ⊆ markedInvariantCurveEntry R c r)
    (hγ : ∀ p ∈ S, markedUnitCurveSolves F (γ p))
    (hη : ∀ p ∈ S, markedUnitCurveSolves F (η p))
    (hγ₀ : ∀ p ∈ S, γ p 0 = p) (hη₀ : ∀ p ∈ S, η p 0 = p) :
    ∀ p ∈ S, EqOn (γ p) (η p) I := by
  intro p hp
  have hG : γ p 0 ∈ markedInvariantCurveEntry R c r := by rw [hγ₀ p hp]; exact hS hp
  have hE : η p 0 ∈ markedInvariantCurveEntry R c r := by rw [hη₀ p hp]; exact hS hp
  exact H.equal_at_one_time (hγ p hp) (hη p hp) hG hE (s := 0) (by norm_num)
    ((hγ₀ p hp).trans (hη₀ p hp).symm)

end Cannas.ActualCoisotropicAffine
