import CannasHarness.Chapter24ActualCyclicProjectedDomain

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff

namespace CannasHarness.Chapter24ActualCyclicProjectedDomainRaw
open Chapter24ActualDarbouxReductionRows Chapter24ActualCyclicProjectedDomain

theorem original_prescribed_open_darboux_domain_descends_at_a_level_raw {n : ℕ}
    (U : Set (Full n)) (hU : IsOpen U) (H : Full n → ℝ) (hH : ContDiffOn ℝ ∞ H U)
    (hzero : ∀ z ∈ U, fderiv ℝ H z (((0 : N n),1),((0 : N n),0)) = 0)
    (c : ℝ) (hconn : ∀ r : Reduced n,
      IsPreconnected {a : ℝ | ((r.1,a),(r.2,c)) ∈ U}) :
    let Ured : Set (Reduced n) := {r | ∃ a : ℝ, ((r.1,a),(r.2,c)) ∈ U}
    IsOpen Ured ∧ ∃ K : Reduced n → ℝ, ContDiffOn ℝ ∞ K Ured ∧
      (∀ (r : Reduced n) (a : ℝ), ((r.1,a),(r.2,c)) ∈ U → K r = H ((r.1,a),(r.2,c))) ∧
      ∀ L : Reduced n → ℝ,
        (∀ (r : Reduced n) (a : ℝ), ((r.1,a),(r.2,c)) ∈ U → L r = H ((r.1,a),(r.2,c))) →
        EqOn L K Ured := by
  exact actual_fixed_level_projected_cyclic_descent hU H hH hzero c hconn

theorem original_two_available_cyclic_sections_same_germ_raw {n : ℕ}
    (U : Set (Full n)) (hU : IsOpen U) (H : Full n → ℝ) (hH : ContDiffOn ℝ ∞ H U)
    (hzero : ∀ z ∈ U, fderiv ℝ H z (((0 : N n),1),((0 : N n),0)) = 0)
    (r : Reduced n) (c a b : ℝ)
    (hab : ∀ x ∈ uIcc a b, ((r.1,x),(r.2,c)) ∈ U) :
    let A : Reduced n × ℝ → ℝ := fun q => H ((q.1.1,a),(q.1.2,q.2))
    let B : Reduced n × ℝ → ℝ := fun q => H ((q.1.1,b),(q.1.2,q.2))
    ∃ O : Set (Reduced n × ℝ), IsOpen O ∧ (r,c) ∈ O ∧
      (∀ q ∈ O, ((q.1.1,a),(q.1.2,q.2)) ∈ U ∧ ((q.1.1,b),(q.1.2,q.2)) ∈ U) ∧
      EqOn A B O ∧ EqOn (fderiv ℝ A) (fderiv ℝ B) O := by
  obtain ⟨O,hO,hp,ha,hb,he,hd⟩ :=
    actual_cyclic_sections_agree_near hU H hH hzero (r,c) a b hab
  exact ⟨O,hO,hp,(fun _ hq => ⟨ha hq,hb hq⟩),he,hd⟩

#print axioms original_prescribed_open_darboux_domain_descends_at_a_level_raw
#print axioms original_two_available_cyclic_sections_same_germ_raw
end CannasHarness.Chapter24ActualCyclicProjectedDomainRaw
