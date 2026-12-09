import CannasHarness.CodexAIGCChapter20StabilityImage

/-! # Equivalent criteria for stability
Cannas da Silva §20.1, Proposition 20.2, physical PDF 129:b007, printed
p. 121. The author's 2022 errata for the 2006 text restricts (d) to
divergence to positive infinity:
https://people.math.ethz.ch/~acannas/Papers/lsg_errata_website.pdf
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace CannasHarness.Legendre.Ch20

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Full proof of the already indexed erratum-corrected Proposition 20.2. -/
theorem coercivityEquivalences (F : V → ℝ) : coercivityEquivalencesStatement F := by
  intro hF
  dsimp only
  have hcritical (p : V) (hp : fderiv ℝ F p = 0) :
      IsMinOn F univ p ∧ (∀ q : V, fderiv ℝ F q = 0 → q = p) := by
    refine ⟨?_, ?_⟩
    · intro q _
      change F p ≤ F q
      by_cases hq : q = p
      · rw [hq]
      · exact (hessianPositive_strict_minimum F hF p q hp hq).le
    · intro q hq
      by_contra h
      exact (hessianPositive_strict_minimum F hF p q hp h).asymm
        (hessianPositive_strict_minimum F hF q p hq (Ne.symm h))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, isLocalMinOn_univ_iff.mp (hcritical p hp).1.localize⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, hp.fderiv_eq_zero⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, hp, (hcritical p hp).1, (hcritical p hp).2⟩
  · rintro ⟨p, hp, _⟩
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    exact coercive_of_critical F hF p hp
  · intro hd
    obtain ⟨p, hmin⟩ := hF.1.continuous.exists_forall_le hd
    have hp : IsMinOn F univ p := fun q _ ↦ hmin q
    exact ⟨p, (isLocalMinOn_univ_iff.mp hp.localize).fderiv_eq_zero⟩

#print axioms coercivityEquivalences
end CannasHarness.Legendre.Ch20
