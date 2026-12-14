import CannasHarness.Chapter24WeightedActualProjectivization
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! The coprime football in Cannas §24.5: the actual weighted projective
quotient maps to the existing weight-one quotient by the literal cross powers.
Exact orbit fibers include both exceptional axes. No orbifold atlas, metric,
or symplectic equivalence is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
noncomputable section

namespace CannasHarness.Chapter24ActualFootballCrossPowers
open Function
open Chapter24WeightedSupportCircle Chapter24WeightedRadialNormalization
  Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization

abbrev bookWeights (k l : ℕ) : Fin 2 → ℕ := ![k,l]
abbrev crossWeights (k l : ℕ) : Fin 2 → ℕ := ![l,k]
abbrev unitWeights : Fin 2 → ℕ := fun _ => 1

/-- Actual two coordinate powers, in the order of the original two axes. -/
def footballPower (k l : ℕ) (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun i => z i ^ crossWeights k l i

def footballPowerNonzero (k l : ℕ) (z : NonzeroVector 2) : NonzeroVector 2 :=
  ⟨footballPower k l z.val, by
    intro h
    apply z.property
    funext i
    have hi := congrFun h i
    change z.val i ^ crossWeights k l i = 0 at hi
    exact eq_zero_of_pow_eq_zero hi⟩

private theorem vector_has_nonzero (z : NonzeroVector 2) : z.val 0 ≠ 0 ∨ z.val 1 ≠ 0 := by
  by_contra! hz
  apply z.property
  funext i
  fin_cases i
  · exact hz.1
  · exact hz.2

/-- The genuine weighted orbit maps inside an ordinary scalar orbit. -/
theorem footballPower_weighted (k l : ℕ) (d : ℂˣ) (z : Fin 2 → ℂ) :
    footballPower k l (complexWeightedScale (bookWeights k l) d z) =
      complexWeightedScale unitWeights (d ^ (k*l)) (footballPower k l z) := by
  funext i
  have h : bookWeights k l i * crossWeights k l i = k*l := by
    fin_cases i
    · simp [bookWeights,crossWeights]
    · simp [bookWeights,crossWeights,mul_comm]
  change (d.val ^ bookWeights k l i * z i) ^ crossWeights k l i =
    ((d ^ (k*l) : ℂˣ).val ^ (1 : ℕ)) * (z i ^ crossWeights k l i)
  rw [mul_pow,← pow_mul,h,Units.val_pow_eq_pow_val,pow_one]

private theorem zpow_pow_swap (x : ℂˣ) (a : ℤ) (n : ℕ) : (x^a)^n = (x^n)^a := by
  rw [← zpow_natCast (x^a),← zpow_mul,mul_comm a (n : ℤ),zpow_mul,zpow_natCast]

private theorem compat_coprime_units {k l : ℕ} (hkl : k.Coprime l)
    {x y : ℂˣ} (hxy : x^l = y^k) : ∃ d : ℂˣ, d^k = x ∧ d^l = y := by
  let A := Nat.gcdA k l
  let B := Nat.gcdB k l
  have hb : (k : ℤ)*A + (l : ℤ)*B = 1 := by
    have h := (Nat.gcd_eq_gcd_ab k l).symm
    rw [hkl.gcd_eq_one] at h
    exact h
  refine ⟨x^A*y^B, ?_, ?_⟩
  · rw [mul_pow,zpow_pow_swap,zpow_pow_swap,← hxy,
      ← zpow_natCast x k,← zpow_natCast x l,← zpow_mul,← zpow_mul,← zpow_add,hb,zpow_one]
  · rw [mul_pow,zpow_pow_swap,zpow_pow_swap,hxy,
      ← zpow_natCast y k,← zpow_natCast y l,← zpow_mul,← zpow_mul,← zpow_add,hb,zpow_one]

private theorem eq_zero_iff_of_power {n : ℕ} (hn : 0 < n) {a b : ℂ} (c : ℂˣ)
    (h : a^n = c.val*b^n) : a = 0 ↔ b = 0 := by
  constructor
  · intro ha
    rw [ha,zero_pow hn.ne'] at h
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h.symm).resolve_left (Units.ne_zero c))
  · intro hb
    rw [hb,zero_pow hn.ne',mul_zero] at h
    exact eq_zero_of_pow_eq_zero h

private theorem unit_root {n : ℕ} (hn : 0 < n) {a : ℂ} (ha : a ≠ 0) :
    ∃ u : ℂˣ, u.val^n = a := by
  let z : ℂ := a ^ ((n : ℂ)⁻¹ : ℂ)
  have hz : z^n = a := Complex.cpow_nat_inv_pow a hn.ne'
  have hz₀ : z ≠ 0 := by
    intro h
    rw [h,zero_pow hn.ne'] at hz
    exact ha hz.symm
  exact ⟨Units.mk0 z hz₀,hz⟩

/-- Actual cross-power fibers are exactly the original weighted C× orbits;
unit coordinates and the two exceptional axes are treated separately. -/
theorem footballPower_exact_fibers (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hkl : k.Coprime l) (a b : NonzeroVector 2) :
    (∃ c : ℂˣ, complexWeightedScale unitWeights c (footballPower k l b.val) =
      footballPower k l a.val) ↔
    (∃ d : ℂˣ, complexWeightedScale (bookWeights k l) d b.val = a.val) := by
  constructor
  · rintro ⟨c,hc⟩
    have hc₀ : a.val 0 ^ l = c.val * b.val 0 ^ l := by
      simpa [complexWeightedScale,unitWeights,footballPower,crossWeights] using (congrFun hc 0).symm
    have hc₁ : a.val 1 ^ k = c.val * b.val 1 ^ k := by
      simpa [complexWeightedScale,unitWeights,footballPower,crossWeights] using (congrFun hc 1).symm
    have h₀ := eq_zero_iff_of_power hl c hc₀
    have h₁ := eq_zero_iff_of_power hk c hc₁
    by_cases hb₀ : b.val 0 = 0
    · have hb₁ := (vector_has_nonzero b).resolve_left (not_not_intro hb₀)
      have ha₁ : a.val 1 ≠ 0 := fun h => hb₁ (h₁.mp h)
      obtain ⟨d,hd⟩ := unit_root hl (div_ne_zero ha₁ hb₁)
      refine ⟨d,?_⟩
      funext i
      fin_cases i
      · change d.val^k*b.val 0 = a.val 0
        rw [hb₀,mul_zero,h₀.mpr hb₀]
      · change d.val^l*b.val 1 = a.val 1
        rw [hd,div_mul_cancel₀ _ hb₁]
    · have ha₀ : a.val 0 ≠ 0 := fun h => hb₀ (h₀.mp h)
      by_cases hb₁ : b.val 1 = 0
      · obtain ⟨d,hd⟩ := unit_root hk (div_ne_zero ha₀ hb₀)
        refine ⟨d,?_⟩
        funext i
        fin_cases i
        · change d.val^k*b.val 0 = a.val 0
          rw [hd,div_mul_cancel₀ _ hb₀]
        · change d.val^l*b.val 1 = a.val 1
          rw [hb₁,mul_zero,h₁.mpr hb₁]
      · have ha₁ : a.val 1 ≠ 0 := fun h => hb₁ (h₁.mp h)
        let x : ℂˣ := Units.mk0 (a.val 0 / b.val 0) (div_ne_zero ha₀ hb₀)
        let y : ℂˣ := Units.mk0 (a.val 1 / b.val 1) (div_ne_zero ha₁ hb₁)
        have hxy : x^l = y^k := by
          apply Units.ext
          simp only [Units.val_pow_eq_pow_val,x,y,Units.val_mk0,div_pow,hc₀,hc₁]
          rw [mul_div_cancel_right₀ _ (pow_ne_zero l hb₀),
            mul_div_cancel_right₀ _ (pow_ne_zero k hb₁)]
        obtain ⟨d,hd₀,hd₁⟩ := compat_coprime_units hkl hxy
        have hd₀' : d.val^k = a.val 0 / b.val 0 := by
          simpa [x,Units.val_pow_eq_pow_val] using congrArg (fun u : ℂˣ => u.val) hd₀
        have hd₁' : d.val^l = a.val 1 / b.val 1 := by
          simpa [y,Units.val_pow_eq_pow_val] using congrArg (fun u : ℂˣ => u.val) hd₁
        refine ⟨d,?_⟩
        funext i
        fin_cases i
        · change d.val^k*b.val 0 = a.val 0
          rw [hd₀',div_mul_cancel₀ _ hb₀]
        · change d.val^l*b.val 1 = a.val 1
          rw [hd₁',div_mul_cancel₀ _ hb₁]
  · rintro ⟨d,hd⟩
    exact ⟨d^(k*l),(footballPower_weighted k l d b.val).symm.trans
      (congrArg (footballPower k l) hd)⟩

/-- Every actual ordinary projective representative lifts to a crossed-power
representative, including when one coordinate is zero. -/
theorem footballPower_surjective (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    Surjective (footballPowerNonzero k l) := by
  intro z
  let r : Fin 2 → ℂ := fun i => z.val i ^ ((crossWeights k l i : ℂ)⁻¹ : ℂ)
  have hn (i : Fin 2) : crossWeights k l i ≠ 0 := by
    fin_cases i
    · exact hl.ne'
    · exact hk.ne'
  have hpow : footballPower k l r = z.val := by
    funext i
    exact Complex.cpow_nat_inv_pow (z.val i) (hn i)
  have hr : r ≠ 0 := by
    intro h
    apply z.property
    funext i
    have hi := congrFun hpow i
    rw [h] at hi
    change (0 : ℂ) ^ crossWeights k l i = z.val i at hi
    rw [zero_pow (hn i)] at hi
    exact hi.symm
  exact ⟨⟨r,hr⟩,Subtype.ext hpow⟩


private theorem mk_eq_iff {w : Fin 2 → ℕ} {a b : NonzeroVector 2} :
    complexQuotientMk w a = complexQuotientMk w b ↔
      ∃ c : ℂˣ, complexWeightedScale w c b.val = a.val := by
  letI := complexNonzeroAction w
  constructor
  · intro h
    obtain ⟨c,hc⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
    exact ⟨c,congrArg Subtype.val hc⟩
  · rintro ⟨c,hc⟩
    exact Quotient.sound (MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨c,Subtype.ext hc⟩))

private theorem football_power_descends (k l : ℕ) (a b : NonzeroVector 2)
    (h : letI := complexNonzeroAction (bookWeights k l)
         MulAction.orbitRel ℂˣ (NonzeroVector 2) a b) :
    complexQuotientMk unitWeights (footballPowerNonzero k l a) =
      complexQuotientMk unitWeights (footballPowerNonzero k l b) := by
  letI := complexNonzeroAction (bookWeights k l)
  obtain ⟨d,hd⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
  have he : complexWeightedScale (bookWeights k l) d b.val = a.val := congrArg Subtype.val hd
  exact mk_eq_iff.mpr ⟨d^(k*l),(footballPower_weighted k l d b.val).symm.trans
    (congrArg (footballPower k l) he)⟩

/-- Native quotient descent, using existing true nonzero-vector actions. -/
def actualFootballCrossPowerMap (k l : ℕ) :
    ComplexProjectiveQuotient (bookWeights k l) → ComplexProjectiveQuotient unitWeights := by
  letI := complexNonzeroAction (bookWeights k l)
  exact Quotient.lift (fun z => complexQuotientMk unitWeights (footballPowerNonzero k l z))
    (football_power_descends k l)

theorem actualFootballCrossPowerMap_mk (k l : ℕ) (z : NonzeroVector 2) :
    actualFootballCrossPowerMap k l (complexQuotientMk (bookWeights k l) z) =
      complexQuotientMk unitWeights (footballPowerNonzero k l z) := rfl

theorem actualFootballCrossPowerMap_continuous (k l : ℕ) :
    Continuous (actualFootballCrossPowerMap k l) := by
  letI := complexNonzeroAction (bookWeights k l)
  have hp : Continuous (footballPowerNonzero k l) := by
    apply Continuous.subtype_mk
    exact continuous_pi (fun i => ((continuous_apply i).comp continuous_subtype_val).pow _)
  exact ((show Continuous (complexQuotientMk unitWeights) from continuous_quot_mk).comp hp).quotient_lift
    (football_power_descends k l)

theorem actualFootballCrossPowerMap_bijective (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hkl : k.Coprime l) : Bijective (actualFootballCrossPowerMap k l) := by
  letI := complexNonzeroAction (bookWeights k l)
  letI := complexNonzeroAction unitWeights
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y fun a b h => ?_
    change complexQuotientMk unitWeights (footballPowerNonzero k l a) =
      complexQuotientMk unitWeights (footballPowerNonzero k l b) at h
    exact mk_eq_iff.mpr ((footballPower_exact_fibers k l hk hl hkl a b).mp (mk_eq_iff.mp h))
  · intro x
    refine Quotient.inductionOn x fun a => ?_
    obtain ⟨b,hb⟩ := footballPower_surjective k l hk hl a
    exact ⟨complexQuotientMk (bookWeights k l) b,
      (actualFootballCrossPowerMap_mk k l b).trans (congrArg (complexQuotientMk unitWeights) hb)⟩

#print axioms footballPower_weighted
#print axioms footballPower_exact_fibers
#print axioms footballPower_surjective
#print axioms actualFootballCrossPowerMap_mk
#print axioms actualFootballCrossPowerMap_continuous
#print axioms actualFootballCrossPowerMap_bijective
end CannasHarness.Chapter24ActualFootballCrossPowers
