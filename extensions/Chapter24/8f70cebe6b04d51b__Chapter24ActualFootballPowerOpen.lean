import CannasHarness.Chapter24ActualFootballCrossPowers
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.ConstMulAction

/-! Actual underlying homeomorphism for the coprime football. Each
coordinate power is open through a root branch at the prescribed preimage,
including zero. The exact earlier cross powers descend openly to the same
literal ordinary scalar quotient; no orbifold or metric structure is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
noncomputable section
open Set Filter Topology

namespace CannasHarness.Chapter24ActualFootballPowerOpen

/-- A local root centered at the actual chosen preimage, including zero. -/
theorem power_local_right_inverse (n : ℕ) (hn : 0 < n) (x : ℂ) :
    ∃ r : ℂ → ℂ, r (x^n) = x ∧ ContinuousAt r (x^n) ∧
      ∀ᶠ y in 𝓝 (x^n), (r y)^n = y := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_cases hx : x = 0
  · subst x
    let p : ℂ := (n : ℂ)⁻¹
    let r : ℂ → ℂ := fun y => y ^ p
    have h0 : r 0 = 0 := Complex.zero_cpow (inv_ne_zero hnC)
    have hrPow (y : ℂ) : (r y)^n = y := Complex.cpow_nat_inv_pow y hn.ne'
    have hrC : ContinuousAt r 0 := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε^n,pow_pos hε n,?_⟩
      intro y hy
      rw [dist_zero_right] at hy
      rw [h0,dist_zero_right]
      have he : ‖r y‖^n = ‖y‖ := by rw [← norm_pow,hrPow]
      by_contra! hbad
      have hh := pow_le_pow_left₀ hε.le hbad n
      rw [he] at hh
      exact (not_le_of_gt hy) hh
    rw [zero_pow hn.ne']
    exact ⟨r,h0,hrC,Eventually.of_forall hrPow⟩
  · let a := x^n
    have ha : a ≠ 0 := pow_ne_zero n hx
    let r : ℂ → ℂ := fun y => x * Complex.exp (Complex.log (y/a)/(n : ℂ))
    have h0 : r a = x := by
      simp [r,ha]
    have hs : a/a ∈ Complex.slitPlane := by simp [ha]
    have hd : Continuous (fun y : ℂ => y/a) := continuous_id.div_const a
    have hlog : ContinuousAt (fun y : ℂ => Complex.log (y/a)) a := hd.continuousAt.clog hs
    have hrC : ContinuousAt r a :=
      continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp (hlog.div_const (n : ℂ)))
    have hNear : ∀ᶠ y : ℂ in 𝓝 a, y ≠ 0 :=
      isClosed_singleton.isOpen_compl.mem_nhds ha
    refine ⟨r,h0,hrC,?_⟩
    filter_upwards [hNear] with y hy
    change (x * Complex.exp (Complex.log (y/a)/(n : ℂ))) ^ n = y
    rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hnC,
      Complex.exp_log (div_ne_zero hy ha)]
    change a*(y/a) = y
    rw [mul_comm,div_mul_cancel₀ _ ha]

theorem positive_complex_power_isOpenMap (n : ℕ) (hn : 0 < n) :
    IsOpenMap (fun z : ℂ => z^n) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,hr,hc,he⟩ := power_local_right_inverse n hn x
  have hPre : r ⁻¹' U ∈ 𝓝 (x^n) :=
    hc.preimage_mem_nhds (by rw [hr]; exact hU.mem_nhds hx)
  filter_upwards [hPre,he] with y hy hye
  exact ⟨r y,hy,hye⟩


open Function
open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24ActualFootballCrossPowers

private theorem footballPower_isOpenMap (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    IsOpenMap (footballPower k l) := by
  let f : Fin 2 → ℂ → ℂ := fun i z => z^crossWeights k l i
  have hpos (i : Fin 2) : 0 < crossWeights k l i := by
    fin_cases i
    · exact hl
    · exact hk
  exact IsOpenMap.piMap (f := f) (fun i => positive_complex_power_isOpenMap _ (hpos i))
    (Eventually.of_forall fun i z => ⟨z ^ ((crossWeights k l i : ℂ)⁻¹ : ℂ),
      Complex.cpow_nat_inv_pow z (hpos i).ne'⟩)

private theorem nonzeroVectors_open : IsOpen {v : Fin 2 → ℂ | v ≠ 0} :=
  isClosed_singleton.isOpen_compl

theorem actualFootballPowerNonzero_isOpenMap (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    IsOpenMap (footballPowerNonzero k l) := by
  let e := nonzeroVectors_open.isOpenEmbedding_subtypeVal
  apply e.isOpenMap_iff.mpr
  exact (footballPower_isOpenMap k l hk hl).comp e.isOpenMap

private theorem nativeScalarMk_open : IsOpenMap (complexQuotientMk unitWeights) := by
  letI := complexNonzeroAction unitWeights
  letI : ContinuousConstSMul ℂˣ (NonzeroVector 2) := ⟨fun c => by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => continuous_const.mul
      ((continuous_apply i).comp continuous_subtype_val)⟩
  exact MulAction.isOpenQuotientMap_quotientMk.isOpenMap

theorem actualFootballCrossPowerMap_isOpenMap (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    IsOpenMap (actualFootballCrossPowerMap k l) := by
  letI := complexNonzeroAction (bookWeights k l)
  have hc : Continuous (complexQuotientMk (bookWeights k l)) := continuous_quot_mk
  have hs : Surjective (complexQuotientMk (bookWeights k l)) := Quotient.mk_surjective
  have he : actualFootballCrossPowerMap k l ∘ complexQuotientMk (bookWeights k l) =
      complexQuotientMk unitWeights ∘ footballPowerNonzero k l := rfl
  have ho : IsOpenMap (actualFootballCrossPowerMap k l ∘ complexQuotientMk (bookWeights k l)) := by
    rw [he]
    exact nativeScalarMk_open.comp (actualFootballPowerNonzero_isOpenMap k l hk hl)
  intro U hU
  have h := ho _ (hU.preimage hc)
  rw [image_comp,hs.image_preimage] at h
  exact h

/-- The original football's underlying quotient homeomorphism; the exact
forward map is the already verified cross powers, not a replacement map. -/
def actualFootballCrossPowerHomeomorph (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hkl : k.Coprime l) :
    ComplexProjectiveQuotient (bookWeights k l) ≃ₜ ComplexProjectiveQuotient unitWeights :=
  (Equiv.ofBijective (actualFootballCrossPowerMap k l)
    (actualFootballCrossPowerMap_bijective k l hk hl hkl)).toHomeomorphOfContinuousOpen
    (actualFootballCrossPowerMap_continuous k l) (actualFootballCrossPowerMap_isOpenMap k l hk hl)

theorem actualFootballCrossPowerHomeomorph_mk (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hkl : k.Coprime l) (z : NonzeroVector 2) :
    actualFootballCrossPowerHomeomorph k l hk hl hkl (complexQuotientMk (bookWeights k l) z) =
      complexQuotientMk unitWeights (footballPowerNonzero k l z) :=
  actualFootballCrossPowerMap_mk k l z

#print axioms actualFootballPowerNonzero_isOpenMap
#print axioms actualFootballCrossPowerMap_isOpenMap
#print axioms actualFootballCrossPowerHomeomorph_mk

#print axioms power_local_right_inverse
#print axioms positive_complex_power_isOpenMap
end CannasHarness.Chapter24ActualFootballPowerOpen
