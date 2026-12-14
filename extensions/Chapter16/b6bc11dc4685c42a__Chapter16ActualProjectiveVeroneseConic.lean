import CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Cannas §16.8: a genuine nonlinear homogeneous projective example.
The normalized degree-two map [a:b] ↦ [a²:√2·a·b:b²] descends to the
literal complex-unit quotients. Its image is exactly Z₁² = 2 Z₀Z₂. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
noncomputable section
open Set Function Topology
open scoped Topology ContDiff
namespace CannasHarness.Ch16ProjectiveVeronese
open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart Chapter24ActualOrdinaryProjectivePivots
  Chapter24ActualOrdinaryProjectiveAtlas
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel

def veroneseWeight : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

theorem veroneseWeight_sq : veroneseWeight ^ 2 = 2 := by
  unfold veroneseWeight
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  norm_num

theorem veroneseWeight_ne_zero : veroneseWeight ≠ 0 := by
  intro h
  have hs := veroneseWeight_sq
  rw [h] at hs
  norm_num at hs

@[simp] theorem veroneseWeight_conj : (starRingEnd ℂ) veroneseWeight = veroneseWeight :=
  Complex.conj_ofReal _

def actualVeroneseHomogeneous (z : V 2) : V 3 :=
  ![z 0 ^ 2, veroneseWeight * z 0 * z 1, z 1 ^ 2]

@[simp] theorem actualVeroneseHomogeneous_zero (z : V 2) :
    actualVeroneseHomogeneous z 0 = z 0 ^ 2 := rfl

@[simp] theorem actualVeroneseHomogeneous_one (z : V 2) :
    actualVeroneseHomogeneous z 1 = veroneseWeight * z 0 * z 1 := rfl

@[simp] theorem actualVeroneseHomogeneous_two (z : V 2) :
    actualVeroneseHomogeneous z 2 = z 1 ^ 2 := rfl

theorem actualVeroneseHomogeneous_continuous : Continuous actualVeroneseHomogeneous := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_apply (0 : Fin 2)).pow 2
  · exact (continuous_const.mul (continuous_apply (0 : Fin 2))).mul (continuous_apply (1 : Fin 2))
  · exact (continuous_apply (1 : Fin 2)).pow 2

theorem actualVeroneseHomogeneous_smul (a : ℂ) (z : V 2) :
    actualVeroneseHomogeneous (a • z) = a^2 • actualVeroneseHomogeneous z := by
  funext i
  fin_cases i
  · change (a * z 0)^2 = (a^2) * (z 0)^2
    ring
  · change veroneseWeight * (a * z 0) * (a * z 1) =
      a^2 * (veroneseWeight * z 0 * z 1)
    ring
  · change (a * z 1)^2 = (a^2) * (z 1)^2
    ring

def actualVeroneseNonzero (z : NonzeroVector 2) : NonzeroVector 3 :=
  ⟨actualVeroneseHomogeneous z.val, by
    intro h
    apply z.property
    funext k
    have h0 : z.val 0 ^ 2 = 0 := congrFun h 0
    have h1 : z.val 1 ^ 2 = 0 := congrFun h 2
    fin_cases k
    · exact sq_eq_zero_iff.mp h0
    · exact sq_eq_zero_iff.mp h1⟩

/-- A literal rescaling by a nonzero complex unit in the same all-one quotient. -/
theorem projectiveOrdinaryMk_eq_scaled {d : ℕ} (z w : NonzeroVector (d+1))
    (a : ℂˣ) (h : a.val • w.val = z.val) :
    complexQuotientMk (ordinaryWeights (d+1)) z = complexQuotientMk (ordinaryWeights (d+1)) w := by
  letI := complexNonzeroAction (ordinaryWeights (d+1))
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  apply MulAction.mem_orbit_iff.mpr
  refine ⟨a,Subtype.ext (funext (fun k => ?_))⟩
  change a.val ^ 1 * w.val k = z.val k
  rw [pow_one]
  exact congrFun h k

private theorem actualVeronese_respects
    (z w : NonzeroVector 2)
    (h : letI := complexNonzeroAction (ordinaryWeights 2)
         MulAction.orbitRel ℂˣ (NonzeroVector 2) z w) :
    complexQuotientMk (ordinaryWeights 3) (actualVeroneseNonzero z) =
      complexQuotientMk (ordinaryWeights 3) (actualVeroneseNonzero w) := by
  letI := complexNonzeroAction (ordinaryWeights 2)
  obtain ⟨a,ha⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
  have he : a.val • w.val = z.val := by
    funext k
    have ht := congrFun (congrArg Subtype.val ha) k
    change a.val ^ 1 * w.val k = z.val k at ht
    change a.val * w.val k = z.val k
    simpa only [pow_one] using ht
  apply projectiveOrdinaryMk_eq_scaled (actualVeroneseNonzero z) (actualVeroneseNonzero w) (a^2)
  change (a.val)^2 • actualVeroneseHomogeneous w.val = actualVeroneseHomogeneous z.val
  rw [← actualVeroneseHomogeneous_smul,he]

def actualProjectiveVeronese : Q 1 → Q 2 := by
  letI := complexNonzeroAction (ordinaryWeights 2)
  exact Quotient.lift (fun z => complexQuotientMk (ordinaryWeights 3) (actualVeroneseNonzero z))
    actualVeronese_respects

@[simp] theorem actualProjectiveVeronese_mk (z : NonzeroVector 2) :
    actualProjectiveVeronese (complexQuotientMk (ordinaryWeights 2) z) =
      complexQuotientMk (ordinaryWeights 3) (actualVeroneseNonzero z) := rfl

theorem actualProjectiveVeronese_continuous : Continuous actualProjectiveVeronese := by
  have hw : Continuous actualVeroneseNonzero :=
    (actualVeroneseHomogeneous_continuous.comp continuous_subtype_val).subtype_mk _
  have h := ((show Continuous (complexQuotientMk (ordinaryWeights 3)) from continuous_quot_mk).comp hw)
  exact h.quotient_lift actualVeronese_respects

def actualHomogeneousConicEquation (z : V 3) : ℂ := z 1 ^ 2 - 2 * z 0 * z 2

theorem actualHomogeneousConicEquation_continuous : Continuous actualHomogeneousConicEquation :=
  ((continuous_apply (1 : Fin 3)).pow 2).sub
    ((continuous_const.mul (continuous_apply (0 : Fin 3))).mul (continuous_apply (2 : Fin 3)))

theorem actualHomogeneousConicEquation_smul (a : ℂ) (z : V 3) :
    actualHomogeneousConicEquation (a • z) = a^2 * actualHomogeneousConicEquation z := by
  change (a * z 1)^2 - 2 * (a * z 0) * (a * z 2) = a^2 * (z 1^2 - 2*z 0*z 2)
  ring

theorem actualHomogeneousConicEquation_veronese (z : V 2) :
    actualHomogeneousConicEquation (actualVeroneseHomogeneous z) = 0 := by
  change (veroneseWeight*z 0*z 1)^2 - 2*(z 0)^2*(z 1)^2 = 0
  rw [mul_pow,mul_pow,veroneseWeight_sq]
  ring

private theorem actualHomogeneousConic_respects
    (z w : NonzeroVector 3)
    (h : letI := complexNonzeroAction (ordinaryWeights 3)
         MulAction.orbitRel ℂˣ (NonzeroVector 3) z w) :
    (actualHomogeneousConicEquation z.val = 0) = (actualHomogeneousConicEquation w.val = 0) := by
  letI := complexNonzeroAction (ordinaryWeights 3)
  obtain ⟨a,ha⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
  have he : z.val = a.val • w.val := by
    funext k
    have ht := congrFun (congrArg Subtype.val ha) k
    change a.val ^ 1 * w.val k = z.val k at ht
    change z.val k = a.val * w.val k
    simpa only [pow_one] using ht.symm
  apply propext
  rw [he,actualHomogeneousConicEquation_smul]
  exact ⟨fun e => (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 (Units.ne_zero a)),
    fun e => by rw [e,mul_zero]⟩

/-- The actual zero locus of the quadratic polynomial on the quotient. -/
def actualProjectiveConic : Set (Q 2) := by
  letI := complexNonzeroAction (ordinaryWeights 3)
  exact Quotient.lift (fun z => actualHomogeneousConicEquation z.val = 0)
    actualHomogeneousConic_respects

@[simp] theorem actualProjectiveConic_mk (z : NonzeroVector 3) :
    complexQuotientMk (ordinaryWeights 3) z ∈ actualProjectiveConic ↔
      z.val 1 ^ 2 = 2 * z.val 0 * z.val 2 := by
  change actualHomogeneousConicEquation z.val = 0 ↔ _
  exact sub_eq_zero

theorem actualProjectiveConic_closed : IsClosed actualProjectiveConic := by
  have hQ : IsQuotientMap (complexQuotientMk (ordinaryWeights 3)) := isQuotientMap_quot_mk
  apply hQ.isCoinducing.isClosed_preimage.mp
  change IsClosed {z : NonzeroVector 3 | actualHomogeneousConicEquation z.val = 0}
  exact isClosed_eq (actualHomogeneousConicEquation_continuous.comp continuous_subtype_val)
    continuous_const

theorem actualProjectiveConic_endpoint_cover (q : Q 2) (hq : q ∈ actualProjectiveConic) :
    q ∈ (ordinaryStdChart (0 : Fin 3)).source ∨ q ∈ (ordinaryStdChart (2 : Fin 3)).source := by
  revert hq
  refine Quotient.inductionOn q (fun z hz => ?_)
  change complexQuotientMk (ordinaryWeights 3) z ∈ actualProjectiveConic at hz
  rw [actualProjectiveConic_mk] at hz
  change complexQuotientMk (ordinaryWeights 3) z ∈ (ordinaryStdChart (0 : Fin 3)).source ∨
    complexQuotientMk (ordinaryWeights 3) z ∈ (ordinaryStdChart (2 : Fin 3)).source
  rw [ordinaryStdChart_source,ordinaryStdChart_source,mem_coordinatePatch_mk_iff,mem_coordinatePatch_mk_iff]
  by_contra h
  push Not at h
  obtain ⟨h0,h2⟩ := h
  apply z.property
  funext i
  have h1 : z.val 1 ^ 2 = 0 := by rw [hz,h0, mul_zero,zero_mul]
  fin_cases i
  · exact h0
  · exact sq_eq_zero_iff.mp h1
  · exact h2

theorem actualProjectiveVeronese_range : range actualProjectiveVeronese = actualProjectiveConic := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    refine Quotient.inductionOn p (fun z => ?_)
    change actualProjectiveVeronese (complexQuotientMk (ordinaryWeights 2) z) ∈ actualProjectiveConic
    rw [actualProjectiveVeronese_mk]
    exact actualHomogeneousConicEquation_veronese z.val
  · refine Quotient.inductionOn q (fun z hz => ?_)
    change complexQuotientMk (ordinaryWeights 3) z ∈ actualProjectiveConic at hz
    have hZ := actualProjectiveConic_mk z |>.mp hz
    by_cases h0 : z.val 0 = 0
    · have h1 : z.val 1 = 0 := sq_eq_zero_iff.mp (by rw [hZ,h0,mul_zero,zero_mul])
      have h2 : z.val 2 ≠ 0 := by
        intro h₂
        apply z.property
        funext i
        fin_cases i
        · exact h0
        · exact h1
        · exact h₂
      let w : NonzeroVector 2 := ⟨![0,1],fun h => one_ne_zero (congrFun h (1 : Fin 2))⟩
      refine ⟨complexQuotientMk (ordinaryWeights 2) w,?_⟩
      rw [actualProjectiveVeronese_mk]
      apply (projectiveOrdinaryMk_eq_scaled z (actualVeroneseNonzero w) (Units.mk0 _ h2) ?_).symm
      funext i
      fin_cases i
      · change z.val 2 * (0 : ℂ)^2 = z.val 0
        rw [h0,zero_pow (by decide),mul_zero]
      · change z.val 2 * (veroneseWeight * 0 * 1) = z.val 1
        rw [h1,mul_zero,zero_mul,mul_zero]
      · change z.val 2 * (1 : ℂ)^2 = z.val 2
        rw [one_pow,mul_one]
    · let t := z.val 1 / (veroneseWeight * z.val 0)
      have ht : (veroneseWeight * z.val 0) * t = z.val 1 :=
        mul_div_cancel₀ _ (mul_ne_zero veroneseWeight_ne_zero h0)
      have hstar : 2 * z.val 0 * (z.val 0 * t^2) = (2 * z.val 0) * z.val 2 := by
        calc
          _ = (veroneseWeight * z.val 0 * t)^2 := by
            rw [mul_pow,mul_pow,veroneseWeight_sq]
            ring
          _ = _ := by rw [ht,hZ]
      have ht2 : z.val 0 * t^2 = z.val 2 :=
        mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) h0) hstar
      let w : NonzeroVector 2 := ⟨![1,t],fun h => one_ne_zero (congrFun h (0 : Fin 2))⟩
      refine ⟨complexQuotientMk (ordinaryWeights 2) w,?_⟩
      rw [actualProjectiveVeronese_mk]
      apply (projectiveOrdinaryMk_eq_scaled z (actualVeroneseNonzero w) (Units.mk0 _ h0) ?_).symm
      funext i
      fin_cases i
      · change z.val 0 * (1 : ℂ)^2 = z.val 0
        rw [one_pow,mul_one]
      · change z.val 0 * (veroneseWeight * 1 * t) = z.val 1
        exact (by rw [mul_one]; ring : _ = _).trans ht
      · exact ht2

#print axioms veroneseWeight_sq
#print axioms actualVeroneseHomogeneous_smul
#print axioms actualProjectiveVeronese
#print axioms actualProjectiveVeronese_continuous
#print axioms actualProjectiveConic_mk
#print axioms actualProjectiveConic_closed
#print axioms actualProjectiveConic_endpoint_cover
#print axioms actualProjectiveVeronese_range
end CannasHarness.Ch16ProjectiveVeronese
