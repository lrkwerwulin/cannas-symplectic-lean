import CannasHarness.CodexAIGCChapter24WeightedCircleOrbitInvariants
import CannasHarness.CodexAIGCChapter24WeightedCircleIntrinsicEllipsoid
import Mathlib.Topology.Homeomorph.Lemmas

/-! Cannas §24.5: the actual weighted orbit quotient has the topology of the
range of the two weighted invariants. No smooth orbifold structure is asserted. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch24WeightedCircle
open Ch23MomentImage

abbrev weightedInvariantRange (k : ℕ) (ξ : ℝ) :=
  Set.range (fun z : NegativeLevel k ξ => weightedOrbitInvariant k z.val)

private theorem continuous_weightedInvariant (k : ℕ) (ξ : ℝ) :
    Continuous (fun z : NegativeLevel k ξ => weightedOrbitInvariant k z.val) := by
  have h1 : Continuous (fun z : NegativeLevel k ξ => z.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have h2 : Continuous (fun z : NegativeLevel k ξ => z.val.2) :=
    continuous_snd.comp continuous_subtype_val
  exact (Complex.continuous_normSq.comp h2).prodMk
    (h1.mul ((Complex.continuous_conj.comp h2).pow k))

/-- Compact-to-Hausdorff identifies the actual orbit quotient topology with the
subspace topology on the invariant range in ℝ × ℂ. -/
def negativeLevelOrbitHomeomorphInvariantRange (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    letI : MulAction Circle (NegativeLevel k ξ) := negativeLevelCircleAction k ξ
    MulAction.orbitRel.Quotient Circle (NegativeLevel k ξ) ≃ₜ weightedInvariantRange k ξ := by
  letI : MulAction Circle (NegativeLevel k ξ) := negativeLevelCircleAction k ξ
  letI : CompactSpace UnitSphere3 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : SphereAmbient) 1)
  letI : Fact (Module.finrank ℝ SphereAmbient = 3 + 1) :=
    ⟨by
      rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).toLinearEquiv.finrank_eq]
      simp [Module.finrank_prod, Complex.finrank_real_complex]⟩
  letI := regularFiberChartedSpace (E := ℂ × ℂ) (moment k) ξ (moment_contMDiff k)
    (fun p => moment_negative_regular k hk ξ hξ p.val p.property)
  let e := (negativeLevelSphereDiffeomorph k hk ξ hξ).toHomeomorph
  letI : CompactSpace (NegativeLevel k ξ) := e.symm.surjective.compactSpace e.symm.continuous
  let f (z : NegativeLevel k ξ) : weightedInvariantRange k ξ :=
    ⟨weightedOrbitInvariant k z.val, ⟨z, rfl⟩⟩
  have hf : Continuous f :=
    (continuous_weightedInvariant k ξ).subtype_mk (fun z => ⟨z, rfl⟩)
  have hs (z w : NegativeLevel k ξ) (h : MulAction.orbitRel Circle _ z w) :
      f z = f w :=
    Subtype.ext ((negativeLevel_orbitRel_iff_invariant k hk ξ hξ w z).mp h)
  let qf : MulAction.orbitRel.Quotient Circle (NegativeLevel k ξ) → weightedInvariantRange k ξ :=
    Quotient.lift f hs
  have hq : Continuous qf := hf.quotient_lift hs
  have hinj : Function.Injective qf := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro z w h
    apply Quotient.sound
    apply (negativeLevel_orbitRel_iff_invariant k hk ξ hξ w z).mpr
    exact congrArg Subtype.val h
  have hsurj : Function.Surjective qf := by
    rintro ⟨v,z,rfl⟩
    exact ⟨Quotient.mk _ z,rfl⟩
  exact (show Continuous (Equiv.ofBijective qf ⟨hinj, hsurj⟩) from hq).homeoOfEquivCompactToT2

/-- A concrete equation obeyed by the invariant range, including its two vanishing
phase fibers. This assertion is only the inclusion into the displayed locus. -/
theorem weightedInvariantRange_equation (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ)
    {v : ℝ × ℂ} (hv : v ∈ weightedInvariantRange k ξ) :
    0 ≤ v.1 ∧ v.1 ≤ -2 * ξ ∧
      Complex.normSq v.2 = ((-2 * ξ - v.1) / k) * v.1 ^ k := by
  obtain ⟨z,rfl⟩ := hv
  have h0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hl := z.property
  change -((k : ℝ) * Complex.normSq z.val.1 + Complex.normSq z.val.2) / 2 = ξ at hl
  have h1 : Complex.normSq z.val.1 = (-2 * ξ - Complex.normSq z.val.2) / k := by
    rw [eq_div_iff h0.ne']
    linarith
  change 0 ≤ Complex.normSq z.val.2 ∧ Complex.normSq z.val.2 ≤ -2 * ξ ∧
    Complex.normSq (z.val.1 * (starRingEnd ℂ z.val.2)^k) =
      ((-2 * ξ - Complex.normSq z.val.2) / k) * Complex.normSq z.val.2 ^ k
  refine ⟨Complex.normSq_nonneg _, ?_, ?_⟩
  · linarith [mul_nonneg h0.le (Complex.normSq_nonneg z.val.1)]
  · rw [map_mul, map_pow, Complex.normSq_conj, h1]

/-- The range is precisely the explicit weighted circle-fiber locus; the
endpoint fibers collapse to a point, because their squared radii are zero. -/
theorem mem_weightedInvariantRange_iff (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (v : ℝ × ℂ) :
    v ∈ weightedInvariantRange k ξ ↔
      0 ≤ v.1 ∧ v.1 ≤ -2 * ξ ∧
        Complex.normSq v.2 = ((-2 * ξ - v.1) / k) * v.1 ^ k := by
  constructor
  · exact weightedInvariantRange_equation k hk ξ
  · rintro ⟨h0, h1, hq⟩
    have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hkn : k ≠ 0 := by omega
    let s := Real.sqrt v.1
    have hs : Complex.normSq (s : ℂ) = v.1 := by
      rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt h0]
    have hconj : starRingEnd ℂ (s : ℂ) = (s : ℂ) := Complex.conj_ofReal _
    let r := (-2 * ξ - v.1) / (k : ℝ)
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr h1) hkR.le
    have hm (a : ℂ) (ha : Complex.normSq a = r) :
        moment k (a, (s : ℂ)) = ξ := by
      unfold moment
      rw [ha, hs]
      dsimp only [r]
      rw [mul_comm (k : ℝ), div_mul_cancel₀ _ hkR.ne']
      ring
    by_cases hv : v.1 = 0
    · have hv' : v.2 = 0 := Complex.normSq_eq_zero.mp (by simpa [hv,zero_pow hkn] using hq)
      let a : ℂ := ↑(Real.sqrt r)
      have ha : Complex.normSq a = r := by
        rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hr]
      refine ⟨⟨(a, (s : ℂ)),hm a ha⟩, Prod.ext hs ?_⟩
      change a * (starRingEnd ℂ (s : ℂ))^k = v.2
      rw [hconj,hv']
      have hz : s = 0 := by simp [s,hv]
      rw [hz,Complex.ofReal_zero,zero_pow hkn,mul_zero]
    · have hs0 : (s : ℂ) ≠ 0 := by
        intro he
        exact hv (hs.symm.trans (by rw [he,map_zero]))
      let a : ℂ := v.2 / (s : ℂ)^k
      have ha : Complex.normSq a = r := by
        dsimp only [a]
        rw [Complex.normSq_div, map_pow, hs, hq]
        exact mul_div_cancel_right₀ _ (pow_ne_zero _ hv)
      refine ⟨⟨(a, (s : ℂ)),hm a ha⟩, Prod.ext hs ?_⟩
      change a * (starRingEnd ℂ (s : ℂ))^k = v.2
      rw [hconj]
      exact div_mul_cancel₀ _ (pow_ne_zero _ hs0)

#print axioms mem_weightedInvariantRange_iff
#print axioms negativeLevelOrbitHomeomorphInvariantRange
#print axioms weightedInvariantRange_equation
end CannasHarness.Smooth.Ch24WeightedCircle
