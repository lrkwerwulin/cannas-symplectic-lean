import CannasHarness.Chapter05LocalBoundaryDefining
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05NonGrazingCollision
open Ch05InwardChordHomeomorph Ch05ReversibleFreeFlight Ch05ActualInwardCone
open Ch05CanonicalInwardNormal Ch05ActualInwardHalfPlane Ch05ActualAnnulusPhase
open Ch05OriginalChiOrientation Ch05LocalBoundaryDefining

/-- Non-grazing is DERIVED at the actual first positive collision. The
true backwards ray enters the body, hence has strictly positive native
inward-normal component. No transverse collision is assumed. -/
theorem actual_exit_normal_strict (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (s : InwardPhase K) :
    inner ℝ (inwardNormal K χ hb (interiorPoint K hK.isClosed hs χ hb hu)
      ⟨exitPoint K hK hs s, (exit_spec K hK hs s).endpoint⟩) s.1.2 < 0 := by
  let c := interiorPoint K hK.isClosed hs χ hb hu
  have hc : c ∈ interior K := interiorPoint_mem K hK.isClosed hs χ hb hu
  let r := freeFlightHomeomorph K hK hs s
  have hv := freeFlight_value K hK hs s
  have hp : r.1.1 = exitPoint K hK hs s := congrArg Prod.fst hv
  have hv2 := congrArg (fun q : ℂ × ℂ => q.2) hv
  have hv' : r.1.2 = s.1.2 := hv2
  have hentry : -s.1.2 ∈ Entry K (exitPoint K hK hs s) := by
    obtain ⟨δ, hδ, hi⟩ := r.2.2.2
    refine ⟨δ, hδ, ?_⟩
    rw [hp, hv'] at hi
    simpa only [smul_neg, sub_eq_add_neg] using hi
  have hh := (entry_iff_normal_positive K hK.isClosed hs χ hχ hb hu c hc
    ⟨exitPoint K hK hs s, (exit_spec K hK hs s).endpoint⟩ (-s.1.2)).mp hentry
  rw [normalCoord_eq_inner, real_inner_comm, inner_neg_right] at hh
  linarith

/-- The normal to ANY original parameter of the true next collision
has nonzero pairing with the physical incoming unit velocity. No
period-class identification or curvature is needed for this fact. -/
theorem actual_exit_arcNormal_ne_zero (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (s : InwardPhase K) (a : ℝ)
    (ha : χ a = exitPoint K hK hs s) : inner ℝ (arcNormal χ a) s.1.2 ≠ 0 := by
  let c := interiorPoint K hK.isClosed hs χ hb hu
  have hc : c ∈ interior K := interiorPoint_mem K hK.isClosed hs χ hb hu
  let p : frontier K := ⟨exitPoint K hK hs s, (exit_spec K hK hs s).endpoint⟩
  have hp : originalBoundaryPoint K χ hb a = p := Subtype.ext ha
  have hn : inner ℝ (inwardNormal K χ hb c p) s.1.2 < 0 :=
    actual_exit_normal_strict K hK hs χ hχ hb hu s
  rcases original_derivative_canonical_line K hK.isClosed hs χ hχ hb hu c hc a with ht | ht
  · have he : arcNormal χ a = -inwardNormal K χ hb c p := by
      rw [arcNormal, ht, hp, canonicalTangent, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
    rw [he, inner_neg_left]
    linarith
  · have he : arcNormal χ a = inwardNormal K χ hb c p := by
      rw [arcNormal, ht, hp, canonicalTangent, mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
    rw [he]
    exact ne_of_lt hn

/-- The scalar boundary equation has its actual nonzero physical-time
derivative at the genuine first collision. ρ's covector is the one
constructed in the previous module, not a transverse derivative witness. -/
theorem actual_exit_equation_derivative (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (s : InwardPhase K) (a : ℝ)
    (ha : χ a = exitPoint K hK hs s) (ρ : ℂ → ℝ)
    (hρ : HasFDerivAt ρ (innerSL ℝ (arcNormal χ a)) (χ a)) :
    HasDerivAt (fun t => ρ (Ch05CompactRayExit.ray s.1.1 s.1.2 t))
      (inner ℝ (arcNormal χ a) s.1.2) (exitDuration K hK hs s) ∧
      inner ℝ (arcNormal χ a) s.1.2 ≠ 0 := by
  refine ⟨?_, actual_exit_arcNormal_ne_zero K hK hs χ hχ hb hu s a ha⟩
  have hρ' : HasFDerivAt ρ (innerSL ℝ (arcNormal χ a)) (exitPoint K hK hs s) := by
    rw [← ha]; exact hρ
  exact hρ'.comp_hasDerivAt _ (freeFlight_native_derivative K hK hs s _)

#print axioms actual_exit_normal_strict
#print axioms actual_exit_arcNormal_ne_zero
#print axioms actual_exit_equation_derivative
end CannasHarness.Smooth.Ch05NonGrazingCollision
