import CannasHarness.Chapter24ActualWeightedLocalEffectiveBall

/-! Cannas da Silva §24.5. Effectivization of the actual weighted
complex projective quotient, by the literal identity on nonzero
coordinate vectors. The same actual stabilizer-ball charts commute
with this comparison. Not a rerun of the old circle-level comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000

noncomputable section
open Set Function Topology

namespace CannasHarness.Chapter24ActualWeightedProjectiveEffectivization

open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart Chapter24EffectiveWeightedProjectivization
  Chapter24ActualWeightedResidualBall Chapter24ActualWeightedStabilizerChart
  Chapter24ActualWeightedLocalEffectiveBall

variable {n : ℕ}

/-- Take the actual d-th power in the original complex unit group. -/
def actualWeightedComplex_effectivePower (w : Fin n → ℕ) : ℂˣ →* ℂˣ :=
  powMonoidHom (commonWeightGcd w)

theorem actualWeightedComplex_effectivePower_surjective (w : Fin n → ℕ)
    (hd : 0 < commonWeightGcd w) : Surjective (actualWeightedComplex_effectivePower w) := by
  intro c
  let a := centeredRoot (commonWeightGcd w) 1 (c : ℂ)
  let u := Units.mk0 a (Complex.exp_ne_zero _)
  refine ⟨u,Units.ext ?_⟩
  change a ^ commonWeightGcd w = (c : ℂ)
  exact centeredRoot_pow (commonWeightGcd w) hd one_ne_zero (Units.ne_zero c)

theorem actualWeightedComplex_effectiveScale (w : Fin n → ℕ) (u : ℂˣ) (z : Fin n → ℂ) :
    complexWeightedScale (effectiveWeights w) (actualWeightedComplex_effectivePower w u) z =
      complexWeightedScale w u z := by
  funext k
  change ((u ^ commonWeightGcd w : ℂˣ) : ℂ)^effectiveWeights w k * z k =
    (u : ℂ)^w k * z k
  rw [Units.val_pow_eq_pow_val,← pow_mul,← weight_factor_exact]

private theorem actualWeightedComplex_effectiveAction (w : Fin n → ℕ) (u : ℂˣ) (z : NonzeroVector n) :
    (complexNonzeroAction (effectiveWeights w)).toSMul.smul (actualWeightedComplex_effectivePower w u) z =
      (complexNonzeroAction w).toSMul.smul u z :=
  Subtype.ext (actualWeightedComplex_effectiveScale w u z)

private def actualWeightedComplexOrbitSetoid (w : Fin n → ℕ) : Setoid (NonzeroVector n) :=
  letI := complexNonzeroAction w
  MulAction.orbitRel ℂˣ (NonzeroVector n)

private theorem actualWeightedComplexOrbit_iff (w : Fin n → ℕ) (a b : NonzeroVector n) :
    actualWeightedComplexOrbitSetoid w a b ↔ ∃ u : ℂˣ, (complexNonzeroAction w).toSMul.smul u b = a := by
  letI := complexNonzeroAction w
  letI : SMul ℂˣ (NonzeroVector n) := (complexNonzeroAction w).toSMul
  exact MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff

theorem actualWeightedComplexOrbit_effective_iff (w : Fin n → ℕ) (hd : 0 < commonWeightGcd w)
    (a b : NonzeroVector n) :
    (letI := complexNonzeroAction w; MulAction.orbitRel ℂˣ (NonzeroVector n) a b) ↔
      (letI := complexNonzeroAction (effectiveWeights w); MulAction.orbitRel ℂˣ (NonzeroVector n) a b) := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (actualWeightedComplexOrbit_iff w a b).1 h
    exact (actualWeightedComplexOrbit_iff (effectiveWeights w) a b).2
      ⟨actualWeightedComplex_effectivePower w u,(actualWeightedComplex_effectiveAction w u b).trans hu⟩
  · intro h
    obtain ⟨u,hu⟩ := (actualWeightedComplexOrbit_iff (effectiveWeights w) a b).1 h
    obtain ⟨c,hc⟩ := actualWeightedComplex_effectivePower_surjective w hd u
    apply (actualWeightedComplexOrbit_iff w a b).2
    refine ⟨c,(actualWeightedComplex_effectiveAction w c b).symm.trans ?_⟩
    rwa [hc]

/-- Identity on raw nonzero vectors respects the two actual orbit
relations in both directions, preserving their original quotient topology. -/
def actualWeightedProjective_effectiveHomeo (w : Fin n → ℕ) (hd : 0 < commonWeightGcd w) :
    ComplexProjectiveQuotient w ≃ₜ ComplexProjectiveQuotient (effectiveWeights w) := by
  have hf : ∀ a b : NonzeroVector n,
      actualWeightedComplexOrbitSetoid w a b → actualWeightedComplexOrbitSetoid (effectiveWeights w) a b :=
    fun a b => (actualWeightedComplexOrbit_effective_iff w hd a b).1
  have hg : ∀ a b : NonzeroVector n,
      actualWeightedComplexOrbitSetoid (effectiveWeights w) a b → actualWeightedComplexOrbitSetoid w a b :=
    fun a b => (actualWeightedComplexOrbit_effective_iff w hd a b).2
  refine { toEquiv := {
            toFun := Quotient.map id hf
            invFun := Quotient.map id hg
            left_inv := ?_
            right_inv := ?_ }
           continuous_toFun := continuous_quot_map hf continuous_id
           continuous_invFun := continuous_quot_map hg continuous_id }
  · intro q
    exact Quotient.inductionOn q fun _ => rfl
  · intro q
    exact Quotient.inductionOn q fun _ => rfl

theorem actualWeightedProjective_effectiveHomeo_mk (w : Fin n → ℕ) (hd : 0 < commonWeightGcd w)
    (z : NonzeroVector n) :
    actualWeightedProjective_effectiveHomeo w hd (complexQuotientMk w z) =
      complexQuotientMk (effectiveWeights w) z := rfl

/-- Both vertical arrows are the literal identity on representatives;
the horizontal maps are the original charts from the same affine ball. -/
theorem actualWeightedProjective_effectiveBallChart_commutes (w : Fin n → ℕ) (i : Fin n)
    (hw : ∀ k, 0 < w k) (hd : 0 < commonWeightGcd w) (v : Transverse i) (r : ℝ)
    (hC : ActualWeightedResidualBallSeparates w i v r)
    (hE : ActualWeightedResidualBallSeparates (effectiveWeights w) i v r)
    (q : ActualWeightedStabilizerBallQuotient w i (hw i) v r) :
    actualWeightedProjective_effectiveHomeo w hd (actualWeightedStabilizerBallChart w i (hw i) v r hC q) =
      actualWeightedStabilizerBallChart (effectiveWeights w) i (effectiveWeights_pos w hw i) v r hE
        (actualWeightedStabilizerBall_effectiveHomeo w i hw hd v r q) := by
  refine Quotient.inductionOn q ?_
  intro a
  change actualWeightedProjective_effectiveHomeo w hd
      (actualWeightedStabilizerBallChart w i (hw i) v r hC
        (actualWeightedStabilizerBallMk w i (hw i) v r a)) =
    actualWeightedStabilizerBallChart (effectiveWeights w) i (effectiveWeights_pos w hw i) v r hE
      (actualWeightedStabilizerBall_effectiveHomeo w i hw hd v r
        (actualWeightedStabilizerBallMk w i (hw i) v r a))
  rw [actualWeightedStabilizerBall_effectiveHomeo_mk,actualWeightedStabilizerBallChart_mk,
    actualWeightedStabilizerBallChart_mk,actualWeightedProjective_effectiveHomeo_mk]

theorem actualWeightedProjective_effectiveBallChart_image (w : Fin n → ℕ) (i : Fin n)
    (hw : ∀ k, 0 < w k) (hd : 0 < commonWeightGcd w) (v : Transverse i) (r : ℝ)
    (hC : ActualWeightedResidualBallSeparates w i v r)
    (hE : ActualWeightedResidualBallSeparates (effectiveWeights w) i v r) :
    actualWeightedProjective_effectiveHomeo w hd '' range (actualWeightedStabilizerBallChart w i (hw i) v r hC) =
      range (actualWeightedStabilizerBallChart (effectiveWeights w) i (effectiveWeights_pos w hw i) v r hE) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
    exact ⟨actualWeightedStabilizerBall_effectiveHomeo w i hw hd v r q,
      (actualWeightedProjective_effectiveBallChart_commutes w i hw hd v r hC hE q).symm⟩
  · rintro _ ⟨p,rfl⟩
    obtain ⟨q,hq⟩ := (actualWeightedStabilizerBall_effectiveHomeo w i hw hd v r).surjective p
    refine ⟨_,⟨q,rfl⟩,?_⟩
    rw [actualWeightedProjective_effectiveBallChart_commutes w i hw hd v r hC hE q,hq]

#print axioms actualWeightedComplex_effectivePower_surjective
#print axioms actualWeightedComplex_effectiveScale
#print axioms actualWeightedComplexOrbit_effective_iff
#print axioms actualWeightedProjective_effectiveHomeo
#print axioms actualWeightedProjective_effectiveHomeo_mk
#print axioms actualWeightedProjective_effectiveBallChart_commutes
#print axioms actualWeightedProjective_effectiveBallChart_image

end CannasHarness.Chapter24ActualWeightedProjectiveEffectivization
