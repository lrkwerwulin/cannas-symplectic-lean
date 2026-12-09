import CannasHarness.NativeTorusFace

noncomputable section
open scoped NNReal

namespace CannasHarness.NativeDelzant

/-- The genuine open nonzero-coordinate locus of the standard action. -/
abbrev StandardFreeChart (n : ℕ) := {z : Fin n → ℂ // ∀ i, z i ≠ 0}

abbrev StandardPositiveMoments (n : ℕ) := {b : Fin n → ℝ≥0 // ∀ i, 0 < b i}

def standardPositiveMoment {n : ℕ} (z : StandardFreeChart n) : StandardPositiveMoments n :=
  ⟨standardMomentOrthant z.val, fun i =>
    pos_iff_ne_zero.mpr ((standardMomentOrthant_eq_zero_iff z.val i).not.mpr (z.property i))⟩

theorem standardPositiveMoment_continuous (n : ℕ) :
    Continuous (standardPositiveMoment : StandardFreeChart n → StandardPositiveMoments n) :=
  ((continuous_standardMomentOrthant n).comp continuous_subtype_val).subtype_mk _

private theorem freeSection_real_norm {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    positiveRealSection (standardMomentOrthant z) i = (‖z i‖ : ℂ) := by
  change (↑(Real.sqrt ((Real.pi * Complex.normSq (z i)) / Real.pi)) : ℂ) = ↑‖z i‖
  rw [mul_div_cancel_left₀ _ Real.pi_ne_zero]
  rfl

private def standardUnitPhase {n : ℕ} (z : StandardFreeChart n) (i : Fin n) : Circle :=
  ⟨z.val i / (‖z.val i‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (z.property i))])⟩

def standardFreePhase {n : ℕ} (z : StandardFreeChart n) : NativeTorus n :=
  fun i => unitAddCirclePhase.symm (standardUnitPhase z i)

private theorem continuous_unitPhase {n : ℕ} (i : Fin n) :
    Continuous (fun z : StandardFreeChart n => standardUnitPhase z i) := by
  let f : StandardFreeChart n → ℂ := fun z => z.val i
  have hf : Continuous f := (continuous_apply i).comp continuous_subtype_val
  apply Continuous.subtype_mk
  exact hf.div (Complex.continuous_ofReal.comp hf.norm)
    (fun z => by exact_mod_cast (norm_ne_zero_iff.mpr (z.property i)))

theorem standardFreePhase_continuous (n : ℕ) :
    Continuous (standardFreePhase : StandardFreeChart n → NativeTorus n) := by
  exact continuous_pi (fun i => unitAddCirclePhase.symm.continuous.comp (continuous_unitPhase i))

theorem standardFreePhase_rotate_section {n : ℕ} (z : StandardFreeChart n) :
    coordinateRotation (standardFreePhase z) (positiveRealSection (standardMomentOrthant z.val)) =
      z.val := by
  funext i
  unfold coordinateRotation
  rw [freeSection_real_norm]
  have h : AddCircle.toCircle (standardFreePhase z i) = standardUnitPhase z i := by
    simpa only [standardFreePhase, unitAddCirclePhase, AddCircle.homeomorphCircle_apply] using
      unitAddCirclePhase.apply_symm_apply (standardUnitPhase z i)
  rw [h]
  exact div_mul_cancel₀ _ (by exact_mod_cast (norm_ne_zero_iff.mpr (z.property i)))

theorem standardMoment_rotate_section {n : ℕ} (b : Fin n → ℝ≥0) (q : NativeTorus n) :
    standardMomentOrthant (coordinateRotation q (positiveRealSection b)) = b :=
  ((standardMoment_eq_iff_orbit _ _).mpr ⟨q, rfl⟩).symm.trans (standardMoment_section b)

def standardFreeUnchart {n : ℕ} (p : StandardPositiveMoments n × NativeTorus n) :
    StandardFreeChart n :=
  ⟨coordinateRotation p.2 (positiveRealSection p.1.val), fun i h => by
    have hz := (standardMomentOrthant_eq_zero_iff _ i).mpr h
    rw [standardMoment_rotate_section] at hz
    exact (ne_of_gt (p.1.property i)) hz⟩

theorem standardFreeUnchart_continuous (n : ℕ) :
    Continuous (standardFreeUnchart : StandardPositiveMoments n × NativeTorus n → StandardFreeChart n) := by
  apply Continuous.subtype_mk
  exact (coordinateRotation_continuous n).comp (continuous_snd.prodMk
    ((continuous_positiveRealSection n).comp (continuous_subtype_val.comp continuous_fst)))

/-- The same chart and moment map, not an arbitrary torsor chosen up to isomorphism. -/
def standardFreeProduct (n : ℕ) :
    StandardFreeChart n ≃ₜ StandardPositiveMoments n × NativeTorus n where
  toFun z := (standardPositiveMoment z, standardFreePhase z)
  invFun := standardFreeUnchart
  left_inv z := Subtype.ext (standardFreePhase_rotate_section z)
  right_inv p := by
    have hval : (standardPositiveMoment (standardFreeUnchart p)).val = p.1.val :=
      standardMoment_rotate_section p.1.val p.2
    refine Prod.ext (Subtype.ext hval) ?_
    have h₁ := standardFreePhase_rotate_section (standardFreeUnchart p)
    rw [show standardMomentOrthant (standardFreeUnchart p).val = p.1.val from hval] at h₁
    have h₂ : coordinateRotation (-p.2 + standardFreePhase (standardFreeUnchart p))
        (positiveRealSection p.1.val) = positiveRealSection p.1.val := by
      rw [coordinateRotation_add, h₁]
      change coordinateRotation (-p.2) (coordinateRotation p.2 (positiveRealSection p.1.val)) = _
      rw [← coordinateRotation_add, neg_add_cancel, coordinateRotation_zero]
    have h₃ : ∀ i, 0 < standardMomentOrthant (positiveRealSection p.1.val) i := by
      rw [standardMoment_section]
      exact p.1.property
    have h := (coordinateRotation_free_iff _).mpr h₃ _ h₂
    exact (neg_add_eq_zero.mp h).symm
  continuous_toFun := (standardPositiveMoment_continuous n).prodMk (standardFreePhase_continuous n)
  continuous_invFun := standardFreeUnchart_continuous n

theorem standardFreeProduct_moment {n : ℕ} (z : StandardFreeChart n) :
    (standardFreeProduct n z).1 = standardPositiveMoment z := rfl

theorem standardFreeProduct_symm_rotation {n : ℕ} (b : StandardPositiveMoments n)
    (q r : NativeTorus n) :
    ((standardFreeProduct n).symm (b, q + r)).val =
      coordinateRotation q ((standardFreeProduct n).symm (b, r)).val :=
  coordinateRotation_add q r (positiveRealSection b.val)

end CannasHarness.NativeDelzant
