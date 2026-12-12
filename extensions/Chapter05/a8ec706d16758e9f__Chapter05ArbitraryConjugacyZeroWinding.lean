import CannasHarness.Chapter05PerturbationGlobalWindingTransfer

/-! Zero winding is sufficient for a genuine homotopy of nonzero
vectors to a constant, by actual lifted angles and positive radii.
Apply any ambient homeomorphism to the simultaneously contracted
pair of points. There is no compact-support or orientation premise. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05ArbitraryConjugacyZeroWinding
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
  Ch05OriginalLiftAllLoopWindingZero Ch05LiteralStripPlaneExtension

def unitVectorOfTurn (u : TurnCircle) : Plane :=
  planeComplex.symm (turnCircleHomeomorph u : ℂ)

theorem continuous_unitVectorOfTurn : Continuous unitVectorOfTurn :=
  planeComplex.symm.continuous.comp (continuous_subtype_val.comp turnCircleHomeomorph.continuous)

theorem unitVectorOfTurn_ne_zero (u : TurnCircle) : unitVectorOfTurn u ≠ 0 := by
  intro h
  have h₀ := congrArg planeComplex h
  change planeComplex (planeComplex.symm (turnCircleHomeomorph u : ℂ)) = planeComplex 0 at h₀
  rw [planeComplex.apply_symm_apply, map_zero] at h₀
  exact Circle.coe_ne_zero _ h₀

private theorem planeVector_norm_pos (v : PuncturedPlane) : 0 < ‖planeComplex v.1‖ :=
  norm_pos_iff.mpr (fun h => v.2 (planeComplex.injective (h.trans (map_zero planeComplex).symm)))

theorem norm_smul_unitVectorOfTurn_angle (v : PuncturedPlane) :
    ‖planeComplex v.1‖ • unitVectorOfTurn (planeAngle v) = v.1 := by
  apply planeComplex.injective
  rw [map_smul, unitVectorOfTurn, planeComplex.apply_symm_apply, Complex.real_smul]
  change ((‖planeComplex v.1‖ : ℝ) : ℂ) *
      (turnCircleHomeomorph (turnCircleHomeomorph.symm (unitDirection v)) : ℂ) = _
  rw [turnCircleHomeomorph.apply_symm_apply]
  change ((‖planeComplex v.1‖ : ℝ) : ℂ) *
    (planeComplex v.1 / ((‖planeComplex v.1‖ : ℝ) : ℂ)) = planeComplex v.1
  rw [mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (planeVector_norm_pos v).ne')]

theorem zero_winding_actual_nonzero_vector_contraction (V : C(I, PuncturedPlane))
    (hc : V 0 = V 1)
    (hzero : angularVariation (planeAngle.comp V) = 0) :
    ∃ (D : C(I × I,PuncturedPlane)) (d : PuncturedPlane),
      (∀ s, D (0,s) = V s) ∧ (∀ s, D (1,s) = d) ∧ (∀ t : I, D (t,0) = D (t,1)) := by
  let F := planeAngle.comp V
  let L := relativePathAngle F
  let Θ : I × I → TurnCircle := fun v =>
    (((1 - (v.1 : ℝ)) * L v.2 : ℝ) : TurnCircle) + F 0
  let R : I × I → ℝ := fun v => (1 - (v.1 : ℝ)) * ‖planeComplex (V v.2).1‖ + (v.1 : ℝ)
  have ht : Continuous (fun v : I × I => (v.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hΘ : Continuous Θ := ((AddCircle.continuous_mk' (1 : ℝ)).comp
    ((continuous_const.sub ht).mul (L.continuous.comp continuous_snd))).add continuous_const
  have hR : Continuous R := ((continuous_const.sub ht).mul
    ((planeComplex.continuous.comp (continuous_subtype_val.comp (V.continuous.comp continuous_snd))).norm)).add ht
  have hp (v : I × I) : 0 < R v := by
    by_cases h : (v.1 : ℝ) = 0
    · change 0 < (1 - (v.1 : ℝ)) * ‖planeComplex (V v.2).1‖ + (v.1 : ℝ)
      simpa only [h, sub_zero, one_mul, add_zero] using planeVector_norm_pos (V v.2)
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr v.1.2.2) (norm_nonneg _))
        (lt_of_le_of_ne v.1.2.1 (Ne.symm h))
  let D : C(I × I, PuncturedPlane) :=
    ⟨fun v => ⟨R v • unitVectorOfTurn (Θ v), smul_ne_zero (hp v).ne' (unitVectorOfTurn_ne_zero _)⟩,
      (hR.smul (continuous_unitVectorOfTurn.comp hΘ)).subtype_mk _⟩
  refine ⟨D, ⟨unitVectorOfTurn (F 0), unitVectorOfTurn_ne_zero _⟩, ?_, ?_, ?_⟩
  · intro s
    apply Subtype.ext
    have hθ : Θ (0,s) = F s := by
      change ((((1 - (0 : ℝ)) * L s : ℝ) : TurnCircle) + F 0) = F s
      rw [sub_zero, one_mul, relativePathAngle_projects, sub_add_cancel]
    have hrad : R (0,s) = ‖planeComplex (V s).1‖ := by
      change (1 - (0 : ℝ)) * _ + 0 = _
      ring
    change R (0,s) • unitVectorOfTurn (Θ (0,s)) = (V s).1
    rw [hθ, hrad]
    exact norm_smul_unitVectorOfTurn_angle (V s)
  · intro s
    apply Subtype.ext
    have hθ : Θ (1,s) = F 0 := by
      change ((((1 - (1 : ℝ)) * L s : ℝ) : TurnCircle) + F 0) = F 0
      rw [sub_self, zero_mul]
      simp
    have hrad : R (1,s) = 1 := by
      change (1 - (1 : ℝ)) * _ + 1 = 1
      ring
    change R (1,s) • unitVectorOfTurn (Θ (1,s)) = unitVectorOfTurn (F 0)
    rw [hθ, hrad, one_smul]
  · intro t
    apply Subtype.ext
    have hL : L 0 = L 1 := (relativePathAngle_zero F).trans hzero.symm
    have hθ : Θ (t,0) = Θ (t,1) := by
      change ((((1 - (t : ℝ)) * L 0 : ℝ) : TurnCircle) + F 0) =
          (((1 - (t : ℝ)) * L 1 : ℝ) : TurnCircle) + F 0
      rw [hL]
    have hrad : R (t,0) = R (t,1) := by
      change (1 - (t : ℝ)) * ‖planeComplex (V 0).1‖ + (t : ℝ) =
        (1 - (t : ℝ)) * ‖planeComplex (V 1).1‖ + (t : ℝ)
      rw [hc]
    change R (t,0) • unitVectorOfTurn (Θ (t,0)) = R (t,1) • unitVectorOfTurn (Θ (t,1))
    rw [hθ, hrad]

/-- Apply an arbitrary ambient homeomorphism to the two-point
contraction, giving zero winding for the conjugate loop. -/
theorem planeLoop_zero_under_arbitrary_conjugacy
    (A g : Plane ≃ₜ Plane) (L : C(I,Plane)) (hL : L 0 = L 1)
    (hN : ∀ s, g (L s) ≠ L s)
    (hzero : angularVariation (planeLoopAngle g g.continuous L hN) = 0) :
    let f := (A.symm.trans g).trans A
    let Q : C(I,Plane) := ⟨fun s => A (L s), A.continuous.comp L.continuous⟩
    ∀ (hQ : ∀ s, f (Q s) ≠ Q s),
      angularVariation (planeLoopAngle f f.continuous Q hQ) = 0 := by
  let f := (A.symm.trans g).trans A
  let Q : C(I,Plane) := ⟨fun s => A (L s), A.continuous.comp L.continuous⟩
  change ∀ (hQ : ∀ t, f (Q t) ≠ Q t), angularVariation (planeLoopAngle f f.continuous Q hQ) = 0
  intro hQ
  let V : C(I, PuncturedPlane) :=
    ⟨fun s => ⟨g (L s) - L s, sub_ne_zero.mpr (hN s)⟩,
      ((g.continuous.comp L.continuous).sub L.continuous).subtype_mk _⟩
  have hVc : V 0 = V 1 := by
    apply Subtype.ext
    change g (L 0) - L 0 = g (L 1) - L 1
    rw [hL]
  obtain ⟨D,d,hD0,hD1,hDc⟩ := zero_winding_actual_nonzero_vector_contraction V hVc hzero
  let B : I × I → Plane := fun v => (1 - (v.1 : ℝ)) • L v.2 + (v.1 : ℝ) • L 0
  have ht : Continuous (fun v : I × I => (v.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hB : Continuous B := ((continuous_const.sub ht).smul
    (L.continuous.comp continuous_snd)).add (ht.smul continuous_const)
  let W : I × I → Plane := fun v => A (B v + (D v).1) - A (B v)
  have hw (v : I × I) : W v ≠ 0 := by
    intro h
    have he := A.injective (sub_eq_zero.mp h)
    exact (D v).2 (add_left_cancel (he.trans (add_zero (B v)).symm))
  let C : C(I × I, TurnCircle) := planeAngle.comp
    ⟨fun v => ⟨W v, hw v⟩,
      ((A.continuous.comp (hB.add (continuous_subtype_val.comp D.continuous))).sub
        (A.continuous.comp hB)).subtype_mk hw⟩
  have hC (t : I) : C (t,0) = C (t,1) := by
    apply congrArg planeAngle; apply Subtype.ext
    change A (B (t,0) + (D (t,0)).1) - A (B (t,0)) =
      A (B (t,1) + (D (t,1)).1) - A (B (t,1))
    rw [hDc t]
    have hbc : B (t,0) = B (t,1) := by
      change (1 - (t : ℝ)) • L 0 + (t : ℝ) • L 0 =
        (1 - (t : ℝ)) • L 1 + (t : ℝ) • L 0
      rw [hL]
    rw [hbc]
  have h0 : angularSlice C 0 = planeLoopAngle f f.continuous Q hQ := by
    ext s
    apply congrArg planeAngle; apply Subtype.ext
    change A (B (0,s) + (D (0,s)).1) - A (B (0,s)) = A (g (A.symm (A (L s)))) - A (L s)
    have hB0 : B (0,s) = L s := by
      change (1 - (0 : ℝ)) • L s + (0 : ℝ) • L 0 = L s
      simp
    rw [hB0, hD0, A.symm_apply_apply]
    change A (L s + (g (L s) - L s)) - A (L s) = A (g (L s)) - A (L s)
    rw [add_sub_cancel]
  have h1 : angularSlice C 1 = ContinuousMap.const I (C (1,0)) := by
    ext s
    apply congrArg planeAngle; apply Subtype.ext
    change A (B (1,s) + (D (1,s)).1) - A (B (1,s)) =
      A (B (1,0) + (D (1,0)).1) - A (B (1,0))
    have hB1 (t : I) : B (1,t) = L 0 := by
      change (1 - (1 : ℝ)) • L t + (1 : ℝ) • L 0 = L 0
      simp
    rw [hB1, hB1, hD1, hD1]
  have h := angularVariation_family_constant_difference C
    (fun t => by rw [hC t, hC 0, sub_self, sub_self]) 0 1
  rwa [h0, h1, angularVariation_const] at h

#print axioms norm_smul_unitVectorOfTurn_angle
#print axioms zero_winding_actual_nonzero_vector_contraction
#print axioms planeLoop_zero_under_arbitrary_conjugacy
end CannasHarness.Ch05ArbitraryConjugacyZeroWinding
