import CannasHarness.Chapter24WeightedNegativeLevelSlice

/-! Cannas §24.5: the literal coordinate-open patch of the original weighted circle
reduction is homeomorphic to the true orbit quotient of its positive-pivot slice by
the residual real rotations. The continuity proof uses recentered local arguments
in the actual level, not a global lift of the angle or the complex quotient chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000

noncomputable section
open Set Topology

namespace CannasHarness.Chapter24WeightedRealSliceQuotient
open Chapter24WeightedSupportCircle Chapter24WeightedActualProjectivization
  Chapter24EffectiveWeightedProjectivization Chapter24WeightedNegativeLevelSlice

variable {n : ℕ}

private theorem finish_forget (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i)
    (s : PivotSlice w i ξ) : fillPivot w i ξ hi (erasePivot w i ξ hi s) = s :=
  (openEllipsoidHomeomorphSlice w i ξ hi).apply_symm_apply s

def residualMotion (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i)
    (g : RealResidual w i) (s : PivotSlice w i ξ) : PivotSlice w i ξ :=
  fillPivot w i ξ hi (rotateEllipsoid w i ξ g.val (erasePivot w i ξ hi s))

/-- The actual motion of each point of the slice is the original circle motion, not
a new relation on a replacement carrier. -/
theorem residualMotion_original (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i)
    (g : RealResidual w i) (s : PivotSlice w i ξ) :
    (residualMotion w i ξ hi g s).val.val = weightedSMul w g.val s.val.val := by
  unfold residualMotion
  rw [← pivotSlice_equivariant w i ξ hi g (erasePivot w i ξ hi s),finish_forget]

@[reducible] def residualSliceAction (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i) :
    MulAction (RealResidual w i) (PivotSlice w i ξ) where
  smul := residualMotion w i ξ hi
  one_smul s := by
    apply Subtype.ext
    apply Subtype.ext
    change (residualMotion w i ξ hi 1 s).val.val = s.val.val
    rw [residualMotion_original]
    letI := weightedAction w
    exact one_smul RadianGroup s.val.val
  mul_smul g h s := by
    apply Subtype.ext
    apply Subtype.ext
    change (residualMotion w i ξ hi (g*h) s).val.val =
      (residualMotion w i ξ hi g (residualMotion w i ξ hi h s)).val.val
    simp only [residualMotion_original]
    letI := weightedAction w
    exact mul_smul g.val h.val s.val.val

abbrev SliceQuotient (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i) :=
  letI := residualSliceAction w i ξ hi
  Quotient (MulAction.orbitRel (RealResidual w i) (PivotSlice w i ξ))

def sliceQuotientMk (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i)
    (s : PivotSlice w i ξ) : SliceQuotient w i ξ hi := by
  letI := residualSliceAction w i ξ hi
  exact Quotient.mk (MulAction.orbitRel (RealResidual w i) (PivotSlice w i ξ)) s

def realLevelPatch (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) : Set (CircleReducedQuotient w ξ) :=
  circleQuotientMk w ξ '' {z : WeightedLevel w ξ | z.val i ≠ 0}

private theorem levelMk_quotient (w : Fin n → ℕ) (ξ : ℝ) :
    IsQuotientMap (circleQuotientMk w ξ) := by
  letI := circleLevelAction w ξ
  exact isQuotientMap_quot_mk

theorem realLevelPatch_mk_iff (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (z : WeightedLevel w ξ) :
    circleQuotientMk w ξ z ∈ realLevelPatch w i ξ ↔ z.val i ≠ 0 := by
  letI := circleLevelAction w ξ
  constructor
  · rintro ⟨a,ha,heq⟩
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact heq))
    intro hz
    apply ha
    have h := congrArg (fun x : WeightedLevel w ξ ↦ x.val i) hg
    change circlePhase (w i • Multiplicative.toAdd g)*z.val i = a.val i at h
    rw [hz,mul_zero] at h
    exact h.symm
  · intro hz
    exact ⟨z,hz,rfl⟩

theorem realLevelPatch_isOpen (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) :
    IsOpen (realLevelPatch w i ξ) := by
  apply ((levelMk_quotient w ξ).isCoinducing.isOpen_preimage).mp
  have he : circleQuotientMk w ξ ⁻¹' realLevelPatch w i ξ =
      {z : WeightedLevel w ξ | z.val i ≠ 0} := by
    ext z
    exact realLevelPatch_mk_iff w i ξ z
  rw [he]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

abbrev RealPatchDomain (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) :=
  {z : WeightedLevel w ξ // circleQuotientMk w ξ z ∈ realLevelPatch w i ξ}

def realPatchProjection (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) :
    RealPatchDomain w i ξ → realLevelPatch w i ξ :=
  (realLevelPatch w i ξ).restrictPreimage (circleQuotientMk w ξ)

theorem realPatchProjection_quotient (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) :
    IsQuotientMap (realPatchProjection w i ξ) :=
  (levelMk_quotient w ξ).restrictPreimage_isOpen (realLevelPatch_isOpen w i ξ)

private theorem patch_pivot_ne (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (z : RealPatchDomain w i ξ) :
    z.val.val i ≠ 0 := (realLevelPatch_mk_iff w i ξ z.val).mp z.property

def slicePointInPatch (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (s : PivotSlice w i ξ) :
    realLevelPatch w i ξ :=
  ⟨circleQuotientMk w ξ s.val,(realLevelPatch_mk_iff w i ξ _).mpr (by
    obtain ⟨r,hr,he⟩ := s.property
    rw [he]
    exact_mod_cast hr.ne')⟩

theorem slicePointInPatch_eq_iff (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i)
    (a b : PivotSlice w i ξ) :
    slicePointInPatch w i ξ a = slicePointInPatch w i ξ b ↔
    ∃ g : RealResidual w i, residualMotion w i ξ hi g b = a := by
  letI := circleLevelAction w ξ
  constructor
  · intro h
    have he : circleQuotientMk w ξ a.val = circleQuotientMk w ξ b.val := congrArg Subtype.val h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact he))
    have ho : ∃ g : RadianGroup,
        weightedSMul w g (fillPivot w i ξ hi (erasePivot w i ξ hi b)).val.val =
          (fillPivot w i ξ hi (erasePivot w i ξ hi a)).val.val := by
      refine ⟨g,?_⟩
      rw [finish_forget,finish_forget]
      exact congrArg Subtype.val hg
    obtain ⟨k,hk⟩ := (weighted_positivePivot_orbit_iff w i ξ hi _ _).mp ho
    refine ⟨k,?_⟩
    unfold residualMotion
    rw [hk,finish_forget]
  · rintro ⟨g,hg⟩
    apply Subtype.ext
    apply Quotient.sound
    refine MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g.val,Subtype.ext ?_⟩)
    change weightedSMul w g.val b.val.val = a.val.val
    rw [← residualMotion_original w i ξ hi g b,hg]

private theorem slice_descends (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i)
    (a b : PivotSlice w i ξ)
    (h : letI := residualSliceAction w i ξ hi
         MulAction.orbitRel (RealResidual w i) (PivotSlice w i ξ) a b) :
    slicePointInPatch w i ξ a = slicePointInPatch w i ξ b := by
  change (∃ g : RealResidual w i, residualMotion w i ξ hi g b = a) at h
  exact (slicePointInPatch_eq_iff w i ξ hi a b).2 h

def sliceToRealPatch (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i) :
    SliceQuotient w i ξ hi → realLevelPatch w i ξ := by
  letI := residualSliceAction w i ξ hi
  exact Quotient.lift (slicePointInPatch w i ξ) (slice_descends w i ξ hi)

theorem sliceToRealPatch_continuous (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i) :
    Continuous (sliceToRealPatch w i ξ hi) :=
  (((levelMk_quotient w ξ).continuous.comp continuous_subtype_val).subtype_mk _).quotient_lift
    (slice_descends w i ξ hi)

theorem sliceToRealPatch_injective (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i) :
    Function.Injective (sliceToRealPatch w i ξ hi) := by
  letI := residualSliceAction w i ξ hi
  intro a b
  refine Quotient.inductionOn₂ a b fun x y h ↦ ?_
  apply Quotient.sound
  change ∃ g : RealResidual w i, residualMotion w i ξ hi g y = x
  exact (slicePointInPatch_eq_iff w i ξ hi x y).1 h

private def negativeArgPhase (c : ℂ) : ℂ :=
  Complex.exp (((-Complex.arg c : ℝ) : ℂ)*Complex.I)

private theorem negativeArgPhase_mul (c : ℂ) : negativeArgPhase c*c = (‖c‖ : ℂ) := by
  let d := Complex.exp ((Complex.arg c : ℂ)*Complex.I)
  have hd : d ≠ 0 := Complex.exp_ne_zero _
  have hv : (‖c‖ : ℂ)*d = c := Complex.norm_mul_exp_arg_mul_I c
  rw [negativeArgPhase,Complex.ofReal_neg,neg_mul,Complex.exp_neg]
  change d⁻¹*c = _
  calc
    d⁻¹*c = ((‖c‖ : ℂ)*d)*d⁻¹ := (congrArg (fun z : ℂ ↦ d⁻¹*z) hv.symm).trans (mul_comm _ _)
    _ = (‖c‖ : ℂ) := by rw [mul_assoc,mul_inv_cancel₀ hd,mul_one]

/-- Recenter the argument at the actual pivot of a fixed representative.
The center is fixed for each continuity proof, and no global lift is used. -/
def centeredAngle (k : ℕ) (c a : ℂ) : ℝ :=
  (-Complex.arg (negativeArgPhase c*a) + -Complex.arg c)/(k : ℝ)

theorem centeredAngle_continuousAt (k : ℕ) {c : ℂ} (hc : c ≠ 0) :
    ContinuousAt (centeredAngle k c) c := by
  have hm : Continuous (fun a : ℂ ↦ negativeArgPhase c*a) := continuous_const.mul continuous_id
  have hs : negativeArgPhase c*c ∈ Complex.slitPlane := by
    rw [negativeArgPhase_mul]
    exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.mpr hc)
  have ha := (Complex.continuousAt_arg hs).comp hm.continuousAt
  exact (ha.neg.add continuousAt_const).div_const _

def centeredRotation (w : Fin n → ℕ) (i : Fin n) (c : ℂ) (z : Fin n → ℂ) : RadianGroup :=
  Multiplicative.ofAdd (centeredAngle (w i) c (z i) : Radian)

theorem centeredRotation_positive_pivot (w : Fin n → ℕ) (i : Fin n) (hi : 0 < w i)
    (c : ℂ) (z : Fin n → ℂ) :
    weightedSMul w (centeredRotation w i c z) z i = (‖z i‖ : ℂ) := by
  let a := z i
  let t := centeredAngle (w i) c a
  have hk : (w i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  have ht : (w i : ℝ)*t = -Complex.arg (negativeArgPhase c*a)+ -Complex.arg c :=
    (mul_comm _ _).trans (div_mul_cancel₀ _ hk)
  letI := weightedAction w
  change ((Multiplicative.ofAdd (t : Radian) : RadianGroup) • z) i = _
  rw [weightedAction_actual_radians w t z i,ht,Complex.ofReal_add,add_mul,Complex.exp_add]
  change (negativeArgPhase (negativeArgPhase c*a)*negativeArgPhase c)*a = (‖a‖ : ℂ)
  have hnorm : ‖negativeArgPhase c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [mul_assoc,negativeArgPhase_mul,norm_mul,hnorm,one_mul]

/-- Use the exact centered real circle rotation, taking its value in the real positive slice. -/
def normalizeToPositivePivot (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i)
    (c : ℂ) (z : RealPatchDomain w i ξ) : PivotSlice w i ξ := by
  letI := circleLevelAction w ξ
  refine ⟨centeredRotation w i c z.val.val • z.val, ‖z.val.val i‖,
    norm_pos_iff.mpr (patch_pivot_ne w i ξ z), ?_⟩
  exact centeredRotation_positive_pivot w i hi c z.val.val

theorem normalizeToPositivePivot_continuousAt (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ)
    (hi : 0 < w i) (x : RealPatchDomain w i ξ) :
    ContinuousAt (normalizeToPositivePivot w i ξ hi (x.val.val i)) x := by
  let c := x.val.val i
  have hcoord (j : Fin n) : Continuous (fun z : RealPatchDomain w i ξ ↦ z.val.val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)
  have ha : ContinuousAt (fun z : RealPatchDomain w i ξ ↦ centeredAngle (w i) c (z.val.val i)) x :=
    ContinuousAt.comp (f := fun z : RealPatchDomain w i ξ ↦ z.val.val i) (x := x)
      (centeredAngle_continuousAt (w i) (patch_pivot_ne w i ξ x)) (hcoord i).continuousAt
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  refine continuousAt_pi.2 fun j ↦ ?_
  have hpoint (z : RealPatchDomain w i ξ) :
      (normalizeToPositivePivot w i ξ hi c z).val.val j =
        Complex.exp ((((w j : ℝ)*centeredAngle (w i) c (z.val.val i) : ℝ) : ℂ)*Complex.I)*z.val.val j := by
    exact weightedAction_actual_radians w (centeredAngle (w i) c (z.val.val i)) z.val.val j
  have hmain : ContinuousAt (fun z : RealPatchDomain w i ξ ↦
      Complex.exp ((((w j : ℝ)*centeredAngle (w i) c (z.val.val i) : ℝ) : ℂ)*Complex.I)*z.val.val j) x := by
    have hscale := (continuousAt_const.mul ha : ContinuousAt (fun z ↦ (w j : ℝ) *
      centeredAngle (w i) c (z.val.val i)) x)
    have hcomplex := Complex.continuous_ofReal.continuousAt.comp hscale
    have hI : ContinuousAt (fun _ : RealPatchDomain w i ξ ↦ Complex.I) x := continuousAt_const
    have hexp := Complex.continuous_exp.continuousAt.comp (hcomplex.mul hI)
    exact hexp.mul (hcoord j).continuousAt
  exact (funext hpoint).symm ▸ hmain

theorem normalizeToPositivePivot_same_real_orbit (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ)
    (hi : 0 < w i) (c : ℂ) (z : RealPatchDomain w i ξ) :
    slicePointInPatch w i ξ (normalizeToPositivePivot w i ξ hi c z) = realPatchProjection w i ξ z := by
  letI := circleLevelAction w ξ
  apply Subtype.ext
  apply Quotient.sound
  exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
    ⟨centeredRotation w i c z.val.val,rfl⟩)

theorem sliceToRealPatch_surjective (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i) :
    Function.Surjective (sliceToRealPatch w i ξ hi) := by
  intro q
  obtain ⟨x,hx⟩ := (realPatchProjection_quotient w i ξ).surjective q
  exact ⟨sliceQuotientMk w i ξ hi (normalizeToPositivePivot w i ξ hi (x.val.val i) x),
    (normalizeToPositivePivot_same_real_orbit w i ξ hi (x.val.val i) x).trans hx⟩

/-- A homeomorphism on the two original quotient topologies. Its inverse is proved
continuous from the literal open quotient projection and the centered real rotations. -/
def realSliceQuotientChart (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i) :
    SliceQuotient w i ξ hi ≃ₜ realLevelPatch w i ξ := by
  let e := Equiv.ofBijective (sliceToRealPatch w i ξ hi)
    ⟨sliceToRealPatch_injective w i ξ hi,sliceToRealPatch_surjective w i ξ hi⟩
  refine ⟨e,sliceToRealPatch_continuous w i ξ hi,(realPatchProjection_quotient w i ξ).continuous_iff.2 ?_⟩
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have he : e.symm ∘ realPatchProjection w i ξ =
      sliceQuotientMk w i ξ hi ∘ normalizeToPositivePivot w i ξ hi (x.val.val i) := by
    funext y
    apply e.injective
    exact (e.apply_symm_apply (realPatchProjection w i ξ y)).trans
      (normalizeToPositivePivot_same_real_orbit w i ξ hi (x.val.val i) y).symm
  change ContinuousAt (e.symm ∘ realPatchProjection w i ξ) x
  rw [he]
  exact (show Continuous (sliceQuotientMk w i ξ hi) from continuous_quot_mk).continuousAt.comp
    (normalizeToPositivePivot_continuousAt w i ξ hi x)

theorem realSliceQuotientChart_on_representative (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i)
    (s : PivotSlice w i ξ) :
    realSliceQuotientChart w i ξ hi (sliceQuotientMk w i ξ hi s) = slicePointInPatch w i ξ s := rfl

#print axioms residualMotion_original
#print axioms realLevelPatch_isOpen
#print axioms slicePointInPatch_eq_iff
#print axioms centeredAngle_continuousAt
#print axioms centeredRotation_positive_pivot
#print axioms normalizeToPositivePivot_continuousAt
#print axioms realSliceQuotientChart
#print axioms realSliceQuotientChart_on_representative
end CannasHarness.Chapter24WeightedRealSliceQuotient
