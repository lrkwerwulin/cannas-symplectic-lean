import CannasHarness.Chapter05OrderedChordAngle

/-! The full displacement of any strictly forward circular comparison
on an actual embedded circle has odd winding. The reference comparison
is a half turn in the parameter, not a round ambient model. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05OddOrderedChordWinding
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
  Ch05OrderedChordAngle

def translateAngle (D : C(I,TurnCircle)) (a : TurnCircle) : C(I,TurnCircle) :=
  ⟨fun t => D t + a,D.continuous.add continuous_const⟩

theorem angularVariation_translate (D : C(I,TurnCircle)) (a : TurnCircle) :
    angularVariation (translateAngle D a) = angularVariation D := by
  have h := relativePathAngle_unique (translateAngle D a) (relativePathAngle D)
    (relativePathAngle_zero D) (by
      intro t
      change ((relativePathAngle D t : ℝ) : TurnCircle) = D t + a - (D 0 + a)
      rw [relativePathAngle_projects]
      abel)
  exact (congrArg (fun g : C(I,ℝ) => g 1) h).symm

def fullChordLeft : C(I,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩

def fullChordRight : C(I,ℝ) :=
  ⟨fun t => (t : ℝ) + 1/2,continuous_subtype_val.add continuous_const⟩

theorem full_chord_gap (t : I) :
    0 < fullChordRight t - fullChordLeft t ∧ fullChordRight t - fullChordLeft t < 1 := by
  change 0 < ((t:ℝ) + 1/2) - (t:ℝ) ∧ ((t:ℝ) + 1/2) - (t:ℝ) < 1
  constructor <;> linarith

def fullHalfShift (J : C(TurnCircle,VectorPlane)) (hJ : Injective J) : C(I,TurnCircle) :=
  orderedChord J hJ fullChordLeft fullChordRight full_chord_gap

theorem halfChord_delta (J : C(TurnCircle,VectorPlane)) (hJ : Injective J) :
    halfChord J hJ 1 - halfChord J hJ 0 = halfTurn := by
  let L := circleParameter J chordLeft
  let R := circleParameter J chordRight
  have hL : L 1 = R 0 := by
    change J (((1:ℝ)/2 : ℝ) : TurnCircle) = J ((0/2+1/2 : ℝ) : TurnCircle)
    congr 2
    ring
  have hR : R 1 = L 0 := by
    change J ((1/2+1/2 : ℝ) : TurnCircle) = J ((0/2 : ℝ) : TurnCircle)
    rw [show ((1:ℝ)/2+1/2)=0/2+1 by ring,period_one_points]
  exact pairAngle_endpoint_difference_of_swap L R _ hL hR

theorem halfTurn_add_self : halfTurn + halfTurn = 0 := by
  rw [halfTurn,← AddCircle.coe_add,show ((1:ℝ)/2+1/2)=1 by ring,AddCircle.coe_period]

theorem full_half_shift_angular_variation (J : C(TurnCircle,VectorPlane)) (hJ : Injective J) :
    angularVariation (fullHalfShift J hJ) = 2 * angularVariation (halfChord J hJ) := by
  let A := halfChord J hJ
  let B := translateAngle A halfTurn
  have hA : A 1 = A 0 + halfTurn := by
    have h := halfChord_delta J hJ
    change A 1 - A 0 = halfTurn at h
    calc
      _ = (A 1 - A 0) + A 0 := (sub_add_cancel _ _).symm
      _ = _ := by rw [h,add_comm]
  have hB0 : B 0 = A 1 := hA.symm
  have hB1 : B 1 = A 0 := by
    change A 1 + halfTurn = A 0
    rw [hA,add_assoc,halfTurn_add_self,add_zero]
  let P : Path (A 0) (A 1) :=
    {toFun := A,continuous_toFun := A.continuous,source' := rfl,target' := rfl}
  let Q : Path (A 1) (A 0) :=
    {toFun := B,continuous_toFun := B.continuous,source' := hB0,target' := hB1}
  have hShape : fullHalfShift J hJ = pathCM (P.trans Q) := by
    ext t
    change fullHalfShift J hJ t = (P.trans Q) t
    rw [Path.trans_apply P Q t]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos ht]
      let u : I := ⟨2*(t:ℝ),(mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1,ht⟩⟩
      change fullHalfShift J hJ t = A u
      apply congrArg planeAngle
      apply Subtype.ext
      change J (((t:ℝ)+1/2:ℝ):TurnCircle) - J ((t:ℝ):TurnCircle) =
        J ((((u:ℝ)/2)+1/2:ℝ):TurnCircle) - J (((u:ℝ)/2:ℝ):TurnCircle)
      rw [show (u:ℝ)/2=(t:ℝ) by change 2*(t:ℝ)/2=(t:ℝ);ring]
    · rw [dif_neg ht]
      let u : I := ⟨2*(t:ℝ)-1,two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le,t.2.2⟩⟩
      change fullHalfShift J hJ t = A u + halfTurn
      let a := circleParameter J chordLeft u
      let b := circleParameter J chordRight u
      have hne : b ≠ a :=
        fun he => positive_turn_gap_distinct (canonical_chord_gap u).1 (canonical_chord_gap u).2 (hJ he)
      change fullHalfShift J hJ t = planeAngle (vectorBetween a b hne) + halfTurn
      rw [← planeAngle_reverse a b hne]
      apply congrArg planeAngle
      apply Subtype.ext
      change J (((t:ℝ)+1/2:ℝ):TurnCircle) - J ((t:ℝ):TurnCircle) =
        J (((u:ℝ)/2:ℝ):TurnCircle) - J ((((u:ℝ)/2)+1/2:ℝ):TurnCircle)
      rw [show (u:ℝ)/2+1/2=(t:ℝ) by change (2*(t:ℝ)-1)/2+1/2=(t:ℝ);ring,
        show (t:ℝ)+1/2=(u:ℝ)/2+1 by change (t:ℝ)+1/2=(2*(t:ℝ)-1)/2+1;ring,
        period_one_points]
  rw [hShape,angularVariation_trans]
  change angularVariation A + angularVariation (translateAngle A halfTurn) = _
  rw [angularVariation_translate]
  ring

theorem forward_chord_angular_variation
    (J : C(TurnCircle,VectorPlane)) (hJ : Injective J)
    (l r : C(I,ℝ)) (hg : ∀ t,0 < r t-l t ∧ r t-l t < 1)
    (hl : l 1 = l 0 + 1) (hr : r 1 = r 0 + 1) :
    angularVariation (orderedChord J hJ l r hg) =
      angularVariation (fullHalfShift J hJ) := by
  let L : C(I × I,ℝ) :=
    ⟨fun p => realInterpolate (l p.2) (fullChordLeft p.2) p.1,
      continuous_realInterpolate continuous_fst (l.continuous.comp continuous_snd)
        (fullChordLeft.continuous.comp continuous_snd)⟩
  let R : C(I × I,ℝ) :=
    ⟨fun p => realInterpolate (r p.2) (fullChordRight p.2) p.1,
      continuous_realInterpolate continuous_fst (r.continuous.comp continuous_snd)
        (fullChordRight.continuous.comp continuous_snd)⟩
  let X : C(I × I,VectorPlane) :=
    ⟨fun p => J (L p : TurnCircle),J.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp L.continuous)⟩
  let Y : C(I × I,VectorPlane) :=
    ⟨fun p => J (R p : TurnCircle),J.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp R.continuous)⟩
  have hne (p : I × I) : Y p ≠ X p := by
    have hh := realInterpolate_lt (hg p.2).1 (full_chord_gap p.2).1 p.1
    have hh' := realInterpolate_lt (hg p.2).2 (full_chord_gap p.2).2 p.1
    rw [realInterpolate_self] at hh hh'
    intro he
    apply positive_turn_gap_distinct (x := L p) (y := R p) _ _ (hJ he)
    · change 0 < realInterpolate (r p.2) (fullChordRight p.2) p.1 -
          realInterpolate (l p.2) (fullChordLeft p.2) p.1
      rwa [realInterpolate_sub]
    · change realInterpolate (r p.2) (fullChordRight p.2) p.1 -
          realInterpolate (l p.2) (fullChordLeft p.2) p.1 < 1
      rwa [realInterpolate_sub]
  have hx (p : I) : X (p,1) = X (p,0) := by
    change J ((realInterpolate (l 1) 1 p : ℝ) : TurnCircle) =
      J ((realInterpolate (l 0) 0 p : ℝ) : TurnCircle)
    rw [hl,show realInterpolate (l 0+1) 1 p = realInterpolate (l 0) 0 p+1 by unfold realInterpolate;ring,
      period_one_points]
  have hy (p : I) : Y (p,1) = Y (p,0) := by
    change J ((realInterpolate (r 1) (1+1/2) p : ℝ) : TurnCircle) =
      J ((realInterpolate (r 0) (0+1/2) p : ℝ) : TurnCircle)
    rw [hr,show realInterpolate (r 0+1) (1+1/2) p =
      realInterpolate (r 0) (0+1/2) p+1 by unfold realInterpolate;ring,period_one_points]
  let A := pairAngleFamily X Y hne
  have ha (p : I) : A (p,1) = A (p,0) := by
    apply congrArg planeAngle
    apply Subtype.ext
    change Y (p,1) - X (p,1) = Y (p,0) - X (p,0)
    rw [hx,hy]
  have h := angularVariation_family_constant_difference A (fun p => by rw [ha p,ha 0,sub_self,sub_self]) 0 1
  have h0 : angularSlice A 0 = orderedChord J hJ l r hg := by
    ext t
    apply congrArg planeAngle
    apply Subtype.ext
    change J ((realInterpolate (r t) (fullChordRight t) 0 : ℝ) : TurnCircle) -
      J ((realInterpolate (l t) (fullChordLeft t) 0 : ℝ) : TurnCircle) =
      J (r t : TurnCircle) - J (l t : TurnCircle)
    rw [realInterpolate_zero,realInterpolate_zero]
  have h1 : angularSlice A 1 = fullHalfShift J hJ := by
    ext t
    apply congrArg planeAngle
    apply Subtype.ext
    change J ((realInterpolate (r t) (fullChordRight t) 1 : ℝ) : TurnCircle) -
      J ((realInterpolate (l t) (fullChordLeft t) 1 : ℝ) : TurnCircle) =
      J (fullChordRight t : TurnCircle) - J (fullChordLeft t : TurnCircle)
    rw [realInterpolate_one,realInterpolate_one]
  rwa [h0,h1] at h

theorem forward_chord_angular_variation_odd
    (J : C(TurnCircle,VectorPlane)) (hJ : Injective J)
    (l r : C(I,ℝ)) (hg : ∀ t,0 < r t-l t ∧ r t-l t < 1)
    (hl : l 1 = l 0 + 1) (hr : r 1 = r 0 + 1) :
    ∃ k : ℤ, angularVariation (orderedChord J hJ l r hg) = 2 * (k : ℝ) + 1 := by
  let A := halfChord J hJ
  have he : ((angularVariation A : ℝ) : TurnCircle) = halfTurn :=
    (angularVariation_projects A).trans (halfChord_delta J hJ)
  have hz : ((angularVariation A - 1/2 : ℝ) : TurnCircle) = 0 := by
    rw [AddCircle.coe_sub,he,halfTurn,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  have hkr : (k : ℝ) = angularVariation A - 1/2 := by
    simpa only [zsmul_eq_mul,mul_one] using hk
  refine ⟨k,?_⟩
  rw [forward_chord_angular_variation J hJ l r hg hl hr,full_half_shift_angular_variation]
  change 2 * angularVariation A = _
  linarith

#print axioms full_half_shift_angular_variation
#print axioms forward_chord_angular_variation_odd
end CannasHarness.Ch05OddOrderedChordWinding
