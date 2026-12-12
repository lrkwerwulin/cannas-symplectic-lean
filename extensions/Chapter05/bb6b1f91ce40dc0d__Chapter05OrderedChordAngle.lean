import CannasHarness.Chapter05NativePlaneDisplacementAngle

/-! Ordered chords in an actual embedded circle. Changing the cut or
the two positive-speed complementary traversals does not change the
real variation along the half-chord path; ambient orientation
isotopy also preserves this number. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05OrderedChordAngle
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle

def pairAngle (x y : C(I,VectorPlane)) (h : ∀ t, y t ≠ x t) : C(I,TurnCircle) :=
  ⟨fun t => planeAngle (vectorBetween (x t) (y t) (h t)),
    planeAngle.continuous.comp ((y.continuous.sub x.continuous).subtype_mk
      (fun t => sub_ne_zero.mpr (h t)))⟩

def pairAngleFamily (x y : C(I × I,VectorPlane)) (h : ∀ t, y t ≠ x t) :
    C(I × I,TurnCircle) :=
  ⟨fun t => planeAngle (vectorBetween (x t) (y t) (h t)),
    planeAngle.continuous.comp ((y.continuous.sub x.continuous).subtype_mk
      (fun t => sub_ne_zero.mpr (h t)))⟩

theorem pairAngle_endpoint_difference_of_swap
    (x y : C(I,VectorPlane)) (h : ∀ t, y t ≠ x t)
    (hxy : x 1 = y 0) (hyx : y 1 = x 0) :
    pairAngle x y h 1 - pairAngle x y h 0 = halfTurn := by
  have he : pairAngle x y h 1 = pairAngle x y h 0 + halfTurn := by
    change planeAngle (vectorBetween (x 1) (y 1) (h 1)) =
      planeAngle (vectorBetween (x 0) (y 0) (h 0)) + halfTurn
    rw [← planeAngle_reverse (x 0) (y 0) (h 0)]
    apply congrArg planeAngle
    apply Subtype.ext
    change y 1 - x 1 = x 0 - y 0
    rw [hxy,hyx]
  rw [he,add_sub_cancel_left]

theorem positive_turn_gap_distinct {x y : ℝ} (hp : 0 < y - x) (hq : y - x < 1) :
    (y : TurnCircle) ≠ (x : TurnCircle) := by
  intro h
  have he : ((y - x : ℝ) : TurnCircle) = 0 := by rw [AddCircle.coe_sub,h,sub_self]
  have hm : y - x ∈ Ico (0 : ℝ) 1 := ⟨hp.le,hq⟩
  exact hp.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico hm).mp he)

def circleParameter (J : C(TurnCircle,VectorPlane)) (l : C(I,ℝ)) : C(I,VectorPlane) :=
  ⟨fun t => J ((l t : ℝ) : TurnCircle),
    J.continuous.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp l.continuous)⟩

theorem period_one_points (J : C(TurnCircle,VectorPlane)) (x : ℝ) :
    J ((x + 1 : ℝ) : TurnCircle) = J (x : TurnCircle) := by
  rw [AddCircle.coe_add, AddCircle.coe_period,add_zero]

def orderedChord (J : C(TurnCircle,VectorPlane)) (hJ : Injective J)
    (l r : C(I,ℝ)) (hg : ∀ t, 0 < r t - l t ∧ r t - l t < 1) : C(I,TurnCircle) :=
  pairAngle (circleParameter J l) (circleParameter J r)
    (fun t h => positive_turn_gap_distinct (hg t).1 (hg t).2 (hJ h))

def chordLeft : C(I,ℝ) :=
  ⟨fun t => (t : ℝ) / 2, continuous_subtype_val.div_const _⟩

def chordRight : C(I,ℝ) :=
  ⟨fun t => chordLeft t + (1/2 : ℝ), chordLeft.continuous.add continuous_const⟩

theorem canonical_chord_gap (t : I) :
    0 < chordRight t - chordLeft t ∧ chordRight t - chordLeft t < 1 := by
  change 0 < chordLeft t + 1/2 - chordLeft t ∧ chordLeft t + 1/2 - chordLeft t < 1
  constructor <;> linarith

def halfChord (J : C(TurnCircle,VectorPlane)) (hJ : Injective J) : C(I,TurnCircle) :=
  orderedChord J hJ chordLeft chordRight canonical_chord_gap

def realInterpolate (x y : ℝ) (t : I) : ℝ := (1-(t : ℝ))*x+(t : ℝ)*y

theorem realInterpolate_zero (x y : ℝ) : realInterpolate x y 0 = x := by
  change (1-(0:ℝ))*x+0*y=x
  ring

theorem realInterpolate_one (x y : ℝ) : realInterpolate x y 1 = y := by
  change (1-(1:ℝ))*x+1*y=y
  ring

theorem continuous_realInterpolate {T : Type*} [TopologicalSpace T]
    {t : T → I} {u v : T → ℝ} (ht : Continuous t) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun p => realInterpolate (u p) (v p) (t p)) := by
  have htr := continuous_subtype_val.comp ht
  exact ((continuous_const.sub htr).mul hu).add (htr.mul hv)

theorem realInterpolate_sub (x y a b : ℝ) (t : I) :
    realInterpolate x y t - realInterpolate a b t = realInterpolate (x-a) (y-b) t := by
  unfold realInterpolate; ring

theorem realInterpolate_lt {x y a b : ℝ} (hx : x < a) (hy : y < b) (t : I) :
    realInterpolate x y t < realInterpolate a b t := by
  unfold realInterpolate
  by_cases ht : (t : ℝ) < 1
  · have hl := mul_lt_mul_of_pos_left hx (sub_pos.mpr ht)
    have hr := mul_le_mul_of_nonneg_left hy.le t.2.1
    exact add_lt_add_of_lt_of_le hl hr
  · have he : (t : ℝ) = 1 := le_antisymm t.2.2 (not_lt.mp ht)
    simpa only [he,sub_self,zero_mul,one_mul,zero_add] using hy

theorem realInterpolate_self (x : ℝ) (t : I) : realInterpolate x x t = x := by
  unfold realInterpolate; ring

theorem ordered_chord_variation_eq_halfChord (J : C(TurnCircle,VectorPlane)) (hJ : Injective J)
    (l r : C(I,ℝ)) (hg : ∀ t, 0 < r t - l t ∧ r t - l t < 1)
    (h01 : l 1 = r 0) (h10 : r 1 = l 0 + 1) :
    angularVariation (orderedChord J hJ l r hg) = angularVariation (halfChord J hJ) := by
  let L : C(I × I,ℝ) :=
    ⟨fun p => realInterpolate (l p.2) (chordLeft p.2) p.1,
      continuous_realInterpolate continuous_fst (l.continuous.comp continuous_snd)
        (chordLeft.continuous.comp continuous_snd)⟩
  let R : C(I × I,ℝ) :=
    ⟨fun p => realInterpolate (r p.2) (chordRight p.2) p.1,
      continuous_realInterpolate continuous_fst (r.continuous.comp continuous_snd)
        (chordRight.continuous.comp continuous_snd)⟩
  let JL : C(I × I,VectorPlane) :=
    ⟨fun p => J ((L p : ℝ) : TurnCircle),
      J.continuous.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp L.continuous)⟩
  let JR : C(I × I,VectorPlane) :=
    ⟨fun p => J ((R p : ℝ) : TurnCircle),
      J.continuous.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp R.continuous)⟩
  have hNZ (p : I × I) : JR p ≠ JL p := by
    have hg' := hg p.2
    have hh' := canonical_chord_gap p.2
    have hl := realInterpolate_lt hg'.1 hh'.1 p.1
    have hr := realInterpolate_lt hg'.2 hh'.2 p.1
    rw [realInterpolate_self] at hl hr
    intro h
    apply positive_turn_gap_distinct (x := L p) (y := R p) _ _ (hJ h)
    · change 0 < realInterpolate (r p.2) (chordRight p.2) p.1 -
          realInterpolate (l p.2) (chordLeft p.2) p.1
      rwa [realInterpolate_sub]
    · change realInterpolate (r p.2) (chordRight p.2) p.1 -
          realInterpolate (l p.2) (chordLeft p.2) p.1 < 1
      rwa [realInterpolate_sub]
  have hc01 : chordLeft 1 = chordRight 0 := by
    change (1:ℝ)/2 = 0/2+1/2
    ring
  have hc10 : chordRight 1 = chordLeft 0 + 1 := by
    change (1:ℝ)/2+1/2 = 0/2+1
    ring
  have hb01 (t : I) : JL (t,1) = JR (t,0) := by
    change J ((realInterpolate (l 1) (chordLeft 1) t : ℝ) : TurnCircle) =
      J ((realInterpolate (r 0) (chordRight 0) t : ℝ) : TurnCircle)
    rw [h01,hc01]
  have hb10 (t : I) : JR (t,1) = JL (t,0) := by
    change J ((realInterpolate (r 1) (chordRight 1) t : ℝ) : TurnCircle) =
      J ((realInterpolate (l 0) (chordLeft 0) t : ℝ) : TurnCircle)
    rw [h10,hc10,show realInterpolate (l 0 + 1) (chordLeft 0 + 1) t =
      realInterpolate (l 0) (chordLeft 0) t + 1 by unfold realInterpolate; ring,period_one_points]
  let A := pairAngleFamily JL JR hNZ
  have hv (t : I) : A (t,1) - A (t,0) = halfTurn :=
    pairAngle_endpoint_difference_of_swap (angularSlice JL t) (angularSlice JR t)
      (fun s => hNZ (t,s)) (hb01 t) (hb10 t)
  have h := angularVariation_family_constant_difference A
    (fun t => (hv t).trans (hv 0).symm) 0 1
  have h0 : angularSlice A 0 = orderedChord J hJ l r hg := by
    ext t
    apply congrArg planeAngle
    apply Subtype.ext
    change J ((realInterpolate (r t) (chordRight t) 0 : ℝ) : TurnCircle) -
      J ((realInterpolate (l t) (chordLeft t) 0 : ℝ) : TurnCircle) =
      J (r t : TurnCircle) - J (l t : TurnCircle)
    rw [realInterpolate_zero,realInterpolate_zero]
  have h1 : angularSlice A 1 = halfChord J hJ := by
    ext t
    apply congrArg planeAngle
    apply Subtype.ext
    change J ((realInterpolate (r t) (chordRight t) 1 : ℝ) : TurnCircle) -
      J ((realInterpolate (l t) (chordLeft t) 1 : ℝ) : TurnCircle) =
      J (chordRight t : TurnCircle) - J (chordLeft t : TurnCircle)
    rw [realInterpolate_one,realInterpolate_one]
  rwa [h0,h1] at h

def postHomeomorph (J : C(TurnCircle,VectorPlane)) (g : VectorPlane ≃ₜ VectorPlane) :
    C(TurnCircle,VectorPlane) := (⟨g,g.continuous⟩ : C(VectorPlane,VectorPlane)).comp J

theorem halfChord_orientation_isotopy_invariant (J : C(TurnCircle,VectorPlane)) (hJ : Injective J)
    (g : VectorPlane ≃ₜ VectorPlane) (H : I → VectorPlane ≃ₜ VectorPlane)
    (hH : Continuous (fun p : I × VectorPlane => H p.1 p.2))
    (h0 : ∀ x,H 0 x = x) (h1 : ∀ x,H 1 x = g x) :
    angularVariation (halfChord J hJ) =
      angularVariation (halfChord (postHomeomorph J g) (g.injective.comp hJ)) := by
  let L := circleParameter J chordLeft
  let R := circleParameter J chordRight
  let JL : C(I × I,VectorPlane) :=
    ⟨fun p => H p.1 (L p.2),hH.comp (continuous_fst.prodMk (L.continuous.comp continuous_snd))⟩
  let JR : C(I × I,VectorPlane) :=
    ⟨fun p => H p.1 (R p.2),hH.comp (continuous_fst.prodMk (R.continuous.comp continuous_snd))⟩
  have hn (p : I × I) : JR p ≠ JL p := by
    intro he
    exact positive_turn_gap_distinct (canonical_chord_gap p.2).1 (canonical_chord_gap p.2).2
      (hJ ((H p.1).injective he))
  have hL : L 1 = R 0 := by
    change J (((1:ℝ)/2 : ℝ) : TurnCircle) = J ((0/2+1/2 : ℝ) : TurnCircle)
    congr 2
    ring
  have hR : R 1 = L 0 := by
    change J ((1/2+1/2 : ℝ) : TurnCircle) = J ((0/2 : ℝ) : TurnCircle)
    rw [show ((1:ℝ)/2+1/2)=0/2+1 by ring,period_one_points]
  let A := pairAngleFamily JL JR hn
  have hv (t : I) : A (t,1) - A (t,0) = halfTurn :=
    pairAngle_endpoint_difference_of_swap (angularSlice JL t) (angularSlice JR t)
      (fun s => hn (t,s))
      (by change H t (L 1) = H t (R 0);rw [hL])
      (by change H t (R 1) = H t (L 0);rw [hR])
  have h := angularVariation_family_constant_difference A
    (fun t => (hv t).trans (hv 0).symm) 0 1
  have hh0 : angularSlice A 0 = halfChord J hJ := by
    ext t
    apply congrArg planeAngle
    apply Subtype.ext
    change H 0 (R t) - H 0 (L t) = R t - L t
    rw [h0,h0]
  have hh1 : angularSlice A 1 = halfChord (postHomeomorph J g) (g.injective.comp hJ) := by
    ext t
    apply congrArg planeAngle
    apply Subtype.ext
    change H 1 (R t) - H 1 (L t) = g (R t) - g (L t)
    rw [h1,h1]
  rwa [hh0,hh1] at h

#print axioms positive_turn_gap_distinct
#print axioms ordered_chord_variation_eq_halfChord
#print axioms halfChord_orientation_isotopy_invariant
end CannasHarness.Ch05OrderedChordAngle
