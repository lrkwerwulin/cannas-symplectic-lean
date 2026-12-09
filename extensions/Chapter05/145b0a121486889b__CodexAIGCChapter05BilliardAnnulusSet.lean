import CannasHarness.CodexAIGCChapter05BilliardFirstReturn
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Analysis.Calculus.Deriv.Shift

set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace Topology
open Set Filter

namespace CannasHarness.Smooth.Ch05Billiard

/-- The actual boundary is marked by a positively oriented, length-periodic
unit-speed lift, injective after passing to the additive circle. -/
structure PeriodicUnitBoundary (L : ℝ) (K : Set Plane) (χ : ℝ → Plane) : Prop where
  periodPositive : 0 < L
  oriented : OrientedUnitBoundaryLift K χ
  periodic : Function.Periodic χ L
  injectiveModulo : ∀ x y, χ x = χ y → (x : AddCircle L) = (y : AddCircle L)

theorem coe_addCircle_eq_iff_zsmul {L x y : ℝ} :
    (x : AddCircle L) = (y : AddCircle L) ↔ ∃ n : ℤ, x = y + n • L := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,by linarith⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,by linarith⟩

theorem PeriodicUnitBoundary.deriv_periodic {L : ℝ} {K : Set Plane} {χ : ℝ → Plane}
    (H : PeriodicUnitBoundary L K χ) : Function.Periodic (deriv χ) L := by
  intro x
  rw [← deriv_comp_add_const]
  exact congrArg (fun f : ℝ → Plane ↦ deriv f x) (funext H.periodic)

theorem PeriodicUnitBoundary.mark_and_tangent_eq {L : ℝ} {K : Set Plane} {χ : ℝ → Plane}
    (H : PeriodicUnitBoundary L K χ) (x y : ℝ) (h : (x : AddCircle L) = (y : AddCircle L)) :
    χ x = χ y ∧ deriv χ x = deriv χ y := by
  obtain ⟨n,rfl⟩ := coe_addCircle_eq_iff_zsmul.mp h
  exact ⟨(H.periodic.zsmul n) y,(H.deriv_periodic.zsmul n) y⟩

abbrev StrictCovector := {p : ℝ →L[ℝ] ℝ // |p 1| < 1}
abbrev BilliardAnnulus (L : ℝ) := AddCircle L × StrictCovector

/-- The true quotient of non-grazing lifted phase space in the length
direction, retaining the full cotangent coordinate. -/
def annulusQuotient (L : ℝ) (p : Phase) (hp : p ∈ phaseStrip) : BilliardAnnulus L :=
  ((p.1 : AddCircle L),⟨p.2,hp⟩)

def annulusPoint (L x v : ℝ) (hv : |v| < 1) : BilliardAnnulus L :=
  ((x : AddCircle L),⟨(phasePoint x v).2,by simpa [phasePoint] using hv⟩)

theorem phasePoint_base (p : Phase) : phasePoint p.1 (p.2 1) = p := by
  refine Prod.ext rfl ?_
  apply ContinuousLinearMap.ext
  intro r
  change p.2 1 * r = p.2 r
  rw [realCovector_apply p.2 r,mul_comm]

theorem annulusQuotient_eq_annulusPoint (L : ℝ) (p : Phase) (hp : p ∈ phaseStrip) :
    annulusQuotient L p hp = annulusPoint L p.1 (p.2 1) hp := by
  refine Prod.ext rfl ?_
  exact Subtype.ext (congrArg Prod.snd (phasePoint_base p)).symm

theorem annulusQuotient_phasePoint (L x v : ℝ) (hp : phasePoint x v ∈ phaseStrip) (hv : |v| < 1) :
    annulusQuotient L (phasePoint x v) hp = annulusPoint L x v hv := rfl

theorem annulusPoint_speed (L x v : ℝ) (hv : |v| < 1) :
    (annulusPoint L x v hv).2.val 1 = v := by simp [annulusPoint,phasePoint]

theorem annulusPoint_congr {L x y v w : ℝ} (hxy : (x : AddCircle L) = (y : AddCircle L))
    (hvw : v = w) (hv : |v| < 1) (hw : |w| < 1) :
    annulusPoint L x v hv = annulusPoint L y w hw := by
  subst w
  exact Prod.ext hxy rfl

theorem annulusPoint_exists (L : ℝ) (a : BilliardAnnulus L) :
    ∃ (x v : ℝ) (hv : |v| < 1), annulusPoint L x v hv = a := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective a.1
  refine ⟨x,a.2.val 1,a.2.property,Prod.ext hx (Subtype.ext ?_)⟩
  exact congrArg Prod.snd (phasePoint_base (x,a.2.val))

def annulusRepresentative (L : ℝ) (a : AddCircle L) : ℝ :=
  Classical.choose (QuotientAddGroup.mk_surjective a)

theorem annulusRepresentative_spec (L : ℝ) (a : AddCircle L) :
    (annulusRepresentative L a : AddCircle L) = a :=
  Classical.choose_spec (QuotientAddGroup.mk_surjective a)

theorem physicalImpacts_same_modulo
    {L : ℝ} {K : Set Plane} {χ : ℝ → Plane} (H : PeriodicUnitBoundary L K χ)
    {x y v : ℝ} (hxy : (x : AddCircle L) = (y : AddCircle L))
    (I : BilliardImpact K χ x v) (J : BilliardImpact K χ y v) :
    I.flightTime = J.flightTime ∧ (I.arrivalParam : AddCircle L) = (J.arrivalParam : AddCircle L) ∧
      incomingSpeed χ (x,I.arrivalParam) = incomingSpeed χ (y,J.arrivalParam) := by
  obtain ⟨hx,hx'⟩ := H.mark_and_tangent_eq x y hxy
  have hR : flightRay (χ x) (inwardUnitVelocity (deriv χ x) v) =
      flightRay (χ y) (inwardUnitVelocity (deriv χ y) v) := by rw [hx,hx']
  have hT : I.flightTime = J.flightTime := (J.uniquePositiveTime _ I.timePositive).mp (by
    rw [← hR,I.arrives]
    exact I.arrivesOnBoundary)
  have hP : χ I.arrivalParam = χ J.arrivalParam := by rw [← I.arrives,← J.arrives,hR,hT]
  have hQ := H.injectiveModulo _ _ hP
  have hD := (H.mark_and_tangent_eq _ _ hQ).2
  refine ⟨hT,hQ,?_⟩
  unfold incomingSpeed ch05ChordComponent
  rw [hx,hP,hD]

theorem physicalImpacts_same_modulo_of_speed_eq {L : ℝ} {K : Set Plane} {χ : ℝ → Plane}
    (H : PeriodicUnitBoundary L K χ) {x y v w : ℝ}
    (hxy : (x : AddCircle L) = (y : AddCircle L)) (hvw : v = w)
    (I : BilliardImpact K χ x v) (J : BilliardImpact K χ y w) :
    I.flightTime = J.flightTime ∧ (I.arrivalParam : AddCircle L) = (J.arrivalParam : AddCircle L) ∧
      incomingSpeed χ (x,I.arrivalParam) = incomingSpeed χ (y,J.arrivalParam) := by
  subst w
  exact physicalImpacts_same_modulo H hxy I J

/-- The actual first physical return as a globally well-defined map on the
quotient annulus. Its marked rule below removes the choice of representatives. -/
def annulusReturn {L : ℝ} {K : Set Plane} {χ : ℝ → Plane} (H : PeriodicUnitBoundary L K χ)
    (hK : IsCompact K) (hcv : StrictConvex ℝ K) (a : BilliardAnnulus L) : BilliardAnnulus L :=
  let x := annulusRepresentative L a.1
  let v := a.2.val 1
  let I := Classical.choice (orientedBoundary_exists_firstReturn K hK hcv χ H.oriented x v a.2.property)
  annulusPoint L I.arrivalParam (incomingSpeed χ (x,I.arrivalParam))
    (chordComponent_abs_lt_one χ x I.arrivalParam _
      I.actualChord.1 (H.oriented.unitTangent _) I.actualChord.2.2)

theorem annulusReturn_marked {L : ℝ} {K : Set Plane} {χ : ℝ → Plane}
    (H : PeriodicUnitBoundary L K χ) (hK : IsCompact K) (hcv : StrictConvex ℝ K)
    {x v : ℝ} (I : BilliardImpact K χ x v) :
    annulusReturn H hK hcv (annulusPoint L x v I.phaseStrict) =
      annulusPoint L I.arrivalParam (incomingSpeed χ (x,I.arrivalParam))
        (chordComponent_abs_lt_one χ x I.arrivalParam _
          I.actualChord.1 (H.oriented.unitTangent _) I.actualChord.2.2) := by
  let a := annulusPoint L x v I.phaseStrict
  let y := annulusRepresentative L a.1
  have hy : (y : AddCircle L) = (x : AddCircle L) := annulusRepresentative_spec L a.1
  have hv : a.2.val 1 = v := annulusPoint_speed L x v I.phaseStrict
  let J := Classical.choice
    (orientedBoundary_exists_firstReturn K hK hcv χ H.oriented y (a.2.val 1) a.2.property)
  obtain ⟨_,hP,hV⟩ := physicalImpacts_same_modulo_of_speed_eq H hy hv J I
  have hJ : |incomingSpeed χ (y,J.arrivalParam)| < 1 :=
    chordComponent_abs_lt_one χ y J.arrivalParam _ J.actualChord.1
      (H.oriented.unitTangent _) J.actualChord.2.2
  have hI : |incomingSpeed χ (x,I.arrivalParam)| < 1 :=
    chordComponent_abs_lt_one χ x I.arrivalParam _ I.actualChord.1
      (H.oriented.unitTangent _) I.actualChord.2.2
  exact annulusPoint_congr hP hV hJ hI

/-- Time reversal flips the tangential speed, retaining the same base mark. -/
def annulusFlip (L : ℝ) (a : BilliardAnnulus L) : BilliardAnnulus L :=
  (a.1,⟨-a.2.val,by simpa using a.2.property⟩)

theorem annulusFlip_point (L x v : ℝ) (hv : |v| < 1) :
    annulusFlip L (annulusPoint L x v hv) = annulusPoint L x (-v) (by simpa using hv) := by
  refine Prod.ext rfl ?_
  exact Subtype.ext (neg_smul v (ContinuousLinearMap.id ℝ ℝ)).symm

theorem annulusFlip_involutive (L : ℝ) : Function.Involutive (annulusFlip L) := by
  intro a
  exact Prod.ext rfl (Subtype.ext (neg_neg a.2.val))

theorem outgoingSpeed_reverse (χ : ℝ → Plane) (x y : ℝ) :
    outgoingSpeed χ (y,x) = -incomingSpeed χ (x,y) := by
  simp only [outgoingSpeed,incomingSpeed,ch05ChordComponent]
  rw [norm_sub_rev (χ y) (χ x),show χ x - χ y = -(χ y - χ x) from (neg_sub _ _).symm,
    inner_neg_left,neg_div]

theorem incomingSpeed_reverse (χ : ℝ → Plane) (x y : ℝ) :
    incomingSpeed χ (y,x) = -outgoingSpeed χ (x,y) := by
  rw [outgoingSpeed_reverse χ y x,neg_neg]

theorem annulusReturn_markedChord {L : ℝ} {K : Set Plane} {χ : ℝ → Plane}
    (H : PeriodicUnitBoundary L K χ) (hK : IsCompact K) (hcv : StrictConvex ℝ K)
    (x y : ℝ) (hxy : χ x ≠ χ y)
    (hv : |outgoingSpeed χ (x,y)| < 1) (hw : |incomingSpeed χ (x,y)| < 1) :
    annulusReturn H hK hcv (annulusPoint L x (outgoingSpeed χ (x,y)) hv) =
      annulusPoint L y (incomingSpeed χ (x,y)) hw := by
  obtain ⟨I,hI⟩ := orientedBoundary_markedChord_firstReturn K hK hcv χ H.oriented x y hxy
  rw [show hv = I.phaseStrict from Subsingleton.elim _ _,annulusReturn_marked H hK hcv I]
  exact Prod.ext (congrArg (fun t : ℝ ↦ (t : AddCircle L)) hI)
    (Subtype.ext (by simp only [annulusPoint,phasePoint,hI]))

/-- Reverse the geometrically genuine chord and both tangent components.
This gives J ∘ F ∘ J ∘ F = id on the actual annulus. -/
theorem annulusReturn_reverse_left {L : ℝ} {K : Set Plane} {χ : ℝ → Plane}
    (H : PeriodicUnitBoundary L K χ) (hK : IsCompact K) (hcv : StrictConvex ℝ K) :
    Function.LeftInverse (annulusFlip L ∘ annulusReturn H hK hcv ∘ annulusFlip L)
      (annulusReturn H hK hcv) := by
  intro a
  obtain ⟨x,v,hv,rfl⟩ := annulusPoint_exists L a
  obtain ⟨I⟩ := orientedBoundary_exists_firstReturn K hK hcv χ H.oriented x v hv
  let y := I.arrivalParam
  let w := incomingSpeed χ (x,y)
  have hw : |w| < 1 := chordComponent_abs_lt_one χ x y _ I.actualChord.1
    (H.oriented.unitTangent _) I.actualChord.2.2
  have hFw : annulusReturn H hK hcv (annulusPoint L x v hv) = annulusPoint L y w hw :=
    annulusReturn_marked H hK hcv I
  have hvo : incomingSpeed χ (y,x) = -v := (incomingSpeed_reverse χ x y).trans
    (congrArg Neg.neg I.outgoingMatches)
  have hwo : outgoingSpeed χ (y,x) = -w := outgoingSpeed_reverse χ x y
  have hS : annulusReturn H hK hcv (annulusPoint L y (-w) (by simpa using hw)) =
      annulusPoint L x (-v) (by simpa using hv) := by
    have hMv : |outgoingSpeed χ (y,x)| < 1 := by rw [hwo,abs_neg]; exact hw
    have hMw : |incomingSpeed χ (y,x)| < 1 := by rw [hvo,abs_neg]; exact hv
    calc
      _ = annulusReturn H hK hcv (annulusPoint L y (outgoingSpeed χ (y,x)) hMv) :=
        congrArg (annulusReturn H hK hcv) (annulusPoint_congr rfl hwo.symm _ _)
      _ = annulusPoint L x (incomingSpeed χ (y,x)) hMw :=
        annulusReturn_markedChord H hK hcv y x I.actualChord.1.symm hMv hMw
      _ = _ := annulusPoint_congr rfl hvo _ _
  change annulusFlip L (annulusReturn H hK hcv (annulusFlip L
    (annulusReturn H hK hcv (annulusPoint L x v hv)))) = _
  rw [hFw,annulusFlip_point,hS,annulusFlip_point]
  exact Prod.ext rfl (Subtype.ext (by simp [annulusPoint,phasePoint]))

theorem annulusReturn_reverse_right {L : ℝ} {K : Set Plane} {χ : ℝ → Plane}
    (H : PeriodicUnitBoundary L K χ) (hK : IsCompact K) (hcv : StrictConvex ℝ K) :
    Function.RightInverse (annulusFlip L ∘ annulusReturn H hK hcv ∘ annulusFlip L)
      (annulusReturn H hK hcv) := by
  intro q
  have h := annulusReturn_reverse_left H hK hcv (annulusFlip L q)
  have hh := congrArg (annulusFlip L) h
  change annulusFlip L (annulusFlip L (annulusReturn H hK hcv
    (annulusFlip L (annulusReturn H hK hcv (annulusFlip L q))))) =
    annulusFlip L (annulusFlip L q) at hh
  rw [annulusFlip_involutive L _,annulusFlip_involutive L _] at hh
  exact hh

/-- The actual bijection, with inverse J ∘ F ∘ J rather than an
unspecified inverse. The smooth charts are attached separately. -/
def annulusReturnEquiv {L : ℝ} {K : Set Plane} {χ : ℝ → Plane}
    (H : PeriodicUnitBoundary L K χ) (hK : IsCompact K) (hcv : StrictConvex ℝ K) :
    BilliardAnnulus L ≃ BilliardAnnulus L where
  toFun := annulusReturn H hK hcv
  invFun := annulusFlip L ∘ annulusReturn H hK hcv ∘ annulusFlip L
  left_inv := annulusReturn_reverse_left H hK hcv
  right_inv := annulusReturn_reverse_right H hK hcv

end CannasHarness.Smooth.Ch05Billiard
