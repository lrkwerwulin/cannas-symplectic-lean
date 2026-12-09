import CannasHarness.CodexAIGCChapter05BilliardLocalGraph

/-! The genuine local non-grazing return graph in real lifted phase
coordinates, and the geometric first-hit and specular information attached
to each transverse chord. The periodic quotient descent is not asserted. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold InnerProductSpace
open Set
namespace CannasHarness.Smooth.Ch05Billiard

/-- A genuine smooth local map between open patches of the strict phase
strip, with exact graph determined by the marked outgoing/incoming chords. -/
theorem transverseChord_lifted_phaseMap
    (χ : ℝ → Plane) (hχ : ContDiff ℝ ∞ χ) (hu : ∀ s : ℝ, ‖deriv χ s‖ = 1)
    (p : ℝ × ℝ) (hp : p ∈ transverseChordDomain χ) :
    ∃ P : OpenPartialHomeomorph Phase Phase,
      phasePoint p.1 (outgoingSpeed χ p) ∈ P.source ∧
      P (phasePoint p.1 (outgoingSpeed χ p)) = phasePoint p.2 (incomingSpeed χ p) ∧
      P.source ⊆ phaseStrip ∧ P.target ⊆ phaseStrip ∧
      ContDiffOn ℝ ∞ P P.source ∧ ContDiffOn ℝ ∞ P.symm P.target ∧
      (∀ x ∈ P.source, (generatingCoordinateOmega ℝ).compContinuousLinearMap
        (fderiv ℝ P x) = generatingCoordinateOmega ℝ) ∧
      ∃ A : Set (ℝ × ℝ), IsOpen A ∧ p ∈ A ∧ A ⊆ transverseChordDomain χ ∧
        ∀ x y : Phase, (x ∈ P.source ∧ y = P x) ↔
          ∃ z ∈ A, (x,y) =
            (phasePoint z.1 (outgoingSpeed χ z), phasePoint z.2 (incomingSpeed χ z)) := by
  let D := transverseChordDomain χ
  let f := negativeLength χ
  have hD : IsOpen D := isOpen_transverseChordDomain χ hχ
  have hsub : D ⊆ chordDomain χ := fun _ h ↦ h.1
  have hf : ContDiffOn ℝ ∞ f D := (ch05NegativeChord_smoothOn χ hχ).mono hsub
  have hLH := leftProjection_eq_phasePoint χ hχ p hp.1
  have hRH := rightProjection_eq_phasePoint χ hχ p hp.1
  obtain ⟨e,he⟩ := mixedHessian_real_equiv_of_transverse χ hχ p.1 p.2 hp.1 hp.2.1 hp.2.2
  obtain ⟨U,W,hWo,_,hpW,_,hWs,hU,hUi,hω,A,hAo,hpA,hAD,hG⟩ :=
    generatingSignedCoordinateEquivalence_of_smoothOn f p hD hp hf e he
  let P := U.restrOpen W hWo
  have hPsource : P.source = W := Set.inter_eq_right.mpr hWs
  have hPtarget : P.target = U '' W := by
    rw [← P.image_source_eq_target,hPsource]
    rfl
  have hMark := (Set.ext_iff.mp hG
    (generatingLeftProjection f p,generatingRightProjection f p)).mpr ⟨p,hpA,rfl⟩
  have hLeft : P.source ⊆ phaseStrip := by
    intro q hq
    rw [hPsource] at hq
    obtain ⟨z,hz,hq'⟩ := (Set.ext_iff.mp hG (q,U q)).mp ⟨hq,rfl⟩
    have hEq : q = generatingLeftProjection f z := congrArg Prod.fst hq'
    rw [hEq]
    exact (left_right_projections_in_phaseStrip χ hχ hu z (hAD hz)).1
  have hRight : P.target ⊆ phaseStrip := by
    intro q hq
    rw [hPtarget] at hq
    obtain ⟨x,hx,rfl⟩ := hq
    obtain ⟨z,hz,hh⟩ := (Set.ext_iff.mp hG (x,U x)).mp ⟨hx,rfl⟩
    have hEq : U x = generatingRightProjection f z := congrArg Prod.snd hh
    rw [hEq]
    exact (left_right_projections_in_phaseStrip χ hχ hu z (hAD hz)).2
  refine ⟨P,?_,?_,hLeft,hRight,?_,?_,?_,A,hAo,hpA,hAD,?_⟩
  · rw [hPsource,← hLH]; exact hpW
  · rw [← hLH,← hRH]
    exact hMark.2.symm
  · rw [hPsource]; exact hU
  · rw [hPtarget]; exact hUi
  · rw [hPsource]; exact hω
  · intro x y
    rw [hPsource]
    change (x ∈ W ∧ y = U x) ↔ _
    change (x,y) ∈ {q : Phase × Phase | q.1 ∈ W ∧ q.2 = U q.1} ↔ _
    rw [hG]
    constructor
    · rintro ⟨z,hz,hq⟩
      exact ⟨z,hz,hq.trans (Prod.ext
        (leftProjection_eq_phasePoint χ hχ z (hAD hz).1)
        (rightProjection_eq_phasePoint χ hχ z (hAD hz).1))⟩
    · rintro ⟨z,hz,hq⟩
      exact ⟨z,hz,hq.trans (Prod.ext
        (leftProjection_eq_phasePoint χ hχ z (hAD hz).1).symm
        (rightProjection_eq_phasePoint χ hχ z (hAD hz).1).symm)⟩

/-- The target component encoded by the chord graph is the actual component
of the reflected unit direction in the tangent line at the next impact. -/
theorem incomingSpeed_eq_reflected_tangential (χ : ℝ → Plane) (p : ℝ × ℝ)
    (hy : ‖deriv χ p.2‖ = 1) :
    incomingSpeed χ p =
      ⟪specularReflect (deriv χ p.2) (unitChord χ p.1 p.2), deriv χ p.2⟫_ℝ := by
  unfold incomingSpeed
  rw [chordComponent_eq_inner_unitChord, specularReflect_tangential _ _ hy]

/-- Starting along the graph's assigned unit ray, the specified arrival
is the first positive impact on a closed strictly convex table, and
the graph's second coordinate is its genuine specular tangential data. -/
theorem transverseChord_certifies_reflectedImpact
    (K : Set Plane) (hK : IsClosed K) (hconv : StrictConvex ℝ K) (χ : ℝ → Plane)
    (hu : ∀ s : ℝ, ‖deriv χ s‖ = 1) (p : ℝ × ℝ) (hp : p ∈ transverseChordDomain χ)
    (hxK : χ p.1 ∈ frontier K) (hyK : χ p.2 ∈ frontier K) :
    let L := ‖chord χ p.1 p.2‖
    let u := unitChord χ p.1 p.2
    let ray := fun t : ℝ ↦ χ p.1 + t • u
    let r := specularReflect (deriv χ p.2) u
    0 < L ∧ ‖u‖ = 1 ∧ outgoingSpeed χ p = ⟪u,deriv χ p.1⟫_ℝ ∧
      ray L = χ p.2 ∧ ray L ∈ frontier K ∧
      (∀ t ∈ Ioo 0 L, ray t ∈ interior K ∧ ray t ∉ frontier K) ∧
      ‖r‖ = 1 ∧ incomingSpeed χ p = ⟪r,deriv χ p.2⟫_ℝ ∧
      chordDet r (deriv χ p.2) = -chordDet u (deriv χ p.2) := by
  obtain ⟨hL,hend,hendK,hopen⟩ :=
    chosenChord_is_firstHit K hK hconv χ p.1 p.2 hp.1 hxK hyK
  have hn := unitChord_norm χ p.1 p.2 hp.1
  refine ⟨hL,hn,chordComponent_eq_inner_unitChord χ p.1 p.2 _,hend,hendK,hopen,?_ ,?_ ,?_⟩
  · exact (specularReflect_norm _ _ (hu p.2)).trans hn
  · exact incomingSpeed_eq_reflected_tangential χ p (hu p.2)
  · exact specularReflect_normal _ _

end CannasHarness.Smooth.Ch05Billiard
