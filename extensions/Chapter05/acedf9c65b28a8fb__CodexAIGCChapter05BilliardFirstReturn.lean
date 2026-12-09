import CannasHarness.CodexAIGCChapter05BilliardVelocity

set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace Topology
open Set Filter

namespace CannasHarness.Smooth.Ch05Billiard

/-- Compatibility of a real boundary lift with the actual closed table.
No periodicity or injectivity of a lift coordinate is stipulated here. -/
structure OrientedUnitBoundaryLift (K : Set Plane) (χ : ℝ → Plane) : Prop where
  smooth : ContDiff ℝ ∞ χ
  unitTangent : ∀ x, ‖deriv χ x‖ = 1
  boundary : ∀ x, χ x ∈ frontier K
  coversBoundary : ∀ p ∈ frontier K, ∃ y, χ y = p
  outwardChart : ∀ x, HasOutwardBoundaryChart K (χ x) (deriv χ x)

theorem OrientedUnitBoundaryLift.tangent_ne_zero {K : Set Plane} {χ : ℝ → Plane}
    (H : OrientedUnitBoundaryLift K χ) (x : ℝ) : deriv χ x ≠ 0 := by
  intro hz
  have h := H.unitTangent x
  simp [hz] at h

theorem OrientedUnitBoundaryLift.chord_normal_signs {K : Set Plane} {χ : ℝ → Plane}
    (H : OrientedUnitBoundaryLift K χ) (hK : IsClosed K) (hcv : StrictConvex ℝ K)
    (x y : ℝ) (hxy : χ x ≠ χ y) :
    chordDet (chord χ x y) (deriv χ x) < 0 ∧
    0 < chordDet (chord χ x y) (deriv χ y) := by
  have hX : χ x ∈ K := hK.closure_eq ▸ frontier_subset_closure (H.boundary x)
  have hY : χ y ∈ K := hK.closure_eq ▸ frontier_subset_closure (H.boundary y)
  refine ⟨boundaryChart_strictChordNormal K hcv (χ x) (deriv χ x) hX (H.tangent_ne_zero x)
    (H.outwardChart x) (χ y) hY hxy,?_⟩
  have hY' := boundaryChart_strictChordNormal K hcv (χ y) (deriv χ y) hY (H.tangent_ne_zero y)
    (H.outwardChart y) (χ x) hX hxy.symm
  rw [show χ x - χ y = -chord χ x y from (neg_sub _ _).symm,← outwardDetNormal_apply,
    map_neg,outwardDetNormal_apply] at hY'
  exact neg_neg_iff_pos.mp hY'

/-- Actual pointwise billiard data for a strict lifted initial phase. A
return lift coordinate is retained, but uniqueness is asserted for time and
the actual planar boundary point, not for this lift coordinate. -/
structure BilliardImpact (K : Set Plane) (χ : ℝ → Plane) (x v : ℝ) where
  arrivalParam : ℝ
  flightTime : ℝ
  phaseStrict : |v| < 1
  timePositive : 0 < flightTime
  arrives : flightRay (χ x) (inwardUnitVelocity (deriv χ x) v) flightTime = χ arrivalParam
  arrivesOnBoundary : χ arrivalParam ∈ frontier K
  beforeInterior : ∀ t ∈ Ioo 0 flightTime,
    flightRay (χ x) (inwardUnitVelocity (deriv χ x) v) t ∈ interior K
  tableInterval : ∀ t : ℝ,
    (0 ≤ t ∧ flightRay (χ x) (inwardUnitVelocity (deriv χ x) v) t ∈ K) ↔ t ∈ Icc 0 flightTime
  uniquePositiveTime : ∀ t > 0,
    flightRay (χ x) (inwardUnitVelocity (deriv χ x) v) t ∈ frontier K ↔ t = flightTime
  actualChord : (x,arrivalParam) ∈ transverseChordDomain χ
  unitChordEq : unitChord χ x arrivalParam = inwardUnitVelocity (deriv χ x) v
  outgoingMatches : outgoingSpeed χ (x,arrivalParam) = v
  reflectedUnit :
    ‖specularReflect (deriv χ arrivalParam) (inwardUnitVelocity (deriv χ x) v)‖ = 1
  reflectedInward :
    chordDet (specularReflect (deriv χ arrivalParam) (inwardUnitVelocity (deriv χ x) v))
      (deriv χ arrivalParam) < 0
  reflectedTangential : ⟪specularReflect (deriv χ arrivalParam) (inwardUnitVelocity (deriv χ x) v),
      deriv χ arrivalParam⟫_ℝ = incomingSpeed χ (x,arrivalParam)

theorem BilliardImpact.same_time_and_point {K : Set Plane} {χ : ℝ → Plane} {x v : ℝ}
    (I J : BilliardImpact K χ x v) :
    I.flightTime = J.flightTime ∧ χ I.arrivalParam = χ J.arrivalParam := by
  have hS := (J.uniquePositiveTime I.flightTime I.timePositive).mp
    (I.arrives.symm ▸ I.arrivesOnBoundary)
  exact ⟨hS,I.arrives.symm.trans (hS.symm ▸ J.arrives)⟩

theorem BilliardImpact.reflected_eq_strict_inward_branch {K : Set Plane}
    {χ : ℝ → Plane} {x v : ℝ} (H : OrientedUnitBoundaryLift K χ) (I : BilliardImpact K χ x v) :
    specularReflect (deriv χ I.arrivalParam) (inwardUnitVelocity (deriv χ x) v) =
      inwardUnitVelocity (deriv χ I.arrivalParam) (incomingSpeed χ (x,I.arrivalParam)) :=
  inwardUnitVelocity_unique _ _ _ (H.unitTangent _)
    (chordComponent_abs_lt_one χ x I.arrivalParam _ I.actualChord.1 (H.unitTangent _)
      I.actualChord.2.2) I.reflectedUnit I.reflectedTangential I.reflectedInward

/-- Every distinct ordered pair of actual boundary marks realizes the
corresponding strictly inward phase and its genuine specular first return. -/
theorem orientedBoundary_markedChord_firstReturn
    (K : Set Plane) (hK : IsCompact K) (hcv : StrictConvex ℝ K) (χ : ℝ → Plane)
    (H : OrientedUnitBoundaryLift K χ) (x y : ℝ) (hxy : χ x ≠ χ y) :
    ∃ I : BilliardImpact K χ x (outgoingSpeed χ (x,y)), I.arrivalParam = y := by
  obtain ⟨hx,hy⟩ := H.chord_normal_signs hK.isClosed hcv x y hxy
  have hp : (x,y) ∈ transverseChordDomain χ := ⟨hxy,hx.ne,hy.ne'⟩
  let v := outgoingSpeed χ (x,y)
  let u := inwardUnitVelocity (deriv χ x) v
  have hv : |v| < 1 := chordComponent_abs_lt_one χ x y _ hxy (H.unitTangent x) hx.ne
  have hd : 0 < ‖chord χ x y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hN : chordDet (unitChord χ x y) (deriv χ x) < 0 := by
    rw [← outwardDetNormal_apply,unitChord,map_smul,outwardDetNormal_apply,smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hd) hx
  have hU : unitChord χ x y = u := inwardUnitVelocity_unique _ _ v
    (H.unitTangent x) hv (unitChord_norm χ x y hxy)
    (chordComponent_eq_inner_unitChord χ x y _).symm hN
  obtain ⟨hL,hend,hLbd,_⟩ :=
    chosenChord_is_firstHit K hK.isClosed hcv χ x y hxy (H.boundary x) (H.boundary y)
  change flightRay (χ x) (unitChord χ x y) ‖chord χ x y‖ = χ y at hend
  change flightRay (χ x) (unitChord χ x y) ‖chord χ x y‖ ∈ frontier K at hLbd
  rw [hU] at hend hLbd
  have huNZ : u ≠ 0 := by
    intro hn
    have h : ‖u‖ = 1 := (inwardUnitVelocity_spec (deriv χ x) v (H.unitTangent x) hv).1
    simp [hn] at h
  obtain ⟨L,hLt,_,hpre,hinterval,huniq⟩ :=
    positiveFlight_unique_boundaryHit K hK.isClosed hK.isBounded hcv (χ x) u
      (H.boundary x) huNZ ⟨‖chord χ x y‖,hL,hK.isClosed.closure_eq ▸
        frontier_subset_closure hLbd⟩
  have heq : ‖chord χ x y‖ = L := (huniq _ hL).mp hLbd
  refine ⟨{
    arrivalParam := y
    flightTime := L
    phaseStrict := hv
    timePositive := hLt
    arrives := heq ▸ hend
    arrivesOnBoundary := H.boundary y
    beforeInterior := hpre
    tableInterval := hinterval
    uniquePositiveTime := huniq
    actualChord := hp
    unitChordEq := hU
    outgoingMatches := rfl
    reflectedUnit := ?_
    reflectedInward := ?_
    reflectedTangential := ?_ },rfl⟩
  · change ‖specularReflect (deriv χ y) u‖ = 1
    rw [← hU,specularReflect_norm _ _ (H.unitTangent y)]
    exact unitChord_norm χ x y hxy
  · change chordDet (specularReflect (deriv χ y) u) (deriv χ y) < 0
    rw [← hU,specularReflect_normal,neg_lt_zero,← outwardDetNormal_apply,unitChord,map_smul,
      outwardDetNormal_apply,smul_eq_mul]
    exact mul_pos (inv_pos.mpr hd) hy
  · change ⟪specularReflect (deriv χ y) u,deriv χ y⟫_ℝ = incomingSpeed χ (x,y)
    rw [← hU]
    exact (incomingSpeed_eq_reflected_tangential χ (x,y) (H.unitTangent y)).symm

/-- Every strict initial phase has a genuine unique geometric next collision
and a reflected strict phase. This is pointwise on the actual table, without
constructing smooth gluing on a periodic quotient. -/
theorem orientedBoundary_exists_firstReturn
    (K : Set Plane) (hK : IsCompact K) (hcv : StrictConvex ℝ K) (χ : ℝ → Plane)
    (H : OrientedUnitBoundaryLift K χ) (x v : ℝ) (hv : |v| < 1) :
    Nonempty (BilliardImpact K χ x v) := by
  let u := inwardUnitVelocity (deriv χ x) v
  obtain ⟨hun,huv,huo⟩ := inwardUnitVelocity_spec (deriv χ x) v (H.unitTangent x) hv
  change ‖u‖ = 1 at hun
  have huNZ : u ≠ 0 := by intro hn; simp [hn] at hun
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hint := inwardBoundaryFlight_eventually_interior K (χ x) (deriv χ x) u (H.outwardChart x) huo
  obtain ⟨t,ht,htI⟩ := (hpos.and hint).exists
  obtain ⟨L,hL,hLf,_,_,_⟩ := positiveFlight_unique_boundaryHit K hK.isClosed hK.isBounded hcv
    (χ x) u (H.boundary x) huNZ ⟨t,ht,interior_subset htI⟩
  obtain ⟨y,hy⟩ := H.coversBoundary _ hLf
  have hchord : chord χ x y = L • u := by
    rw [chord,hy,flightRay]
    abel
  have hxy : χ x ≠ χ y := by
    intro he
    have hzero : chord χ x y = 0 := by rw [chord,he,sub_self]
    exact hL.ne' ((smul_eq_zero.mp (hchord.symm.trans hzero)).resolve_right huNZ)
  have hC : ‖chord χ x y‖ = L := by
    rw [hchord,norm_smul,Real.norm_eq_abs,abs_of_nonneg hL.le]
    rw [hun,mul_one]
  have hU : unitChord χ x y = u := by
    rw [unitChord,hC,hchord,smul_smul,inv_mul_cancel₀ hL.ne',one_smul]
  have hV : outgoingSpeed χ (x,y) = v := by
    change ch05ChordComponent χ x y (deriv χ x) = v
    rw [chordComponent_eq_inner_unitChord,hU]
    exact huv
  obtain ⟨I,_⟩ := orientedBoundary_markedChord_firstReturn K hK hcv χ H x y hxy
  exact ⟨hV ▸ I⟩

/-- At every strict marked initial phase, there is an open lift chart whose
smooth area-preserving map realizes physical first return at every source
point in that chart, not just at its chosen center. -/
theorem orientedBoundary_firstReturn_locally_preserves_area
    (K : Set Plane) (hK : IsCompact K) (hcv : StrictConvex ℝ K) (χ : ℝ → Plane)
    (H : OrientedUnitBoundaryLift K χ) (x v : ℝ) (hv : |v| < 1) :
    ∃ (I : BilliardImpact K χ x v) (P : OpenPartialHomeomorph Phase Phase),
      phasePoint x v ∈ P.source ∧
      P (phasePoint x v) = phasePoint I.arrivalParam (incomingSpeed χ (x,I.arrivalParam)) ∧
      P.source ⊆ phaseStrip ∧ P.target ⊆ phaseStrip ∧
      ContDiffOn ℝ ∞ P P.source ∧ ContDiffOn ℝ ∞ P.symm P.target ∧
      (∀ z ∈ P.source, (generatingCoordinateOmega ℝ).compContinuousLinearMap
        (fderiv ℝ P z) = generatingCoordinateOmega ℝ) ∧
      ∀ q ∈ P.source, ∃ (a s : ℝ) (J : BilliardImpact K χ a s),
        q = phasePoint a s ∧
          P q = phasePoint J.arrivalParam (incomingSpeed χ (a,J.arrivalParam)) := by
  obtain ⟨I⟩ := orientedBoundary_exists_firstReturn K hK hcv χ H x v hv
  obtain ⟨P,hsource,hvalue,hS,hT,hP,hPi,hω,A,_,_,hAD,hgraph⟩ :=
    transverseChord_lifted_phaseMap χ H.smooth H.unitTangent _ I.actualChord
  rw [I.outgoingMatches] at hsource hvalue
  refine ⟨I,P,hsource,hvalue,hS,hT,hP,hPi,hω,?_⟩
  intro q hq
  obtain ⟨z,hz,heq⟩ := (hgraph q (P q)).mp ⟨hq,rfl⟩
  obtain ⟨J,hJ⟩ := orientedBoundary_markedChord_firstReturn K hK hcv χ H z.1 z.2 (hAD hz).1
  refine ⟨z.1,outgoingSpeed χ z,J,congrArg Prod.fst heq,?_⟩
  rw [hJ]
  exact congrArg Prod.snd heq

end CannasHarness.Smooth.Ch05Billiard
