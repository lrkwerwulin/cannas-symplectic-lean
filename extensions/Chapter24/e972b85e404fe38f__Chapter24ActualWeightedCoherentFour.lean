import CannasHarness.Chapter24ActualWeightedCoherentTriple

/-! Cannas da Silva §24.5. The actual corrected branches satisfy
four-chart phase coherence as a genuine equality of stabilizer units,
even when some nonidentity units act ineffectively. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 295000

noncomputable section
open Set Function Topology

namespace CannasHarness.Chapter24ActualWeightedCoherentFour

open Chapter24WeightedFiniteCoordinateChart Chapter24ActualWeightedResidualBall
  Chapter24ActualWeightedChosenPivotOverlap Chapter24ActualWeightedCorrectedTripleRoot
  Chapter24ActualWeightedCoherentTriple

variable {n : ℕ} {w : Fin n → ℕ} {i j k l : Fin n}
  {v₁ : Transverse i} {v₂ : Transverse j} {v₃ : Transverse k} {v₄ : Transverse l}
  {r₁ r₂ r₃ r₄ : ℝ} {x₁ : Transverse i} {x₂ : Transverse j} {x₃ : Transverse k} {x₄ : Transverse l}
  {m12 : ActualWeightedChosenPivotOverlap w i j v₁ v₂ r₁ r₂ x₁ x₂}
  {m13 : ActualWeightedChosenPivotOverlap w i k v₁ v₃ r₁ r₃ x₁ x₃}
  {m14 : ActualWeightedChosenPivotOverlap w i l v₁ v₄ r₁ r₄ x₁ x₄}
  {m23 : ActualWeightedChosenPivotOverlap w j k v₂ v₃ r₂ r₃ x₂ x₃}
  {m24 : ActualWeightedChosenPivotOverlap w j l v₂ v₄ r₂ r₄ x₂ x₄}
  {m34 : ActualWeightedChosenPivotOverlap w k l v₃ v₄ r₃ r₄ x₃ x₄}

private theorem correctedFour_scalar (a b c d e f : ℂ) (hd : d ≠ 0) (he : e ≠ 0) :
    ((a*b)⁻¹*d)*((d*c)⁻¹*f) = ((b*c)⁻¹*e)*((a*e)⁻¹*f) := by
  simp only [mul_inv_rev]
  calc
    (b⁻¹*a⁻¹*d)*(c⁻¹*d⁻¹*f) = (a⁻¹*b⁻¹*c⁻¹*f)*(d*d⁻¹) := by ac_rfl
    _ = a⁻¹*b⁻¹*c⁻¹*f := by rw [mul_inv_cancel₀ hd,mul_one]
    _ = (a⁻¹*b⁻¹*c⁻¹*f)*(e*e⁻¹) := by rw [mul_inv_cancel₀ he,mul_one]
    _ = (c⁻¹*b⁻¹*e)*(e⁻¹*a⁻¹*f) := by ac_rfl

/-- Equality of the *units* in the genuine target point stabilizer.
The proof compares the literal fixed corrected root ratios and never
cancels an action on a possibly ineffective chart. -/
theorem actualWeightedCoherentFour_phase_identity
    (C123 : ActualWeightedCoherentTriple m12 m23 m13)
    (C124 : ActualWeightedCoherentTriple m12 m24 m14)
    (C134 : ActualWeightedCoherentTriple m13 m34 m14)
    (C234 : ActualWeightedCoherentTriple m23 m34 m24) :
    m34.groupEquiv C123.phase * C134.phase = C234.phase * C124.phase := by
  let a := actualWeightedChosenRoot m12 x₁
  let b := actualWeightedChosenRoot m23 x₂
  let c := actualWeightedChosenRoot m34 x₃
  let d := actualWeightedChosenRoot m13 x₁
  let e := actualWeightedChosenRoot m24 x₂
  let f := actualWeightedChosenRoot m14 x₁
  have h123 : ((C123.phase.val.val : ℂˣ) : ℂ) = (a*b)⁻¹*d := by
    have h := C123.ratio_eq x₁ C123.center_mem
    change ((C123.phase.val.val : ℂˣ) : ℂ) =
      (a * actualWeightedChosenRoot m23 (m12.map x₁))⁻¹*d at h
    rwa [m12.target_point_eq] at h
  have h124 : ((C124.phase.val.val : ℂˣ) : ℂ) = (a*e)⁻¹*f := by
    have h := C124.ratio_eq x₁ C124.center_mem
    change ((C124.phase.val.val : ℂˣ) : ℂ) =
      (a * actualWeightedChosenRoot m24 (m12.map x₁))⁻¹*f at h
    rwa [m12.target_point_eq] at h
  have h134 : ((C134.phase.val.val : ℂˣ) : ℂ) = (d*c)⁻¹*f := by
    have h := C134.ratio_eq x₁ C134.center_mem
    change ((C134.phase.val.val : ℂˣ) : ℂ) =
      (d * actualWeightedChosenRoot m34 (m13.map x₁))⁻¹*f at h
    rwa [m13.target_point_eq] at h
  have h234 : ((C234.phase.val.val : ℂˣ) : ℂ) = (b*c)⁻¹*e := by
    have h := C234.ratio_eq x₂ C234.center_mem
    change ((C234.phase.val.val : ℂˣ) : ℂ) =
      (b * actualWeightedChosenRoot m34 (m23.map x₂))⁻¹*e at h
    rwa [m23.target_point_eq] at h
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  change (((m34.groupEquiv C123.phase).val.val : ℂˣ) : ℂ) *
      ((C134.phase.val.val : ℂˣ) : ℂ) =
    ((C234.phase.val.val : ℂˣ) : ℂ) * ((C124.phase.val.val : ℂˣ) : ℂ)
  rw [m34.groupEquiv_units,h123,h134,h234,h124]
  exact correctedFour_scalar a b c d e f (actualWeightedChosenRoot_ne_zero m13 x₁)
    (actualWeightedChosenRoot_ne_zero m24 x₂)

/-- Intersect the three real source neighborhoods and the inverse
image of the fourth in the actual source of the first map. -/
def actualWeightedCoherentFour_openDomain
    (C123 : ActualWeightedCoherentTriple m12 m23 m13)
    (C124 : ActualWeightedCoherentTriple m12 m24 m14)
    (C134 : ActualWeightedCoherentTriple m13 m34 m14)
    (C234 : ActualWeightedCoherentTriple m23 m34 m24) : Set (Transverse i) :=
  ((C123.neighborhood ∩ C124.neighborhood) ∩ C134.neighborhood) ∩
    (m12.map.source ∩ m12.map ⁻¹' C234.neighborhood)

variable
  (C123 : ActualWeightedCoherentTriple m12 m23 m13)
  (C124 : ActualWeightedCoherentTriple m12 m24 m14)
  (C134 : ActualWeightedCoherentTriple m13 m34 m14)
  (C234 : ActualWeightedCoherentTriple m23 m34 m24)

theorem actualWeightedCoherentFour_open_center :
    IsOpen (actualWeightedCoherentFour_openDomain C123 C124 C134 C234) ∧
    x₁ ∈ actualWeightedCoherentFour_openDomain C123 C124 C134 C234 := by
  refine ⟨((C123.isOpen_neighborhood.inter C124.isOpen_neighborhood).inter C134.isOpen_neighborhood).inter
    (m12.map.isOpen_inter_preimage C234.isOpen_neighborhood),⟨
      ⟨⟨C123.center_mem,C124.center_mem⟩,C134.center_mem⟩,⟨m12.source_point,?_⟩⟩⟩
  change m12.map x₁ ∈ C234.neighborhood
  rw [m12.target_point_eq]
  exact C234.center_mem

theorem actualWeightedCoherentFour_invariant (g : actualWeightedAffineStabilizer w i x₁) :
    MapsTo (residualScale w i g.val) (actualWeightedCoherentFour_openDomain C123 C124 C134 C234)
      (actualWeightedCoherentFour_openDomain C123 C124 C134 C234) := by
  intro a ha
  refine ⟨⟨⟨C123.invariant g ha.1.1.1,C124.invariant g ha.1.1.2⟩,C134.invariant g ha.1.2⟩,
    ⟨m12.invariant_source g ha.2.1,?_⟩⟩
  change m12.map (residualScale w i g.val a) ∈ C234.neighborhood
  rw [m12.equivariant_forward]
  exact C234.invariant (m12.groupEquiv g) ha.2.2

theorem actualWeightedCoherentFour_route_domains (a : Transverse i)
    (ha : a ∈ actualWeightedCoherentFour_openDomain C123 C124 C134 C234) :
    a ∈ m12.map.source ∧ m12.map a ∈ m23.map.source ∧
    m23.map (m12.map a) ∈ m34.map.source ∧
    a ∈ m13.map.source ∧ m13.map a ∈ m34.map.source ∧
    m12.map a ∈ m24.map.source ∧ a ∈ m14.map.source :=
  ⟨ha.2.1,(C123.in_common ha.1.1.1).1.2,(C234.in_common ha.2.2).1.2,
    (C134.in_common ha.1.2).1.1,(C134.in_common ha.1.2).1.2,
    (C124.in_common ha.1.1.2).1.2,(C124.in_common ha.1.1.2).2⟩

/-- Both factorizations of the actual three-edge route hold on the
same true invariant open set, with domains certified independently. -/
theorem actualWeightedCoherentFour_routes (a : Transverse i)
    (ha : a ∈ actualWeightedCoherentFour_openDomain C123 C124 C134 C234) :
    m34.map (m23.map (m12.map a)) =
      residualScale w l (m34.groupEquiv C123.phase * C134.phase).val (m14.map a) ∧
    m34.map (m23.map (m12.map a)) =
      residualScale w l (C234.phase * C124.phase).val (m14.map a) := by
  have h123 := C123.comparison a ha.1.1.1
  have h124 := C124.comparison a ha.1.1.2
  have h134 := C134.comparison a ha.1.2
  have h234 := C234.comparison (m12.map a) ha.2.2
  constructor
  · calc
      m34.map (m23.map (m12.map a)) =
        m34.map (residualScale w k C123.phase.val (m13.map a)) :=
          congrArg (m34.map : Transverse k → Transverse l) h123.symm
      _ = residualScale w l (m34.groupEquiv C123.phase).val (m34.map (m13.map a)) :=
          m34.equivariant_forward C123.phase (m13.map a)
      _ = residualScale w l (m34.groupEquiv C123.phase).val
            (residualScale w l C134.phase.val (m14.map a)) :=
          congrArg (residualScale w l (m34.groupEquiv C123.phase).val) h134.symm
      _ = residualScale w l (m34.groupEquiv C123.phase * C134.phase).val (m14.map a) :=
          ((residualAction w l).mul_smul (m34.groupEquiv C123.phase).val C134.phase.val (m14.map a)).symm
  · calc
      m34.map (m23.map (m12.map a)) = residualScale w l C234.phase.val (m24.map (m12.map a)) :=
        h234.symm
      _ = residualScale w l C234.phase.val (residualScale w l C124.phase.val (m14.map a)) :=
        congrArg (residualScale w l C234.phase.val) h124.symm
      _ = residualScale w l (C234.phase * C124.phase).val (m14.map a) :=
        ((residualAction w l).mul_smul C234.phase.val C124.phase.val (m14.map a)).symm

#print axioms actualWeightedCoherentFour_phase_identity
#print axioms actualWeightedCoherentFour_open_center
#print axioms actualWeightedCoherentFour_invariant
#print axioms actualWeightedCoherentFour_route_domains
#print axioms actualWeightedCoherentFour_routes

end CannasHarness.Chapter24ActualWeightedCoherentFour
