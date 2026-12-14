import CannasHarness.Chapter28ActualUnmarkedPrimitiveCharacterColumns

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
namespace CannasHarness.Chapter28ActualUnmarkedPrimitiveCharacterPhase
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualUnmarkedFullLineRealPhase
open CannasHarness.Chapter28ActualOriginalUnmarkedStabilizerPeriodLattice
open CannasHarness.Chapter28ActualUnmarkedPrimitiveCharacterColumns
open CannasHarness.Chapter28ActualWeightPeriodLatticeEquivalence
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers

variable {N K : Type}
variable {H : Subgroup (N → Circle)} {φ : K → H →ₜ* Circle}

private def characterTuple (φ : K → H →ₜ* Circle) : H →* (K → Circle) where
  toFun h j := φ j h
  map_one' := funext (fun j ↦ map_one (φ j))
  map_mul' a b := funext (fun j ↦ map_mul (φ j) a b)

/-- The plain group isomorphism is precisely the actual
simultaneous character evaluation and its true inverse. -/
def actualUnmarkedCharacterTupleMulEquiv (φ : K → H →ₜ* Circle)
    (hBij : Bijective (fun (h : H) (j : K) ↦ φ j h)) : H ≃* (K → Circle) :=
  MulEquiv.ofBijective (characterTuple φ) hBij

theorem actualUnmarkedCharacterTupleMulEquiv_apply
    (φ : K → H →ₜ* Circle) (hBij : Bijective (fun (h : H) (j : K) ↦ φ j h))
    (h : H) (j : K) :
    actualUnmarkedCharacterTupleMulEquiv φ hBij h j = φ j h := rfl

variable [Fintype N] [Fintype K]

/-- The inverse of the true faithful full character tuple, projected
to the original ambient torus, is the literal monomial with columns
C⁻¹e_j in ℤᴺ. There is no finite-to-one substitute and no ambient
complement among the data. -/
theorem actualUnmarkedCharacterTupleMulEquiv_inverse_monomial
    (P : ActualUnmarkedCharacterPeriodLattice H φ)
    (hBij : Bijective (fun (h : H) (j : K) ↦ φ j h)) (t : K → Circle) :
    ((actualUnmarkedCharacterTupleMulEquiv φ hBij).symm t).val =
      actualIntegerArrayMonomial (actualUnmarkedPrimitiveCharacterColumn P) t := by
  let χ := actualUnmarkedCharacterTupleMulEquiv φ hBij
  obtain ⟨x,rfl⟩ := actualWeightPeriod_surjective t
  let v := P.realCoordinates.symm x
  have hv : χ (actualUnmarkedFullLinePeriod H v) = actualTorusPeriodization x := by
    funext j
    change φ j (actualUnmarkedFullLinePeriod H v) = periodOneCircle (x j)
    rw [P.period_eval,show P.realCoordinates v = x from P.realCoordinates.apply_symm_apply x]
  have he : χ.symm (actualTorusPeriodization x) = actualUnmarkedFullLinePeriod H v := by
    rw [←hv,χ.symm_apply_apply]
  change (χ.symm (actualTorusPeriodization x)).val = _
  rw [he,actualUnmarkedFullLinePeriod_val,actualIntegerArrayMonomial_periodization,
    actualUnmarkedPrimitiveCharacterColumn_realMap]
  rfl

private theorem primitiveCharacterMonomial_continuous
    (P : ActualUnmarkedCharacterPeriodLattice H φ) :
    Continuous (actualIntegerArrayMonomial (actualUnmarkedPrimitiveCharacterColumn P)) :=
  actualWeightPhaseHom_continuous (fun n j ↦ actualUnmarkedPrimitiveCharacterColumn P j n)

/-- The same inverse is continuous for the actual inherited
stabilizer topology, by its ambient monomial formula. -/
def actualUnmarkedPrimitiveCharacterPhaseEquiv
    (P : ActualUnmarkedCharacterPeriodLattice H φ)
    (hBij : Bijective (fun (h : H) (j : K) ↦ φ j h)) : H ≃ₜ* (K → Circle) := by
  let χ := actualUnmarkedCharacterTupleMulEquiv φ hBij
  have hCont : Continuous χ := continuous_pi (fun j ↦ (φ j).continuous)
  have hInv : Continuous χ.symm := by
    apply continuous_induced_rng.mpr
    change Continuous (fun t : K → Circle ↦ (χ.symm t).val)
    rw [show (fun t : K → Circle ↦ (χ.symm t).val) =
      actualIntegerArrayMonomial (actualUnmarkedPrimitiveCharacterColumn P) from
        funext (actualUnmarkedCharacterTupleMulEquiv_inverse_monomial P hBij)]
    exact primitiveCharacterMonomial_continuous P
  exact { χ with continuous_toFun := hCont, continuous_invFun := hInv }

theorem actualUnmarkedPrimitiveCharacterPhaseEquiv_apply
    (P : ActualUnmarkedCharacterPeriodLattice H φ)
    (hBij : Bijective (fun (h : H) (j : K) ↦ φ j h)) (h : H) (j : K) :
    actualUnmarkedPrimitiveCharacterPhaseEquiv P hBij h j = φ j h := rfl

theorem actualUnmarkedPrimitiveCharacterPhaseEquiv_inverse_val
    (P : ActualUnmarkedCharacterPeriodLattice H φ)
    (hBij : Bijective (fun (h : H) (j : K) ↦ φ j h)) (t : K → Circle) :
    ((actualUnmarkedPrimitiveCharacterPhaseEquiv P hBij).symm t).val =
      actualIntegerArrayMonomial (actualUnmarkedPrimitiveCharacterColumn P) t :=
  actualUnmarkedCharacterTupleMulEquiv_inverse_monomial P hBij t

/-- The new inverse monomial is an actual closed embedding onto H
itself. It is not just a finite phase with the same identity image. -/
theorem actualUnmarkedPrimitiveCharacterMonomial_embedding_range
    (P : ActualUnmarkedCharacterPeriodLattice H φ)
    (hBij : Bijective (fun (h : H) (j : K) ↦ φ j h)) :
    IsClosedEmbedding (actualIntegerArrayMonomial (actualUnmarkedPrimitiveCharacterColumn P)) ∧
      range (actualIntegerArrayMonomial (actualUnmarkedPrimitiveCharacterColumn P)) = (H : Set (N → Circle)) := by
  let χ := actualUnmarkedPrimitiveCharacterPhaseEquiv P hBij
  let A := actualIntegerArrayMonomial (actualUnmarkedPrimitiveCharacterColumn P)
  have hev (t : K → Circle) : (χ.symm t).val = A t :=
    actualUnmarkedPrimitiveCharacterPhaseEquiv_inverse_val P hBij t
  have hinj : Injective A := by
    intro t u htu
    exact χ.symm.injective (Subtype.ext ((hev t).trans (htu.trans (hev u).symm)))
  refine ⟨(primitiveCharacterMonomial_continuous P).isClosedEmbedding hinj,?_⟩
  ext g
  constructor
  · rintro ⟨t,rfl⟩
    change A t ∈ H
    rw [←hev t]
    exact (χ.symm t).property
  · intro hg
    let h : H := ⟨g,hg⟩
    exact ⟨χ h,(hev (χ h)).symm.trans (congrArg Subtype.val (χ.symm_apply_apply h))⟩

#print axioms actualUnmarkedCharacterTupleMulEquiv_inverse_monomial
#print axioms actualUnmarkedPrimitiveCharacterPhaseEquiv_inverse_val
#print axioms actualUnmarkedPrimitiveCharacterMonomial_embedding_range
end CannasHarness.Chapter28ActualUnmarkedPrimitiveCharacterPhase
