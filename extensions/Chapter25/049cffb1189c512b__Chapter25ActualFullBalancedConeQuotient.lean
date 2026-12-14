import CannasHarness.Chapter25ActualFullBalancedConeFibers
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Properness of the actual balanced outer-product map extends the link
quotient through its cone vertex, using its genuine quotient topology. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open Topology
namespace CannasHarness.Smooth.Ch25Conifold

theorem balancedToCone_preimage_compact {K : Set (↥matrixCone)} (hK : IsCompact K) :
    IsCompact (balancedToCone ⁻¹' K) := by
  let f : (↥matrixCone) → ℝ := fun q => matrixRadius q.val
  have hf : Continuous f := matrixRadius_continuous.comp continuous_subtype_val
  obtain ⟨R,hR⟩ := (hK.image hf).bddAbove
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  refine (isCompact_closedBall (0 : Mat) (Real.sqrt R)).of_isClosed_subset ?_ ?_
  · exact balancedLevel_closed.isClosedEmbedding_subtypeVal.isClosedMap _
      (hK.isClosed.preimage balancedToCone_continuous)
  · rintro _ ⟨p,hp,rfl⟩
    have hbound : matrixRadius (balancedToCone p).val ≤ R := hR ⟨balancedToCone p,hp,rfl⟩
    have h₁ : rowSquare p.val.1 ≤ R := (balancedToCone_radius p) ▸ hbound
    have h₂ : rowSquare p.val.2 ≤ R := p.property ▸ h₁
    have ha (z : ℂ) (hz : Complex.normSq z ≤ R) : ‖z‖ ≤ Real.sqrt R := by
      rw [Complex.normSq_eq_norm_sq] at hz
      exact (Real.sqrt_sq (norm_nonneg z)).symm.trans_le (Real.sqrt_le_sqrt hz)
    change Complex.normSq p.val.1.1 + Complex.normSq p.val.1.2 ≤ R at h₁
    change Complex.normSq p.val.2.1 + Complex.normSq p.val.2.2 ≤ R at h₂
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Prod.norm_def,Prod.norm_def]
    exact ⟨max_le (ha _ (by linarith [Complex.normSq_nonneg p.val.1.2]))
      (ha _ (by linarith [Complex.normSq_nonneg p.val.1.1])),
      max_le (ha _ (by linarith [Complex.normSq_nonneg p.val.2.2]))
      (ha _ (by linarith [Complex.normSq_nonneg p.val.2.1]))⟩

theorem balancedToCone_proper : IsProperMap balancedToCone :=
  isProperMap_iff_isCompact_preimage.mpr
    ⟨balancedToCone_continuous,fun _ hK => balancedToCone_preimage_compact hK⟩

abbrev FullBalancedConeQuotient := Quotient (MulAction.orbitRel Circle BalancedLevel)

def balancedConeOrbitMk : BalancedLevel → FullBalancedConeQuotient :=
  Quotient.mk (MulAction.orbitRel Circle BalancedLevel)

theorem balancedConeOrbitMk_quotient : IsQuotientMap balancedConeOrbitMk :=
  isQuotientMap_quotient_mk'

def phaseConeDescend : FullBalancedConeQuotient → ↥matrixCone :=
  Quotient.lift balancedToCone (by
    intro p q h
    obtain ⟨z,rfl⟩ := MulAction.orbitRel_apply.mp h
    exact balancedToCone_invariant z q)

theorem phaseConeDescend_continuous : Continuous phaseConeDescend :=
  balancedConeOrbitMk_quotient.continuous_iff.mpr balancedToCone_continuous

theorem phaseConeDescend_closedMap : IsClosedMap phaseConeDescend := by
  intro S hS
  have h := balancedToCone_proper.isClosedMap (balancedConeOrbitMk ⁻¹' S)
    (hS.preimage balancedConeOrbitMk_quotient.continuous)
  have hid : balancedToCone '' (balancedConeOrbitMk ⁻¹' S) = phaseConeDescend '' S := by
    calc
      balancedToCone '' (balancedConeOrbitMk ⁻¹' S) =
          phaseConeDescend '' (balancedConeOrbitMk '' (balancedConeOrbitMk ⁻¹' S)) :=
        (image_image phaseConeDescend balancedConeOrbitMk (balancedConeOrbitMk ⁻¹' S)).symm
      _ = phaseConeDescend '' S := congrArg (Set.image phaseConeDescend)
        (balancedConeOrbitMk_quotient.surjective.image_preimage S)
  rwa [hid] at h

theorem phaseConeDescend_bijective : Bijective phaseConeDescend := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro p q h
    refine Quotient.sound (MulAction.orbitRel_apply.mpr ?_)
    obtain ⟨z,hz⟩ := (balancedToCone_fibers q p).mp h.symm
    exact ⟨z,hz⟩
  · intro m
    obtain ⟨p,h⟩ := balancedToCone_surjective m
    exact ⟨balancedConeOrbitMk p,h⟩

def actualFullBalancedConeHomeomorph : FullBalancedConeQuotient ≃ₜ ↥matrixCone :=
  (Equiv.ofBijective phaseConeDescend phaseConeDescend_bijective).toHomeomorphOfContinuousClosed
    phaseConeDescend_continuous phaseConeDescend_closedMap

theorem actualFullBalancedConeHomeomorph_mk (p : BalancedLevel) :
    actualFullBalancedConeHomeomorph (balancedConeOrbitMk p) = balancedToCone p := rfl

theorem actualFullBalancedConeHomeomorph_zero :
    actualFullBalancedConeHomeomorph (balancedConeOrbitMk balancedZero) = coneZero :=
  balancedToCone_at_zero

#print axioms balancedToCone_preimage_compact
#print axioms balancedToCone_proper
#print axioms phaseConeDescend_closedMap
#print axioms phaseConeDescend_bijective
#print axioms actualFullBalancedConeHomeomorph
#print axioms actualFullBalancedConeHomeomorph_zero
end CannasHarness.Smooth.Ch25Conifold
