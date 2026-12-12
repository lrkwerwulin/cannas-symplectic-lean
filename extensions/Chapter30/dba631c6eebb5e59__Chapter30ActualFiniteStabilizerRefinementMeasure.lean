import CannasHarness.Chapter30ActualFiniteStabilizerCosetSheets
import CannasHarness.Chapter30ActualFiniteKernelPushforward
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Restrict

/-! Count the actual disjoint coset sheets of a SMALLER isotropy
chart under a finite invariant measure. This works without a
free action, a normal stabilizer or any finiteness of mass. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
noncomputable section
open Set Function TopologicalSpace Topology MeasureTheory
open scoped ENNReal
namespace CannasHarness.Smooth.Ch30ActualIsotropyBetaRefinement
open Ch30ActualLiteralSliceIsotropy Ch30ActualEffectiveLinearModel

variable {K X Q : Type*} [Group K] [Finite K] [MulAction K X]
  [TopologicalSpace X] [TopologicalSpace Q] [ContinuousConstSMul K X]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Q] [BorelSpace Q]
variable {x : X}

omit [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q] in
theorem actual_stabilizer_coset_borel_preimage_mass (p : X→Q)
    (hF : ∀ u v,p u=p v ↔ u∈MulAction.orbit K v)
    (σ : Measure X)
    (hI : ∀ (a : K) (S : Set X),MeasurableSet S → σ ((fun y : X=>a•y) '' S)=σ S)
    (U : ActualFiniteIsotropyNeighborhood K x) (B : Set Q)
    (hB : MeasurableSet (p ⁻¹' B)) :
    let H := MulAction.stabilizer K x
    let C := p ⁻¹' B ∩ (U.carrier:Set X)
    (∀ r : K ⧸ H,MeasurableSet (actualStabilizerCosetSheet H C r) ∧
      σ (actualStabilizerCosetSheet H C r)=σ C) ∧
    σ (p ⁻¹' (B ∩ p '' (U.carrier:Set X)))=(Nat.card (K ⧸ H) : ℝ≥0∞)*σ C := by
  classical
  let H := MulAction.stabilizer K x
  let C := p ⁻¹' B ∩ (U.carrier:Set X)
  letI : Fintype (K ⧸ H) := Fintype.ofFinite (K ⧸ H)
  have hC : MeasurableSet C := hB.inter U.carrier.isOpen.measurableSet
  have hInv (a : H) (z : X) (hz : z∈C) : a.val•z∈C := by
    have hp : p (a.val•z)=p z := (hF _ _).mpr ⟨a.val,rfl⟩
    exact ⟨by change p (a.val•z)∈B; rw [hp]; exact hz.1,(U.invariant a z).mpr hz.2⟩
  have hImage : p '' C=B ∩ p '' (U.carrier:Set X) := by
    ext q
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz.1,⟨z,hz.2,rfl⟩⟩
    · rintro ⟨h,⟨z,hz,rfl⟩⟩
      exact ⟨z,⟨h,hz⟩,rfl⟩
  have hMeas (r : K ⧸ H) : MeasurableSet (actualStabilizerCosetSheet H C r) :=
    ((Homeomorph.smul (actualStabilizerCosetRep H r)).toMeasurableEquiv.measurableEmbedding
      ).measurableSet_image.mpr hC
  have hMass (r : K ⧸ H) : σ (actualStabilizerCosetSheet H C r)=σ C := hI _ _ hC
  have hDis := actual_stabilizer_coset_sheets_disjoint U C inter_subset_right
  have hUnion := actual_stabilizer_coset_sheets_saturation p hF H C hInv
  rw [hImage] at hUnion
  refine ⟨fun r=>⟨hMeas r,hMass r⟩,?_⟩
  rw [←hUnion,measure_iUnion hDis hMeas]
  change (∑' r : K ⧸ H,σ (actualStabilizerCosetSheet H C r))=(Nat.card (K ⧸ H):ℝ≥0∞)*σ C
  simp only [hMass,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.card_eq_fintype_card]

omit [TopologicalSpace X] [TopologicalSpace Q] [ContinuousConstSMul K X]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Q] [BorelSpace Q] [MulAction K X] in
theorem actual_finite_stabilizer_index_weight (H : Subgroup K) :
    (Nat.card K : ℝ≥0∞)⁻¹*(Nat.card (K ⧸ H) : ℝ≥0∞)=(Nat.card H : ℝ≥0∞)⁻¹ := by
  have h : (Nat.card K : ℝ≥0∞)=(Nat.card (K ⧸ H) : ℝ≥0∞)*(Nat.card H : ℝ≥0∞) := by
    exact_mod_cast H.card_eq_card_quotient_mul_card_subgroup
  have h0 : (Nat.card (K ⧸ H) : ℝ≥0∞)≠0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.card_pos (α:=K ⧸ H))
  rw [h,ENNReal.mul_inv (Or.inl h0) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm (Nat.card (K ⧸ H) : ℝ≥0∞)⁻¹ _,mul_assoc,
    ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _),mul_one]

/-- The full normalizations agree even if some or all elements
of the smaller stabilizer act ineffectively. Its entire order,
not just an effective quotient order, is the remaining divisor. -/
theorem actual_finite_stabilizer_normalized_pushforward_refinement (p : X→Q)
    (hp : Continuous p) (ho : IsOpenMap p)
    (hF : ∀ u v,p u=p v ↔ u∈MulAction.orbit K v)
    (σ : Measure X)
    (hI : ∀ (a : K) (S : Set X),MeasurableSet S → σ ((fun y : X=>a•y) '' S)=σ S)
    (U : ActualFiniteIsotropyNeighborhood K x) :
    (actualFiniteChartPushforward K p σ).restrict (p '' (U.carrier:Set X))=
      actualFiniteChartPushforward (MulAction.stabilizer K x) p (σ.restrict U.carrier) := by
  ext B hB
  have hBm : MeasurableSet (B ∩ p '' (U.carrier:Set X)) :=
    hB.inter (ho _ U.carrier.isOpen).measurableSet
  have hpre := hp.measurable hB
  have h := (actual_stabilizer_coset_borel_preimage_mass p hF σ hI U B hpre).2
  simp only [Measure.restrict_apply hB,actualFiniteChartPushforward,Measure.smul_apply,
    Measure.map_apply hp.measurable hBm,Measure.map_apply hp.measurable hB,
    Measure.restrict_apply hpre,smul_eq_mul]
  rw [h,←mul_assoc,actual_finite_stabilizer_index_weight]

#print axioms actual_stabilizer_coset_borel_preimage_mass
#print axioms actual_finite_stabilizer_index_weight
#print axioms actual_finite_stabilizer_normalized_pushforward_refinement

end CannasHarness.Smooth.Ch30ActualIsotropyBetaRefinement
