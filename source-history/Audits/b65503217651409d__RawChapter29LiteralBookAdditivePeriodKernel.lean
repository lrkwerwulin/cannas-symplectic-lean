import CannasHarness.Chapter29LiteralBookAdditivePeriodKernel

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Set Function Module
open scoped BigOperators
namespace RawChapter29LiteralBookAdditivePeriodKernel

open CannasHarness.Chapter29LiteralBookMarkActiveSlot
open CannasHarness.Chapter29LiteralBookCanonicalActiveLattice
open CannasHarness.Chapter29LiteralBookQuotientLattice
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookFaceIntegralIntersection
open CannasHarness.Chapter29LiteralBookAdditivePeriodKernel

section GivenFace
variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) →L[ℝ] ℝ)

local notation "A" => literalBookMarkActiveLabel normal bound rows q
local notation "L" => literalBookCanonicalLattice normal bound rows q
local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "H" => literalBookActivePhaseSubgroup normal bound rows q
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q
local notation "C" => literalBookPeriodCast K

omit [Fintype K] in
theorem raw_literal_signed_phase_is_same_additive_active_map (u : A → AddCircle (1 : ℝ)) (k : K) :
    letI : Fintype A := Fintype.ofFinite A
    literalBookActiveAddPhase normal bound rows q u k = ∑ a : A, normal a.val.val k • u a :=
  literalBookActiveAddPhase_apply normal bound rows q u k

omit [Fintype K] in
theorem raw_actual_stock_phase_zero_iff_original_real_active_plus_integer (x : K → ℝ) :
    letI : Fintype A := Fintype.ofFinite A
    (QuotientAddGroup.mk' H) (fun k : K => (x k : AddCircle (1 : ℝ))) = 0 ↔
      ∃ u : A → ℝ, ∃ z : K → ℤ,
        x = (∑ a : A, u a • (fun k : K => (normal a.val.val k : ℝ))) + fun k : K => (z k : ℝ) := by
  letI : Fintype A := Fintype.ofFinite A
  change literalBookAmbientToFacePhase normal bound rows q x = 0 ↔
    ∃ u : A → ℝ, ∃ z : K → ℤ,
      x = (∑ a : A, u a • (fun k : K => (normal a.val.val k : ℝ))) + C z
  simpa only [literalBookActiveRealMap_apply] using
    literalBookAmbientToFacePhase_zero_iff normal bound rows q x

omit [Fintype K] in
theorem raw_real_quotient_projection_surjective_kernel_actual_integer_image :
    Surjective ρ ∧ (ρ).ker = (((W).mkQ.toAddMonoidHom).comp C).range :=
  ⟨literalBookRealFacePeriodization_surjective normal bound rows q,
    literalBookRealFacePeriodization_kernel_eq normal bound rows q⟩

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hi : ∀ i, idx i ∈ rows)
  (hr : ∀ i, B (Sum.inl i) = normal (idx i))
  (ha : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hc : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

include B hi hr ha hc in
theorem raw_genuine_mark_forces_exact_integral_intersection (z : K → ℤ) :
    z ∈ L ↔ (fun k => (z k : ℝ)) ∈ W :=
  literalBookFaceIntegral_mem_iff_real normal bound rows q B idx hi hr ha hc z

include B hi hr ha hc in
theorem raw_original_integer_quotient_identified_with_actual_period_kernel :
    ∃ e : ((K → ℤ) ⧸ L) ≃+ (ρ).ker,
      ∀ z : K → ℤ, (e ((L).mkQ z)).val = (W).mkQ (fun k => (z k : ℝ)) :=
  ⟨literalBookAdditivePeriodKernelEquiv normal bound rows q B idx hi hr ha hc,
    literalBookAdditivePeriodKernelEquiv_actual_period normal bound rows q B idx hi hr ha hc⟩

end GivenFace

section NonprimitiveCheck
def doubleNormal : Unit → Unit → ℤ := fun _ _ => 2
def doubleBound : Unit → ℝ := fun _ => 0
def doubleRows : Finset Unit := Finset.univ
def doubleAnchor : (Unit → ℝ) → ℝ := fun _ => 0
local notation "A" => literalBookMarkActiveLabel doubleNormal doubleBound doubleRows doubleAnchor
local notation "L" => literalBookCanonicalLattice doubleNormal doubleBound doubleRows doubleAnchor
local notation "W" => literalBookActiveRealSpace doubleNormal doubleBound doubleRows doubleAnchor
local notation "ι" => literalBookIntegralFaceIntoReal doubleNormal doubleBound doubleRows doubleAnchor

/-- For the literal row twice a primitive generator, the actual
integer class of one survives the nonprimitive row 2, although its
real quotient class vanishes. No full integral mark can be dropped. -/
theorem raw_nonprimitive_row_gives_noninjective_integer_quotient_map :
    ¬ Injective ι := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  let z : Unit → ℤ := fun _ => 1
  let a : A := ⟨⟨(),Finset.mem_univ _⟩,rfl⟩
  have hn : z ∉ L := by
    rintro ⟨f,hf⟩
    change literalBookCanonicalInclusion doubleNormal doubleBound doubleRows doubleAnchor f = z at hf
    have h := congrFun hf ()
    rw [literalBookCanonicalInclusion_apply] at h
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,doubleNormal] at h
    rw [← Finset.sum_mul] at h
    change (∑ b : A, f b) * 2 = 1 at h
    omega
  have hp : literalBookPeriodCast Unit z ∈ W := by
    refine ⟨fun _ => (1 / 2 : ℝ),?_⟩
    change literalBookActiveRealMap doubleNormal doubleBound doubleRows doubleAnchor
      (fun _ => (1 / 2 : ℝ)) = literalBookPeriodCast Unit z
    rw [literalBookActiveRealMap_apply]
    have hA : (Finset.univ : Finset A) = {a} := by
      ext b
      exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr (Subsingleton.elim b a))
    rw [hA,Finset.sum_singleton]
    funext k
    simp only [Pi.smul_apply,smul_eq_mul,doubleNormal]
    change (1 / 2 : ℝ) * ((2 : ℤ) : ℝ) = ((1 : ℤ) : ℝ)
    norm_num
  intro he
  have hz : (L).mkQ z = 0 := by
    apply he
    rw [literalBookIntegralFaceIntoReal_mkQ,map_zero]
    exact (Submodule.Quotient.mk_eq_zero (W)).mpr hp
  exact hn ((Submodule.Quotient.mk_eq_zero (L)).mp hz)

end NonprimitiveCheck

#print axioms raw_literal_signed_phase_is_same_additive_active_map
#print axioms raw_actual_stock_phase_zero_iff_original_real_active_plus_integer
#print axioms raw_real_quotient_projection_surjective_kernel_actual_integer_image
#print axioms raw_genuine_mark_forces_exact_integral_intersection
#print axioms raw_original_integer_quotient_identified_with_actual_period_kernel
#print axioms raw_nonprimitive_row_gives_noninjective_integer_quotient_map
end RawChapter29LiteralBookAdditivePeriodKernel
