import CannasHarness.Chapter17ActualKodairaThurstonChartwisePeriodLinearMap
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.NormNum

/-! Actual first closed/exact quotient of the same real chartwise model.
It is not a stock de Rham or singular (co)homology comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 25000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold unitInterval

namespace CannasHarness.Ch17ActualKodairaThurston

/-- The genuine range of the actual derivative is the kernel of the full
real period character, not just the kernel of three formal probes. -/
theorem ktChartwiseExact_eq_ker_actualPeriod :
    ktChartwiseExactSubmodule = LinearMap.ker ktClosedChartwisePeriodLinear := by
  apply Submodule.ext
  intro α
  constructor
  · exact fun h => LinearMap.mem_ker.mpr (ktClosedChartwisePeriod_zero_of_exact α h)
  · intro h
    have hα : ktClosedChartwisePeriodLinear α = 0 := LinearMap.mem_ker.mp h
    obtain ⟨c,f,hf,hp⟩ := ktActualClosedFormChartwise_spanned α.1
      (ktClosedChartwiseOneForm_smooth α) (ktClosedChartwiseOneForm_closed α)
    let β := ktClosedCoordinateOneForm c
    have he : α - β ∈ ktChartwiseExactSubmodule :=
      (ktChartwiseExact_mem_iff_global_smooth_primitive (α - β)).mpr ⟨f,hf,hp⟩
    have hp0 := ktClosedChartwisePeriod_zero_of_exact (α - β) he
    have he' : ktClosedChartwisePeriodLinear α - ktClosedChartwisePeriodLinear β = 0 :=
      (map_sub ktClosedChartwisePeriodLinear α β).symm.trans hp0
    have hb0 : ktClosedChartwisePeriodLinear β = 0 := (sub_eq_zero.mp he').symm.trans hα
    have hβ : ktDeckCharacterFromWeights c = 0 :=
      (ktClosedChartwisePeriod_coordinate c).symm.trans hb0
    have hc : c = 0 := by
      calc
        c = ktRealDeckCharacterWeights (ktDeckCharacterFromWeights c) :=
          (ktRealDeckCharacterWeights_fromWeights c).symm
        _ = ktRealDeckCharacterWeights 0 := congrArg ktRealDeckCharacterWeights hβ
        _ = 0 := map_zero _
    have hz (q : ActualKTQuotient) : ktActualCoordinateForm c q = 0 := by
      rw [hc,ktActualCoordinateForm_linear_combination]
      simp
    have heq : (fun q => α.1 q - ktActualCoordinateForm c q) = α.1 := by
      funext q
      rw [hz q]
      exact sub_zero (α.1 q)
    exact (ktChartwiseExact_mem_iff_global_smooth_primitive α).mpr ⟨f,hf,heq ▸ hp⟩

theorem ktClosedChartwisePeriod_surjective : Surjective ktClosedChartwisePeriodLinear := by
  intro φ
  let c := ktRealDeckCharacterWeights φ
  refine ⟨ktClosedCoordinateOneForm c,(ktClosedChartwisePeriod_coordinate c).trans ?_⟩
  apply Subtype.ext
  funext γ
  exact (ktRealDeckCharacter_eq_pairing φ γ).symm

private abbrev ktCZGroup : AddCommGroup KTClosedChartwiseOneForm :=
  Submodule.addCommGroup ktClosedChartwiseSubmodule

private abbrev ktCZModule :
    @Module ℝ KTClosedChartwiseOneForm Real.instRing.toSemiring ktCZGroup.toAddCommMonoid :=
  Submodule.module ktClosedChartwiseSubmodule

/-- This is the standard native submodule quotient relation on the same
actual covectors. Here the underlying additive/module instances are explicit. -/
abbrev ktActualChartwiseHOneRel : Setoid KTClosedChartwiseOneForm :=
  @Submodule.quotientRel ℝ KTClosedChartwiseOneForm Real.instRing ktCZGroup ktCZModule ktChartwiseExactSubmodule

abbrev KTActualChartwiseHOne := Quotient ktActualChartwiseHOneRel

instance ktActualChartwiseHOne_addCommGroup : AddCommGroup KTActualChartwiseHOne :=
  @Submodule.Quotient.addCommGroup ℝ KTClosedChartwiseOneForm Real.instRing ktCZGroup ktCZModule ktChartwiseExactSubmodule

instance ktActualChartwiseHOne_module : Module ℝ KTActualChartwiseHOne :=
  @Submodule.Quotient.module ℝ KTClosedChartwiseOneForm Real.instRing ktCZGroup ktCZModule ktChartwiseExactSubmodule

abbrev ktActualChartwiseHOneMk (α : KTClosedChartwiseOneForm) : KTActualChartwiseHOne :=
  Quotient.mk ktActualChartwiseHOneRel α

theorem ktActualChartwiseHOne_mk_eq_zero_iff (α : KTClosedChartwiseOneForm) :
    ktActualChartwiseHOneMk α = 0 ↔ α ∈ ktChartwiseExactSubmodule :=
  @Submodule.Quotient.mk_eq_zero ℝ KTClosedChartwiseOneForm α Real.instRing ktCZGroup ktCZModule ktChartwiseExactSubmodule

theorem ktActualChartwiseHOne_class_eq_iff (α β : KTClosedChartwiseOneForm) :
    (ktActualChartwiseHOneMk α : KTActualChartwiseHOne) = ktActualChartwiseHOneMk β ↔
      ∃ f : ActualKTQuotient → ℝ, ContMDiff KTRealAtlasModel KTRealScalarModel ∞ f ∧
        KTAtlasIsPrimitive f (fun q => α.1 q - β.1 q) := by
  exact (@Submodule.Quotient.eq ℝ KTClosedChartwiseOneForm Real.instRing ktCZGroup ktCZModule ktChartwiseExactSubmodule α β).trans
    (ktChartwiseExact_mem_iff_global_smooth_primitive (α - β))

/-- Descend the actual period map through the exact ordinary quotient. -/
def ktActualChartwiseHOnePeriodLinear : KTActualChartwiseHOne →ₗ[ℝ] KTRealDeckCharacter where
  toFun := Quotient.lift (fun α => ktClosedChartwisePeriodLinear α) fun α β h => by
    have he : ktActualChartwiseHOneMk α = ktActualChartwiseHOneMk β := Quotient.sound h
    have hx := (@Submodule.Quotient.eq ℝ KTClosedChartwiseOneForm Real.instRing
      ktCZGroup ktCZModule ktChartwiseExactSubmodule α β).mp he
    have hn := ktClosedChartwisePeriod_zero_of_exact (α - β) hx
    exact sub_eq_zero.mp ((map_sub ktClosedChartwisePeriodLinear α β).symm.trans hn)
  map_add' := by
    rintro ⟨α⟩ ⟨β⟩
    exact map_add ktClosedChartwisePeriodLinear α β
  map_smul' := by
    rintro a ⟨α⟩
    exact map_smul ktClosedChartwisePeriodLinear a α

theorem ktActualChartwiseHOnePeriodLinear_bijective : Bijective ktActualChartwiseHOnePeriodLinear := by
  constructor
  · rintro ⟨α⟩ ⟨β⟩ h
    change ktClosedChartwisePeriodLinear α = ktClosedChartwisePeriodLinear β at h
    have h0 : ktClosedChartwisePeriodLinear (α - β) = 0 :=
      (map_sub ktClosedChartwisePeriodLinear α β).trans (sub_eq_zero.mpr h)
    have hk : α - β ∈ LinearMap.ker ktClosedChartwisePeriodLinear := LinearMap.mem_ker.mpr h0
    have he : α - β ∈ ktChartwiseExactSubmodule := ktChartwiseExact_eq_ker_actualPeriod.symm ▸ hk
    exact (@Submodule.Quotient.eq ℝ KTClosedChartwiseOneForm Real.instRing
      ktCZGroup ktCZModule ktChartwiseExactSubmodule α β).mpr he
  · intro φ
    obtain ⟨α,hα⟩ := ktClosedChartwisePeriod_surjective φ
    exact ⟨ktActualChartwiseHOneMk α,hα⟩

def ktActualChartwiseHOnePeriodEquiv : KTActualChartwiseHOne ≃ₗ[ℝ] KTRealDeckCharacter :=
  LinearEquiv.ofBijective ktActualChartwiseHOnePeriodLinear ktActualChartwiseHOnePeriodLinear_bijective

@[simp] theorem ktActualChartwiseHOnePeriodEquiv_mk (α : KTClosedChartwiseOneForm) :
    ktActualChartwiseHOnePeriodEquiv (ktActualChartwiseHOneMk α) = ktClosedChartwisePeriodLinear α := by
  rfl

/-- The real quotient equivalence sends a class to its literal periods on
the actual γ₃, γ₂, γ₄, in that order. -/
def ktActualChartwiseHOneRealTriple : KTActualChartwiseHOne ≃ₗ[ℝ] KTFormWeights :=
  ktActualChartwiseHOnePeriodEquiv.trans ktActualDeckCharacterLinearEquivWeights

theorem ktActualChartwiseHOneRealTriple_mk (α : KTClosedChartwiseOneForm) :
    ktActualChartwiseHOneRealTriple (ktActualChartwiseHOneMk α) =
      ktRealDeckCharacterWeights (ktClosedChartwiseDeckCharacter α) := by
  rfl

theorem ktActualChartwiseHOneRealTriple_inverse_coordinate (c : KTFormWeights) :
    ktActualChartwiseHOneRealTriple.symm c = ktActualChartwiseHOneMk (ktClosedCoordinateOneForm c) := by
  apply ktActualChartwiseHOneRealTriple.injective
  rw [LinearEquiv.apply_symm_apply,ktActualChartwiseHOneRealTriple_mk]
  change c = ktRealDeckCharacterWeights (ktClosedChartwisePeriodLinear (ktClosedCoordinateOneForm c))
  rw [ktClosedChartwisePeriod_coordinate,ktRealDeckCharacterWeights_fromWeights]

theorem ktActualChartwiseHOnePeriod_on_literal_loop (α : KTClosedChartwiseOneForm)
    {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q) (p : Path q q) :
    (ktActualChartwiseHOnePeriodEquiv (ktActualChartwiseHOneMk α)).1 (ktBasedLoopLabel x hx p) =
      ktClosedCoverRadialPrimitive α.1 (ktBasedLift x hx p 1) -
      ktClosedCoverRadialPrimitive α.1 (ktBasedLift x hx p 0) := by
  rw [ktActualChartwiseHOnePeriodEquiv_mk]
  exact ktActualOneFormLoopCharacter_on_native_lift α.1 (ktClosedChartwiseOneForm_smooth α)
    (ktClosedChartwiseOneForm_closed α) x hx p

theorem ktActualChartwiseHOne_moduleFinite : Module.Finite ℝ KTActualChartwiseHOne :=
  Module.Finite.equiv ktActualChartwiseHOneRealTriple.symm

theorem ktActualChartwiseHOne_finrank : Module.finrank ℝ KTActualChartwiseHOne = 3 := by
  calc
    _ = Module.finrank ℝ KTFormWeights := ktActualChartwiseHOneRealTriple.finrank_eq
    _ = 3 := by
      change Module.finrank ℝ (ℝ × (ℝ × ℝ)) = 3
      rw [Module.finrank_prod,Module.finrank_prod]
      norm_num [CommSemiring.finrank_self]

#print axioms ktChartwiseExact_eq_ker_actualPeriod
#print axioms ktActualChartwiseHOne_class_eq_iff
#print axioms ktActualChartwiseHOnePeriodEquiv
#print axioms ktActualChartwiseHOneRealTriple
#print axioms ktActualChartwiseHOneRealTriple_inverse_coordinate
#print axioms ktActualChartwiseHOnePeriod_on_literal_loop
#print axioms ktActualChartwiseHOne_moduleFinite
#print axioms ktActualChartwiseHOne_finrank

end CannasHarness.Ch17ActualKodairaThurston
