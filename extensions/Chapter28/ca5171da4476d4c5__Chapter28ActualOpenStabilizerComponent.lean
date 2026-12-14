import CannasHarness.Chapter28ActualFullStabilizerMarkFromPeriodSpan

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
namespace CannasHarness.Chapter28ActualOpenStabilizerComponent
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualFullStabilizerMarkFromPeriodSpan

variable {N : Type} [Fintype N]
local notation "G" => (N → Circle)

/-- The true connected component of the identity in the original
closed embedded stock subgroup is open. In the actual lifted real
coordinates a discrete quotient first gives an open window whose
points are joined by real paths to the identity. Translate that window
within the same actual subgroup. -/
theorem actualClosedStockSubgroup_identity_component_open
    (H : Subgroup G) (hClosed : IsClosed (H : Set G)) :
    IsOpen (connectedComponent (1 : H)) := by
  let A := actualTorusClosedLift H
  let L := fullRealLineSpace A
  let Q := quotientFullLineImage A
  letI : DiscreteTopology Q :=
    (actual_full_line_quotient_closed_discrete A (actual_torus_lift_closed H hClosed)).2
  let p := actualFullLiftPeriodize H
  let q : A → Q := fun x ↦ ⟨L.mkQ x.val,⟨x.val,x.property,rfl⟩⟩
  have hq : Continuous q := (L.continuous_mkQ.comp continuous_subtype_val).subtype_mk _
  let U := q ⁻¹' ({q 0} : Set Q)
  have hU : IsOpen U := (isOpen_discrete _).preimage hq
  let V := p '' U
  have hVO : IsOpen V := (actualFullLiftPeriodize_open_surjective H).1 U hU
  have hVOne : (1 : H) ∈ V := by
    refine ⟨0,mem_singleton _,Subtype.ext ?_⟩
    exact actualTorusPeriodization_zero
  let K := Subgroup.connectedComponentOfOne H
  have hVK : V ⊆ (K : Set H) := by
    rintro _ ⟨u,hu,rfl⟩
    have hU' : q u = q 0 := mem_singleton_iff.mp hu
    have hd : L.mkQ u.val = 0 := by
      have hh : L.mkQ u.val = L.mkQ (0 : N → ℝ) := congrArg Subtype.val hU'
      rwa [map_zero] at hh
    have hL : u.val ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hd
    let β : ℝ → H := fun t ↦ ⟨actualTorusPeriodization (t • u.val),
      full_real_line_space_subset A (L.smul_mem t hL)⟩
    have hβ : Continuous β :=
      (actualTorusPeriodization_continuous.comp (continuous_id.smul continuous_const)).subtype_mk _
    have hβ0 : β 0 = 1 := by
      apply Subtype.ext
      change actualTorusPeriodization ((0:ℝ) • u.val) = 1
      rw [zero_smul,actualTorusPeriodization_zero]
    have hβ1 : β 1 = p u := by
      apply Subtype.ext
      change actualTorusPeriodization ((1:ℝ) • u.val) = actualTorusPeriodization u.val
      rw [one_smul]
    exact (isConnected_range hβ).subset_connectedComponent ⟨0,hβ0⟩ ⟨1,hβ1⟩
  change IsOpen (K : Set H)
  rw [isOpen_iff_mem_nhds]
  intro h hh
  let τ : H → H := fun x ↦ h⁻¹*x
  have hτ : Continuous τ := continuous_const.mul continuous_id
  have hVh : h ∈ τ ⁻¹' V := by
    change h⁻¹*h ∈ V
    rw [inv_mul_cancel]
    exact hVOne
  refine Filter.mem_of_superset ((hVO.preimage hτ).mem_nhds hVh) ?_
  intro x hx
  have hK : h⁻¹*x ∈ K := hVK hx
  simpa [mul_assoc] using K.mul_mem hh hK

#print axioms actualClosedStockSubgroup_identity_component_open
end CannasHarness.Chapter28ActualOpenStabilizerComponent
