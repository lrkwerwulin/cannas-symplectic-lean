import CannasHarness.Chapter28ActualOpenStabilizerComponent

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace CannasHarness.Chapter28ActualContinuousOperatorCosets

variable {T H E : Type} [Group T] [Group H]
  [TopologicalSpace T] [CompactSpace T]
  [TopologicalSpace H] [T2Space H] [IsTopologicalGroup H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuity of the operator family descends through a compact
phase quotient onto its actual open range. The representation law
then extends it on the open cosets of the original group; neither a
Lie atlas nor a global phase equivalence is required. -/
theorem actualContinuousOperatorHom_of_open_compact_phase
    (f : T →* H) (hf : Continuous f) (hOpen : IsOpen (range f))
    (R : H →* (E →L[ℝ] E)) (hComp : Continuous (R ∘ f)) :
    Continuous R := by
  let P := range f
  let q : T → P := fun t ↦ ⟨f t,mem_range_self t⟩
  have hq : Continuous q := hf.subtype_mk _
  have hqS : Surjective q := by
    rintro ⟨x,⟨t,rfl⟩⟩
    exact ⟨t,rfl⟩
  have hqQ : IsQuotientMap q := hq.isClosedMap.isQuotientMap hq hqS
  let R₀ : P → (E →L[ℝ] E) := fun x ↦ R x.val
  have hR₀ : Continuous R₀ := hqQ.continuous_iff.mpr hComp
  apply continuous_iff_continuousAt.mpr
  intro h
  let τ : H → H := fun x ↦ h⁻¹*x
  have hτ : Continuous τ := continuous_const.mul continuous_id
  let V := τ ⁻¹' P
  have hVO : IsOpen V := hOpen.preimage hτ
  have hh : h ∈ V := by
    change h⁻¹*h ∈ range f
    rw [inv_mul_cancel]
    exact ⟨1,map_one f⟩
  let σ : V → P := fun x ↦ ⟨τ x.val,x.property⟩
  have hσ : Continuous σ := (hτ.comp continuous_subtype_val).subtype_mk _
  have hLoc : ContinuousOn R V := by
    rw [continuousOn_iff_continuous_restrict]
    apply (continuous_const.clm_comp (hR₀.comp hσ)).congr
    intro x
    change (R h).comp (R (h⁻¹*x.val)) = R x.val
    calc
      _ = R (h*(h⁻¹*x.val)) := (map_mul R _ _).symm
      _ = R x.val := by simp
  exact hLoc.continuousAt (hVO.mem_nhds hh)

#print axioms actualContinuousOperatorHom_of_open_compact_phase
end CannasHarness.Chapter28ActualContinuousOperatorCosets
