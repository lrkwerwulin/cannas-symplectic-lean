import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Connected.Basic

/-!
A finite-area separator obstruction used by the annulus intersection property.
The hypotheses concern the actual scalar separator and actual homeomorphism.
This is a support lemma, NOT the Poincaré–Birkhoff fixed-point theorem.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology MeasureTheory
namespace CannasHarness.Ch05FiniteAreaBarrier

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- An area-preserving homeomorphism cannot send an entire connected separator
strictly to its positive side, if its lower side is connected, has a preserved
lower anchor, and accumulates on the separator. -/
theorem not_all_positive_of_lower_anchor
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (e : X ≃ₜ X) (he : MeasurePreserving e μ μ)
    (h : X → ℝ) (hh : Continuous h)
    (hneg : IsPreconnected {p | h p < 0})
    (hanchor : ∃ p, h p < 0 ∧ h (e.symm p) < 0)
    (hzero : ∃ p, h p = 0)
    (hclosure : ∀ p, h p = 0 → p ∈ closure {q | h q < 0}) :
    ¬ (∀ p, h p = 0 → 0 < h (e p)) := by
  intro hpos
  let U : Set X := {p | h p < 0}
  have hU : IsOpen U := isOpen_lt hh continuous_const
  have hpre : IsOpen (e ⁻¹' U) := hU.preimage e.continuous
  have hne (p : X) (hp : p ∈ U) : h (e.symm p) ≠ 0 := by
    intro hz
    have := hpos (e.symm p) hz
    rw [e.apply_symm_apply] at this
    exact (not_lt_of_ge (le_of_lt hp)) this
  have hpreinv : ∀ p ∈ U, h (e.symm p) < 0 := by
    obtain ⟨a, ha, hea⟩ := hanchor
    intro p hp
    exact hneg.gt_of_ne (hh.comp e.symm.continuous).continuousOn hne ⟨a, ha, hea⟩ hp
  have hsub : e ⁻¹' U ⊆ U := by
    intro p hp
    have := hpreinv (e p) hp
    change h p < 0
    simpa using this
  obtain ⟨z, hz⟩ := hzero
  have hopen : IsOpen {p | 0 < h (e p)} :=
    isOpen_lt continuous_const (hh.comp e.continuous)
  obtain ⟨p, hp0, hp1⟩ :=
    mem_closure_iff.mp (hclosure z hz) _ hopen (hpos z hz)
  let V : Set X := {p | h p < 0 ∧ 0 < h (e p)}
  have hV : IsOpen V := hU.inter hopen
  have hVne : V.Nonempty := ⟨p, hp1, hp0⟩
  have hVsub : V ⊆ U \ (e ⁻¹' U) := by
    intro p hp
    exact ⟨hp.1, not_lt_of_ge (le_of_lt hp.2)⟩
  have hm : μ (e ⁻¹' U) = μ U := he.measure_preimage hU.measurableSet.nullMeasurableSet
  have hd : μ (U \ (e ⁻¹' U)) = 0 := by
    rw [measure_sdiff hsub hpre.measurableSet.nullMeasurableSet (measure_ne_top μ _), hm,
      tsub_self]
  exact hV.measure_ne_zero μ hVne (measure_mono_null hVsub hd)

/-- The actual separator must meet its image when both sides satisfy the
finite-area barrier and the zero level is connected. -/
theorem exists_zero_mapped_to_zero
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (e : X ≃ₜ X) (he : MeasurePreserving e μ μ)
    (h : X → ℝ) (hh : Continuous h)
    (hneg : IsPreconnected {p | h p < 0})
    (hpos : IsPreconnected {p | 0 < h p})
    (hlevel : IsPreconnected {p | h p = 0})
    (hlower : ∃ p, h p < 0 ∧ h (e.symm p) < 0)
    (hupper : ∃ p, 0 < h p ∧ 0 < h (e.symm p))
    (hzero : ∃ p, h p = 0)
    (hclower : ∀ p, h p = 0 → p ∈ closure {q | h q < 0})
    (hcupper : ∀ p, h p = 0 → p ∈ closure {q | 0 < h q}) :
    ∃ p, h p = 0 ∧ h (e p) = 0 := by
  by_contra hn
  have hz : ∀ p ∈ {p | h p = 0}, h (e p) ≠ 0 := by
    intro p hp heq
    exact hn ⟨p, hp, heq⟩
  rcases hlevel.mapsTo_Ioi_or_Iio (hh.comp e.continuous).continuousOn hz with hp | hn'
  · exact not_all_positive_of_lower_anchor μ e he h hh hneg hlower hzero hclower
      (fun p hp0 => hp hp0)
  · have hnneg : IsPreconnected {p | -h p < 0} := by
      simpa only [neg_lt_zero] using hpos
    have hl : ∃ p, -h p < 0 ∧ -h (e.symm p) < 0 := by
      simpa only [neg_lt_zero] using hupper
    have h0 : ∃ p, -h p = 0 := by
      simpa only [neg_eq_zero] using hzero
    have hc : ∀ p, -h p = 0 → p ∈ closure {q | -h q < 0} := by
      simpa only [neg_eq_zero, neg_lt_zero] using hcupper
    exact not_all_positive_of_lower_anchor μ e he (fun p => -h p) hh.neg
      hnneg hl h0 hc (fun p hp0 => neg_pos.mpr (hn' (neg_eq_zero.mp hp0)))

#print axioms not_all_positive_of_lower_anchor
#print axioms exists_zero_mapped_to_zero
end CannasHarness.Ch05FiniteAreaBarrier
