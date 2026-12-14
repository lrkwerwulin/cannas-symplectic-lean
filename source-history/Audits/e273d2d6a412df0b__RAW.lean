import CannasHarness.Chapter23ActualFixedCircleZeroOrbit

set_option autoImplicit false
set_option warningAsError true
open Set
open scoped Manifold ContDiff Topology
namespace CannasHarness.Raw
open CannasHarness.Smooth.Chapter23CircleOrbitPeriod

theorem literal_actual_fixed_radian_zero_orbit {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M]
    [AddAction (AddCircle (2 * Real.pi)) M] (x : M)
    (h : AddAction.stabilizer (AddCircle (2 * Real.pi)) x = ⊤) :
    let O := AddAction.orbit (AddCircle (2 * Real.pi)) x
    let S := AddAction.stabilizer (AddCircle (2 * Real.pi)) x
    let Q := actualFixedCircleAmbientChart (E:=E) x
    let I₀ := 𝓘(ℝ, Fin 0 → ℝ)
    letI := actualFixedCircleOrbitZeroChartedSpace (2 * Real.pi) x h
    letI := actualFixedCircleCosetZeroChartedSpace (2 * Real.pi) x h
    let i : O → M := Subtype.val
    Module.finrank ℝ (Fin 0 → ℝ) = 0 ∧
    IsCompact O ∧ IsManifold I₀ ∞ O ∧ IsManifold I₀ ∞ (AddCircle (2 * Real.pi) ⧸ S) ∧
    IsOpen Q.source ∧ x ∈ Q.source ∧ Q x = 0 ∧ Q '' (Q.source ∩ O) = {0} ∧
    ContMDiff I₀ 𝓘(ℝ,E) ∞ i ∧ (∀ p : O, mfderiv I₀ 𝓘(ℝ,E) i p = 0) ∧
    ∃ D : (AddCircle (2 * Real.pi) ⧸ S) ≃ₘ⟮I₀,I₀⟯ O,
      ∀ g : AddCircle (2 * Real.pi), (D (g : AddCircle (2 * Real.pi) ⧸ S) : M) = g +ᵥ x := by
  letI := actualFixedCircleOrbitZeroChartedSpace (2 * Real.pi) x h
  letI := actualFixedCircleCosetZeroChartedSpace (2 * Real.pi) x h
  let Q := actualFixedCircleAmbientChart (E:=E) x
  have hc : IsCompact (AddAction.orbit (AddCircle (2 * Real.pi)) x) := by
    rw [(actual_circle_stabilizer_top_iff_orbit_singleton (2 * Real.pi) x).mp h]
    exact isCompact_singleton
  obtain ⟨hq,hq0,hqS,_,_⟩ := actualFixedCircleAmbientChart_spec (E:=E) (2 * Real.pi) x h
  obtain ⟨hs,hd⟩ := actualFixedCircleOrbit_inclusion_smooth_zero (E:=E) (2 * Real.pi) x h
  exact ⟨Module.finrank_fin_fun ℝ,hc,actualFixedCircleOrbit_zero_isManifold (2 * Real.pi) x h,
    actualFixedCircleCoset_zero_isManifold (2 * Real.pi) x h,Q.open_source,hq,hq0,hqS,hs,hd,
    actualFixedCircleCosetOrbitDiffeomorph (2 * Real.pi) x h,
    actualFixedCircleCosetOrbitDiffeomorph_apply_mk (2 * Real.pi) x h⟩

#print axioms literal_actual_fixed_radian_zero_orbit
end CannasHarness.Raw
