import CannasHarness.Chapter23ActualShortCircleOrbitStraighten

set_option autoImplicit false
set_option warningAsError true
open Set Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Raw
open CannasHarness.Smooth.Chapter23CircleOrbitPeriod

theorem literal_actual_short_radian_orbit_straightened {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddAction (AddCircle (2 * Real.pi)) M] [ContinuousVAdd (AddCircle (2 * Real.pi)) M]
    (hA : ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun z : ℝ × M => (z.1 : AddCircle (2 * Real.pi)) +ᵥ z.2))
    (x : M) [Finite (AddAction.stabilizer (AddCircle (2 * Real.pi)) x)] (t : ℝ) :
    let c : ℝ → M := fun u => (u : AddCircle (2 * Real.pi)) +ᵥ x
    let e := chartAt E (c t)
    let γ := extChartAt 𝓘(ℝ,E) (c t) ∘ c
    ∃ (L : E →L[ℝ] ℝ) (B : Set ℝ) (ψ : ℝ → L.ker)
      (Q : OpenPartialHomeomorph M (ℝ × L.ker)),
      IsOpen B ∧ 0 ∈ B ∧ ContDiffOn ℝ ∞ ψ B ∧
      L (fderiv ℝ γ t 1) = 1 ∧
      IsOpen Q.source ∧ IsOpen Q.target ∧ c t ∈ Q.source ∧ Q (c t) = (0, 0) ∧
      ContDiffOn ℝ ∞ (Q ∘ e.symm) (e '' Q.source) ∧
      ContDiffOn ℝ ∞ (e ∘ Q.symm) Q.target ∧
      (∀ y : M, let b := L (e y - γ t)
        (Q y).1 = b ∧ ((Q y).2 : E) =
          e y - γ t - b • fderiv ℝ γ t 1 - (ψ b : E)) ∧
      (∀ z ∈ Q.target, e (Q.symm z) =
        γ t + z.1 • fderiv ℝ γ t 1 + ((z.2 + ψ z.1 : L.ker) : E)) ∧
      Q '' (Q.source ∩ AddAction.orbit (AddCircle (2 * Real.pi)) x) =
        (fun b : ℝ => (b, (0 : L.ker))) '' B ∧
      Q '' (Q.source ∩ AddAction.orbit (AddCircle (2 * Real.pi)) x) =
        Q.target ∩ {z | z.2 = 0} := by
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  obtain ⟨G,V,hVo,hQt,hQ0,hQs,hQis,hQimg,hQslice⟩ :=
    actual_shortOrbit_straightened_ambient (2 * Real.pi) hp hA x t
  let c := shortCircleOrbitInRealChart (2 * Real.pi) hp x t
  let e := chartAt E (c t)
  let γ := actualShortOrbitAmbientCoordinateCurve (E:=E) (2 * Real.pi) hp x t
  let Q := (e.trans G.straightenChart).restrOpen V hVo
  have hQ (y : M) : Q y = G.straighten (e y) := rfl
  have hQf (y : M) : let b := G.readout (e y - γ t)
      (Q y).1 = b ∧ ((Q y).2 : E) =
        e y - γ t - b • fderiv ℝ γ t 1 - (G.transverseGraph b : E) := by
    dsimp only
    rw [hQ]
    refine ⟨rfl, ?_⟩
    change ((G.remainder (e y - γ t) - G.transverseGraph (G.readout (e y - γ t)) : G.readout.ker) : E) = _
    rw [Submodule.coe_sub, G.coe_remainder]
  have hQi (z : ℝ × G.readout.ker) (hz : z ∈ Q.target) :
      e (Q.symm z) = γ t + z.1 • fderiv ℝ γ t 1 +
        ((z.2 + G.transverseGraph z.1 : G.readout.ker) : E) := by
    change e (Q.symm z) = G.unstraighten z
    calc
      _ = G.unstraighten (G.straighten (e (Q.symm z))) := (G.unstraighten_straighten _).symm
      _ = G.unstraighten z := by rw [← hQ, Q.right_inv hz]
  have hRes :
      IsOpen G.baseWindow ∧ 0 ∈ G.baseWindow ∧ ContDiffOn ℝ ∞ G.transverseGraph G.baseWindow ∧
      G.readout (fderiv ℝ γ t 1) = 1 ∧
      IsOpen Q.source ∧ IsOpen Q.target ∧ c t ∈ Q.source ∧ Q (c t) = (0, 0) ∧
      ContDiffOn ℝ ∞ (Q ∘ e.symm) (e '' Q.source) ∧
      ContDiffOn ℝ ∞ (e ∘ Q.symm) Q.target ∧
      (∀ y : M, let b := G.readout (e y - γ t)
        (Q y).1 = b ∧ ((Q y).2 : E) =
          e y - γ t - b • fderiv ℝ γ t 1 - (G.transverseGraph b : E)) ∧
      (∀ z ∈ Q.target, e (Q.symm z) =
        γ t + z.1 • fderiv ℝ γ t 1 + ((z.2 + G.transverseGraph z.1 : G.readout.ker) : E)) ∧
      Q '' (Q.source ∩ AddAction.orbit (AddCircle (2 * Real.pi)) x) =
        (fun b : ℝ => (b, (0 : G.readout.ker))) '' G.baseWindow ∧
      Q '' (Q.source ∩ AddAction.orbit (AddCircle (2 * Real.pi)) x) =
        Q.target ∩ {z | z.2 = 0} :=
    ⟨G.base_open,G.base_center,G.transverseGraph_smooth,G.readout_velocity,
      Q.open_source,Q.open_target,hQt,hQ0,hQs,hQis,hQf,hQi,hQimg,hQslice⟩
  refine ⟨G.readout,G.baseWindow,G.transverseGraph,Q,?_⟩
  simp only [e,c,γ,actualShortOrbitAmbientCoordinateCurve,shortCircleOrbitInRealChart_eq_lift] at hRes
  unfold actualLiftedOrbitCurve at hRes
  exact hRes

#print axioms literal_actual_short_radian_orbit_straightened
end CannasHarness.Raw
