import CannasHarness.Chapter28OriginalOrbitInterval

/-! Every actual original saturated open region is an ordinary open
height band on the original compact connected Hamiltonian Circle surface.
This uses the proved true quotient interval homeomorphism and open native
orbit projection, not an assumed open moment map to the full real line. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalSaturatedHeightDomains
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter28OriginalCircleOrbitQuotient
open CannasHarness.Chapter28OriginalOrbitInterval
local notation "MI" => 𝓘(ℝ,ℂ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- No height domain is supplied: it is actually derived from a genuine
original saturated open set. The real set may extend beyond the image
endpoints, as required by their genuine relative interval topology. -/
theorem original_saturated_open_eq_height_band
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective)
    (U : Set M) (hU : IsOpen U)
    (hSat : ∀ (u : Circle) (x : M), x ∈ U → ψ.action u x ∈ U) :
    ∃ J : Set ℝ, IsOpen J ∧ U = (fun x ↦ μ x generatorModel) ⁻¹' J := by
  obtain ⟨a,b,_pMin,_pMax,_hab,_hne,_hMin,_hMax,_hFixed,e,hDiagram⟩ :=
    exists_original_orbit_interval_homeomorph ψ η μ hm hη hEff
  let f : M → Icc a b := fun x ↦ e (actualCircleOrbitProjection ψ x)
  let S := f '' U
  have hS : IsOpen S := by
    have hh := e.isOpenMap _ (isOpenMap_actualCircleOrbitProjection ψ U hU)
    simpa only [Set.image_image] using hh
  obtain ⟨J,hJ,hJS⟩ := isOpen_induced_iff.mp hS
  refine ⟨J,hJ,?_⟩
  ext x
  constructor
  · intro hx
    have hf : f x ∈ S := ⟨x,hx,rfl⟩
    rw [← hJS] at hf
    change (f x).val ∈ J at hf
    change μ x generatorModel ∈ J
    simpa only [f,hDiagram] using hf
  · intro hx
    change μ x generatorModel ∈ J at hx
    have hf : f x ∈ S := by
      rw [← hJS]
      change (f x).val ∈ J
      simpa only [f,hDiagram] using hx
    obtain ⟨y,hy,he⟩ := hf
    have hp : actualCircleOrbitProjection ψ y = actualCircleOrbitProjection ψ x := e.injective he
    obtain ⟨u,hu⟩ := (actualCircleOrbitProjection_eq_iff ψ y x).mp hp
    exact hu ▸ hSat u y hy

end CannasHarness.Chapter28OriginalSaturatedHeightDomains
