import CannasHarness.Chapter28OriginalCircleGlobalSingleOrbits

/-! The original global single-orbit theorem upgrades the ACTUAL regular
product target to the ENTIRE inverse image of its original base. This is
not an input global principal trivialization. Every point of the actual
product region is nonfixed, by its native inverse group coordinate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalMomentFullBands
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductFibers
open CannasHarness.Chapter28OriginalCircleGlobalSingleOrbits
local notation "MI" => 𝓘(ℝ,ℂ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- A genuine whole-Circle product region contains no fixed point. This
uses the ACTUAL native inverse coordinate, not a free-action premise. -/
theorem actual_product_region_nonfixed
    (ψ : SmoothAction CircleModel Circle ℂ M) (μ : M → CircleModel →L[ℝ] ℝ) {p : M}
    (C : EquivariantMomentProduct ψ μ p) {x : M} (hx : x ∈ C.product.target) :
    ¬∀ u : Circle, ψ.action u x = x := by
  intro hFix
  have hh := inverse_action C (-1) hx
  rw [hFix (-1)] at hh
  have he := congrArg Prod.fst hh
  have hneg : (-1 : Circle) = 1 := mul_right_cancel (he.symm.trans (one_mul _).symm)
  have hcoe := congrArg (fun u : Circle ↦ (u : ℂ)) hneg
  norm_num at hcoe

variable [IsManifold MI ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Raw original global single-orbit fibers make the ACTUAL native
regular product region a FULL original moment band. This strengthens the
old local-intersection fiber statement without silently changing its scope. -/
theorem actual_product_target_eq_full_moment_band
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) {p : M}
    (C : EquivariantMomentProduct ψ μ p) : C.product.target = μ ⁻¹' C.U := by
  ext x
  constructor
  · intro hx
    have hy := (C.source_eq ▸ C.product.map_target hx).2
    rwa [inverse_base_eq_moment C hx] at hy
  · intro hx
    let s := momentSection C (μ x)
    have hs : μ s = μ x := section_moment C hx
    have hScalar := congrArg (fun ξ : CircleModel →L[ℝ] ℝ ↦ ξ
      CannasHarness.Chapter29IntervalResidualFullMomentMap.generatorModel) hs
    obtain ⟨u,hu⟩ := (original_moment_eq_iff_same_orbit ψ η μ hm hη hEff s x).mp hScalar
    rw [← hu]
    exact C.saturated u s (section_mem_region C hx)

end CannasHarness.Chapter28OriginalMomentFullBands
