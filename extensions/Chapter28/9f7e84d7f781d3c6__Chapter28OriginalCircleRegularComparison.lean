import CannasHarness.Chapter28OriginalMomentFullBands
import CannasHarness.Chapter28OriginalRegularHeightSection
import CannasHarness.Chapter28SurfaceMomentComparison
import CannasHarness.Chapter28RegularOrbitLocalUniqueness

/-! ACTUAL native standard-Circle regular comparison between TWO ORIGINAL
surfaces on a FULL common moment band. No product-Circle replacement,
local comparison, gauge, form identity or global fiber hypothesis is input.
The one-dimensional automatic symplectic lemma avoids any unspecified
comparison between Circle and an iterated product atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalCircleRegularComparison
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter28OriginalCircleSemifree
open CannasHarness.Chapter28OriginalMomentFiniteOrbits
open CannasHarness.Chapter28OriginalMomentFullBands
open CannasHarness.Chapter28OriginalRegularHeightSection
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductFibers
open CannasHarness.Chapter28MomentProductRestriction
open CannasHarness.Chapter28MomentProductComparison
open CannasHarness.Chapter28SurfaceMomentComparison
local notation "MI" => 𝓘(ℝ,ℂ)
local notation "RI" => 𝓘(ℝ,ℝ)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold MI ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- Native original standard-Circle local symplectic comparison on the
ENTIRE same original moment band, including both exact source/target
identities. It is CONSTRUCTED from raw original Hamiltonian inputs. -/
theorem exists_actual_circle_regular_full_band_comparison
    (ψ : SmoothAction CircleModel Circle ℂ M) (χ : SmoothAction CircleModel Circle ℂ N)
    (η : SymplecticForm ℂ M) (θ : SymplecticForm ℂ N)
    (μ : M → CircleModel →L[ℝ] ℝ) (ν : N → CircleModel →L[ℝ] ℝ)
    (hm : IsMomentMap ψ η μ) (hn : IsMomentMap χ θ ν)
    (hη : ψ.IsSymplectic η) (hθ : χ.IsSymplectic θ)
    (hEffM : ψ.IsEffective) (hEffN : χ.IsEffective)
    (p : M) (q : N) (hp : ¬∀ u : Circle, ψ.action u p = p)
    (hq : ¬∀ u : Circle, χ.action u q = q) (hc : μ p = ν q) :
    ∃ J : Set ℝ, IsOpen J ∧ μ p generatorModel ∈ J ∧
      ∃ e : OpenPartialHomeomorph M N,
        e.source = (fun x ↦ μ x generatorModel) ⁻¹' J ∧
        e.target = (fun y ↦ ν y generatorModel) ⁻¹' J ∧
        p ∈ e.source ∧ e p = q ∧
        ContMDiffOn MI MI ∞ e e.source ∧ ContMDiffOn MI MI ∞ e.symm e.target ∧
        (∀ (u : Circle) (x : M), x ∈ e.source → ψ.action u x ∈ e.source) ∧
        (∀ (u : Circle) (y : N), y ∈ e.target → χ.action u y ∈ e.target) ∧
        (∀ (u : Circle) (x : M), x ∈ e.source → e (ψ.action u x) = χ.action u (e x)) ∧
        (∀ x ∈ e.source, ν (e x) = μ x) ∧
        ∀ x ∈ e.source, Form.pullback e θ.form x = η.form x := by
  obtain ⟨C₁⟩ := exists_equivariantMomentProduct ψ η μ (originalCircle_toric ψ η μ hm hη hEffM) p
    (originalCircle_regular_of_nonfixed ψ η μ hm p hp)
  obtain ⟨C₂⟩ := exists_equivariantMomentProduct χ θ ν (originalCircle_toric χ θ ν hn hθ hEffN) q
    (originalCircle_regular_of_nonfixed χ θ ν hn q hq)
  let W := C₁.U ∩ C₂.U
  have hW : IsOpen W := C₁.base_open.inter C₂.base_open
  have hpW : μ p ∈ W := ⟨C₁.base_center,hc.symm ▸ C₂.base_center⟩
  have hqW : ν q ∈ W := hc ▸ hpW
  let A := restrictBase C₁ W hW (fun _ ht ↦ ht.1) hpW
  let B := restrictBase C₂ W hW (fun _ ht ↦ ht.2) hqW
  let e := momentComparison A B
  let J := scalarCovectorMap ⁻¹' W
  have hJ : IsOpen J := hW.preimage scalarCovectorMap.continuous
  have hpJ : μ p generatorModel ∈ J := by
    change scalarCovectorMap (μ p generatorModel) ∈ W
    rw [scalarCovectorMap_readout]
    exact hpW
  have hsrc : e.source = (fun x ↦ μ x generatorModel) ⁻¹' J := by
    rw [momentComparison_source A B rfl,actual_product_target_eq_full_moment_band ψ η μ hm hη hEffM A]
    ext x
    change μ x ∈ W ↔ scalarCovectorMap (μ x generatorModel) ∈ W
    rw [scalarCovectorMap_readout]
  have htgt : e.target = (fun y ↦ ν y generatorModel) ⁻¹' J := by
    rw [momentComparison_target A B rfl,actual_product_target_eq_full_moment_band χ θ ν hn hθ hEffN B]
    ext y
    change ν y ∈ W ↔ scalarCovectorMap (ν y generatorModel) ∈ W
    rw [scalarCovectorMap_readout]
  have heF := momentComparison_smooth A B
  have heI := momentComparison_inverse_smooth A B
  have heEq : ∀ (u : Circle) (x : M), x ∈ e.source → e (ψ.action u x) = χ.action u (e x) :=
    fun u _ hx ↦ momentComparison_equivariant A B u hx
  have heMom : ∀ x ∈ e.source, ν (e x) = μ x := fun _ hx ↦ momentComparison_moment A B hx
  refine ⟨J,hJ,hpJ,e,hsrc,htgt,?_,momentComparison_center A B hc,heF,heI,?_,?_,heEq,heMom,?_⟩
  · exact hsrc.symm ▸ hpJ
  · exact fun u _ hx ↦ momentComparison_source_saturated A B rfl u hx
  · exact fun u _ hy ↦ momentComparison_target_saturated A B rfl u hy
  · intro x hx
    have hxA : x ∈ A.product.target := (momentComparison_source A B rfl) ▸ hx
    exact equivariant_moment_map_pullback_at_nonfixed ψ χ η θ
      (fun z ↦ μ z generatorModel) (fun z ↦ ν z generatorModel)
      ((scalar_moment_contMDiff χ θ ν hn).of_le (by simp))
      (fun z v ↦ hm.hamiltonian unitPeriodGenerator z v)
      (fun z v ↦ hn.hamiltonian unitPeriodGenerator z v)
      e e.source e.open_source heF heEq
      (fun z hz ↦ congrArg (fun ξ : CircleModel →L[ℝ] ℝ ↦ ξ generatorModel) (heMom z hz)) hx
      (actual_product_region_nonfixed ψ μ A hxA)

end CannasHarness.Chapter28OriginalCircleRegularComparison
