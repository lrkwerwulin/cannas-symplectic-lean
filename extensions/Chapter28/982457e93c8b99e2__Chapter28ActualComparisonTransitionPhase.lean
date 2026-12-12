import CannasHarness.Chapter28OriginalMomentFullBands
import CannasHarness.Chapter28OriginalRegularHeightSection

/-! Derive the ACTUAL native smooth Circle phase between TWO ORIGINAL
local comparisons on a full original height neighborhood. No phase,
logarithm, principal bundle, product chart or fiber connectedness is input.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualComparisonTransitionPhase
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter28OriginalCircleSemifree
open CannasHarness.Chapter28OriginalMomentFiniteOrbits
open CannasHarness.Chapter28OriginalCircleGlobalSingleOrbits
open CannasHarness.Chapter28OriginalMomentFullBands
open CannasHarness.Chapter28OriginalRegularHeightSection
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductFibers
local notation "MI" => 𝓘(ℝ,ℂ)
local notation "RI" => 𝓘(ℝ,ℝ)
local notation "CI" => 𝓘(ℝ,CircleModel)
local notation "DI" => 𝓘(ℝ,CircleModel →L[ℝ] ℝ)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold MI ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- ACTUAL phase extraction between actual ORIGINAL comparisons, with
uniform equality on EVERY original orbit in a constructed full height
band. The original comparison sources are assumed saturated as their
already constructed regular/pole comparisons genuinely are. -/
theorem exists_actual_comparison_transition_phase
    (ψ : SmoothAction CircleModel Circle ℂ M) (χ : SmoothAction CircleModel Circle ℂ N)
    (η : SymplecticForm ℂ M) (θ : SymplecticForm ℂ N)
    (μ : M → CircleModel →L[ℝ] ℝ) (ν : N → CircleModel →L[ℝ] ℝ)
    (hm : IsMomentMap ψ η μ) (hn : IsMomentMap χ θ ν)
    (hη : ψ.IsSymplectic η) (hθ : χ.IsSymplectic θ)
    (hEffM : ψ.IsEffective) (hEffN : χ.IsEffective)
    (e₁ e₂ : OpenPartialHomeomorph M N)
    (he₁ : ContMDiffOn MI MI ∞ e₁ e₁.source) (he₂ : ContMDiffOn MI MI ∞ e₂ e₂.source)
    (hSat₁ : ∀ (u : Circle) (x : M), x ∈ e₁.source → ψ.action u x ∈ e₁.source)
    (hSat₂ : ∀ (u : Circle) (x : M), x ∈ e₂.source → ψ.action u x ∈ e₂.source)
    (hEq₁ : ∀ (u : Circle) (x : M), x ∈ e₁.source → e₁ (ψ.action u x) = χ.action u (e₁ x))
    (hEq₂ : ∀ (u : Circle) (x : M), x ∈ e₂.source → e₂ (ψ.action u x) = χ.action u (e₂ x))
    (hMom₁ : ∀ x ∈ e₁.source, ν (e₁ x) = μ x)
    (hMom₂ : ∀ x ∈ e₂.source, ν (e₂ x) = μ x)
    (p : M) (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source)
    (hp : ¬∀ u : Circle, ψ.action u p = p) :
    ∃ J : Set ℝ, IsOpen J ∧ μ p generatorModel ∈ J ∧
      (fun x ↦ μ x generatorModel) ⁻¹' J ⊆ e₁.source ∩ e₂.source ∧
      ∃ h : ℝ → Circle, ContMDiffOn RI CI ∞ h J ∧
        ∀ x : M, μ x generatorModel ∈ J →
          e₂ x = χ.action (h (μ x generatorModel)) (e₁ x) := by
  have hpN : ¬∀ u : Circle, χ.action u (e₁ p) = e₁ p := by
    intro hFixed
    apply hp
    intro u
    exact e₁.injOn (hSat₁ u p hp₁) hp₁ ((hEq₁ u p hp₁).trans (hFixed u))
  obtain ⟨A⟩ := exists_equivariantMomentProduct ψ η μ (originalCircle_toric ψ η μ hm hη hEffM) p
    (originalCircle_regular_of_nonfixed ψ η μ hm p hp)
  obtain ⟨B⟩ := exists_equivariantMomentProduct χ θ ν (originalCircle_toric χ θ ν hn hθ hEffN) (e₁ p)
    (originalCircle_regular_of_nonfixed χ θ ν hn (e₁ p) hpN)
  let σ : ℝ → M := fun t ↦ momentSection A (scalarCovectorMap t)
  let V := scalarCovectorMap ⁻¹' (A.U ∩ B.U)
  have hV : IsOpen V := (A.base_open.inter B.base_open).preimage scalarCovectorMap.continuous
  have hσ : ContMDiffOn RI MI ∞ σ V :=
    (momentSection_contMDiffOn A).comp scalarCovectorMap.contDiff.contMDiff.contMDiffOn
      (fun _ ht ↦ ht.1)
  have hσ0 : σ (μ p generatorModel) = p := by
    change A.product (1,scalarCovectorMap (μ p generatorModel)) = p
    rw [scalarCovectorMap_readout,A.center]
  have hpV : μ p generatorModel ∈ V := by
    change scalarCovectorMap (μ p generatorModel) ∈ A.U ∩ B.U
    rw [scalarCovectorMap_readout]
    exact ⟨A.base_center,(hMom₁ p hp₁) ▸ B.base_center⟩
  let J := V ∩ σ ⁻¹' (e₁.source ∩ e₂.source)
  have hJ : IsOpen J := hσ.continuousOn.isOpen_inter_preimage hV (e₁.open_source.inter e₂.open_source)
  have hpJ : μ p generatorModel ∈ J := ⟨hpV,by change σ (μ p generatorModel) ∈ e₁.source ∩ e₂.source;rw [hσ0];exact ⟨hp₁,hp₂⟩⟩
  have hσJ : ContMDiffOn RI MI ∞ σ J := hσ.mono inter_subset_left
  have hMomσ (t : ℝ) (ht : t ∈ J) : μ (σ t) = scalarCovectorMap t := section_moment A ht.1.1
  have hB₁ (t : ℝ) (ht : t ∈ J) : e₁ (σ t) ∈ B.product.target := by
    rw [actual_product_target_eq_full_moment_band χ θ ν hn hθ hEffN B]
    change ν (e₁ (σ t)) ∈ B.U
    rw [hMom₁ (σ t) ht.2.1,hMomσ t ht]
    exact ht.1.2
  have hB₂ (t : ℝ) (ht : t ∈ J) : e₂ (σ t) ∈ B.product.target := by
    rw [actual_product_target_eq_full_moment_band χ θ ν hn hθ hEffN B]
    change ν (e₂ (σ t)) ∈ B.U
    rw [hMom₂ (σ t) ht.2.2,hMomσ t ht]
    exact ht.1.2
  let g₁ : ℝ → Circle := fun t ↦ (B.product.symm (e₁ (σ t))).1
  let g₂ : ℝ → Circle := fun t ↦ (B.product.symm (e₂ (σ t))).1
  have hg₁ : ContMDiffOn RI CI ∞ g₁ J := contMDiff_fst.comp_contMDiffOn
    (B.inverse_smooth.comp (he₁.comp hσJ (fun _ ht ↦ ht.2.1)) hB₁)
  have hg₂ : ContMDiffOn RI CI ∞ g₂ J := contMDiff_fst.comp_contMDiffOn
    (B.inverse_smooth.comp (he₂.comp hσJ (fun _ ht ↦ ht.2.2)) hB₂)
  let h : ℝ → Circle := fun t ↦ g₂ t*(g₁ t)⁻¹
  have hh : ContMDiffOn RI CI ∞ h J := hg₂.mul hg₁.inv
  have hLocal (t : ℝ) (ht : t ∈ J) : e₂ (σ t) = χ.action (h t) (e₁ (σ t)) := by
    have hb₁ : (B.product.symm (e₁ (σ t))).2 = scalarCovectorMap t :=
      (inverse_base_eq_moment B (hB₁ t ht)).trans ((hMom₁ (σ t) ht.2.1).trans (hMomσ t ht))
    have hb₂ : (B.product.symm (e₂ (σ t))).2 = scalarCovectorMap t :=
      (inverse_base_eq_moment B (hB₂ t ht)).trans ((hMom₂ (σ t) ht.2.2).trans (hMomσ t ht))
    apply B.product.symm.injOn (hB₂ t ht) (B.saturated (h t) _ (hB₁ t ht))
    rw [inverse_action B (h t) (hB₁ t ht)]
    apply Prod.ext
    · change g₂ t = (g₂ t*(g₁ t)⁻¹)*g₁ t
      simp only [mul_assoc,inv_mul_cancel,mul_one]
    · exact hb₂.trans hb₁.symm
  have hLift (x : M) (hx : μ x generatorModel ∈ J) :
      ∃ u : Circle, ψ.action u (σ (μ x generatorModel)) = x := by
    apply (original_moment_eq_iff_same_orbit ψ η μ hm hη hEffM _ x).mp
    rw [hMomσ _ hx,scalarCovectorMap_generator]
  refine ⟨J,hJ,hpJ,?_,h,hh,?_⟩
  · intro x hx
    obtain ⟨u,hu⟩ := hLift x hx
    exact ⟨hu ▸ hSat₁ u _ hx.2.1,hu ▸ hSat₂ u _ hx.2.2⟩
  · intro x hx
    obtain ⟨u,hu⟩ := hLift x hx
    let t := μ x generatorModel
    calc
      e₂ x = χ.action u (e₂ (σ t)) := hu ▸ hEq₂ u _ hx.2.2
      _ = χ.action u (χ.action (h t) (e₁ (σ t))) := congrArg (χ.action u) (hLocal t hx)
      _ = χ.action (h t) (χ.action u (e₁ (σ t))) := by rw [← χ.mul,← χ.mul,mul_comm]
      _ = χ.action (h t) (e₁ x) := congrArg (χ.action (h t)) (hu ▸ hEq₁ u _ hx.2.1).symm

end CannasHarness.Chapter28ActualComparisonTransitionPhase
