import CannasHarness.Chapter26ActualOrbitVanishingCohomology

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26OrbitDescent.Raw

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "TG" => GroupLieAlgebra ID G
local notation "Dual" => (D →L[ℝ] ℝ)

theorem raw_actual_bracket_differential (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (hψ : ∀ g, Form.pullback (ψ.action g) w.form = w.form) (X Y : TG) (p : M)
    (v : TangentSpace IE p) :
    mfderiv IE IR (fun q => Form.eval₂ w.form q (ψ.fundamental X q) (ψ.fundamental Y q)) p v =
      Form.eval₂ w.form p (ψ.fundamental ⁅X,Y⁆ p) v :=
  ch26_original_orbit_bracket_differential ψ w hψ p X Y v

theorem raw_original_all_groups (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (hψ : ∀ g, Form.pullback (ψ.action g) w.form = w.form)
    (h₁ : ∀ β : Module.Dual ℝ D, (∀ X Y : TG, β (show TG from ⁅X,Y⁆) = 0) → β = 0)
    (h₂ : ∀ c : LinearMap.BilinForm ℝ D, c.IsAlt →
      (∀ X Y Z : TG, c (show TG from ⁅X,Y⁆) Z + c (show TG from ⁅Y,Z⁆) X + c (show TG from ⁅Z,X⁆) Y = 0) →
      ∃ β : Module.Dual ℝ D, ∀ X Y : TG, c X Y = -β (show TG from ⁅X,Y⁆)) :
    ∃ μ : M → Dual, ContMDiff IE 𝓘(ℝ,Dual) ∞ μ ∧
      (∀ (X : TG) (p : M) (v : TangentSpace IE p),
        mfderiv IE IR (fun q => μ q X) p v = Form.eval₂ w.form p (ψ.fundamental X p) v) ∧
      (∀ (g : G) (p : M) (X : TG), μ (ψ.action g p) X =
        μ p (mfderiv ID ID (fun a : G => g⁻¹*a*g) 1 X)) := by
  obtain ⟨_, μ, hμ⟩ := ch26_original_theorem26_2_arbitrary_lie_group ψ w hψ h₁ h₂
  refine ⟨μ,hμ.smooth,hμ.hamiltonian,fun g p X => ?_⟩
  have h := hμ.equivariant g p X
  rwa [adjointAtOne, inv_inv] at h

#print axioms raw_actual_bracket_differential
#print axioms raw_original_all_groups
end CannasHarness.Smooth.Ch26OrbitDescent.Raw
