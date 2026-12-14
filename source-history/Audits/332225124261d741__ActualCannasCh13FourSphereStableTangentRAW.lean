import CannasHarness.Chapter13ActualS4StableSmoothTrivialization

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section
open Set Bundle
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace ActualCannasCh13FourSphereStableTangentRAW
open CannasHarness.Chapter13ActualFourSphere

abbrev Ambient := EuclideanSpace ℝ (Fin 5)
abbrev RoundS4 := Metric.sphere (0 : Ambient) 1
local instance : ChartedSpace K4 RoundS4 := sphere4Atlas
local notation "I" => 𝓘(ℝ,K4)
local notation "IA" => 𝓘(ℝ,Ambient)
local notation "IT" => ModelWithCorners.prod I I
local notation "IX" => ModelWithCorners.prod IT 𝓘(ℝ,ℝ)
local notation "IY" => ModelWithCorners.prod I IA
local instance : IsManifold I ∞ RoundS4 := sphere4_manifold

/-- Precise geometric input for the S⁴ branch, not the characteristic-class
calculation or the almost-complex obstruction. -/
theorem printed_p76_four_sphere_stable_tangent_dependency :
    Module.finrank ℝ K4 = 4 ∧ IsManifold I ∞ RoundS4 ∧
    ∃ A : ∀ x : RoundS4, (TangentSpace I x × ℝ) ≃L[ℝ] Ambient,
      ∃ F : ((TangentBundle I RoundS4) × ℝ) ≃ₘ⟮IX,IY⟯ (RoundS4 × Ambient),
        (∀ z : TangentBundle I RoundS4 × ℝ, (F z).1 = z.1.1) ∧
        ∀ (x : RoundS4) (u : TangentSpace I x) (t : ℝ),
          F ((Bundle.TotalSpace.mk' K4 x u : TangentBundle I RoundS4),t) =
            (x,A x (u,t)) ∧
          A x (u,t) = @HAdd.hAdd Ambient Ambient Ambient inferInstance
            (mfderiv I IA ((↑) : RoundS4 → Ambient) x u) (t • (x : Ambient)) := by
  exact ⟨sphere4_model_rank, sphere4_manifold, sphere4StableFiberEquiv,
    sphere4StableTrivialization, sphere4_stable_trivialization_base, fun _ _ _ => ⟨rfl,rfl⟩⟩

theorem actual_stable_inverse_has_literal_orthogonal_radial_components (x : RoundS4) (w : Ambient) :
    let z := sphere4StableTrivialization.symm (x,w)
    z.1.1 = x ∧ z.2 = ⟪(x : Ambient),w⟫ ∧
      mfderiv I IA ((↑) : RoundS4 → Ambient) z.1.1 z.1.2 =
        w - ⟪(x : Ambient),w⟫ • (x : Ambient) := by
  exact ⟨rfl, sphere4_radial_inverse_coordinate x w, sphere4_tangent_inverse_ambient x w⟩

#print axioms printed_p76_four_sphere_stable_tangent_dependency
#print axioms actual_stable_inverse_has_literal_orthogonal_radial_components
end ActualCannasCh13FourSphereStableTangentRAW
