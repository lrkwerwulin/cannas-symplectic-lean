import CannasHarness.CodexAIGCMomentMaps

/-! Identity derivatives of actual equivariant maps along a smooth
homomorphism, needed for the normal, not product, version of §24.3. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualEquivariantGenerator

variable {D F A B G H X Y : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [Group H] [TopologicalSpace H] [ChartedSpace F H]
  [TopologicalSpace X] [ChartedSpace A X]
  [TopologicalSpace Y] [ChartedSpace B Y]

/-- No naturality of the generators is assumed: differentiate both
literal factorizations of the equivariant orbit map at the identity. -/
theorem generatorDerivativeAlongEquivariantHom
    (φ : G →* H) (hφ : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,F) ∞ (φ : G → H))
    (a : SmoothAction D G A X) (b : SmoothAction F H B Y)
    (u : X → Y) (hu : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ u)
    (he : ∀ (g : G) (x : X), u (a.action g x) = b.action (φ g) (u x))
    (X₀ : D) (x : X) :
    (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) u x) (a.fundamental X₀ x) =
      b.fundamental ((mfderiv 𝓘(ℝ,D) 𝓘(ℝ,F) φ (1 : G)) X₀) (u x) := by
  let α : G → X := fun g ↦ a.action g x
  let β : H → Y := fun h ↦ b.action h (u x)
  have ha : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,A) ∞ α :=
    a.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hb : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,B) ∞ β :=
    b.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have da := mfderiv_comp (I := 𝓘(ℝ,D)) (I' := 𝓘(ℝ,A)) (I'' := 𝓘(ℝ,B)) (1 : G)
    (hu.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp))
  have db := mfderiv_comp (I := 𝓘(ℝ,D)) (I' := 𝓘(ℝ,F)) (I'' := 𝓘(ℝ,B)) (1 : G)
    (hb.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))
  have h : u ∘ α = β ∘ φ := funext (fun g ↦ he g x)
  rw [h,show α (1 : G) = x from a.one x] at da
  rw [map_one] at db
  exact DFunLike.congr_fun (da.symm.trans db) X₀

#print axioms generatorDerivativeAlongEquivariantHom
end CannasHarness.Smooth.Ch24ActualEquivariantGenerator

