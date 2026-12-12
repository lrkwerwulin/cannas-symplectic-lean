import CannasHarness.Chapter28RegularToricOrbitGeometry
import CannasHarness.Chapter28NativeFiniteOrbitIsotropy
import CannasHarness.CodexAIGCReduction

/-!
# Actual regular toric stabilizers have identity native derivative

All geometric hypotheses previously left external to the finite-isotropy
lemma are now derived except for faithful derivative: finiteness comes from
the actual compact group plus native moment regularity, and coisotropy from
the full toric half-dimension and native moment assumptions. Form preservation
is taken from the actual toric action, not supplied as a pointwise pairing input.

The conclusion is the literal `mfderiv` of each actual stabilizer action.
It does NOT yet conclude a trivial stabilizer/free action or classification.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RegularToricStabilizerDerivative
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch27RegularMomentKernel
open CannasHarness.NativeStabilizerTangent
open CannasHarness.Chapter28RegularToricOrbitGeometry
open CannasHarness.Chapter28NativeFiniteOrbitIsotropy

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [CompactSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- No finite-stabilizer, Lagrangian, coisotropic or pointwise-isometry input:
all are obtained from the actual regular toric action. -/
theorem regular_toric_stabilizer_mfderiv_eq_id
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (ht : IsSymplecticToric ψ w μ) (p : M)
    (hreg : Function.Surjective (momentLinear (E := E) μ p))
    (g : ↥(ψ.stabilizer p)) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g.val) p =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ,E) p) := by
  letI : MulAction G M := ψ.toMulAction
  letI : Finite ↥(ψ.stabilizer p) := regular_hamiltonian_stabilizer_finite ψ w μ ht.moment_map p hreg
  let i : ↥(MulAction.stabilizer G p) → ↥(ψ.stabilizer p) := fun h ↦ ⟨h.val,h.property⟩
  have hi : Function.Injective i := by
    intro a b hab
    exact Subtype.ext (congrArg Subtype.val hab)
  letI : Finite ↥(MulAction.stabilizer G p) := Finite.of_injective i hi
  have hd (h : ↥(MulAction.stabilizer G p)) :
      MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (fun x : M ↦ h.val • x) p :=
    (ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have ho : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) (fun h : G ↦ h • p) 1 :=
    (ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  let Ω : ∀ q : M, LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ,E) q) := fun q ↦ nativeBilin (E := E) w q
  have hs (h : G) (v z : TangentSpace 𝓘(ℝ,E) p) :
      Ω (h • p) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun x : M ↦ h • x) p v)
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun x : M ↦ h • x) p z) = Ω p v z := by
    let v0 : E := v
    let z0 : E := z
    let A : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action h) p
    let F : M → E [⋀^Fin 2]→L[ℝ] ℝ := fun q ↦ w.form q
    have H := congrArg (fun β : Form E M 2 ↦ β p ![v0,z0]) (ht.preserves_form h)
    have Hplain : F (ψ.action h p) ![A v0,A z0] = F p ![v0,z0] := by
      unfold Form.pullback at H
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at H
      have htuple : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action h) p) ∘
          (![v0,z0] : Fin 2 → E) = ![A v0,A z0] := by
        funext j
        fin_cases j <;> rfl
      rw [htuple] at H
      exact H
    have hb : nativeBilin w (ψ.action h p) (A v0) (A z0) = nativeBilin w p v0 z0 :=
      (nativeBilin_apply w _ _ _).trans (Hplain.trans (nativeBilin_apply w p _ _).symm)
    convert! hb using 1
  have hcois : (Ω p).orthogonal (orbitTangent (G := G) 𝓘(ℝ,E) p 𝓘(ℝ,D)) ≤
      orbitTangent (G := G) 𝓘(ℝ,E) p 𝓘(ℝ,D) := by
    convert! (regular_toric_orbit_right_selfOrthogonal ψ w μ ht p hreg).le using 1
  let g' : ↥(MulAction.stabilizer G p) := ⟨g.val,g.property⟩
  exact actual_stabilizer_mfderiv_eq_id 𝓘(ℝ,E) p hd 𝓘(ℝ,D) ho Ω hs hcois g'

end CannasHarness.Chapter28RegularToricStabilizerDerivative
