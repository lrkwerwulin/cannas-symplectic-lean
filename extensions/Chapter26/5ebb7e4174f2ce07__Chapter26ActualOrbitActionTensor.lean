import CannasHarness.CodexAIGCMomentMaps
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-! The two genuine partial differentials of the original action. In the
left-invariant group frame, both differentiate to the same action
translate of the corresponding tangent vector at the original point.
Hence the original pulled-back tensor is horizontally invariant. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch26OrbitDescent

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup ID ∞ G]
  [IsManifold IE ∞ M] in
theorem ch26_action_slice_smooth (ψ : SmoothAction D G E M) (g : G) :
    ContMDiff IE IE ∞ (ψ.action g) :=
  ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup ID ∞ G]
  [IsManifold IE ∞ M] in
theorem ch26_orbit_smooth (ψ : SmoothAction D G E M) (p : M) :
    ContMDiff ID IE ∞ (fun g : G => ψ.action g p) :=
  ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)

/- Actual differentiation along a left-invariant group vector at any group
element; this is not a hypothesis about the action on identity components. -/
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold IE ∞ M] in
theorem ch26_genuine_action_horizontal (ψ : SmoothAction D G E M)
    (g : G) (p : M) (X : TangentSpace ID (1 : G)) :
    mfderiv ID IE (fun h : G => ψ.action h p) g (mulInvariantVectorField X g) =
      mfderiv IE IE (ψ.action g) p (ψ.fundamental X p) := by
  let L : G → G := fun h => g*h
  let O : G → M := fun h => ψ.action h p
  let A : M → M := ψ.action g
  have hL : ContMDiff ID ID ∞ L := contMDiff_const.mul contMDiff_id
  have eql : O ∘ L = A ∘ O := funext (fun a => ψ.mul g a p)
  have hl := mfderiv_comp (x := (1 : G))
    ((ch26_orbit_smooth ψ p).mdifferentiableAt (x := L 1) (by simp))
    (hL.mdifferentiableAt (by simp))
  have hr := mfderiv_comp (x := (1 : G))
    ((ch26_action_slice_smooth ψ g).mdifferentiableAt (x := O 1) (by simp))
    ((ch26_orbit_smooth ψ p).mdifferentiableAt (by simp))
  rw [eql,hr,show L 1 = g from mul_one g,show O 1 = p from ψ.one p] at hl
  exact (DFunLike.congr_fun hl X).symm

/- Each original group element preserves the ordered original tensor with
its actual tangent differential in both slots. -/
omit [FiniteDimensional ℝ D] [LieGroup ID ∞ G] in
theorem ch26_action_two_eval (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (hψ : ψ.IsSymplectic w) (g : G) (p : M) (u v : TangentSpace IE p) :
    Form.eval₂ w.form (ψ.action g p)
      (mfderiv IE IE (ψ.action g) p u) (mfderiv IE IE (ψ.action g) p v) =
      Form.eval₂ w.form p u v := by
  let A : E →L[ℝ] E := mfderiv IE IE (ψ.action g) p
  have h := congrArg (fun f : Form E M 2 => f p ![u,v]) (hψ g)
  have he : (fun i : Fin 2 => A (![u,v] i)) = ![A u,A v] := by
    funext i
    fin_cases i <;> rfl
  change (w.form (ψ.action g p)) (fun i => A (![u,v] i)) = w.form p ![u,v] at h
  rw [he] at h
  exact h

/- Naturality of the actual fundamental vector under every original group
element, by differentiating the actual conjugation identity. -/
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold IE ∞ M] in
theorem ch26_action_actual_adjoint_tangent (ψ : SmoothAction D G E M)
    (g : G) (p : M) (X : TangentSpace ID (1 : G)) :
    mfderiv IE IE (ψ.action g) p (ψ.fundamental X p) =
      ψ.fundamental (adjointAtOne (D := D) g X) (ψ.action g p) := by
  let C : G → G := fun h => g*h*g⁻¹
  let O : G → M := fun h => ψ.action h p
  let A : M → M := ψ.action g
  let O' : G → M := fun h => ψ.action h (ψ.action g p)
  have hC : ContMDiff ID ID ∞ C := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have eql : A ∘ O = O' ∘ C := by
    funext h
    change ψ.action g (ψ.action h p) = ψ.action (g*h*g⁻¹) (ψ.action g p)
    rw [←ψ.mul,←ψ.mul,mul_assoc,inv_mul_cancel,mul_one]
  have hl := mfderiv_comp (x := (1 : G))
    ((ch26_action_slice_smooth ψ g).mdifferentiableAt (x := O 1) (by simp))
    ((ch26_orbit_smooth ψ p).mdifferentiableAt (by simp))
  have hr := mfderiv_comp (x := (1 : G))
    ((ch26_orbit_smooth ψ (ψ.action g p)).mdifferentiableAt (x := C 1) (by simp))
    (hC.mdifferentiableAt (by simp))
  rw [eql,hr,show O 1 = p from ψ.one p,show C 1 = 1 by simp [C]] at hl
  exact (DFunLike.congr_fun hl X).symm

/-- The two actual finite-dimensional orbit partials in the original form
yield its canonical cocycle coefficient. -/
def ch26OrbitCoefficient (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (p : M) (X Y : TangentSpace ID (1 : G)) : ℝ :=
  Form.eval₂ w.form p (ψ.fundamental X p) (ψ.fundamental Y p)

omit [FiniteDimensional ℝ D] in
theorem ch26_genuine_orbit_adjoint_invariant (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w) (g : G) (p : M)
    (X Y : TangentSpace ID (1 : G)) :
    ch26OrbitCoefficient ψ w (ψ.action g p) (adjointAtOne (D := D) g X)
      (adjointAtOne (D := D) g Y) = ch26OrbitCoefficient ψ w p X Y := by
  unfold ch26OrbitCoefficient
  rw [←ch26_action_actual_adjoint_tangent,←ch26_action_actual_adjoint_tangent]
  exact ch26_action_two_eval ψ w hψ g p (ψ.fundamental X p) (ψ.fundamental Y p)

#print axioms ch26_genuine_action_horizontal
#print axioms ch26_action_two_eval
#print axioms ch26_action_actual_adjoint_tangent
#print axioms ch26_genuine_orbit_adjoint_invariant
end CannasHarness.Smooth.Ch26OrbitDescent
