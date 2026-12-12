import NativeStabilizerTangent
import CannasHarness.Chapter28FiniteLagrangianIsotropy

/-!
# Finite-order stabilizers on actual coisotropic orbit tangents

The orbit subspace is the IMAGE OF THE ACTUAL NATIVE orbit-map derivative.
The stabilizer representation is the ACTUAL NATIVE derivative of the action.
Commutativity proves that it fixes this image pointwise; form preservation and
the general square-zero lemma then force each finite-order stabilizer derivative
to be identity whenever the actual orbit tangent is coisotropic.

Finiteness/coisotropy, and (for group triviality) faithfulness of the derivative
representation, remain explicit. This does NOT claim these hypotheses for an
arbitrary regular toric action, nor does it prove Delzant classification.
-/
set_option autoImplicit false
noncomputable section
open scoped Manifold
namespace CannasHarness.Chapter28NativeFiniteOrbitIsotropy
open CannasHarness.NativeStabilizerTangent
open CannasHarness.Chapter28FiniteLagrangianIsotropy

universe ug
variable {G : Type ug} {M H F : Type*} [Group G] [MulAction G M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M] (p : M)
  (hd : ∀ g : ↥(MulAction.stabilizer G p), MDifferentiableAt I I (fun x : M => g.val • x) p)
variable {JH JF : Type*} [TopologicalSpace G] [TopologicalSpace JH] [ChartedSpace JH G]
  [NormedAddCommGroup JF] [NormedSpace ℝ JF] (J : ModelWithCorners ℝ JF JH)
  [IsMulCommutative G]
include hd
local notation "V" => TangentSpace I p

/-- The exact native differential of any finite-order actual stabilizer is identity
on the entire tangent, once the actual orbit tangent is coisotropic. -/
theorem tangentRepresentation_eq_one_of_isOfFinOrder
    (ho : MDifferentiableAt J I (fun g : G => g • p) (1 : G))
    (ω : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x))
    (hs : ∀ (g : G) (v w : V),
      ω (g • p) (mfderiv I I (fun x : M => g • x) p v)
        (mfderiv I I (fun x : M => g • x) p w) = ω p v w)
    (hcois : (ω p).orthogonal (orbitTangent (G := G) I p J) ≤ orbitTangent (G := G) I p J)
    (g : ↥(MulAction.stabilizer G p)) (horder : IsOfFinOrder g) :
    tangentRepresentation I p hd g = 1 := by
  apply eq_one_of_isOfFinOrder (ω p) (orbitTangent (G := G) I p J)
  · exact tangentRepresentation_preserves_form I p hd ω hs g
  · intro x hx
    exact tangentRepresentation_fixes_orbit I p hd J ho g hx
  · exact hcois
  · exact (tangentRepresentation I p hd).isOfFinOrder horder

/-- In particular EVERY actual finite stabilizer element has identity derivative. -/
theorem tangentRepresentation_eq_one_of_finite
    [Finite ↥(MulAction.stabilizer G p)]
    (ho : MDifferentiableAt J I (fun g : G => g • p) (1 : G))
    (ω : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x))
    (hs : ∀ (g : G) (v w : V),
      ω (g • p) (mfderiv I I (fun x : M => g • x) p v)
        (mfderiv I I (fun x : M => g • x) p w) = ω p v w)
    (hcois : (ω p).orthogonal (orbitTangent (G := G) I p J) ≤ orbitTangent (G := G) I p J)
    (g : ↥(MulAction.stabilizer G p)) : tangentRepresentation I p hd g = 1 :=
  tangentRepresentation_eq_one_of_isOfFinOrder I p hd J ho ω hs hcois g
    (isOfFinOrder_of_finite g)

/-- The result also stated literally with `mfderiv`, not an abstract representation. -/
theorem actual_stabilizer_mfderiv_eq_id
    [Finite ↥(MulAction.stabilizer G p)]
    (ho : MDifferentiableAt J I (fun g : G => g • p) (1 : G))
    (ω : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x))
    (hs : ∀ (g : G) (v w : V),
      ω (g • p) (mfderiv I I (fun x : M => g • x) p v)
        (mfderiv I I (fun x : M => g • x) p w) = ω p v w)
    (hcois : (ω p).orthogonal (orbitTangent (G := G) I p J) ≤ orbitTangent (G := G) I p J)
    (g : ↥(MulAction.stabilizer G p)) :
    mfderiv I I (fun x : M => g.val • x) p = ContinuousLinearMap.id ℝ V := by
  ext v
  change tangentRepresentation I p hd g v = v
  rw [tangentRepresentation_eq_one_of_finite I p hd J ho ω hs hcois g]
  rfl

/-- Group-level triviality is only asserted WITH faithfulness of this actual
native tangent representation; that geometric faithfulness is not assumed proven. -/
theorem actual_finite_stabilizer_subsingleton_of_faithful_tangent
    [Finite ↥(MulAction.stabilizer G p)]
    (ho : MDifferentiableAt J I (fun g : G => g • p) (1 : G))
    (ω : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x))
    (hs : ∀ (g : G) (v w : V),
      ω (g • p) (mfderiv I I (fun x : M => g • x) p v)
        (mfderiv I I (fun x : M => g • x) p w) = ω p v w)
    (hcois : (ω p).orthogonal (orbitTangent (G := G) I p J) ≤ orbitTangent (G := G) I p J)
    (hfaithful : Function.Injective (tangentRepresentation I p hd)) :
    Subsingleton ↥(MulAction.stabilizer G p) := by
  refine ⟨fun g h ↦ hfaithful ?_⟩
  rw [tangentRepresentation_eq_one_of_finite I p hd J ho ω hs hcois g,
    tangentRepresentation_eq_one_of_finite I p hd J ho ω hs hcois h]

end CannasHarness.Chapter28NativeFiniteOrbitIsotropy
