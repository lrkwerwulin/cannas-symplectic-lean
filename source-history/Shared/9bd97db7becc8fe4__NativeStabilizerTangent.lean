import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic

noncomputable section
open scoped Manifold
namespace CannasHarness.NativeStabilizerTangent

universe ug
variable {G : Type ug} {M H F : Type*} [Group G] [MulAction G M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M]
  (p : M)

local notation "V" => TangentSpace I p

def actionDerivative (g : ↥(MulAction.stabilizer G p)) : V →L[ℝ] V :=
  mfderiv I I (fun x : M => g.val • x) p

theorem actionDerivative_one :
    actionDerivative (G := G) I p 1 = ContinuousLinearMap.id ℝ V := by
  have he : (fun x : M => (1 : ↥(MulAction.stabilizer G p)).val • x) = id := by
    funext x
    exact one_smul G x
  unfold actionDerivative
  rw [he]
  exact mfderiv_id

variable (hd : ∀ g : ↥(MulAction.stabilizer G p), MDifferentiableAt I I (fun x : M => g.val • x) p)

include hd in
theorem actionDerivative_mul (g h : ↥(MulAction.stabilizer G p)) :
    actionDerivative I p (g*h) = (actionDerivative I p g).comp (actionDerivative I p h) := by
  have hfix : h.val • p = p := h.property
  have he : (fun x : M => (g*h).val • x) =
      (fun x : M => g.val • x) ∘ (fun x : M => h.val • x) := by
    funext x
    exact mul_smul g.val h.val x
  unfold actionDerivative
  rw [he]
  have ht := mfderiv_comp_of_eq (hd g) (hd h) hfix
  let f (y : M) : F →L[ℝ] F := by
    change TangentSpace I y →L[ℝ] TangentSpace I (g.val • y)
    exact mfderiv I I (fun x : M => g.val • x) y
  have hh := congrArg f hfix
  exact ht.trans (congrArg (fun f : F →L[ℝ] F =>
    f.comp (mfderiv I I (fun x : M => h.val • x) p)) hh)

def tangentActionEquiv (g : ↥(MulAction.stabilizer G p)) : V ≃ₗ[ℝ] V where
  toLinearMap := (actionDerivative I p g).toLinearMap
  invFun := actionDerivative I p g⁻¹
  left_inv v := by
    change ((actionDerivative I p g⁻¹).comp (actionDerivative I p g)) v = v
    rw [← actionDerivative_mul I p hd, inv_mul_cancel, actionDerivative_one]
    rfl
  right_inv v := by
    change ((actionDerivative I p g).comp (actionDerivative I p g⁻¹)) v = v
    rw [← actionDerivative_mul I p hd, mul_inv_cancel, actionDerivative_one]
    rfl

def tangentRepresentation : ↥(MulAction.stabilizer G p) →* (V ≃ₗ[ℝ] V) where
  toFun := tangentActionEquiv I p hd
  map_one' := by
    ext v
    change actionDerivative I p (1 : ↥(MulAction.stabilizer G p)) v = v
    rw [actionDerivative_one]
    rfl
  map_mul' g h := by
    ext v
    exact DFunLike.congr_fun (actionDerivative_mul I p hd g h) v

variable {JH JF : Type*} [TopologicalSpace G] [TopologicalSpace JH] [ChartedSpace JH G]
  [NormedAddCommGroup JF] [NormedSpace ℝ JF] (J : ModelWithCorners ℝ JF JH)

def orbitTangent : Submodule ℝ V :=
  (mfderiv J I (fun g : G => g • p) (1 : G)).toLinearMap.range

/-- In a commutative group action the fixed-point derivatives fix the
actual differential image of the orbit map pointwise. -/
theorem tangentRepresentation_fixes_orbit [IsMulCommutative G]
    (ho : MDifferentiableAt J I (fun g : G => g • p) (1 : G))
    (g : ↥(MulAction.stabilizer G p)) {w : V} (hw : w ∈ orbitTangent (G := G) I p J) :
    tangentRepresentation I p hd g w = w := by
  obtain ⟨v,rfl⟩ := hw
  have he : (fun x : M => g.val • x) ∘ (fun h : G => h • p) = (fun h : G => h • p) := by
    funext h
    have hfix : g.val • p = p := g.property
    change g.val • h • p = h • p
    rw [← mul_smul, mul_comm' g.val h, mul_smul, hfix]
  have hcomp := mfderiv_comp_apply_of_eq (I := J) (I' := I) (I'' := I) (x := (1 : G)) (y := p)
    (hd g) ho (one_smul G p) v
  rw [he] at hcomp
  exact hcomp.symm


omit [TopologicalSpace G] in
include hd in
theorem tangentRepresentation_preserves_form
    (ω : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x))
    (hs : ∀ (g : G) (v w : V),
      ω (g • p) (mfderiv I I (fun x : M => g • x) p v)
        (mfderiv I I (fun x : M => g • x) p w) = ω p v w)
    (g : ↥(MulAction.stabilizer G p)) (v w : V) :
    ω p (tangentRepresentation I p hd g v) (tangentRepresentation I p hd g w) = ω p v w := by
  have hfix : g.val • p = p := g.property
  change ω p (actionDerivative I p g v) (actionDerivative I p g w) = ω p v w
  have he := congrArg (fun y : M => (ω y : LinearMap.BilinForm ℝ F)
    (actionDerivative I p g v) (actionDerivative I p g w)) hfix
  exact he.symm.trans (hs g.val v w)

theorem orbitTangent_isotropic_of_invariant_momentum
    (ω : LinearMap.BilinForm ℝ V)
    (Hμ : TangentSpace J (1 : G) → M → ℝ)
    (ho : MDifferentiableAt J I (fun g : G => g • p) (1 : G))
    (hdμ : ∀ a, MDifferentiableAt I (𝓘(ℝ, ℝ)) (Hμ a) p)
    (hinv : ∀ a (g : G), Hμ a (g • p) = Hμ a p)
    (hHam : ∀ (a : TangentSpace J (1 : G)) (v : V),
      ω (mfderiv J I (fun g : G => g • p) (1 : G) a) v =
        mfderiv I (𝓘(ℝ, ℝ)) (Hμ a) p v)
    (u v : V) (hu : u ∈ orbitTangent (G := G) I p J)
    (hv : v ∈ orbitTangent (G := G) I p J) : ω u v = 0 := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,rfl⟩ := hv
  have he : Hμ a ∘ (fun g : G => g • p) = fun _ => Hμ a p := funext (hinv a)
  have hc := mfderiv_comp_apply_of_eq (I := J) (I' := I) (I'' := 𝓘(ℝ, ℝ))
    (x := (1 : G)) (y := p) (hdμ a) ho (one_smul G p) b
  change ω (mfderiv J I (fun g : G => g • p) 1 a)
    (mfderiv J I (fun g : G => g • p) 1 b) = 0
  rw [hHam, ← hc, he, mfderiv_const]
  rfl

end CannasHarness.NativeStabilizerTangent
