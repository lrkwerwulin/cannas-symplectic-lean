import Mathlib.Algebra.Quaternion
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Star
import Mathlib.Tactic.FunProp

/-! The natural Euclidean-coordinate topology on the literal real
Hamilton quaternions. It is expressly defined by their four real
coordinates; no unavailable stock quaternion norm instance is used
or installed. The actual ring operations are continuous in this topology. -/

namespace CannasHarness.Smooth.Ch26CompactSymplectic

open scoped Quaternion
open Topology

local notation "H" => ℍ[ℝ]
abbrev QuaternionRealQuad := ℝ × ℝ × ℝ × ℝ

def quaternionFourCoords : H ≃ QuaternionRealQuad :=
  QuaternionAlgebra.equivProd (-1:ℝ) (0:ℝ) (-1:ℝ)

/-- Transport the ordinary product topology of the four *real*
quaternion coordinates onto the original Hamilton carrier. -/
@[implicit_reducible]
def quaternionRealCoordTopology : TopologicalSpace H :=
  TopologicalSpace.induced quaternionFourCoords inferInstance

attribute [local instance] quaternionRealCoordTopology

def quaternionRealCoordHomeo : H ≃ₜ QuaternionRealQuad :=
  quaternionFourCoords.toHomeomorphOfIsInducing ⟨rfl⟩

theorem quaternionRealCoordHomeo_apply (q : H) :
    quaternionRealCoordHomeo q = (q.re, q.imI, q.imJ, q.imK) := rfl

theorem quaternionRealCoordT2Space : T2Space H :=
  quaternionRealCoordHomeo.isEmbedding.t2Space

@[fun_prop] theorem quaternion_coord_re_continuous : Continuous (fun q : H => q.re) :=
  quaternionRealCoordHomeo.continuous.fst

@[fun_prop] theorem quaternion_coord_imI_continuous : Continuous (fun q : H => q.imI) :=
  quaternionRealCoordHomeo.continuous.snd.fst

@[fun_prop] theorem quaternion_coord_imJ_continuous : Continuous (fun q : H => q.imJ) :=
  quaternionRealCoordHomeo.continuous.snd.snd.fst

@[fun_prop] theorem quaternion_coord_imK_continuous : Continuous (fun q : H => q.imK) :=
  quaternionRealCoordHomeo.continuous.snd.snd.snd

private theorem continuous_into_real_quaternions {X : Type*} [TopologicalSpace X]
    {f : X → H} (h₀ : Continuous (fun x => (f x).re)) (h₁ : Continuous (fun x => (f x).imI))
    (h₂ : Continuous (fun x => (f x).imJ)) (h₃ : Continuous (fun x => (f x).imK)) :
    Continuous f :=
  continuous_induced_rng.mpr (h₀.prodMk (h₁.prodMk (h₂.prodMk h₃)))

theorem quaternion_realCoordTopologicalRing : IsTopologicalRing H where
  continuous_add := by
    apply continuous_into_real_quaternions
    · simp only [Quaternion.re_add]; fun_prop
    · simp only [Quaternion.imI_add]; fun_prop
    · simp only [Quaternion.imJ_add]; fun_prop
    · simp only [Quaternion.imK_add]; fun_prop
  continuous_mul := by
    apply continuous_into_real_quaternions
    · simp only [Quaternion.re_mul]; fun_prop
    · simp only [Quaternion.imI_mul]; fun_prop
    · simp only [Quaternion.imJ_mul]; fun_prop
    · simp only [Quaternion.imK_mul]; fun_prop
  continuous_neg := by
    apply continuous_into_real_quaternions
    · simp only [Quaternion.re_neg]; fun_prop
    · simp only [Quaternion.imI_neg]; fun_prop
    · simp only [Quaternion.imJ_neg]; fun_prop
    · simp only [Quaternion.imK_neg]; fun_prop

theorem quaternion_realCoordContinuousStar : ContinuousStar H where
  continuous_star := by
    apply continuous_into_real_quaternions
    · simp only [Quaternion.re_star]; fun_prop
    · simp only [Quaternion.imI_star]; fun_prop
    · simp only [Quaternion.imJ_star]; fun_prop
    · simp only [Quaternion.imK_star]; fun_prop

#print axioms quaternionRealCoordHomeo
#print axioms quaternion_realCoordTopologicalRing
#print axioms quaternion_realCoordContinuousStar

end CannasHarness.Smooth.Ch26CompactSymplectic
