import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! The signed contraction in Cannas Homework 3(1), for actual tangent
fibers of an arbitrary finite-dimensional real smooth manifold. The
computable-in-a-chart operator is built from the native continuous
alternating tensor, not a supplied matrix inverse. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Bundle
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.HW03ActualExactLiouville

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "D" => (E →L[ℝ] ℝ)
local notation "A2" => (E [⋀^Fin 2]→L[ℝ] ℝ)

def bookContraction (B : A2) : E →L[ℝ] D :=
  ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp B.curryLeft

@[simp] theorem bookContraction_apply (B : A2) (u v : E) :
    bookContraction B u v = B ![u,v] := by
  change B (Matrix.vecCons u (fun _ : Fin 1 => v)) = B ![u,v]
  apply congrArg B
  apply congrArg (Matrix.vecCons u)
  exact (Matrix.cons_fin_one v Matrix.vecEmpty).symm

def BookNondegenerate (B : A2) : Prop := ∀ u : E, (∀ v : E, B ![u,v] = 0) → u = 0

theorem bookContraction_injective (B : A2) (hB : BookNondegenerate B) :
    Function.Injective (bookContraction B) := by
  intro u v h
  apply sub_eq_zero.mp
  apply hB
  intro w
  have he : bookContraction B (u-v) = 0 := by
    rw [map_sub, h, sub_self]
  exact (bookContraction_apply B _ _).symm.trans
    (show bookContraction B (u-v) w = 0 from congrArg (fun a : D => a w) he)

theorem bookContraction_invertible [FiniteDimensional ℝ E] (B : A2)
    (hB : BookNondegenerate B) : (bookContraction B).IsInvertible := by
  let L : Module.Dual ℝ E ≃ₗ[ℝ] D := LinearMap.toContinuousLinearMap
  letI : FiniteDimensional ℝ D := FiniteDimensional.of_injective L.symm.toLinearMap L.symm.injective
  have hdim : Module.finrank ℝ E = Module.finrank ℝ D :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans L.finrank_eq
  let T := (bookContraction B).toLinearMap.linearEquivOfInjective
    (bookContraction_injective B hB) hdim
  refine ⟨T.toContinuousLinearEquiv, ?_⟩
  ext v
  rfl

def bookLiouvilleVector (B : A2) (a : D) : E := (bookContraction B).inverse (-a)

/-- The actual equation uses minus the primitive on the right and
inserts the unique tangent in the first slot of omega. -/
theorem bookLiouvilleVector_contraction [FiniteDimensional ℝ E] (B : A2)
    (hB : BookNondegenerate B) (a : D) (u : E) :
    B ![bookLiouvilleVector B a,u] = -a u := by
  have h : bookContraction B (bookLiouvilleVector B a) = -a :=
    ((bookContraction_invertible B hB).inverse_apply_eq.mp rfl).symm
  simpa using congrArg (fun q : D => q u) h

theorem bookLiouvilleVector_unique [FiniteDimensional ℝ E] (B : A2)
    (hB : BookNondegenerate B) (a : D) (v : E)
    (hv : ∀ u : E, B ![v,u] = -a u) : v = bookLiouvilleVector B a := by
  apply bookContraction_injective B hB
  ext u
  simpa only [bookContraction_apply] using
    (hv u).trans (bookLiouvilleVector_contraction B hB a u).symm

variable [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "DG" => (M ≃ₘ⟮IE,IE⟯ M)

/-- A field taking values in the actual native tangent over each base
point. A Mathlib model identifies the fiber type with E but its change
of coordinates is still the true chart differential. -/
def bookNativeLiouville (omega : M → A2) (alpha : M → D)
    (x : M) : TangentSpace IE x := bookLiouvilleVector (E := E) (omega x) (alpha x)

theorem bookNativeLiouville_existsUnique [FiniteDimensional ℝ E]
    (omega : M → A2) (alpha : M → D) (hω : ∀ x, BookNondegenerate (omega x)) :
    ∃! V : (x : M) → TangentSpace IE x, ∀ x u, omega x ![V x,u] = -alpha x u := by
  refine ⟨bookNativeLiouville omega alpha, fun x => bookLiouvilleVector_contraction _ (hω x) _, ?_⟩
  intro V hV
  funext x
  exact bookLiouvilleVector_unique _ (hω x) _ _ (hV x)

def BookPreservesTwo (omega : M → A2) (g : DG) : Prop :=
  ∀ x (u v : TangentSpace IE x),
    omega (g x) ![mfderiv IE IE g x u,mfderiv IE IE g x v] = omega x ![u,v]

def BookPreservesOne (alpha : M → D) (g : DG) : Prop :=
  ∀ x (u : TangentSpace IE x), alpha (g x) (mfderiv IE IE g x u) = alpha x u

/-- The true push-forward of the actual negative contraction field
equals the same vector at the image point. This uses just the two
native pullback equalities from the printed hypotheses. -/
theorem bookNativeLiouville_preserved [FiniteDimensional ℝ E]
    (omega : M → A2) (alpha : M → D) (hω : ∀ x, BookNondegenerate (omega x))
    (g : DG) (hgω : BookPreservesTwo omega g) (hgα : BookPreservesOne alpha g)
    (x : M) :
    mfderiv IE IE g x (bookNativeLiouville omega alpha x) =
      bookNativeLiouville omega alpha (g x) := by
  let X := bookNativeLiouville omega alpha x
  change mfderiv IE IE g x X = bookLiouvilleVector (omega (g x)) (alpha (g x))
  apply bookLiouvilleVector_unique _ (hω (g x))
  intro u
  let e := g.toHomeomorph.toOpenPartialHomeomorph
  have he : e.MDifferentiable IE IE := g.toOpenPartialHomeomorph_mdifferentiable (by simp)
  have hx : x ∈ e.source := Set.mem_univ _
  have hS : Function.Surjective (mfderiv IE IE g x) := he.mfderiv_surjective hx
  obtain ⟨v,hv⟩ := hS u
  calc
    omega (g x) ![mfderiv IE IE g x X,u] =
      omega (g x) ![mfderiv IE IE g x X,mfderiv IE IE g x v] := by rw [hv]
    _ = omega x ![X,v] := hgω x X v
    _ = -alpha x v := bookLiouvilleVector_contraction _ (hω x) _ v
    _ = -alpha (g x) (mfderiv IE IE g x v) := congrArg Neg.neg (hgα x v).symm
    _ = -alpha (g x) u := by rw [hv]

#print axioms bookContraction_invertible
#print axioms bookLiouvilleVector_contraction
#print axioms bookNativeLiouville_existsUnique
#print axioms bookNativeLiouville_preserved
end CannasHarness.Smooth.HW03ActualExactLiouville
