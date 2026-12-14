import CannasHarness.Chapter18ActualCotangentClockHamiltonian
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Cannas Homework 3(3), exact model ingredients. Antisymmetrizing
the genuine first derivative of the pulled-back tautological
covector cancels the actual Hessian of the chart map, giving the
native signed canonical pairing. Finite-dimensional genuine
continuous coordinates separate the two tangent slots. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace CannasHarness.Smooth.HW03ActualCotangentEuler

open CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "D" => Fiber E
local notation "P" => Phase E

def eulerModelTautological (x v : P) : ℝ := x.2 v.1

def eulerModelTautologicalPullback (F : P → P) (y v : P) : ℝ :=
  eulerModelTautological (F y) (fderiv ℝ F y v)

theorem eulerModelTautological_fderiv (w v u : P) :
    fderiv ℝ (fun y => eulerModelTautological y v) w u = u.2 v.1 := by
  let L := (ContinuousLinearMap.apply ℝ ℝ v.1).comp (ContinuousLinearMap.snd ℝ E D)
  have hL : HasFDerivAt (fun y => eulerModelTautological y v) L w := L.hasFDerivAt
  exact congrArg (fun J : P →L[ℝ] ℝ => J u) hL.fderiv

/-- Differentiate the actual evaluation of the pulled-back covector
on a fixed constant model tangent. No exterior identity is assumed. -/
theorem eulerModelTautologicalPullback_fderiv {F : P → P} {w : P}
    (hF : ContDiffAt ℝ ∞ F w) (v u : P) :
    fderiv ℝ (fun y => eulerModelTautologicalPullback F y v) w u =
      (F w).2 ((fderiv ℝ (fderiv ℝ F) w u v).1) +
        (fderiv ℝ F w u).2 (fderiv ℝ F w v).1 := by
  let A := fderiv ℝ F w
  let B := fderiv ℝ (fderiv ℝ F) w
  let pr₁ := ContinuousLinearMap.fst ℝ E D
  let pr₂ := ContinuousLinearMap.snd ℝ E D
  have hA : HasFDerivAt F A w := (hF.differentiableAt (by simp)).hasFDerivAt
  have hB : HasFDerivAt (fderiv ℝ F) B w :=
    ((hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hv₀ : HasFDerivAt (fun y : P => fderiv ℝ F y v)
      (A.comp (0 : P →L[ℝ] P) + B.flip v) w := hB.clm_apply (hasFDerivAt_const v w)
  have hv : HasFDerivAt (fun y : P => fderiv ℝ F y v) (B.flip v) w := by
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using hv₀
  have hP : HasFDerivAt (fun y => (fderiv ℝ F y v).1) (pr₁.comp (B.flip v)) w :=
    pr₁.hasFDerivAt.comp w hv
  have hQ : HasFDerivAt (fun y => (F y).2) (pr₂.comp A) w :=
    pr₂.hasFDerivAt.comp w hA
  have hC := hQ.clm_apply hP
  exact congrArg (fun L : P →L[ℝ] ℝ => L u) hC.fderiv

/-- With the author's \(-d\alpha\) sign: the first genuine derivatives
of the two fixed-slot pullback evaluations alternate to the signed
canonical pairing of the actual tangent images. -/
theorem eulerModelTautologicalPullback_negative_exterior {F : P → P} {w : P}
    (hF : ContDiffAt ℝ ∞ F w) (u v : P) :
    fderiv ℝ (fun y => eulerModelTautologicalPullback F y u) w v -
      fderiv ℝ (fun y => eulerModelTautologicalPullback F y v) w u =
      bookCanonical (fderiv ℝ F w u) (fderiv ℝ F w v) := by
  have hreg : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl 2
  have hB := (hF.isSymmSndFDerivAt hreg).eq v u
  rw [eulerModelTautologicalPullback_fderiv hF u v, eulerModelTautologicalPullback_fderiv hF v u, hB]
  simp only [bookCanonical,add_sub_add_left_eq_sub]

theorem eulerModelCanonical_of_tautological_germ {F : P → P} {w : P}
    (hF : ContDiffAt ℝ ∞ F w)
    (hα : ∀ᶠ y in 𝓝 w, ∀ v : P,
      eulerModelTautologicalPullback F y v = eulerModelTautological y v)
    (u v : P) :
    bookCanonical (fderiv ℝ F w u) (fderiv ℝ F w v) = bookCanonical u v := by
  have hu : (fun y => eulerModelTautologicalPullback F y u) =ᶠ[𝓝 w]
      (fun y => eulerModelTautological y u) := hα.mono (fun _ hy => hy u)
  have hv : (fun y => eulerModelTautologicalPullback F y v) =ᶠ[𝓝 w]
      (fun y => eulerModelTautological y v) := hα.mono (fun _ hy => hy v)
  have hu' := hu.fderiv_eq (𝕜 := ℝ)
  have hv' := hv.fderiv_eq (𝕜 := ℝ)
  rw [← eulerModelTautologicalPullback_negative_exterior hF u v, hu', hv',
    eulerModelTautological_fderiv, eulerModelTautological_fderiv]
  rfl

/-- The book's canonical pairing is left faithful on the actual
cotangent phase model in the finite-dimensional original scope. -/
theorem eulerModelCanonical_left_faithful [FiniteDimensional ℝ E] (u v : P)
    (h : ∀ w : P, bookCanonical u w = bookCanonical v w) : u = v := by
  have hp : u.2 = v.2 := by
    ext x
    simpa [bookCanonical] using h (x,0)
  let b := Module.finBasis ℝ E
  have hq : b.repr u.1 = b.repr v.1 := by
    ext i
    let L : D := LinearMap.toContinuousLinearMap (b.coord i)
    have hL : L u.1 = L v.1 := by simpa [bookCanonical] using h (0,L)
    exact hL
  exact Prod.ext (b.repr.injective hq) hp

#print axioms eulerModelTautological_fderiv
#print axioms eulerModelTautologicalPullback_fderiv
#print axioms eulerModelTautologicalPullback_negative_exterior
#print axioms eulerModelCanonical_of_tautological_germ
#print axioms eulerModelCanonical_left_faithful
end CannasHarness.Smooth.HW03ActualCotangentEuler
