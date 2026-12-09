import CannasHarness.CodexAIGCChapter20QuadraticGrowth
import CannasHarness.CodexAIGCUnnumbered20LegendreMinimum
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # The Legendre map under quadratic growth
Cannas da Silva §20.2 PDF 130:b004, with Homework 15 item 5
(PDF 134:b005). -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter Set
open scoped ContDiff

namespace CannasHarness.Legendre.Ch20

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem transform_contDiff (F : V → ℝ) (hF : HessianPositive F) :
    ContDiff ℝ ∞ (transform F) :=
  hF.1.fderiv_right (by simp)

omit [FiniteDimensional ℝ V] in
/-- The actual derivative map is injective by strictness at critical
points of its linear shifts, independently of a chosen inverse. -/
theorem transform_injective (F : V → ℝ) (hF : HessianPositive F) :
    Function.Injective (transform F) := by
  intro x y hxy
  let ell := transform F x
  let f := linearPerturbation F ell
  have hf : HessianPositive f := (hessianPositive_linearPerturbation_iff F ell).mpr hF
  have hd (z : V) : fderiv ℝ f z = transform F z - ell := by
    change fderiv ℝ (fun q : V ↦ F q - ell q) z = fderiv ℝ F z - ell
    rw [fderiv_fun_sub (hF.1.differentiable (by simp) z) ell.differentiableAt, ell.fderiv]
  have hx : fderiv ℝ f x = 0 := by rw [hd]; exact sub_self ell
  have hy : fderiv ℝ f y = 0 := by rw [hd, ← hxy]; exact sub_self ell
  by_contra hn
  exact (hessianPositive_strict_minimum f hf x y hx (Ne.symm hn)).asymm
    (hessianPositive_strict_minimum f hf y x hy hn)

omit [FiniteDimensional ℝ V] in
/-- Every point in the actual stability set is reached by a critical
point of its coercive shift. No abstract inverse is used. -/
theorem mem_range_transform_of_stable (F : V → ℝ) (hF : HessianPositive F)
    (ell : V →L[ℝ] ℝ) (hs : ell ∈ stabilitySet F) :
    ell ∈ range (transform F) := by
  let f := linearPerturbation F ell
  have hsf : IsStable f := hs
  obtain ⟨p, hp⟩ := hsf.1.1.continuous.exists_forall_le hsf.2
  have hmin : IsMinOn f univ p := fun q _ ↦ hp q
  have hd := (isLocalMinOn_univ_iff.mp hmin.localize).fderiv_eq_zero
  change fderiv ℝ (fun q : V ↦ F q - ell q) p = 0 at hd
  rw [fderiv_fun_sub (hF.1.differentiable (by simp) p) ell.differentiableAt, ell.fderiv] at hd
  exact ⟨p, sub_eq_zero.mp hd⟩

/-- The concrete global bijection in the quadratic growth case. -/
theorem transform_bijective_of_quadraticGrowth (F : V → ℝ)
    (hF : HessianPositive F) (hg : HasQuadraticGrowth F) :
    Function.Bijective (transform F) := by
  refine ⟨transform_injective F hF, fun ell ↦ mem_range_transform_of_stable F hF ell ?_⟩
  rw [stabilitySet_eq_univ_of_quadraticGrowth F hF hg]
  exact mem_univ _

private def transformDerivativeEquiv (F : V → ℝ) (hF : HessianPositive F) (p : V) :
    V ≃L[ℝ] (V →L[ℝ] ℝ) := by
  let A := fderiv ℝ (transform F) p
  have hinj : Function.Injective A := by
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective A.toLinearMap)
    rw [LinearMap.ker_eq_bot']
    intro v hv
    by_contra hn
    have hp := hF.2 p v hn
    change 0 < A v v at hp
    change A v = 0 at hv
    simp [hv] at hp
  have hdim : Module.finrank ℝ V = Module.finrank ℝ (V →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm.trans
      (show Module.Dual ℝ V ≃ₗ[ℝ] (V →L[ℝ] ℝ) from LinearMap.toContinuousLinearMap).finrank_eq
  exact (A.toLinearMap.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv

/-- A smooth globally bijective transform has smooth inverse by the
local inverse function theorem applied to its positive Hessian. -/
theorem transform_globalSmoothEquiv (F : V → ℝ) (hF : HessianPositive F)
    (hbij : Function.Bijective (transform F)) :
    ∃ e : V ≃ (V →L[ℝ] ℝ),
      (e : V → V →L[ℝ] ℝ) = transform F ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  let e := Equiv.ofBijective (transform F) hbij
  refine ⟨e, rfl, transform_contDiff F hF, contDiff_iff_contDiffAt.mpr ?_⟩
  intro ell
  let p := e.symm ell
  have hp : transform F p = ell := e.apply_symm_apply ell
  have hs := (transform_contDiff F hF).contDiffAt (x := p)
  have hd : HasFDerivAt (transform F) (transformDerivativeEquiv F hF p : V →L[ℝ] (V →L[ℝ] ℝ)) p :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hzero : (∞ : ℕ∞ω) ≠ 0 := by simp
  let lh := hs.toOpenPartialHomeomorph (transform F) hd hzero
  have hmem : ell ∈ lh.target := hp ▸ hs.image_mem_toOpenPartialHomeomorph_target hd hzero
  have hsm := hs.to_localInverse hd hzero
  rw [hp] at hsm
  apply hsm.congr_of_eventuallyEq
  filter_upwards [lh.open_target.mem_nhds hmem] with q hq
  apply hbij.1
  change transform F (e.symm q) = transform F (lh.symm q)
  exact (e.apply_symm_apply q).trans (lh.right_inv hq).symm

/-- The actual global smooth Legendre equivalence under the printed
quadratic-growth hypothesis. -/
theorem transform_globalSmoothEquiv_of_quadraticGrowth (F : V → ℝ)
    (hF : HessianPositive F) (hg : HasQuadraticGrowth F) :
    ∃ e : V ≃ (V →L[ℝ] ℝ),
      (e : V → V →L[ℝ] ℝ) = transform F ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm :=
  transform_globalSmoothEquiv F hF (transform_bijective_of_quadraticGrowth F hF hg)

#print axioms transform_globalSmoothEquiv
#print axioms transform_globalSmoothEquiv_of_quadraticGrowth
#print axioms transform_contDiff
#print axioms transform_injective
#print axioms mem_range_transform_of_stable
#print axioms transform_bijective_of_quadraticGrowth
end CannasHarness.Legendre.Ch20
