import CannasHarness.CodexAIGCUnnumbered15Wirtinger
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Homework 12 item 2, printed p.96 / PDF104:b004. This is the
explicit reciprocal-coordinate map of Homework 11 item 1's overlap,
not a construction of the full projective atlas. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Set

namespace CannasHarness.Smooth.Ch16ProjectiveOverlap

abbrev AffineChart (n : ℕ) := Ch15Chart (n+1)

variable {n : ℕ}

/-- The open overlap where the first affine coordinate is nonzero. -/
def overlap (n : ℕ) : Set (AffineChart n) := {z | z (0 : Fin (n+1)) ≠ 0}

theorem overlap_isOpen (n : ℕ) : IsOpen (overlap n) := by
  exact isOpen_ne_fun (EuclideanSpace.proj (0 : Fin (n+1))).continuous continuous_const

/-- The textbook transition (z₁,…,zₙ) ↦ (1/z₁,z₂/z₁,…,zₙ/z₁).
Index zero in Lean denotes the first affine coordinate z₁. -/
def reciprocalTransition (z : AffineChart n) : AffineChart n :=
  WithLp.toLp 2 (Fin.cases (z 0)⁻¹ (fun j => z j.succ / z 0))

@[simp] theorem reciprocalTransition_zero (z : AffineChart n) :
    reciprocalTransition z 0 = (z 0)⁻¹ := rfl

@[simp] theorem reciprocalTransition_succ (z : AffineChart n) (j : Fin n) :
    reciprocalTransition z j.succ = z j.succ / z 0 := rfl

theorem reciprocalTransition_mapsTo : MapsTo
    (reciprocalTransition (n := n)) (overlap n) (overlap n) := by
  intro z hz
  change reciprocalTransition z 0 ≠ 0
  exact inv_ne_zero hz

theorem reciprocalTransition_leftInv : LeftInvOn
    (reciprocalTransition (n := n)) reciprocalTransition (overlap n) := by
  intro z hz
  change z 0 ≠ 0 at hz
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [hz]

set_option backward.isDefEq.respectTransparency false in
/-- The transition and its inverse (the same formula) are complex smooth
on the overlap, for every order, including the analytic order. -/
theorem reciprocalTransition_contDiffOn {r : WithTop ENat} :
    ContDiffOn ℂ r (reciprocalTransition (n := n)) (overlap n) := by
  refine (contDiffOn_piLp 2).2 (fun i => ?_)
  have hcoord (j : Fin (n+1)) : ContDiffOn ℂ r (fun z : AffineChart n => z j) (overlap n) :=
    contDiffOn_piLp_apply (𝕜 := ℂ) (i := j) 2
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [reciprocalTransition_zero] using
      (hcoord 0).inv (fun _ hz => hz)
  · change ContDiffOn ℂ r (fun z : AffineChart n => z j.succ / z 0) (overlap n)
    exact (hcoord j.succ).div (hcoord 0) (fun _ hz => hz)

/-- The reciprocal change is a genuine partial homeomorphism, with open
source and target both equal to the nonzero first-coordinate locus. -/
def reciprocalOverlapHomeomorph (n : ℕ) :
    OpenPartialHomeomorph (AffineChart n) (AffineChart n) where
  toFun := reciprocalTransition
  invFun := reciprocalTransition
  source := overlap n
  target := overlap n
  map_source' := reciprocalTransition_mapsTo
  map_target' := reciprocalTransition_mapsTo
  left_inv' := reciprocalTransition_leftInv
  right_inv' := reciprocalTransition_leftInv
  open_source := overlap_isOpen n
  open_target := overlap_isOpen n
  continuousOn_toFun := (reciprocalTransition_contDiffOn (r := ∞)).continuousOn
  continuousOn_invFun := (reciprocalTransition_contDiffOn (r := ∞)).continuousOn

theorem reciprocalOverlap_biholomorphic (n : ℕ) :
    let e := reciprocalOverlapHomeomorph n
    DifferentiableOn ℂ e e.source ∧ DifferentiableOn ℂ e.symm e.target :=
  ⟨(reciprocalTransition_contDiffOn (r := ∞)).differentiableOn (by simp),
    (reciprocalTransition_contDiffOn (r := ∞)).differentiableOn (by simp)⟩

/-- The actual real Fubini–Study potential on complex affine space. -/
def fsPotential {m : ℕ} (z : Ch15Chart m) : ℝ :=
  Real.log (‖z‖^2+1)

theorem reciprocalTransition_norm_sq_add_one (z : AffineChart n) (hz : z ∈ overlap n) :
    ‖reciprocalTransition z‖^2+1 = (‖z‖^2+1) / ‖z 0‖^2 := by
  change z 0 ≠ 0 at hz
  have hd : ‖z 0‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [reciprocalTransition_zero, reciprocalTransition_succ, norm_inv, norm_div,
    div_pow, inv_pow, ← Finset.sum_div]
  field_simp
  ring

/-- The potential changes by the scalar log gauge exactly as in (⋆). -/
theorem fsPotential_reciprocalTransition (z : AffineChart n) (hz : z ∈ overlap n) :
    fsPotential (reciprocalTransition z) =
      fsPotential z + Real.log (1 / ‖z 0‖^2) := by
  have hd : ‖z 0‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  unfold fsPotential
  rw [reciprocalTransition_norm_sq_add_one z hz,
    Real.log_div (by positivity) hd, one_div, Real.log_inv, sub_eq_add_neg]

#print axioms reciprocalTransition_leftInv
#print axioms reciprocalOverlap_biholomorphic
#print axioms reciprocalTransition_contDiffOn
#print axioms fsPotential_reciprocalTransition

end CannasHarness.Smooth.Ch16ProjectiveOverlap
