import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Ring

/-!
Cannas da Silva §22.2, PDF143 printed p.135 b010. Smooth geometry
of the original real dilation example: the actual time map on each
nonzero signed orbit is a diffeomorphism with its literal real
logarithmic inverse. Nothing about the old orbit quotient topology
is re-proved.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section
open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace CannasHarness.Chapter22ActualRealDilationOrbitGeometry

local notation "J" => 𝓘(ℝ,ℝ)

def realDilate (t x : ℝ) : ℝ := Real.exp t * x

theorem realDilate_zero (x : ℝ) : realDilate 0 x = x := by
  rw [realDilate,Real.exp_zero,one_mul]

theorem realDilate_add (s t x : ℝ) : realDilate (s+t) x = realDilate s (realDilate t x) := by
  simp only [realDilate,Real.exp_add,mul_assoc]

theorem realDilate_fixed_zero (t : ℝ) : realDilate t 0 = 0 := mul_zero _

/-- The actual original real group action, with no default action replaced. -/
@[implicit_reducible]
def originalRealDilationAction : MulAction (Multiplicative ℝ) ℝ where
  smul t x := realDilate t.toAdd x
  one_smul := realDilate_zero
  mul_smul s t x := realDilate_add s.toAdd t.toAdd x

theorem realDilate_joint_smooth : ContMDiff ((J).prod J) J ∞ (fun p : ℝ × ℝ => realDilate p.1 p.2) := by
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
  exact ((Real.contDiff_exp.comp contDiff_fst).mul contDiff_snd).contMDiff

def realDilationDifferential (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  Real.exp p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ +
    p.2 • (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem realDilationDifferential_eval (p v : ℝ × ℝ) :
    realDilationDifferential p v = Real.exp p.1 * (v.1*p.2 + v.2) := by
  change Real.exp p.1 * v.2 + p.2 * (Real.exp p.1 * v.1) = _
  ring

/-- True derivative of the two-variable evaluation of the original action. -/
theorem realDilate_joint_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => realDilate z.1 z.2) (realDilationDifferential p) p := by
  have h₁ : HasFDerivAt (fun z : ℝ × ℝ => Real.exp z.1)
      (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h := (Real.hasDerivAt_exp p.1).hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    refine h.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    change v.1 * Real.exp p.1 = Real.exp p.1 * v.1
    exact mul_comm _ _
  exact h₁.mul (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt

theorem realDilate_time_hasDerivAt (x t : ℝ) :
    HasDerivAt (fun s => realDilate s x) (realDilate t x) t :=
  (Real.hasDerivAt_exp t).mul_const x

theorem realDilate_original_generator (x : ℝ) :
    HasDerivAt (fun s => realDilate s x) x 0 := by
  simpa only [realDilate_zero] using realDilate_time_hasDerivAt x 0

/-- The unchanged open subset of actual real points of the same sign. -/
def signedDilationOrbit (x : ℝ) : Opens ℝ :=
  ⟨{y | 0 < y*x},isOpen_lt continuous_const (continuous_id.mul continuous_const)⟩

theorem signedDilationOrbit_positive {x : ℝ} (hx : 0 < x) :
    ((signedDilationOrbit x : Opens ℝ) : Set ℝ) = Ioi 0 := by
  ext y
  change 0 < y*x ↔ 0 < y
  constructor
  · intro h
    rcases mul_pos_iff.mp h with h | h
    · exact h.1
    · exact (not_lt_of_ge hx.le h.2).elim
  · intro hy
    exact mul_pos hy hx

theorem signedDilationOrbit_negative {x : ℝ} (hx : x < 0) :
    ((signedDilationOrbit x : Opens ℝ) : Set ℝ) = Iio 0 := by
  ext y
  change 0 < y*x ↔ y < 0
  constructor
  · intro h
    rcases mul_pos_iff.mp h with h | h
    · exact (not_lt_of_ge hx.le h.2).elim
    · exact h.1
  · intro hy
    exact mul_pos_of_neg_of_neg hy hx

private theorem ratio_pos {x y : ℝ} (hy : y ∈ (signedDilationOrbit x : Set ℝ)) :
    0 < y/x :=
  div_pos_iff.mpr (mul_pos_iff.mp hy)

def orbitTimeMap (x : ℝ) (hx : x ≠ 0) (t : ℝ) : signedDilationOrbit x :=
  ⟨realDilate t x, by
    change 0 < (Real.exp t*x)*x
    rw [mul_assoc]
    exact mul_pos (Real.exp_pos t) (mul_self_pos.mpr hx)⟩

def orbitLogClock (x : ℝ) (y : signedDilationOrbit x) : ℝ :=
  Real.log (y.val/x)

theorem orbitTimeMap_left_inv (x : ℝ) (hx : x ≠ 0) :
    LeftInverse (orbitLogClock x) (orbitTimeMap x hx) := by
  intro t
  change Real.log (Real.exp t*x/x) = t
  rw [mul_div_cancel_right₀ _ hx,Real.log_exp]

theorem orbitTimeMap_right_inv (x : ℝ) (hx : x ≠ 0) :
    RightInverse (orbitLogClock x) (orbitTimeMap x hx) := by
  intro y
  apply Subtype.ext
  change Real.exp (Real.log (y.val/x))*x = y.val
  rw [Real.exp_log (ratio_pos y.property),div_mul_cancel₀ _ hx]

theorem realDilationTime_range (x : ℝ) (hx : x ≠ 0) :
    Set.range (fun t : ℝ => realDilate t x) = (signedDilationOrbit x : Set ℝ) := by
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact (orbitTimeMap x hx t).property
  · intro hy
    let y' : signedDilationOrbit x := ⟨y,hy⟩
    exact ⟨orbitLogClock x y',congrArg Subtype.val (orbitTimeMap_right_inv x hx y')⟩

theorem orbitTimeMap_smooth (x : ℝ) (hx : x ≠ 0) : ContMDiff J J ∞ (orbitTimeMap x hx) := by
  apply (ContMDiff.subtypeVal_comp_iff (I := J) (I' := J) (signedDilationOrbit x) (orbitTimeMap x hx)).mp
  exact (Real.contDiff_exp.mul contDiff_const).contMDiff

theorem orbitLogClock_smooth (x : ℝ) : ContMDiff J J ∞ (orbitLogClock x) := by
  intro y
  have hd : ContDiffAt ℝ ∞ (fun z : ℝ => z/x) y.val := contDiff_id.contDiffAt.div_const x
  have hl : ContDiffAt ℝ ∞ Real.log (y.val/x) :=
    Real.contDiffAt_log.mpr (ratio_pos y.property).ne'
  have h := hl.comp y.val hd
  have hval : ContMDiffAt J J ∞ (Subtype.val : signedDilationOrbit x → ℝ) y :=
    contMDiff_subtype_val.contMDiffAt
  exact h.comp_contMDiffAt hval

/-- The original time evaluation on the literal open orbit, not a new
chosen smooth model replacing that orbit. -/
def realDilationOrbitDiffeomorph (x : ℝ) (hx : x ≠ 0) :
    ℝ ≃ₘ⟮J,J⟯ signedDilationOrbit x where
  toEquiv := ⟨orbitTimeMap x hx,orbitLogClock x,
    orbitTimeMap_left_inv x hx,orbitTimeMap_right_inv x hx⟩
  contMDiff_toFun := orbitTimeMap_smooth x hx
  contMDiff_invFun := orbitLogClock_smooth x

theorem realDilationOrbitDiffeomorph_apply (x : ℝ) (hx : x ≠ 0) (t : ℝ) :
    (realDilationOrbitDiffeomorph x hx t).val = Real.exp t*x := rfl

theorem realDilationOrbitDiffeomorph_symm_apply (x : ℝ) (hx : x ≠ 0)
    (y : signedDilationOrbit x) :
    (realDilationOrbitDiffeomorph x hx).symm y = Real.log (y.val/x) := rfl

theorem orbitLogClock_hasDerivAt (x : ℝ) (hx : x ≠ 0) (y : signedDilationOrbit x) :
    HasDerivAt (fun r : ℝ => Real.log (r/x)) (1/y.val) y.val := by
  have h := ((hasDerivAt_id y.val).div_const x).log (ratio_pos y.property).ne'
  rw [div_div_div_cancel_right₀ hx] at h
  exact h

/-- The action on the literal orbit, with original ambient action value. -/
def dilationOnOrbit (x t : ℝ) (y : signedDilationOrbit x) : signedDilationOrbit x :=
  ⟨realDilate t y.val, by
    change 0 < (Real.exp t*y.val)*x
    rw [mul_assoc]
    exact mul_pos (Real.exp_pos t) y.property⟩

theorem orbitLogClock_equivariant (x t : ℝ) (y : signedDilationOrbit x) :
    orbitLogClock x (dilationOnOrbit x t y) = t + orbitLogClock x y := by
  change Real.log (Real.exp t*y.val/x) = t + Real.log (y.val/x)
  rw [mul_div_assoc,Real.log_mul (Real.exp_ne_zero t) (ratio_pos y.property).ne',Real.log_exp]

#print axioms originalRealDilationAction
#print axioms realDilate_joint_smooth
#print axioms realDilate_joint_hasFDerivAt
#print axioms realDilate_original_generator
#print axioms signedDilationOrbit_positive
#print axioms signedDilationOrbit_negative
#print axioms realDilationTime_range
#print axioms realDilationOrbitDiffeomorph
#print axioms orbitLogClock_hasDerivAt
#print axioms orbitLogClock_equivariant

end CannasHarness.Chapter22ActualRealDilationOrbitGeometry
