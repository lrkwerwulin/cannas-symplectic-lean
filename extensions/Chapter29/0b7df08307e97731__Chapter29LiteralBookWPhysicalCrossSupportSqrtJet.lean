import CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportDeformation
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.TangentCone.Real

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 860000
noncomputable section

open Set Function Topology ContinuousLinearMap
namespace CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportSqrtJet
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportDeformation

private theorem normSq_zero_jet : HasFDerivAt Complex.normSq (0 : ℂ →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hc] with z hz
  have hv : ‖z‖ < c := by simpa only [Metric.mem_ball,dist_zero_right] using hz
  have hk : ‖Complex.normSq z - Complex.normSq (0 : ℂ)‖ ≤ c * ‖z‖ := by
    rw [Complex.normSq_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg z),
      Complex.normSq_eq_norm_sq,pow_two]
    exact mul_le_mul_of_nonneg_right hv.le (norm_nonneg z)
  simpa only [zero_apply,sub_zero] using hk

private theorem normSq_linear_obstructs_oneSided {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (f : ℝ → ℂ) (hf : ∀ t ∈ Icc 0 ε, Complex.normSq (f t) = t * a) :
    ¬ DifferentiableWithinAt ℝ f (Icc 0 ε) 0 := by
  intro hd
  have h0 : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl,hε.le⟩
  have hz : f 0 = 0 := Complex.normSq_eq_zero.mp (by simpa only [zero_mul] using hf 0 h0)
  have hN : HasFDerivAt Complex.normSq (0 : ℂ →L[ℝ] ℝ) (f 0) := by
    rw [hz]
    exact normSq_zero_jet
  have hc := hN.comp_hasFDerivWithinAt 0 hd.hasFDerivWithinAt
  rw [zero_comp] at hc
  have hZ : HasFDerivWithinAt (fun t : ℝ => t*a) (0 : ℝ →L[ℝ] ℝ) (Icc 0 ε) 0 :=
    hc.congr' (fun t ht => (hf t ht).symm) h0
  have hA : HasFDerivWithinAt (fun t : ℝ => t*a) (toSpanSingleton ℝ a) (Icc 0 ε) 0 := by
    simpa only [id_eq,one_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const a).hasFDerivAt.hasFDerivWithinAt
  have he := (uniqueDiffOn_Icc hε 0 h0).eq hZ hA
  have h := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) he
  exact ha.ne' (by simpa only [zero_apply,toSpanSingleton_apply,one_smul] using h.symm)

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "U" => bookWPhysicalCrossWindow normal bound rows
local notation "Fq" => bookWPhysicalCrossDeformation normal bound rows

/-- The actual physical affine path is written on real time so that
a right derivative at 0 is a meaningful intrinsic test in the
ambient w-vector space. -/
def bookWPhysicalAffineMomentPath (q₀ q₁ : V) (t : ℝ) : V :=
  (1-t) • q₀ + t • q₁

local notation "m" => (bookWPhysicalAffineMomentPath (K := K))

omit [Fintype K] in
theorem bookWPhysicalAffineMomentPath_clock (q₀ : P) (q₁ : V) (t : BookWCrossSupportClock) :
    m q₀.val q₁ t.val = bookWPhysicalCrossMoment normal bound rows q₀ t q₁ := rfl

/-- For any actual lift of the same affine covector, not only the
accepted phase-preserving lift, a newly opened slot has exact
square norm proportional to elapsed time. -/
theorem bookWPhysicalOpenedSlot_normSq (hβ : Surjective β) (q₀ q₁ : P)
    (i : D) (hi : q₀.val (n i) = bound i.val) (w : Z) (t : ℝ)
    (hw : μ hβ (πw w) = m q₀.val q₁.val t) :
    Complex.normSq (w.val i) = t * ((bound i.val - q₁.val (n i)) / Real.pi) := by
  calc
    _ = (bound i.val - μ hβ (πw w) (n i)) / Real.pi := by
      rw [bookWPhysicalQuotientMoment_project_row,sub_sub_cancel,mul_comm Real.pi,
        mul_div_cancel_right₀ _ Real.pi_ne_zero]
    _ = (t * (bound i.val - q₁.val (n i))) / Real.pi := by
      rw [hw]
      change (bound i.val - ((1-t) * q₀.val (n i) + t * q₁.val (n i))) / Real.pi = _
      rw [hi]
      ring
    _ = _ := mul_div_assoc _ _ _

theorem bookWPhysicalOpenedSlot_norm (hβ : Surjective β) (q₀ q₁ : P)
    (i : D) (hi : q₀.val (n i) = bound i.val) (w : Z) (t : ℝ) (ht : 0 ≤ t)
    (hw : μ hβ (πw w) = m q₀.val q₁.val t) :
    ‖w.val i‖ = Real.sqrt ((bound i.val - q₁.val (n i)) / Real.pi) * Real.sqrt t := by
  rw [Complex.norm_def,bookWPhysicalOpenedSlot_normSq normal bound rows hβ q₀ q₁ i hi w t hw,
    Real.sqrt_mul ht,mul_comm]

/-- The obstruction is independent of the choice of phase and of
representatives, and applies on every nontrivial right interval
where the affine physical moment law holds. -/
theorem bookWPhysicalOpenedSlot_not_differentiableWithin
    (hβ : Surjective β) (q₀ q₁ : P) (i : D) (hi : q₀.val (n i) = bound i.val)
    (hj : q₁.val (n i) < bound i.val) (γ : ℝ → Z) {ε : ℝ} (hε : 0 < ε)
    (hγ : ∀ t ∈ Icc 0 ε, μ hβ (πw (γ t)) = m q₀.val q₁.val t) :
    ¬ DifferentiableWithinAt ℝ (fun t => (γ t).val i) (Icc 0 ε) 0 :=
  normSq_linear_obstructs_oneSided (div_pos (sub_pos.mpr hj) Real.pi_pos) hε _
    (fun t ht => bookWPhysicalOpenedSlot_normSq normal bound rows hβ q₀ q₁ i hi (γ t) t (hγ t ht))

theorem bookWPhysicalCrossMotion_no_differentiable_ambient_lift
    (hβ : Surjective β) (q₀ : P) (x : U hβ q₀) (i : D)
    (hi : q₀.val (n i) = bound i.val) (hj : μ hβ x.val (n i) < bound i.val)
    (γ : ℝ → Z)
    (hγ : ∀ (t : ℝ) (ht : t ∈ Icc 0 1), πw (γ t) = (Fq hβ q₀ ⟨t,ht⟩ x).val) :
    ¬ DifferentiableWithinAt ℝ (fun t => (γ t).val) (Icc 0 1) 0 := by
  intro hd
  let q₁ : P := ⟨μ hβ x.val,bookWPhysicalQuotientMoment_mem normal bound rows hβ x.val⟩
  have h := bookWPhysicalOpenedSlot_not_differentiableWithin normal bound rows hβ q₀ q₁ i hi hj γ zero_lt_one
    (fun t ht => by
      rw [hγ t ht,bookWPhysicalCrossDeformation_moment]
      rfl)
  exact h ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D => ℂ) i).differentiableAt.comp_differentiableWithinAt 0 hd)

#print axioms bookWPhysicalAffineMomentPath_clock
#print axioms bookWPhysicalOpenedSlot_normSq
#print axioms bookWPhysicalOpenedSlot_norm
#print axioms bookWPhysicalOpenedSlot_not_differentiableWithin
#print axioms bookWPhysicalCrossMotion_no_differentiable_ambient_lift
end CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportSqrtJet
