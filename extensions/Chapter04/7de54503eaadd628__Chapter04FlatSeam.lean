import CannasHarness.Chapter04ArcLength
import CannasHarness.CannasSix.Ch19.SmoothArcSplice
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Flatten and join two actual Riemannian path pieces

Scope: the piecewise-smooth path issue at Cannas da Silva Def.4.3
(print p.25 / PDF33:b004), reused for HW4 item 3. These are genuine
collared paths and genuine exact subinterval lengths. This does not
yet compare the complete piecewise distance infimum, or assert any
geodesic, endpoint derivative, exp map, or symplectic-flow theorem. -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch04ArcLength
open CannasHarness.Variation.Ch19
open CannasHarness.Variation.Ch19CornerRounding

namespace CannasHarness.Smooth.Ch04FlatSeam

/-- A smooth nondecreasing time change, with constant collars in both
outer quarters, for a nondegenerate interval `[a,b]`. -/
def flatParam (a b t : ℝ) : ℝ :=
  a + (b - a) * Real.smoothTransition (2 * (t - a) / (b - a) - 1 / 2)

theorem flatParam_left {a b t : ℝ} (hab : a < b) (ht : t ≤ a + (b - a) / 4) :
    flatParam a b t = a := by
  have hT : 0 < b - a := sub_pos.mpr hab
  have ht' : 2 * (t - a) / (b - a) ≤ 1 / 2 :=
    (div_le_iff₀ hT).mpr (by linarith)
  simp only [flatParam, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht'),
    mul_zero, add_zero]

theorem flatParam_right {a b t : ℝ} (hab : a < b) (ht : b - (b - a) / 4 ≤ t) :
    flatParam a b t = b := by
  have hT : 0 < b - a := sub_pos.mpr hab
  have ht' : (3 / 2 : ℝ) ≤ 2 * (t - a) / (b - a) :=
    (le_div_iff₀ hT).mpr (by linarith)
  have harg : 1 ≤ 2 * (t - a) / (b - a) - 1 / 2 := by linarith
  rw [flatParam, Real.smoothTransition.one_of_one_le harg, mul_one]
  ring

theorem flatParam_mem {a b : ℝ} (hab : a < b) (t : ℝ) : flatParam a b t ∈ Icc a b := by
  let w := Real.smoothTransition (2 * (t - a) / (b - a) - 1 / 2)
  have h0 : 0 ≤ (b - a) * w := mul_nonneg (sub_nonneg.mpr hab.le) (Real.smoothTransition.nonneg _)
  have h1 : (b - a) * w ≤ (b - a) * 1 :=
    mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (sub_nonneg.mpr hab.le)
  change a ≤ a + (b - a) * w ∧ a + (b - a) * w ≤ b
  constructor <;> linarith

theorem flatParam_mono {a b : ℝ} (hab : a < b) : Monotone (flatParam a b) := by
  intro t u h
  have harg : 2 * (t - a) / (b - a) - 1 / 2 ≤ 2 * (u - a) / (b - a) - 1 / 2 :=
    sub_le_sub_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right h a)
        (by norm_num)) (sub_nonneg.mpr hab.le)) _
  unfold flatParam
  have hs := mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone harg) (sub_nonneg.mpr hab.le)
  linarith

theorem flatParam_smooth (a b : ℝ) : ContDiff ℝ ∞ (flatParam a b) := by
  have hLin : ContDiff ℝ ∞ (fun t : ℝ ↦ 2 * (t - a)) :=
    (contDiff_const (c := (2 : ℝ))).mul (contDiff_id.sub contDiff_const)
  have hArg : ContDiff ℝ ∞ (fun t : ℝ ↦ 2 * (t - a) / (b - a) - 1 / 2) :=
    (hLin.div_const (b - a)).sub contDiff_const
  have hTheta : ContDiff ℝ ∞
      (fun t : ℝ ↦ Real.smoothTransition (2 * (t - a) / (b - a) - 1 / 2)) :=
    Real.smoothTransition.contDiff.comp hArg
  exact (contDiff_const (c := a)).add ((contDiff_const (c := b - a)).mul hTheta)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

local notation "IBase" => 𝓘(ℝ, E)
local notation "IReal" => 𝓘(ℝ, ℝ)

/-- The original smooth piece traversed exactly once with flat collars. -/
def flatArc (gamma : ℝ → M) (a b : ℝ) : ℝ → M := gamma ∘ flatParam a b

theorem flatArc_smooth (gamma : ℝ → M) {a b : ℝ} (hab : a < b)
    (hg : ContMDiffOn IReal IBase ∞ gamma (Icc a b)) :
    ContMDiff IReal IBase ∞ (flatArc gamma a b) :=
  contMDiffOn_univ.mp (hg.comp (flatParam_smooth a b).contMDiff.contMDiffOn
    (fun t _ ↦ flatParam_mem hab t))

omit [TopologicalSpace M] in
theorem flatArc_left (gamma : ℝ → M) {a b t : ℝ} (hab : a < b)
    (ht : t ≤ a + (b - a) / 4) : flatArc gamma a b t = gamma a :=
  congrArg gamma (flatParam_left hab ht)

omit [TopologicalSpace M] in
theorem flatArc_right (gamma : ℝ → M) {a b t : ℝ} (hab : a < b)
    (ht : b - (b - a) / 4 ≤ t) : flatArc gamma a b t = gamma b :=
  congrArg gamma (flatParam_right hab ht)

theorem flatArc_length (g : RiemannianMetric E M) (gamma : ℝ → M)
    {a b : ℝ} (hab : a < b) (hgamma : MDifferentiableOn IReal IBase gamma (Icc a b)) :
    intervalArcLength g (flatArc gamma a b) a b = intervalArcLength g gamma a b := by
  have hA : flatParam a b a = a := flatParam_left hab (by linarith)
  have hB : flatParam a b b = b := flatParam_right hab (by linarith)
  have hg : MDifferentiableOn IReal IBase gamma (Icc (flatParam a b a) (flatParam a b b)) := by
    rw [hA,hB]
    exact hgamma
  have ht : DifferentiableOn ℝ (flatParam a b) (Icc a b) :=
    (flatParam_smooth a b).contDiffOn.differentiableOn (by simp)
  simpa only [flatArc,hA,hB] using
    intervalArcLength_comp_monotone g gamma (flatParam a b) hab ((flatParam_mono hab).monotoneOn (Icc a b)) ht hg

/-- Equality on a time interval preserves the genuine within-interval
length. Uses the shared Ch19 exact tangent-map congruence, not a
congruence of a surrogate action. -/
theorem intervalArcLength_eqOn (g : RiemannianMetric E M) {gamma delta : ℝ → M}
    {a b : ℝ} (hab : a ≤ b) (hEq : EqOn gamma delta (Icc a b)) :
    intervalArcLength g gamma a b = intervalArcLength g delta a b := by
  let L : TangentBundle IBase M → ℝ := fun v ↦ metricNorm (E := E) g v.proj v.snd
  change manifoldAction L gamma a b = manifoldAction L delta a b
  exact manifoldAction_eqOn L hab hEq

/-- Round the genuine seam of two consecutive pieces of the original
piecewise path. Endpoint and joint values and both true constituent
lengths are unchanged. No smoothness of the unrounded joint is
assumed. Full finite partition/additivity is another step. -/
theorem exists_two_piece_flattening (g : RiemannianMetric E M) (gamma : ℝ → M)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hL : ContMDiffOn IReal IBase ∞ gamma (Icc a c))
    (hR : ContMDiffOn IReal IBase ∞ gamma (Icc c b)) :
    ∃ delta : ℝ → M,
      ContMDiffOn IReal IBase ∞ delta (Icc a b) ∧
      delta a = gamma a ∧ delta c = gamma c ∧ delta b = gamma b ∧
      intervalArcLength g delta a c = intervalArcLength g gamma a c ∧
      intervalArcLength g delta c b = intervalArcLength g gamma c b := by
  let f := flatArc gamma a c
  let h := flatArc gamma c b
  let r := min ((c - a) / 4) ((b - c) / 4)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hf_c : f c = gamma c := flatArc_right gamma hac (by linarith)
  have hh_c : h c = gamma c := flatArc_left gamma hcb (by linarith)
  have hj : f c = h c := hf_c.trans hh_c.symm
  have hfNear (s : ℝ) (hs : c - r < s) (_ : s ≤ c) : f s = f c := by
    have hrad : r ≤ (c - a) / 4 := min_le_left _ _
    exact (flatArc_right gamma hac (by linarith)).trans hf_c.symm
  have hhNear (s : ℝ) (_ : c < s) (hs : s < c + r) : h s = h c := by
    have hrad : r ≤ (b - c) / 4 := min_le_right _ _
    exact (flatArc_left gamma hcb (by linarith)).trans hh_c.symm
  have hSmooth : ContMDiffOn IReal IBase ∞ (splice c f h) (Icc a b) :=
    splice_contMDiffOn f h hac.le hcb.le hr (flatArc_smooth gamma hac hL).contMDiffOn
      (flatArc_smooth gamma hcb hR).contMDiffOn hj hfNear hhNear
  have heL := splice_eqOn_left f h a c
  have heR := splice_eqOn_right f h c b hj
  refine ⟨splice c f h,hSmooth,?_,?_,?_,?_,?_⟩
  · exact (heL ⟨le_rfl,hac.le⟩).trans (flatArc_left gamma hac (by linarith))
  · exact (heL ⟨hac.le,le_rfl⟩).trans hf_c
  · exact (heR ⟨hcb.le,le_rfl⟩).trans (flatArc_right gamma hcb (by linarith))
  · exact (intervalArcLength_eqOn g hac.le heL).trans
      (flatArc_length g gamma hac (hL.mdifferentiableOn (by simp)))
  · exact (intervalArcLength_eqOn g hcb.le heR).trans
      (flatArc_length g gamma hcb (hR.mdifferentiableOn (by simp)))

end CannasHarness.Smooth.Ch04FlatSeam
