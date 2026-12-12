import CannasHarness.Chapter28EffectiveSurfacePoleUniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-! The ORIGINAL standard-circle moment critical locus, without assuming
an original fixed-point/flow correspondence. The real orbit is proved
constant from its zero native velocity. No quotient connectivity is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalCircleCriticalLocus
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualHamiltonian
local notation "MI" => 𝓘(ℝ,ℂ)
local notation "RI" => 𝓘(ℝ,ℝ)
local notation "CI" => 𝓘(ℝ,CircleModel)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]

/-- A genuinely native C1 real curve with zero differential is constant
on the original manifold, not merely in an assumed global chart. -/
theorem real_curve_eq_of_native_zero (f : ℝ → M) (hf : ContMDiff RI MI 1 f)
    (hz : ∀ t : ℝ, (mfderiv RI MI f t : ℝ →L[ℝ] ℂ) = 0) (s t : ℝ) : f s = f t := by
  have hloc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    let κ := chartAt ℂ (f x)
    have hx : f x ∈ κ.source := mem_chart_source ℂ (f x)
    have hU : IsOpen (f ⁻¹' κ.source) := κ.open_source.preimage hf.continuous
    obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hU x hx
    let B := Metric.ball x r
    have hder (y : ℝ) (hy : y ∈ B) :
        HasFDerivAt (κ ∘ f) (0 : ℝ →L[ℝ] ℂ) y := by
      have hy' : f y ∈ κ.source := hB hy
      have hc : ContMDiffAt MI MI 1 (κ : M → ℂ) (f y) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f x)) hy'
      have hd := mfderiv_comp y (hc.mdifferentiableAt (by simp))
        (hf.mdifferentiableAt (by simp))
      rw [hz,ContinuousLinearMap.comp_zero,mfderiv_eq_fderiv] at hd
      have hdiff := (hc.comp y hf.contMDiffAt).contDiffAt.differentiableAt (by simp)
      exact hd ▸ hdiff.hasFDerivAt
    have hconst (y : ℝ) (hy : y ∈ B) : κ (f y) = κ (f x) :=
      (convex_ball x r).is_const_of_fderivWithin_eq_zero
        (fun z hz ↦ (hder z hz).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ (hder z hz).hasFDerivWithinAt.fderivWithin
          (Metric.isOpen_ball.uniqueDiffOn z hz)) hy (Metric.mem_ball_self hr)
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    exact κ.injOn (hB hy) hx (hconst y hy)
  exact hloc.apply_eq_of_preconnectedSpace s t

/-- The period-one real parameter covers the ACTUAL standard Circle. -/
theorem unitPeriodCircle_surjective : Function.Surjective unitPeriodCircle := by
  intro u
  obtain ⟨s,hs⟩ := Circle.exp_surjective u
  refine ⟨s/(2*Real.pi),?_⟩
  unfold unitPeriodCircle
  convert! hs using 1
  congr 1
  field_simp [Real.pi_ne_zero]

/-- Actual additive parameter law; no substitute circle quotient is used. -/
theorem unitPeriodCircle_add (s t : ℝ) :
    unitPeriodCircle (s+t) = unitPeriodCircle s*unitPeriodCircle t := by
  simp only [unitPeriodCircle,mul_add,Circle.exp_add]

/-- The actual full circle fixes p iff its period-one fundamental vector
vanishes. The nontrivial implication is a native curve argument. -/
theorem actualCircle_fixed_iff_fundamental_zero
    (ψ : SmoothAction CircleModel Circle ℂ M) (p : M) :
    (∀ u : Circle, ψ.action u p = p) ↔ ψ.fundamental unitPeriodGenerator p = 0 := by
  have ho : ContMDiff CI MI ∞ (fun u : Circle ↦ ψ.action u p) :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  let f : ℝ → M := fun t ↦ ψ.action (unitPeriodCircle t) p
  have hf : ContMDiff RI MI ∞ f := ho.comp unitPeriodCircle_contMDiff
  have hf0 : f 0 = p := by
    change ψ.action (unitPeriodCircle 0) p = p
    rw [unitPeriodCircle_zero,ψ.one]
  have hvel : mfderiv RI MI f 0 (1 : ℝ) = ψ.fundamental unitPeriodGenerator p := by
    have h := mfderiv_comp 0 (ho.mdifferentiableAt (by simp))
      (unitPeriodCircle_contMDiff.mdifferentiableAt (by simp))
    rw [unitPeriodCircle_zero] at h
    have hh := congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L (1 : ℝ)) h
    unfold SmoothAction.fundamental unitPeriodGenerator
    exact hh
  constructor
  · intro hfix
    have he : (fun u : Circle ↦ ψ.action u p) = fun _ ↦ p := funext hfix
    change mfderiv CI MI (fun u : Circle ↦ ψ.action u p) 1 unitPeriodGenerator = 0
    rw [he,mfderiv_const]
    rfl
  · intro hv
    have hd0 : (mfderiv RI MI f 0 : ℝ →L[ℝ] ℂ) = 0 := by
      apply ContinuousLinearMap.ext
      intro s
      have he := (mfderiv RI MI f 0 : ℝ →L[ℝ] ℂ).map_smul s (1 : ℝ)
      simpa only [smul_eq_mul,mul_one,hvel,hv,smul_zero,zero_apply] using he
    have hd (t : ℝ) : (mfderiv RI MI f t : ℝ →L[ℝ] ℂ) = 0 := by
      have he : f ∘ (fun s : ℝ ↦ t+s) = (ψ.action (unitPeriodCircle t)) ∘ f := by
        funext s
        exact (congrArg (fun u : Circle ↦ ψ.action u p) (unitPeriodCircle_add t s)).trans
          (ψ.mul (unitPeriodCircle t) (unitPeriodCircle s) p)
      have hs : ContMDiff MI MI ∞ (ψ.action (unitPeriodCircle t)) :=
        ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
      have hh := mfderiv_comp 0 (hf.mdifferentiableAt (x := (fun s : ℝ ↦ t+s) 0) (by simp))
        ((contMDiff_const.add contMDiff_id : ContMDiff RI RI ∞ (fun s : ℝ ↦ t+s)).mdifferentiableAt (by simp))
      have hc := mfderiv_comp 0 (hs.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
      rw [he] at hh
      rw [hc,hd0,ContinuousLinearMap.comp_zero] at hh
      have htrans : mfderiv RI RI (fun s : ℝ ↦ t+s) 0 = ContinuousLinearMap.id ℝ ℝ := by
        rw [mfderiv_eq_fderiv]
        exact ((hasFDerivAt_id (0 : ℝ)).const_add t).fderiv
      have hh' : (show ℝ →L[ℝ] ℂ from mfderiv RI MI f (t+0)).comp
          (ContinuousLinearMap.id ℝ ℝ) = 0 := by
        rw [htrans] at hh
        convert! hh.symm using 1
      have heval := congrArg (fun r : ℝ ↦ (show ℝ →L[ℝ] ℂ from mfderiv RI MI f r)) (add_zero t)
      rw [heval] at hh'
      exact hh'
    intro u
    obtain ⟨t,rfl⟩ := unitPeriodCircle_surjective u
    exact (real_curve_eq_of_native_zero f (hf.of_le (by simp)) hd t 0).trans hf0

/-- The ORIGINAL scalar Hamiltonian critical locus equals the original
common fixed locus. Native nondegeneracy supplies the exact converse. -/
theorem original_moment_critical_iff_fixed
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (H : M → ℝ)
    (hHam : ∀ (q : M) (v : ℂ), mfderiv MI RI H q v = η.form q ![ψ.fundamental unitPeriodGenerator q,v])
    (p : M) :
    (mfderiv MI RI H p : ℂ →L[ℝ] ℝ) = 0 ↔ ∀ u : Circle, ψ.action u p = p := by
  rw [actualCircle_fixed_iff_fundamental_zero]
  constructor
  · intro hd
    apply η.isSymplectic.2.2 p
    intro v
    exact (hHam p v).symm.trans (by rw [hd];rfl)
  · intro hv
    ext v
    rw [hHam,hv]
    exact (η.form p).map_coord_zero 0 rfl

end CannasHarness.Chapter28OriginalCircleCriticalLocus
