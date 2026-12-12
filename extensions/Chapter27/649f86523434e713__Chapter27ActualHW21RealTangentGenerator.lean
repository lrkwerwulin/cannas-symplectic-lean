import CannasHarness.Chapter27ActualHW21OriginalRealMomentFlow
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-! The actual one-parameter derivative representation for an arbitrary
real direction, in the original tangent fiber. Its genuine derivative is
smooth as an operator and its kernel is exactly the tangent subspace fixed
by the whole topological closure, not just by a chosen circle. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology ContinuousLinearMap
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HW21RealHessian
open Ch27HW21ArbitraryFixed
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualSourceActionCoordinateWindow

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "T" => K → Circle
local notation "V" => K → ℝ
local notation "B" => CircleProductModel K
local notation "IT" => 𝓘(ℝ,B)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "OP" => E →L[ℝ] E
local instance hw21GeneratorTorusAtlas : ChartedSpace B T := standardCircleProductChartedSpace K

def hw21RealTangentAction (ψ : SmoothAction B T E M) (x : V) (p : M) (t : ℝ) : OP :=
  mfderiv IM IM (ψ.action (hw21RealLine x t)) p

def hw21RealTangentGenerator (ψ : SmoothAction B T E M) (x : V) (p : M) : OP :=
  deriv (hw21RealTangentAction ψ x p) 0

theorem hw21RealTangentAction_zero (ψ : SmoothAction B T E M) (x : V) (p : M) :
    hw21RealTangentAction ψ x p 0 = (1 : OP) := by
  unfold hw21RealTangentAction
  rw [hw21RealLine_zero]
  have he : ψ.action 1 = id := funext ψ.one
  rw [he,mfderiv_id]
  rfl

theorem hw21RealTangentAction_add (ψ : SmoothAction B T E M) (x : V) (p : M)
    (hp : p ∈ hw21SubgroupFix ψ (hw21RealClosureGroup x)) (s t : ℝ) :
    hw21RealTangentAction ψ x p (s+t) =
      hw21RealTangentAction ψ x p s * hw21RealTangentAction ψ x p t := by
  let ρ := hw21SubgroupDerivativeHom ψ (hw21RealClosureGroup x) p hp
  let g (u : ℝ) : hw21RealClosureGroup x := ⟨hw21RealLine x u,hw21RealLine_mem_closure x u⟩
  have h : g (s+t) = g s * g t := Subtype.ext (hw21RealLine_add x s t)
  change ρ (g (s+t)) = ρ (g s) * ρ (g t)
  rw [h,map_mul]

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Differentiating the actual action in the original centered chart just
to the spatial side gives the full operator norm smooth curve, including
its derivative for irrational speeds. -/
theorem hw21RealTangentAction_smooth (ψ : SmoothAction B T E M) (x : V) (p : M)
    (hp : p ∈ hw21SubgroupFix ψ (hw21RealClosureGroup x)) :
    ContDiff ℝ ∞ (hw21RealTangentAction ψ x p) := by
  let g : E × ℝ → E × T := fun z => (z.1,hw21RealLine x z.2)
  let f : E × ℝ → E := (actualSourceCenteredAction ψ p) ∘ g
  let j : ℝ → E × ℝ := fun t => (0,t)
  let J : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
  let H : ((E × ℝ) →L[ℝ] E) →L[ℝ] OP := (compL ℝ E (E × ℝ) E).flip J
  have hg : ContMDiff (ModelWithCorners.prod IM IR) (ModelWithCorners.prod IM IT) ∞ g :=
    contMDiff_fst.prodMk ((hw21RealLine_smooth x).comp contMDiff_snd)
  have hFix (t : ℝ) : ψ.action (hw21RealLine x t) p = p := hp ⟨_,hw21RealLine_mem_closure x t⟩
  have hMem (t : ℝ) : (0,hw21RealLine x t) ∈ hw21AmbientCoordinateDomain ψ p := by
    refine ⟨?_,?_⟩
    · change (0:E) + chartAt E p p ∈ (chartAt E p).target
      rw [zero_add]
      exact (chartAt E p).map_source (mem_chart_source E p)
    · change ψ.action (hw21RealLine x t) (actualSourceCenteredInverse p (0:E)) ∈ (chartAt E p).source
      rw [actualSourceCenteredInverse_zero,hFix t]
      exact mem_chart_source E p
  have hA (t : ℝ) : ContDiffAt ℝ ∞ f (j t) := by
    have h : ContMDiffAt (ModelWithCorners.prod IM IT) IM ∞ (actualSourceCenteredAction ψ p) (g (j t)) :=
      ((hw21AmbientCoordinateAction_smooth ψ p) _ (hMem t)).contMDiffAt
        ((hw21AmbientCoordinateDomain_open ψ p).mem_nhds (hMem t))
    have hc := h.comp (j t) (hg.contMDiffAt (x := j t))
    have h' : ContMDiffAt 𝓘(ℝ,E × ℝ) IM ∞ f (j t) := by
      rw [modelWithCornersSelf_prod,←chartedSpaceSelf_prod]
      exact hc
    exact h'.contDiffAt
  have hEq (t : ℝ) : hw21RealTangentAction ψ x p t = H (fderiv ℝ f (j t)) := by
    have hi : HasFDerivAt (fun u : E => (u,t)) J 0 :=
      (hasFDerivAt_id (0:E)).prodMk (hasFDerivAt_const t (0:E))
    have h := ((hA t).differentiableAt (by simp)).hasFDerivAt.comp 0 hi
    have h' := hw21OriginalFixedElement_hasFDerivAt_zero ψ p (hw21RealLine x t) (hFix t)
    exact h'.fderiv.symm.trans h.fderiv
  have hj : ContDiff ℝ ∞ j := contDiff_const.prodMk contDiff_id
  have heq : hw21RealTangentAction ψ x p = fun t => H (fderiv ℝ f (j t)) := funext hEq
  rw [heq]
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have h := (hA t).fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have h' : ContDiffAt ℝ ∞ (fun t => fderiv ℝ f (j t)) t := h.comp t hj.contDiffAt
  exact H.contDiff.contDiffAt.comp t h'

theorem hw21RealTangentGenerator_evalJet (ψ : SmoothAction B T E M) (x : V) (p : M)
    (hp : p ∈ hw21SubgroupFix ψ (hw21RealClosureGroup x)) (u : E) :
    HasDerivAt (fun t => hw21RealTangentAction ψ x p t u) (hw21RealTangentGenerator ψ x p u) 0 :=
  (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp_hasDerivAt 0
    (((hw21RealTangentAction_smooth ψ x p hp).contDiffAt.differentiableAt (by simp)).hasDerivAt)

theorem hw21RealTangentGenerator_kernel_line (ψ : SmoothAction B T E M) (x : V) (p : M)
    (hp : p ∈ hw21SubgroupFix ψ (hw21RealClosureGroup x)) (u : E) :
    hw21RealTangentGenerator ψ x p u = 0 ↔ ∀ t : ℝ, hw21RealTangentAction ψ x p t u = u := by
  let R := hw21RealTangentAction ψ x p
  let f : ℝ → E := fun t => R t u
  have hf : ContDiff ℝ ∞ f := (hw21RealTangentAction_smooth ψ x p hp).clm_apply contDiff_const
  have h0 := hw21RealTangentGenerator_evalJet ψ x p hp u
  have hzero : f 0 = u := by simp [f,R,hw21RealTangentAction_zero]
  constructor
  · intro hh
    have hD (s : ℝ) : deriv f s = 0 := by
      have hL : HasDerivAt (fun t : ℝ => f (s+t)) (deriv f s) 0 := by
        have hs : HasDerivAt f (deriv f s) (s+0) := by
          rw [add_zero]
          exact (hf.contDiffAt.differentiableAt (by simp)).hasDerivAt
        have ht : HasDerivAt (fun t : ℝ => s+t) 1 0 :=
          (hasDerivAt_id (0:ℝ)).const_add s
        simpa only [one_smul,Function.comp_def] using hs.scomp 0 ht
      have hR : HasDerivAt (fun t => R s (f t)) 0 0 := by
        have h0f : HasDerivAt f (hw21RealTangentGenerator ψ x p u) 0 := h0
        rw [hh] at h0f
        have h : HasDerivAt ((R s) ∘ f) (R s 0) 0 :=
          (R s).hasFDerivAt.comp_hasDerivAt 0 h0f
        rw [map_zero] at h
        exact h
      have he : (fun t : ℝ => f (s+t)) = fun t => R s (f t) := by
        funext t
        change hw21RealTangentAction ψ x p (s+t) u =
          hw21RealTangentAction ψ x p s (hw21RealTangentAction ψ x p t u)
        rw [hw21RealTangentAction_add ψ x p hp s t]
        rfl
      exact hL.deriv.symm.trans ((congrArg (fun q : ℝ → E => deriv q 0) he).trans hR.deriv)
    intro t
    exact (is_const_of_deriv_eq_zero (hf.differentiable (by simp)) hD t 0).trans hzero
  · intro h
    exact h0.deriv.symm.trans ((congrArg (fun q : ℝ → E => deriv q 0) (funext h)).trans
      (hasDerivAt_const (0:ℝ) u).deriv)

variable [T2Space M]

theorem hw21RealTangentGenerator_kernel (ψ : SmoothAction B T E M) (x : V) (p : M)
    (hp : p ∈ hw21SubgroupFix ψ (hw21RealClosureGroup x)) :
    (hw21RealTangentGenerator ψ x p).ker = hw21SubgroupFixedTangent ψ (hw21RealClosureGroup x) p := by
  have hP : p ∈ hw21SubgroupFix ψ (hw21RealLineGroup x) := by
    have he := hw21SubgroupFix_closure ψ (hw21RealLineGroup x)
    exact he ▸ hp
  ext u
  change hw21RealTangentGenerator ψ x p u = 0 ↔
    u ∈ hw21SubgroupFixedTangent ψ (hw21RealClosureGroup x) p
  rw [hw21RealTangentGenerator_kernel_line ψ x p hp u, hw21RealClosureGroup,
    hw21SubgroupFixedTangent_closure ψ _ p hP]
  constructor
  · intro h g
    obtain ⟨t,ht⟩ := g.property
    change (mfderiv IM IM (ψ.action g.val) p : OP) u = u
    rw [←ht]
    exact h t
  · intro h t
    exact h ⟨hw21RealLine x t,mem_range_self t⟩

#print axioms hw21RealTangentAction_smooth
#print axioms hw21RealTangentGenerator_evalJet
#print axioms hw21RealTangentGenerator_kernel
end CannasHarness.Smooth.Ch27HW21RealHessian
