import CannasHarness.CodexAIGCChapter20BundleLegendreInverse
import CannasHarness.CodexAIGCUnnumbered20LegendreDualValue

/-! # Smoothness of the total dual Hamiltonian
Cannas da Silva §20.3, PDF 131:b001–b002, Hamiltonian smoothness component. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set Bundle Filter Topology

namespace CannasHarness.Smooth.Ch20Bundle

open Ch11ContactAnnihilator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.tangent 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,CotangentModel E)

/-- A smooth velocity assigned over the same base as its cotangent
argument gives a smooth actual evaluation pairing. -/
theorem cotangent_eval_contMDiff (g : CotangentBundle E M → TangentBundle I M)
    (hg : ContMDiff IC IT ∞ g) (hb : ∀ q, (g q).proj = q.proj) :
    ContMDiff IC 𝓘(ℝ,ℝ) ∞
      (fun q : CotangentBundle E M ↦ q.snd (show E from (g q).snd)) := by
  intro q
  let a := q.proj
  let T := trivializationAt E (TangentSpace I) a
  have hi : ContMDiffAt IC ((I : ModelWithCorners ℝ E E).prod 𝓘(ℝ,E →L[ℝ] ℝ)) ∞
      (fun r : CotangentBundle E M ↦ r) q := by
    rw [← modelWithCornersSelf_prod]
    exact contMDiffAt_id
  have hη : ContMDiffAt IC 𝓘(ℝ,E →L[ℝ] ℝ) ∞ (coordinateCovector a) q :=
    ((contMDiffAt_hom_bundle (fun r : CotangentBundle E M ↦ r)).mp hi).2
  have hν : ContMDiffAt IC I ∞ (fun r ↦ (T (g r)).2) q := by
    have hs := (contMDiffAt_totalSpace (f := g)).mp (hg q)
    simpa only [T, a, hb q] using hs.2
  apply (hη.clm_apply hν).congr_of_eventuallyEq
  have ha : a ∈ T.baseSet := mem_baseSet_trivializationAt _ _ _
  have hc : ContinuousAt (fun r : CotangentBundle E M ↦ r.proj) q :=
    (FiberBundle.continuous_proj (E →L[ℝ] ℝ) (CotangentFiber E M)).continuousAt
  filter_upwards [hc (T.open_baseSet.mem_nhds ha)] with r hr
  change r.proj ∈ T.baseSet at hr
  have hr' : (g r).proj ∈ T.baseSet := hb r ▸ hr
  have hv := T.continuousLinearMapAt_apply_of_mem ℝ hr' (g r).snd
  change r.snd (show E from (g r).snd) = coordinateCovector a r (T (g r)).2
  rw [← hv]
  unfold coordinateCovector ContinuousLinearMap.inCoordinates
  change r.snd (show E from (g r).snd) =
    (Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ r.proj
      (r.snd (T.symmL ℝ r.proj (T.continuousLinearMapAt ℝ (g r).proj (g r).snd)))
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  have he (p : M) (u : TangentSpace I p) (h : p ∈ T.baseSet) :
      (show E from T.symmL ℝ p (T.continuousLinearMapAt ℝ p u)) = u :=
    T.symmL_continuousLinearMapAt h u
  have hs : (show E from T.symmL ℝ r.proj
      (T.continuousLinearMapAt ℝ (g r).proj (g r).snd)) = (g r).snd := by
    rw [← hb r]
    exact he _ _ hr'
  exact (congrArg (fun v : E ↦ r.snd v) hs).symm

/-- The existing mechanics Hamiltonian is jointly smooth on the real
cotangent total space, with no extra regularity assumption on the dual
family. -/
theorem legendreHamiltonian_contMDiff [FiniteDimensional ℝ E]
    (F : TangentBundle I M → ℝ)
    (hF : ContMDiff IT 𝓘(ℝ,ℝ) ∞ F)
    (hfiber : ∀ p : M, Legendre.HessianPositive (fiberLagrangian F p))
    (hS : ∀ p : M, Legendre.stabilitySet (fiberLagrangian F p) = univ) :
    ContMDiff IC 𝓘(ℝ,ℝ) ∞ (legendreHamiltonian F) := by
  obtain ⟨e, he⟩ := bundleLegendre_exists_diffeomorph F hF hfiber hS
  let g : CotangentBundle E M → TangentBundle I M := e.symm
  have hg : ContMDiff IC IT ∞ g := e.symm.contMDiff
  have hright (q : CotangentBundle E M) : bundleLegendre F (g q) = q := by
    rw [← he]
    exact e.apply_symm_apply q
  have hb (q : CotangentBundle E M) : (g q).proj = q.proj :=
    congrArg (fun r : CotangentBundle E M ↦ r.proj) (hright q)
  have hformula : legendreHamiltonian F =
      fun q : CotangentBundle E M ↦ q.snd (show E from (g q).snd) - F (g q) := by
    funext q
    let f := fiberLagrangian F q.proj
    let ell : E →L[ℝ] ℝ := q.snd
    let v : E := (g q).snd
    have hm := congrArg (fun r : CotangentBundle E M ↦ (show E →L[ℝ] ℝ from r.snd)) (hright q)
    change Legendre.transform (fiberLagrangian F (g q).proj) v = ell at hm
    rw [hb q] at hm
    have hf : Legendre.HessianPositive f := hfiber _
    let k := Legendre.Ch20.linearPerturbation f ell
    have hk : Legendre.HessianPositive k :=
      (Legendre.Ch20.hessianPositive_linearPerturbation_iff f ell).2 hf
    have hcrit : fderiv ℝ k v = 0 := by
      change fderiv ℝ (fun w : E ↦ f w - ell w) v = 0
      rw [fderiv_fun_sub (hf.1.differentiable (by simp) v) ell.differentiableAt, ell.fderiv]
      exact sub_eq_zero.mpr hm
    have hmin : IsMinOn k univ v := by
      intro w _
      change k v ≤ k w
      by_cases hw : w = v
      · rw [hw]
      · exact (Legendre.hessianPositive_strict_minimum k hk v w hcrit hw).le
    have hval := Legendre.dualFunction_eq_neg_of_isMinOn f ell v hmin
    change Legendre.dualFunction f ell = ell v - F (g q)
    rw [hval, neg_sub]
    congr 1
    change F ⟨q.proj,v⟩ = F (g q)
    congr 1
    exact Bundle.TotalSpace.ext (hb q).symm (heq_of_eq (rfl : v = (g q).snd))
  rw [hformula]
  exact (cotangent_eval_contMDiff g hg hb).sub (hF.comp hg)

#print axioms legendreHamiltonian_contMDiff
#print axioms cotangent_eval_contMDiff
end CannasHarness.Smooth.Ch20Bundle
