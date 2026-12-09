import CannasHarness.CodexAIGCChapter27PeriodOneTorusLieGroup
import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic

/-! Cannas §§27.2–27.3, p.171/PDF179:b002,b004, January 2006.
On the actual preferred atlas, freeness forces the infinitesimal orbit map
to be injective. The proof differentiates the actual translated
one-parameter paths and uses a fixed target chart and real mean value. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

open Set Filter ChartedSpace
open scoped Topology Manifold ContDiff

namespace CannasHarness.Smooth.Ch27TorusFreeOrbitDifferential

open Ch27TorusNativeOneParameter

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private theorem realCurve_isLocallyConstant_of_hasMFDerivAt_zero (f : ℝ → M)
    (h : ∀ t, HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) f t 0) : IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_exists_open f).mpr
  intro t
  have ht : f t ∈ (chartAt E (f t)).source := mem_chart_source E (f t)
  have hs : (chartAt E (f t)).source ∈ 𝓝 (f t) :=
    (chartAt E (f t)).open_source.mem_nhds ht
  obtain ⟨a,b,htab,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((h t).continuousAt.preimage_mem_nhds hs)
  let c := extChartAt 𝓘(ℝ,E) (f t)
  let F : ℝ → E := c ∘ f
  have hF (s : ℝ) (hs' : s ∈ Ioo a b) : HasFDerivAt F (0 : ℝ →L[ℝ] E) s := by
    have hc : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) c (f s) :=
      mdifferentiableAt_extChartAt (hab hs')
    have hd := HasMFDerivAt.comp s hc.hasMFDerivAt (h s)
    have hz : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) F s 0 := by
      change HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (c ∘ f) s 0
      apply hd.congr_mfderiv
      change (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c (f s)).comp
        (0 : ℝ →L[ℝ] E) = (0 : ℝ →L[ℝ] E)
      exact ContinuousLinearMap.comp_zero _
    exact hz.hasFDerivAt
  have hdiff : DifferentiableOn ℝ F (Ioo a b) :=
    fun s hs' ↦ (hF s hs').differentiableAt.differentiableWithinAt
  have hz : Set.EqOn (fderiv ℝ F) (0 : ℝ → (ℝ →L[ℝ] E)) (Ioo a b) := by
    intro s hs'
    change fderiv ℝ F s = (0 : ℝ →L[ℝ] E)
    exact (hF s hs').fderiv
  refine ⟨Ioo a b,isOpen_Ioo,htab,?_⟩
  intro s hs'
  have he : c (f s) = c (f t) :=
    isOpen_Ioo.is_const_of_fderiv_eq_zero isPreconnected_Ioo hdiff hz hs' htab
  exact (chartAt E (f t)).injOn (hab hs') ht ((𝓘(ℝ,E)).injective he)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- A genuine zero infinitesimal orbit direction gives a zero derivative
at every point of the corresponding real one-parameter orbit. -/
theorem periodOneTorusOrbit_path_hasMFDerivAt_zero {n : ℕ} :
    letI := periodOneTorusChartedSpace n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M) (p : M)
      (v : TorusVector n),
      (show TorusVector n →L[ℝ] E from
        mfderiv 𝓘(ℝ,TorusVector n) 𝓘(ℝ,E) (fun g ↦ ψ.action g p) 1) v = 0 →
      ∀ t : ℝ, HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E)
        (fun s ↦ ψ.action (periodOneTorusOneParameter v s) p) t 0 := by
  letI := periodOneTorusChartedSpace n
  intro ψ p v hv t
  let γ := periodOneTorusOneParameter v
  let O : PeriodOneGroup n → M := fun g ↦ ψ.action g p
  let f : ℝ → M := O ∘ γ
  let d : ℝ →L[ℝ] TorusVector n := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hpair : ContMDiff 𝓘(ℝ,TorusVector n)
      (𝓘(ℝ,TorusVector n).prod 𝓘(ℝ,E)) ∞ (fun g : PeriodOneGroup n ↦ (g,p)) :=
    contMDiff_id.prodMk contMDiff_const
  have hO : ContMDiff 𝓘(ℝ,TorusVector n) 𝓘(ℝ,E) ∞ O := ψ.smooth.comp hpair
  have hγ : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,TorusVector n) γ 0 d :=
    torusOneParameter_hasMFDerivAt v 0
  have hm : (show TorusVector n →L[ℝ] E from
      mfderiv 𝓘(ℝ,TorusVector n) 𝓘(ℝ,E) O (γ 0)) = mfderiv
        𝓘(ℝ,TorusVector n) 𝓘(ℝ,E) O 1 := by
    change (show TorusVector n →L[ℝ] E from mfderiv 𝓘(ℝ,TorusVector n)
      𝓘(ℝ,E) O (periodOneTorusOneParameter v 0)) = mfderiv 𝓘(ℝ,TorusVector n) 𝓘(ℝ,E) O 1
    rw [periodOneTorusOneParameter_zero]
  have hz : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) f 0 0 := by
    have hd := HasMFDerivAt.comp (0 : ℝ)
      ((hO.mdifferentiableAt (by simp)).hasMFDerivAt) hγ
    apply hd.congr_mfderiv
    change ((show TorusVector n →L[ℝ] E from
      mfderiv 𝓘(ℝ,TorusVector n) 𝓘(ℝ,E) O (γ 0)).comp d) = (0 : ℝ →L[ℝ] E)
    rw [hm]
    apply ContinuousLinearMap.ext
    intro s
    change (show TorusVector n →L[ℝ] E from
      mfderiv 𝓘(ℝ,TorusVector n) 𝓘(ℝ,E) O 1) (s • v) = (0 : E)
    rw [map_smul,hv,smul_zero]
  let sh : ℝ → ℝ := fun s ↦ s-t
  have hshift : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) sh t (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) t).sub_const t).hasMFDerivAt
  have hst : sh t = 0 := sub_self t
  have hfsh : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) f (sh t) 0 := hst ▸ hz
  have hc : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (f ∘ sh) t 0 := by
    have hcomp := HasMFDerivAt.comp t hfsh hshift
    apply hcomp.congr_mfderiv
    change (0 : ℝ →L[ℝ] E).comp (ContinuousLinearMap.id ℝ ℝ) = (0 : ℝ →L[ℝ] E)
    exact ContinuousLinearMap.zero_comp _
  let A : M → M := ψ.action (γ t)
  have hpair' : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,TorusVector n).prod 𝓘(ℝ,E)) ∞
      (fun x : M ↦ (γ t,x)) := contMDiff_const.prodMk contMDiff_id
  have hA : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ A := ψ.smooth.comp hpair'
  have hd : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (A ∘ (f ∘ sh)) t 0 := by
    have hcomp := HasMFDerivAt.comp t ((hA.mdifferentiableAt (by simp)).hasMFDerivAt) hc
    apply hcomp.congr_mfderiv
    change (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) A ((f ∘ sh) t)).comp
      (0 : ℝ →L[ℝ] E) = (0 : ℝ →L[ℝ] E)
    exact ContinuousLinearMap.comp_zero _
  have he : A ∘ (f ∘ sh) = f := by
    funext s
    change ψ.action (γ t) (ψ.action (γ (s-t)) p) = ψ.action (γ s) p
    rw [← ψ.mul]
    change ψ.action (periodOneTorusOneParameter v t * periodOneTorusOneParameter v (s-t)) p =
      ψ.action (periodOneTorusOneParameter v s) p
    rw [← periodOneTorusOneParameter_add,add_comm t,sub_add_cancel]
  rw [he] at hd
  exact hd

/-- The true orbit differential at the identity is injective at a
free point, in the exact preferred atlas of the actual period-one quotient. -/
theorem periodOneTorus_orbitDifferential_injective_of_free {n : ℕ} :
    letI := periodOneTorusChartedSpace n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M) (p : M),
      ψ.stabilizer p = ⊥ →
      Function.Injective (show TorusVector n →L[ℝ] E from
        mfderiv 𝓘(ℝ,TorusVector n) 𝓘(ℝ,E) (fun g ↦ ψ.action g p) 1) := by
  letI := periodOneTorusChartedSpace n
  intro ψ p hp
  let D : TorusVector n →L[ℝ] E :=
    mfderiv 𝓘(ℝ,TorusVector n) 𝓘(ℝ,E) (fun g ↦ ψ.action g p) 1
  have hz (v : TorusVector n) (hv : D v = 0) : v = 0 := by
    let γ := periodOneTorusOneParameter v
    let f : ℝ → M := fun s ↦ ψ.action (γ s) p
    have hd : ∀ t, HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) f t 0 :=
      periodOneTorusOrbit_path_hasMFDerivAt_zero ψ p v hv
    have hf : IsLocallyConstant f := realCurve_isLocallyConstant_of_hasMFDerivAt_zero f hd
    have h0 : f 0 = p := by
      change ψ.action (periodOneTorusOneParameter v 0) p = p
      rw [periodOneTorusOneParameter_zero,ψ.one]
    have hg : γ = fun _ : ℝ ↦ (1 : PeriodOneGroup n) := by
      funext t
      have hmem : γ t ∈ ψ.stabilizer p := (hf.apply_eq_of_preconnectedSpace t 0).trans h0
      exact (Subgroup.eq_bot_iff_forall (ψ.stabilizer p)).mp hp (γ t) hmem
    let d : ℝ →L[ℝ] TorusVector n := (ContinuousLinearMap.id ℝ ℝ).smulRight v
    have hγ : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,TorusVector n) γ 0 d :=
      torusOneParameter_hasMFDerivAt v 0
    have hm : (show ℝ →L[ℝ] TorusVector n from
        mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,TorusVector n) γ 0) = d := hγ.mfderiv
    have hm0 : (show ℝ →L[ℝ] TorusVector n from
        mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,TorusVector n) γ 0) = 0 := by
      rw [hg]
      exact (hasMFDerivAt_const (1 : PeriodOneGroup n) (0 : ℝ)).mfderiv
    have hone := congrArg (fun L : ℝ →L[ℝ] TorusVector n ↦ L 1) (hm.symm.trans hm0)
    change (1 : ℝ) • v = (0 : TorusVector n) at hone
    rwa [one_smul] at hone
  change Function.Injective D
  intro v w hvw
  have hsub : D (v-w) = 0 := by rw [map_sub,hvw,sub_self]
  exact sub_eq_zero.mp (hz (v-w) hsub)

end CannasHarness.Smooth.Ch27TorusFreeOrbitDifferential
