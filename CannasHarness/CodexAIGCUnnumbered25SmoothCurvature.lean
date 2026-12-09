import CannasHarness.CodexAIGCUnnumbered25FlatModuli
import CannasHarness.CodexAIGCUnnumbered25CurvatureEquivariance
import CannasHarness.CodexAIGCUnnumbered15ChartNaturality
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-! §25.4, PDF167 b003: the literal smooth invariant curvature map,
with chart smoothness proved from the ordinary derivative of a genuine
smooth connection and of the principal action. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter

namespace CannasHarness.Smooth.Ch25Curvature

open Ch25ConnectionAffine Ch25GaugeAction Ch15ChartNaturality

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

def lieFormInChart {k : ℕ} (beta : LieValuedForm (E := E) (M := M) (D := D) k)
    (p : M) (y : E) : E [⋀^Fin k]→L[ℝ] D :=
  (beta ((chartAt E p).symm y)).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y)

def lieOneAsForm (A : LieValuedOneForm E M D) : LieValuedForm (E := E) (M := M) (D := D) 1 :=
  fun p => ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1) (A p)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem lieOneInChart_eval (A : LieValuedOneForm E M D) (p : M) (y : E) :
    lieFormInChart (lieOneAsForm A) p y =
      ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1) (A.inChart p y) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem lieFormInChart_transition {k : ℕ} (beta : LieValuedForm (E := E) (M := M) (D := D) k)
    (p q : M) (y : E) (hy : y ∈ (chartTransition (E := E) p q).source) :
    let t := chartTransition (E := E) p q
    lieFormInChart beta p y = (lieFormInChart beta q (t y)).compContinuousLinearMap
      (fderiv ℝ t y) := by
  dsimp only
  let t := chartTransition (E := E) p q
  have hys : (chartAt E p).symm y ∈ (chartAt E q).source :=
    ((chartTransition_source (E := E) p q) ▸ hy).2
  have hpoint : (chartAt E q).symm (t y) = (chartAt E p).symm y :=
    (chartAt E q).left_inv hys
  rw [chartTransition_fderiv p q y hy]
  let x := (chartAt E p).symm y
  let Dp : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y
  let Dq : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E q).symm (t y)
  let Aq : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E q) x
  change (beta x).compContinuousLinearMap Dp =
    ((beta ((chartAt E q).symm (t y))).compContinuousLinearMap Dq).compContinuousLinearMap
      (Aq.comp Dp)
  rw [congrArg beta hpoint]
  have hq : Dq.comp Aq = ContinuousLinearMap.id ℝ E := chartInverse_forwardDeriv q _ hys
  apply ContinuousAlternatingMap.ext
  intro v
  apply congrArg (fun args => beta x args)
  funext i
  exact (DFunLike.congr_fun hq (Dp (v i))).symm

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem lieOneInChart_smooth (A : LieValuedOneForm E M D)
    (hA : ∀ p : M, ContDiffOn ℝ ∞ (A.inChart p) (chartAt E p).target) (p : M) :
    ContDiffOn ℝ ∞ (lieFormInChart (lieOneAsForm A) p) (chartAt E p).target := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := D) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have heq : lieFormInChart (lieOneAsForm A) p = L ∘ A.inChart p := by
    funext y
    exact lieOneInChart_eval A p y
  rw [heq]
  exact L.contDiff.comp_contDiffOn (hA p)

theorem extDeriv_lieOne_transition (A : LieValuedOneForm E M D)
    (hA : ∀ p : M, ContDiffOn ℝ ∞ (A.inChart p) (chartAt E p).target)
    (p q : M) (y : E) (hy : y ∈ (chartTransition (E := E) p q).source) :
    let t := chartTransition (E := E) p q
    extDerivWithin (lieFormInChart (lieOneAsForm A) p) (chartAt E p).target y =
      (extDerivWithin (lieFormInChart (lieOneAsForm A) q) (chartAt E q).target (t y)).compContinuousLinearMap
        (fderiv ℝ t y) := by
  dsimp only
  let t := chartTransition (E := E) p q
  let forms := lieFormInChart (lieOneAsForm A)
  have hyp : y ∈ (chartAt E p).target :=
    ((chartTransition_source (E := E) p q) ▸ hy).1
  have hp : extDerivWithin (forms p) (chartAt E p).target y =
      extDerivWithin (forms p) t.source y := by
    simp only [extDerivWithin, fderivWithin_of_mem_nhds ((chartAt E p).open_target.mem_nhds hyp),
      fderivWithin_of_mem_nhds (t.open_source.mem_nhds hy)]
  have hv : MapsTo t t.source (chartAt E q).target := chartTransition_mapsTo p q
  have heq : EqOn (forms p)
      (fun z => (forms q (t z)).compContinuousLinearMap (fderivWithin ℝ t t.source z)) t.source := by
    intro z hz
    dsimp only
    rw [fderivWithin_of_mem_nhds (t.open_source.mem_nhds hz)]
    exact lieFormInChart_transition (lieOneAsForm A) p q z hz
  rw [hp, extDerivWithin_congr' heq hy]
  have h2 : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top)
  rw [extDerivWithin_pullback ((lieOneInChart_smooth A hA q).differentiableOn (by simp) _ (hv hy))
    (chartTransition_contDiffAt p q y hy).contDiffWithinAt h2
    t.open_source.uniqueDiffOn (subset_closure (t.open_source.interior_eq.symm ▸ hy)) hy hv,
    fderivWithin_of_mem_nhds (t.open_source.mem_nhds hy)]

theorem lieExteriorDerivative_inChart (A : LieValuedOneForm E M D)
    (hA : ∀ p : M, ContDiffOn ℝ ∞ (A.inChart p) (chartAt E p).target)
    (p : M) : EqOn (lieFormInChart (exteriorDerivative A) p)
      (extDerivWithin (lieFormInChart (lieOneAsForm A) p) (chartAt E p).target) (chartAt E p).target := by
  intro y hy
  let q := (chartAt E p).symm y
  have hyt : y ∈ (chartTransition (E := E) p q).source := by
    rw [chartTransition_source]
    exact ⟨hy, mem_chart_source E q⟩
  have hh := extDeriv_lieOne_transition A hA p q y hyt
  dsimp only at hh
  rw [hh, chartTransition_fderiv p q y hyt]
  rfl

theorem lieExteriorDerivative_smooth (A : LieValuedOneForm E M D)
    (hA : ∀ p : M, ContDiffOn ℝ ∞ (A.inChart p) (chartAt E p).target)
    (p : M) : ContDiffOn ℝ ∞ (lieFormInChart (exteriorDerivative A) p) (chartAt E p).target := by
  let s := (chartAt E p).target
  let L : (E →L[ℝ] E [⋀^Fin 1]→L[ℝ] D) →L[ℝ] E [⋀^Fin 2]→L[ℝ] D :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E D
  have hD : ContDiffOn ℝ ∞ (extDerivWithin (lieFormInChart (lieOneAsForm A) p) s) s :=
    L.contDiff.comp_contDiffOn
      ((lieOneInChart_smooth A hA p).fderivWithin (chartAt E p).open_target.uniqueDiffOn (by rw [ENat.coe_top_add_one]))
  exact hD.congr (lieExteriorDerivative_inChart A hA p)

/-- Coordinate matrix of the action in the Lie-algebra direction. -/
def fundamentalInChart (ψ : SmoothAction D G E M) (p : M) (y : E) : D →L[ℝ] E :=
  let e := chartAt E p
  let x := e.symm y
  (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e x).comp (fundamentalCLM ψ x)

/-- Smoothness of the action gives smooth dependence of its partial
derivative in the group argument, in the actual chart. -/
theorem fundamentalInChart_smooth (ψ : SmoothAction D G E M) (p : M) :
    ContDiffOn ℝ ∞ (fundamentalInChart ψ p) (chartAt E p).target := by
  let e := chartAt E p
  let c := chartAt D (1 : G)
  let x₀ := c 1
  let L₀ : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c (1 : G)
  let J : D →L[ℝ] D × E := (ContinuousLinearMap.inl ℝ D E).comp L₀
  let U : D × E → M := fun xy => ψ.action (c.symm xy.1) (e.symm xy.2)
  let K : D × E → E := fun xy => e (U xy)
  have h1 : (1 : G) ∈ c.source := mem_chart_source D 1
  have hx₀ : x₀ ∈ c.target := c.map_source h1
  have hu0 (y : E) : U (x₀,y) = e.symm y := by
    change ψ.action (c.symm (c 1)) (e.symm y) = e.symm y
    rw [c.left_inv h1, ψ.one]
  have hK (y : E) (hy : y ∈ e.target) : ContDiffAt ℝ ∞ K (x₀,y) := by
    have hci : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c.symm x₀ :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas 1) hx₀
    have hei : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm y :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy
    have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e (U (x₀,y)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
        (by rw [hu0]; exact e.map_target hy)
    have hfst : ContMDiffAt 𝓘(ℝ,D × E) 𝓘(ℝ,D) ∞ (Prod.fst : D × E → D) (x₀,y) :=
      (ContinuousLinearMap.fst ℝ D E).contDiff.contDiffAt.contMDiffAt
    have hsnd : ContMDiffAt 𝓘(ℝ,D × E) 𝓘(ℝ,E) ∞ (Prod.snd : D × E → E) (x₀,y) :=
      (ContinuousLinearMap.snd ℝ D E).contDiff.contDiffAt.contMDiffAt
    have hpair : ContMDiffAt 𝓘(ℝ,D × E) (𝓘(ℝ,D).prod 𝓘(ℝ,E)) ∞
        (fun xy : D × E => (c.symm xy.1, e.symm xy.2)) (x₀,y) :=
      (hci.comp (x₀,y) hfst).prodMk (hei.comp (x₀,y) hsnd)
    have ha : ContMDiffAt 𝓘(ℝ,D × E) 𝓘(ℝ,E) ∞ U (x₀,y) :=
      ψ.smooth.contMDiffAt.comp (x₀,y) hpair
    exact (he.comp (x₀,y) ha).contDiffAt
  have hK_eq (y : E) (hy : y ∈ e.target) :
      (fderiv ℝ K (x₀,y)).comp J = fundamentalInChart ψ p y := by
    let q := e.symm y
    let j : D → D × E := fun z => (ContinuousLinearMap.inl ℝ D E) z + (0,y)
    let i : G → D × E := j ∘ c
    let orb : G → M := fun g => ψ.action g q
    have hi1 : i 1 = (x₀,y) := by simp [i,j,x₀]
    have hce : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c 1 :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas 1) h1
    have hj' : ContDiff ℝ ∞ j := (ContinuousLinearMap.inl ℝ D E).contDiff.add contDiff_const
    have hj : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D × E) ∞ j (c 1) := hj'.contDiffAt.contMDiffAt
    have hi : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D × E) ∞ i 1 := hj.comp 1 hce
    have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e (orb 1) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
        (by change ψ.action 1 q ∈ e.source; rw [ψ.one]; exact e.map_target hy)
    have hEq : K ∘ i =ᶠ[𝓝 (1 : G)] (e ∘ orb) :=
      Filter.eventuallyEq_of_mem (c.open_source.mem_nhds h1) (fun g hg => by
        have hig : i g = (c g, y) := by simp [i,j]
        change K (i g) = e (orb g)
        rw [hig]
        change e (ψ.action (c.symm (c g)) q) = e (ψ.action g q)
        rw [c.left_inv hg])
    have hd := hEq.mfderiv_eq (I := 𝓘(ℝ,D)) (I' := 𝓘(ℝ,E))
    have hmK : ContMDiffAt 𝓘(ℝ,D × E) 𝓘(ℝ,E) ∞ K (i 1) := by
      rw [hi1]
      exact (hK y hy).contMDiffAt
    have hr := mfderiv_comp 1 (he.mdifferentiableAt (by simp))
      ((orbit_map_contMDiff ψ q).mdifferentiableAt (by simp))
    have hl := mfderiv_comp 1 (hmK.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
    have hd' := hl.symm.trans (hd.trans hr)
    have hDi : mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D × E) i (1 : G) = J := by
      unfold i
      rw [mfderiv_comp (f := (c : G → D)) 1 (hj.mdifferentiableAt (by simp))
        (hce.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      have hjder : fderiv ℝ j (c 1) = ContinuousLinearMap.inl ℝ D E :=
        ((ContinuousLinearMap.inl ℝ D E).hasFDerivAt.add_const (0,y)).fderiv
      rw [hjder]
      rfl
    rw [hDi, hi1, mfderiv_eq_fderiv] at hd'
    have hOrb1 : orb 1 = q := ψ.one q
    rw [hOrb1] at hd'
    exact hd'
  intro y hy
  have hKd : ContDiffAt ℝ ∞ (fderiv ℝ K) (x₀,y) := (hK y hy).fderiv_right (by simp)
  have hPair : ContDiffAt ℝ ∞ (fun z : E => (x₀,z)) y :=
    contDiffAt_const.prodMk contDiffAt_id
  have hcomp : ContDiffAt ℝ ∞ (fun z : E => (fderiv ℝ K (x₀,z)).comp J) y :=
    (hKd.comp y hPair).clm_comp contDiffAt_const
  refine hcomp.contDiffWithinAt.congr_of_eventuallyEq ?_ (hK_eq y hy).symm
  apply Filter.EventuallyEq.filter_mono _ nhdsWithin_le_nhds
  filter_upwards [e.open_target.mem_nhds hy] with z hz
  exact (hK_eq z hz).symm

/-- Normalized alternatization gives a bounded linear retraction from
continuous bilinear maps onto continuous alternating two-forms. -/
def alternatizationTwoCLM :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) D →L[ℝ] E [⋀^Fin 2]→L[ℝ] D :=
  ({ toFun := ContinuousMultilinearMap.alternatization
     map_add' := map_add _
     map_smul' := by
       intro r f
       apply ContinuousAlternatingMap.ext
       intro v
       change ContinuousMultilinearMap.alternatization (r • f) v =
         r • ContinuousMultilinearMap.alternatization f v
       simp only [ContinuousMultilinearMap.alternatization_apply_apply,
        ContinuousMultilinearMap.smul_apply, Finset.smul_sum]
       apply Finset.sum_congr rfl
       intro sigma _
       exact smul_comm (Equiv.Perm.sign sigma) r (f (v ∘ sigma)) } :
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) D →ₗ[ℝ] E [⋀^Fin 2]→L[ℝ] D).mkContinuous 2 (by
    intro f
    change ‖ContinuousMultilinearMap.alternatization f‖ ≤ 2 * ‖f‖
    rw [← ContinuousAlternatingMap.norm_toContinuousMultilinearMap,
      ContinuousMultilinearMap.alternatization_apply_toContinuousMultilinearMap]
    refine (norm_sum_le _ _).trans_eq ?_
    simp [norm_units_zsmul, ContinuousMultilinearMap.norm_domDomCongr, Fintype.card_perm])

theorem alternatizationTwoCLM_of_alternating (a : E [⋀^Fin 2]→L[ℝ] D) :
    alternatizationTwoCLM a.toContinuousMultilinearMap = (2 : ℝ) • a := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change (ContinuousMultilinearMap.alternatization a.toContinuousMultilinearMap).toAlternatingMap =
    ((2 : ℝ) • a).toAlternatingMap
  rw [ContinuousMultilinearMap.alternatization_apply_toAlternatingMap]
  have h := AlternatingMap.coe_alternatization a.toAlternatingMap
  change MultilinearMap.alternatization a.toContinuousMultilinearMap.toMultilinearMap = _ at h
  rw [h]
  ext v
  change (2 : ℕ) • a v = (2 : ℝ) • a v
  norm_num [two_smul]

/-- Smooth variable pullback of continuous alternating two-forms by linear maps. -/
theorem contDiffOn_alt_two_precompose {s : Set E}
    {a : E → E [⋀^Fin 2]→L[ℝ] D} {H : E → E →L[ℝ] E}
    (ha : ContDiffOn ℝ ∞ a s) (hH : ContDiffOn ℝ ∞ H s) :
    ContDiffOn ℝ ∞ (fun y => (a y).compContinuousLinearMap (H y)) s := by
  let C : (E [⋀^Fin 2]→L[ℝ] D) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) D :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  let ARG (y : E) : (Fin 2 → E →L[ℝ] E) ×
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) D := (fun _ => H y, C (a y))
  have hA : ContDiffOn ℝ ∞ ARG s :=
    (contDiffOn_pi.mpr fun _ => hH).prodMk (C.contDiff.comp_contDiffOn ha)
  let K (xy : (Fin 2 → E →L[ℝ] E) × ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) D) :=
    xy.2.compContinuousLinearMap xy.1
  have hK : ContDiff ℝ ∞ K := contDiff_iff_contDiffAt.mpr fun x =>
    (ContinuousMultilinearMap.cpolynomialAt_uncurry_compContinuousLinearMap (q := x)).contDiffAt
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) D →L[ℝ] E [⋀^Fin 2]→L[ℝ] D :=
    (2 : ℝ)⁻¹ • alternatizationTwoCLM
  have hn : ContDiffOn ℝ ∞ (L ∘ K ∘ ARG) s :=
    L.contDiff.comp_contDiffOn (hK.comp_contDiffOn hA)
  have hEq : L ∘ K ∘ ARG = fun y => (a y).compContinuousLinearMap (H y) := by
    funext y
    let b := (a y).compContinuousLinearMap (H y)
    change (2 : ℝ)⁻¹ • alternatizationTwoCLM b.toContinuousMultilinearMap = b
    rw [alternatizationTwoCLM_of_alternating, smul_smul]
    norm_num
  rwa [hEq] at hn

/-- Literal horizontal projection matrix in the chosen chart. -/
def horizontalInChart (ψ : SmoothAction D G E M) (A : LieValuedOneForm E M D)
    (p : M) (y : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (fundamentalInChart ψ p y).comp (A.inChart p y)

theorem horizontalInChart_smooth (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (p : M) :
    ContDiffOn ℝ ∞ (horizontalInChart ψ A.1 p) (chartAt E p).target := by
  exact contDiffOn_const.sub ((fundamentalInChart_smooth ψ p).clm_comp (A.2.smooth p))

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem horizontalInChart_comm (ψ : SmoothAction D G E M) (A : LieValuedOneForm E M D)
    (p : M) {y : E} (hy : y ∈ (chartAt E p).target) (v : E) :
    let x := (chartAt E p).symm y
    let di : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y
    horizontalProjection ψ A x (di v) = di (horizontalInChart ψ A p y v) := by
  let e := chartAt E p
  let x := e.symm y
  let di : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y
  let de : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e x
  have hleft : di.comp de = ContinuousLinearMap.id ℝ E := by
    have h := chartInverse_forwardDeriv p x (e.map_target hy)
    change (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e x)).comp de = _ at h
    rw [show e x = y from e.right_inv hy] at h
    exact h
  change horizontalProjection ψ A x (di v) = di (horizontalInChart ψ A p y v)
  rw [horizontalProjection_apply]
  change di v - (fundamentalCLM ψ x) (A x (di v)) =
    di (v - de ((fundamentalCLM ψ x) (A x (di v))))
  rw [di.map_sub]
  apply congrArg (fun z : E => di v - z)
  exact (DFunLike.congr_fun hleft ((fundamentalCLM ψ x) (A x (di v)))).symm

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem curvature_inChart (ψ : SmoothAction D G E M) (A : LieValuedOneForm E M D)
    (p : M) {y : E} (hy : y ∈ (chartAt E p).target) :
    lieFormInChart (curvature ψ A) p y =
      (lieFormInChart (exteriorDerivative A) p y).compContinuousLinearMap
        (horizontalInChart ψ A p y) := by
  let x := (chartAt E p).symm y
  let di : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y
  apply ContinuousAlternatingMap.ext
  intro v
  change exteriorDerivative A x (fun i => horizontalProjection ψ A x (di (v i))) =
    exteriorDerivative A x (fun i => di (horizontalInChart ψ A p y (v i)))
  apply congrArg (fun w => exteriorDerivative A x w)
  funext i
  exact horizontalInChart_comm ψ A p hy (v i)

theorem curvature_inChart_smooth (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (p : M) :
    ContDiffOn ℝ ∞ (lieFormInChart (curvature ψ A.1) p) (chartAt E p).target := by
  apply (contDiffOn_alt_two_precompose (lieExteriorDerivative_smooth A.1 A.2.smooth p)
    (horizontalInChart_smooth ψ A p)).congr
  intro y hy
  exact curvature_inChart ψ A.1 p hy

variable {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace F B]

/-- Smooth differential forms on the total space, horizontal and
Ad-equivariant under the actual structure-group action. -/
abbrev SmoothHorizontalAdEquivariantTwoForms (ψ : SmoothAction D G E M) (π : M → B) :=
  {beta : LieValuedForm (D := D) (E := E) (M := M) 2 //
    IsHorizontalAdEquivariant (F := F) ψ π beta ∧
    ∀ p : M, ContDiffOn ℝ ∞ (lieFormInChart beta p) (chartAt E p).target}

/-- The actual full smooth codomain of the curvature map in §25.4.
This is not a claim about a Hamiltonian structure on the space of connections. -/
def smoothCurvatureMap (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π) (A : ConnectionForms ψ) :
    SmoothHorizontalAdEquivariantTwoForms (F := F) ψ π :=
  ⟨curvatureMap ψ A, (curvatureMapInvariant ψ π hπ A).2, curvature_inChart_smooth ψ A⟩

#print axioms lieFormInChart_transition
#print axioms lieExteriorDerivative_inChart
#print axioms lieExteriorDerivative_smooth
#print axioms fundamentalInChart_smooth
#print axioms contDiffOn_alt_two_precompose
#print axioms horizontalInChart_smooth
#print axioms horizontalInChart_comm
#print axioms curvature_inChart
#print axioms curvature_inChart_smooth
#print axioms SmoothHorizontalAdEquivariantTwoForms
#print axioms smoothCurvatureMap

end CannasHarness.Smooth.Ch25Curvature
