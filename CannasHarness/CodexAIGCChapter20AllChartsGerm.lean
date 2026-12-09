import CannasHarness.CodexAIGCChapter20EulerLagrangeTransition

/-! # Actual chart Lagrangian under change of coordinates
Cannas da Silva §20.3, Theorem 20.10, PDF 131:b004, change-of-chart
bridge for the all-compatible-charts reading. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter Set Bundle Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch20Bundle

open Variation.Ch19
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)
local notation "R" => 𝓘(ℝ,ℝ)

/-- Actual overlap in the model coordinates of the chosen compatible chart. -/
def chartOverlap (e : OpenPartialHomeomorph M E) (p : M) : Set E :=
  e.target ∩ e.symm ⁻¹' (chartAt E p).source

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem chartOverlap_nhds (e : OpenPartialHomeomorph M E) (p : M)
    {z : E} (hz : z ∈ chartOverlap e p) : chartOverlap e p ∈ nhds z := by
  have hT := e.open_target.mem_nhds hz.1
  have hs : ContinuousAt e.symm z := (e.continuousOn_symm z hz.1).continuousAt hT
  exact inter_mem hT (hs ((chartAt E p).open_source.mem_nhds hz.2))

/-- The genuine transition from the arbitrary compatible chart to the
native chart is smooth on the actual overlap. -/
theorem chartTransition_contDiffAt (e : OpenPartialHomeomorph M E) (p : M)
    (he : ContMDiffOn I I ∞ e.symm e.target) {z : E}
    (hz : z ∈ chartOverlap e p) :
    ContDiffAt ℝ ∞ (chartAt E p ∘ e.symm) z := by
  have hs := (he z hz.1).contMDiffAt (e.open_target.mem_nhds hz.1)
  have ht : ContMDiffAt I I ∞ (chartAt E p) (e.symm z) :=
    (contMDiffOn_chart («I» := 𝓘(ℝ,E)) (n := ∞) (x := p) _ hz.2).contMDiffAt
      ((chartAt E p).open_source.mem_nhds hz.2)
  exact (ht.comp z hs).contDiffAt

/-- The arbitrary-chart Lagrangian and the native-chart Lagrangian
agree under the actual tangent map of the transition, on the full
velocity fiber over the open overlap. -/
theorem lagrangianInChart_eq_transition (F : TangentBundle I M → ℝ)
    (e : OpenPartialHomeomorph M E) (p : M)
    (he : ContMDiffOn I I ∞ e.symm e.target) :
    EqOn (lagrangianInChart F e)
      (transitionLagrangian (chartAt E p ∘ e.symm) (chartLagrangian F p))
      (chartOverlap e p ×ˢ (univ : Set E)) := by
  rintro ⟨z,v⟩ hz
  let c := chartAt E p
  let q := e.symm z
  have hs : q ∈ c.source := hz.1.2
  have hq := c.left_inv hs
  have he' := ((he z hz.1.1).contMDiffAt (e.open_target.mem_nhds hz.1.1)).mdifferentiableAt (by simp)
  have hc : ContMDiffOn I I ∞ c c.source := contMDiffOn_chart
  have hc' := ((hc q hs).contMDiffAt (c.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp z hc' he'
  rw [mfderiv_eq_fderiv] at hd
  have hi := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (x := p)
    (show q ∈ (extChartAt I p).source from by rwa [extChartAt_source])
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    mfderivWithin_univ] at hi
  change F ⟨q, mfderiv I I e.symm z v⟩ =
    F ⟨c.symm (c q), mfderiv I I c.symm (c q) (fderiv ℝ (c ∘ e.symm) z v)⟩
  apply congrArg F
  refine Bundle.TotalSpace.ext hq.symm ?_
  apply heq_of_eq
  have hv := congrArg (fun L : E →L[ℝ] E ↦ L (mfderiv I I e.symm z v)) hi
  have hD := congrArg (fun L : E →L[ℝ] E ↦ L v) hd
  change (show E from mfderiv I I e.symm z v) =
    mfderiv I I c.symm (c q) (fderiv ℝ (c ∘ e.symm) z v)
  exact hv.symm.trans (congrArg (fun w : E ↦ (show E from mfderiv I I c.symm (c q) w)) hD.symm)

private theorem residual_lagrangianInChart_eq_transition (F : TangentBundle I M → ℝ)
    (e : OpenPartialHomeomorph M E) (p : M)
    (he : ContMDiffOn I I ∞ e.symm e.target)
    (x v : ℝ → E) (t : ℝ) (hx : ContinuousAt x t) (ht : x t ∈ chartOverlap e p)
    (u : E) :
    eulerResidual (lagrangianInChart F e) x v t u =
      eulerResidual (transitionLagrangian (chartAt E p ∘ e.symm) (chartLagrangian F p)) x v t u := by
  have hop := chartOverlap_nhds e p ht
  have heq := lagrangianInChart_eq_transition F e p he
  have hpos :
      (fun z ↦ lagrangianInChart F e (z,v t)) =ᶠ[nhds (x t)]
      (fun z ↦ transitionLagrangian (chartAt E p ∘ e.symm) (chartLagrangian F p) (z,v t)) := by
    filter_upwards [hop] with z hz
    exact heq ⟨hz, mem_univ _⟩
  have hvel :
      (fun s ↦ timeMomentum (lagrangianInChart F e) x v s u) =ᶠ[nhds t]
      (fun s ↦ timeMomentum (transitionLagrangian (chartAt E p ∘ e.symm) (chartLagrangian F p)) x v s u) := by
    filter_upwards [hx hop] with s hs
    have hh : (fun w ↦ lagrangianInChart F e (x s,w)) =
        (fun w ↦ transitionLagrangian (chartAt E p ∘ e.symm) (chartLagrangian F p) (x s,w)) :=
      funext fun w ↦ heq ⟨hs, mem_univ w⟩
    unfold timeMomentum
    rw [hh]
  unfold eulerResidual positionDerivative
  rw [hpos.fderiv_eq, hvel.deriv_eq]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem residual_eq_of_curve_germs (L : E × E → ℝ)
    {x y v w : ℝ → E} {t : ℝ}
    (hx : x =ᶠ[nhds t] y) (hv : v =ᶠ[nhds t] w) (u : E) :
    eulerResidual L x v t u = eulerResidual L y w t u := by
  have h : (fun s ↦ timeMomentum L x v s u) =ᶠ[nhds t] fun s ↦ timeMomentum L y w s u := by
    filter_upwards [hx,hv] with s hs ht
    unfold timeMomentum
    rw [hs,ht]
  unfold eulerResidual
  rw [hx.eq_of_nhds, hv.eq_of_nhds, h.deriv_eq]

/-- If the native-atlas equations hold, the same original curve solves
the E–L equations in any compatible chart, by the actual transition law. -/
theorem eulerLagrangeOnAllCharts_of_nativeAtlas
    (F : TangentBundle I M → ℝ) (γ : ℝ → M) {a b : ℝ}
    (hF : ContMDiff (I : ModelWithCorners ℝ E E).tangent R ∞ F)
    (hγ : ContMDiff R I ∞ γ)
    (h : EulerLagrangeOnNativeAtlas F γ a b) :
    ∀ (e : OpenPartialHomeomorph M E) (s r : ℝ),
      ContMDiffOn I I ∞ e e.source → ContMDiffOn I I ∞ e.symm e.target →
      a ≤ s → r ≤ b → s < r → MapsTo γ (Icc s r) e.source →
      Variation.EulerLagrangeOn (lagrangianInChart F e) (fun τ ↦ e (γ τ)) s r := by
  intro e s r hes hei has hrb hsr hU t ht u
  let p := γ t
  let c := chartAt E p
  let ψ := c ∘ e.symm
  let L := chartLagrangian F p
  let x := e ∘ γ
  let v := fun τ ↦ derivWithin x (Icc s r) τ
  let y := c ∘ γ
  have hgcont := (hγ t).continuousAt
  obtain ⟨l, k, hsl, hkr, htk, hUc⟩ :=
    exists_closed_interval_mapsTo_chart γ p ht hgcont (mem_chart_source E p)
  have hlk : l < k := htk.1.trans htk.2
  let w := fun τ ↦ derivWithin y (Icc l k) τ
  have hxm : ContDiffOn ℝ ∞ x (Icc s r) := (hes.comp hγ.contMDiffOn hU).contDiffOn
  have hym : ContDiffOn ℝ ∞ y (Icc l k) :=
    (contMDiffOn_chart.comp hγ.contMDiffOn hUc).contDiffOn
  have hne : Icc s r ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  have hnc : Icc l k ∈ nhds t := Icc_mem_nhds htk.1 htk.2
  have hxt : t ∈ Icc s r := ⟨ht.1.le, ht.2.le⟩
  have hyt : t ∈ Icc l k := ⟨htk.1.le, htk.2.le⟩
  have hov (τ : ℝ) (hτ : τ ∈ Icc s r) (hτ' : τ ∈ Icc l k) :
      x τ ∈ chartOverlap e p :=
    ⟨e.map_source (hU hτ), by
      change e.symm (e (γ τ)) ∈ c.source
      rw [e.left_inv (hU hτ)]
      exact hUc hτ'⟩
  have hy_eq (τ : ℝ) (hτ : τ ∈ Icc s r) : (ψ ∘ x) τ = y τ := by
    change c (e.symm (e (γ τ))) = c (γ τ)
    rw [e.left_inv (hU hτ)]
  have hy_ev : (ψ ∘ x) =ᶠ[nhds t] y := by
    filter_upwards [hne] with τ hτ
    exact hy_eq τ hτ
  let w' := fun τ ↦ fderiv ℝ ψ (x τ) (v τ)
  have hv_ev : w' =ᶠ[nhds t] w := by
    filter_upwards [isOpen_Ioo.mem_nhds ht, isOpen_Ioo.mem_nhds htk] with τ hτ hτ'
    have hτ₀ : τ ∈ Icc s r := ⟨hτ.1.le, hτ.2.le⟩
    have hτ₁ : τ ∈ Icc l k := ⟨hτ'.1.le, hτ'.2.le⟩
    have hne₀ : Icc s r ∈ nhds τ := Icc_mem_nhds hτ.1 hτ.2
    have hne₁ : Icc l k ∈ nhds τ := Icc_mem_nhds hτ'.1 hτ'.2
    have hψ := chartTransition_contDiffAt e p hei (hov τ hτ₀ hτ₁)
    have hdx : HasDerivAt x (v τ) τ := by
      rw [show v τ = deriv x τ from derivWithin_of_mem_nhds hne₀]
      exact ((hxm τ hτ₀).contDiffAt hne₀).differentiableAt (by simp) |>.hasDerivAt
    have he := ((hψ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ hdx).deriv
    have he' : (ψ ∘ x) =ᶠ[nhds τ] y := by
      filter_upwards [hne₀] with t' ht'
      exact hy_eq t' ht'
    rw [he'.deriv_eq] at he
    exact he.symm.trans (derivWithin_of_mem_nhds hne₁).symm
  have hD (τ : ℝ) (hτ : τ ∈ Icc l k) : (y τ,w τ) ∈ c.target ×ˢ (univ : Set E) :=
    ⟨c.map_source (hUc hτ), mem_univ _⟩
  have hOpen : IsOpen (c.target ×ˢ (univ : Set E)) := c.open_target.prod isOpen_univ
  have hL := chartLagrangian_contDiffOn F hF p
  have hLe : ∀ᶠ τ in nhds t, DifferentiableAt ℝ L ((ψ ∘ x) τ, w' τ) := by
    filter_upwards [hy_ev, hv_ev, hnc] with τ h₁ h₂ h₃
    rw [h₁,h₂]
    exact ((hL _ (hD τ h₃)).contDiffAt (hOpen.mem_nhds (hD τ h₃))).differentiableAt (by simp)
  have hw : ContDiffOn ℝ ∞ w (Icc l k) :=
    (hym.fderivWithin (m := ∞) (uniqueDiffOn_Icc hlk) (by simp)).clm_apply contDiffOn_const
  have hchart := ((chartLegendre_contDiffOn F hF p) _ (hD t hyt)).contDiffAt (hOpen.mem_nhds (hD t hyt))
  have hPair : ContDiffAt ℝ ∞ (fun τ ↦ (y τ,w τ)) t :=
    ((hym t hyt).contDiffAt hnc).prodMk ((hw t hyt).contDiffAt hnc)
  have hP : DifferentiableAt ℝ (timeMomentum L y w) t := by
    have hh := (contDiff_snd.contDiffAt.comp _ (hchart.comp t hPair)).differentiableAt (by simp)
    exact hh
  have hP' : timeMomentum L (ψ ∘ x) w' =ᶠ[nhds t] timeMomentum L y w := by
    filter_upwards [hy_ev,hv_ev] with τ h₁ h₂
    unfold timeMomentum
    rw [h₁,h₂]
  have hPm : DifferentiableAt ℝ (timeMomentum L (ψ ∘ x) w') t :=
    hP.congr_of_eventuallyEq hP'
  have hdX : HasDerivAt x (v t) t := by
    rw [show v t = deriv x t from derivWithin_of_mem_nhds hne]
    exact ((hxm t hxt).contDiffAt hne).differentiableAt (by simp) |>.hasDerivAt
  let hu' := fderiv ℝ ψ (x t) u
  have hEL := h p l k (has.trans hsl) (hkr.trans hrb) hlk hUc t htk hu'
  have hres : eulerResidual L y w t hu' = 0 := by
    change positionDerivative L (y t) (w t) hu' - deriv (fun τ ↦ timeMomentum L y w τ hu') t = 0
    rw [← derivWithin_of_mem_nhds hnc]
    exact sub_eq_zero.mpr hEL
  have hg := (residual_lagrangianInChart_eq_transition F e p hei x v t
    hdX.continuousAt (hov t hxt hyt) u).trans
    (eulerResidual_transition ψ L x v t u (chartTransition_contDiffAt e p hei (hov t hxt hyt))
      hdX hLe hPm)
  change eulerResidual (lagrangianInChart F e) x v t u = eulerResidual L (ψ ∘ x) w' t hu' at hg
  have hr0 := hg.trans ((residual_eq_of_curve_germs L hy_ev hv_ev hu').trans hres)
  change positionDerivative (lagrangianInChart F e) (x t) (v t) u -
    deriv (fun τ ↦ timeMomentum (lagrangianInChart F e) x v τ u) t = 0 at hr0
  rw [derivWithin_of_mem_nhds hne]
  exact sub_eq_zero.mp hr0

/-- Complete proof of the literal previously indexed Theorem 20.10. -/
theorem eulerLagrangeHamilton [FiniteDimensional ℝ E]
    (F : TangentBundle I M → ℝ) (γ : ℝ → M) (a b : ℝ) :
    eulerLagrangeHamiltonStatement F γ a b := by
  intro _ hF hγ hconv hstable
  constructor
  · intro h
    exact intrinsicHamiltonOn_of_eulerLagrangeOnAllCharts F γ hF hγ hconv hstable h
  · intro h
    exact eulerLagrangeOnAllCharts_of_nativeAtlas F γ hF hγ
      ((eulerLagrangeOnNativeAtlas_iff_intrinsicHamiltonOn F γ hF hγ.contMDiffOn hconv hstable).2 h)

#print axioms eulerLagrangeHamilton
#print axioms eulerLagrangeOnAllCharts_of_nativeAtlas
#print axioms residual_lagrangianInChart_eq_transition
#print axioms lagrangianInChart_eq_transition
#print axioms chartTransition_contDiffAt
end CannasHarness.Smooth.Ch20Bundle
