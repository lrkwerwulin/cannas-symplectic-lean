import CannasHarness.Chapter22ActualHW17ConstantRankSplitVertical
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-! A genuine smooth product normalization of a constant-rank germ after
linear splitting of its derivative at the base. The graph of the original
map is constructed, not supplied. This is the Euclidean input for actual
locally immersed coadjoint orbits and their stabilizer fibers. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Topology ContDiff
open Set Filter Function
namespace CannasHarness.Smooth.Ch22HW17.ConstantRank

variable {K R Z : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ K] [FiniteDimensional ℝ R]

/-- The actual chart is `(k,r) ↦ (k,(F(k,r)).1)`, obtained from IFT, and
the second coordinate of the genuine map is constant on its vertical fibers. -/
theorem splitConstantRank_actualLocalGraph
    {F : K × R → R × Z} {O : Set (K × R)} {z₀ : K × R}
    (hO : IsOpen O) (hz : z₀ ∈ O) (hF : ContDiffOn ℝ ∞ F O)
    (hproj : (ContinuousLinearMap.fst ℝ R Z).comp (fderiv ℝ F z₀) =
      ContinuousLinearMap.snd ℝ K R)
    (hrank : ∀ z ∈ O, Module.finrank ℝ (LinearMap.range (fderiv ℝ F z).toLinearMap) =
      Module.finrank ℝ R) :
    ∃ e : OpenPartialHomeomorph (K × R) (K × R),
      (e : K × R → K × R) = (fun z => (z.1,(F z).1)) ∧ z₀ ∈ e.source ∧
      ContDiffAt ℝ ∞ e.symm (e z₀) ∧
      ∃ U : Set K, ∃ V : Set R, IsOpen U ∧ IsOpen V ∧ z₀.1 ∈ U ∧ (F z₀).1 ∈ V ∧
        U ×ˢ V ⊆ e.target ∧ MapsTo e.symm (U ×ˢ V) O ∧
        ContDiffOn ℝ ∞ e.symm (U ×ˢ V) ∧
        ∃ γ : R → Z, ContDiffOn ℝ ∞ γ V ∧
          ∀ w ∈ U ×ˢ V, F (e.symm w) = (w.2,γ w.2) := by
  let T : K × R → K × R := fun z => (z.1,(F z).1)
  let J := ContinuousLinearEquiv.refl ℝ (K × R)
  have hfAt (z : K × R) (hzo : z ∈ O) : ContDiffAt ℝ ∞ F z :=
    (hF z hzo).contDiffAt (hO.mem_nhds hzo)
  have hTAt (z : K × R) (hzo : z ∈ O) : ContDiffAt ℝ ∞ T z :=
    contDiffAt_fst.prodMk (hfAt z hzo).fst
  have hDF : HasFDerivAt (fun z => (F z).1) (ContinuousLinearMap.snd ℝ K R) z₀ := by
    have h := (ContinuousLinearMap.fst ℝ R Z).hasFDerivAt.comp z₀
      ((hfAt z₀ hz).differentiableAt (by simp)).hasFDerivAt
    rwa [hproj] at h
  have hDT : HasFDerivAt T (J : (K × R) →L[ℝ] K × R) z₀ :=
    (ContinuousLinearMap.fst ℝ K R).hasFDerivAt.prodMk hDF
  let e := (hTAt z₀ hz).toOpenPartialHomeomorph T hDT (by simp)
  let w₀ := T z₀
  have he : (e : K × R → K × R) = T := rfl
  have h₀ : z₀ ∈ e.source := (hTAt z₀ hz).mem_toOpenPartialHomeomorph_source hDT (by simp)
  have ht : w₀ ∈ e.target := (hTAt z₀ hz).image_mem_toOpenPartialHomeomorph_target hDT (by simp)
  have hψ₀ : e.symm w₀ = z₀ := e.left_inv h₀
  have hψ : ContDiffAt ℝ ∞ e.symm w₀ := (hTAt z₀ hz).to_localInverse hDT (by simp)
  have hpre : e.symm ⁻¹' O ∈ 𝓝 w₀ :=
    (e.continuousAt_symm ht) (hO.mem_nhds (show e.symm w₀ ∈ O from hψ₀.symm ▸ hz))
  have hψdiff : {w | DifferentiableAt ℝ e.symm w} ∈ 𝓝 w₀ := by
    have h1 : ContDiffAt ℝ 1 e.symm w₀ := hψ.of_le (by
      change ((1:ℕ∞):ℕ∞ω) ≤ ((⊤:ℕ∞):ℕ∞ω)
      exact WithTop.coe_le_coe.mpr le_top)
    exact (h1.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  let N := e.target ∩ (e.symm ⁻¹' O ∩ {w | DifferentiableAt ℝ e.symm w})
  have hN : N ∈ 𝓝 w₀ := inter_mem (e.open_target.mem_nhds ht) (inter_mem hpre hψdiff)
  obtain ⟨U₀,hU₀,V₀,hV₀,hRect₀⟩ := mem_nhds_prod_iff.mp hN
  obtain ⟨ε,hε,hUε⟩ := Metric.mem_nhds_iff.mp hU₀
  obtain ⟨δ,hδ,hVδ⟩ := Metric.mem_nhds_iff.mp hV₀
  let U := Metric.ball w₀.1 ε
  let V := Metric.ball w₀.2 δ
  have hU : IsOpen U := Metric.isOpen_ball
  have hV : IsOpen V := Metric.isOpen_ball
  have hxU : z₀.1 ∈ U := Metric.mem_ball_self hε
  have hxV : (F z₀).1 ∈ V := Metric.mem_ball_self hδ
  have hRect : U ×ˢ V ⊆ N := (prod_mono hUε hVδ).trans hRect₀
  have hTarget : U ×ˢ V ⊆ e.target := fun w hw => (hRect hw).1
  have hMaps : MapsTo e.symm (U ×ˢ V) O := fun w hw => (hRect hw).2.1
  let B : K × R → R × Z := F ∘ e.symm
  have hsplit (p : K × R) (hp : p ∈ U ×ˢ V) : (B p).1 = p.2 := by
    have h := e.right_inv (hTarget hp)
    change T (e.symm p) = p at h
    exact congrArg Prod.snd h
  have hdB (p : K × R) (hp : p ∈ U ×ˢ V) : DifferentiableAt ℝ B p :=
    ((hfAt _ (hMaps hp)).differentiableAt (by simp)).comp p (hRect hp).2.2
  have hrB (p : K × R) (hp : p ∈ U ×ˢ V) :
      Module.finrank ℝ (LinearMap.range (fderiv ℝ B p).toLinearMap) = Module.finrank ℝ R := by
    let x := e.symm p
    have hx : x ∈ e.source := e.map_target (hTarget hp)
    have ediff : DifferentiableAt ℝ e.symm p := (hRect hp).2.2
    have hxp : T x = p := e.right_inv (hTarget hp)
    have hTdiff : DifferentiableAt ℝ T x := (hTAt _ (hMaps hp)).differentiableAt (by simp)
    have hround : e.symm ∘ T =ᶠ[𝓝 x] id :=
      Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hx) fun y hy => e.left_inv hy
    have ediff' : DifferentiableAt ℝ e.symm (T x) := by rwa [hxp]
    have hdround := (ediff'.hasFDerivAt.comp x hTdiff.hasFDerivAt).fderiv
    rw [hround.fderiv_eq,fderiv_id,hxp] at hdround
    have surj : Function.Surjective (fderiv ℝ e.symm p) := by
      intro v
      exact ⟨fderiv ℝ T x v,congrArg (fun f : K × R →L[ℝ] K × R => f v) hdround.symm⟩
    have hdb := (((hfAt _ (hMaps hp)).differentiableAt (by simp)).hasFDerivAt.comp p
      ediff.hasFDerivAt).fderiv
    change fderiv ℝ B p = _ at hdb
    have hrange : LinearMap.range (fderiv ℝ B p).toLinearMap =
        LinearMap.range (fderiv ℝ F x).toLinearMap := by
      rw [hdb]
      ext v
      constructor
      · rintro ⟨a,ha⟩
        exact ⟨fderiv ℝ e.symm p a,ha⟩
      · rintro ⟨b,hb⟩
        obtain ⟨a,ha⟩ := surj b
        refine ⟨a,?_⟩
        change fderiv ℝ F x (fderiv ℝ e.symm p a) = v
        rw [ha]
        exact hb
    rw [hrange]
    exact hrank _ (hMaps hp)
  have hInv : ContDiffOn ℝ ∞ e.symm (U ×ˢ V) := by
    intro p hp
    let x := e.symm p
    have hpt := hTarget hp
    have hx : x ∈ e.source := e.map_target hpt
    have hxp : T x = p := e.right_inv hpt
    have eDiff : DifferentiableAt ℝ e.symm p := (hRect hp).2.2
    have tDiff : DifferentiableAt ℝ T x := (hTAt _ (hMaps hp)).differentiableAt (by simp)
    have eDiff' : DifferentiableAt ℝ e.symm (T x) := by rwa [hxp]
    have left : e.symm ∘ T =ᶠ[𝓝 x] id :=
      Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hx) fun y hy => e.left_inv hy
    have right : T ∘ e.symm =ᶠ[𝓝 p] id :=
      Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hpt) fun y hy => e.right_inv hy
    have hl := (eDiff'.hasFDerivAt.comp x tDiff.hasFDerivAt).fderiv
    have hr := (tDiff.hasFDerivAt.comp p eDiff.hasFDerivAt).fderiv
    rw [left.fderiv_eq,fderiv_id,hxp] at hl
    rw [right.fderiv_eq,fderiv_id] at hr
    let Jp := ContinuousLinearEquiv.equivOfInverse' (fderiv ℝ T x) (fderiv ℝ e.symm p) hr.symm hl.symm
    exact (e.contDiffAt_symm (f₀' := Jp) hpt tDiff.hasFDerivAt (hTAt x (hMaps hp))).contDiffWithinAt
  let γ : R → Z := fun r => (B (z₀.1,r)).2
  have hG : ContDiffOn ℝ ∞ γ V := by
    intro r hr
    have hp : (z₀.1,r) ∈ U ×ˢ V := ⟨hxU,hr⟩
    have hB : ContDiffAt ℝ ∞ B (z₀.1,r) :=
      (hfAt _ (hMaps hp)).comp (z₀.1,r) ((hInv _ hp).contDiffAt ((hU.prod hV).mem_nhds hp))
    have hi : ContDiffAt ℝ ∞ (fun q : R => (z₀.1,q)) r :=
      contDiffAt_const.prodMk contDiffAt_id
    exact (hB.snd.comp r hi).contDiffWithinAt
  refine ⟨e,he,h₀,hψ,U,V,hU,hV,hxU,hxV,hTarget,hMaps,hInv,γ,hG,?_⟩
  rintro ⟨x,r⟩ hp
  have hc := actualSplitConstantRank_constantOnVertical hU hV (convex_ball _ _)
    hsplit hdB hrB hp.2 hp.1 hxU
  change B (x,r) = (r,γ r)
  rw [hc]
  exact Prod.ext (hsplit (z₀.1,r) ⟨hxU,hp.2⟩) rfl

#print axioms splitConstantRank_actualLocalGraph
end CannasHarness.Smooth.Ch22HW17.ConstantRank
