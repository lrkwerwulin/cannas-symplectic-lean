import CannasHarness.CodexAIGCChapter05BilliardEmbeddedBoundary
import CannasHarness.CodexAIGCChapter05BilliardOutwardGraph

set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace Topology
open Set Filter

namespace CannasHarness.Smooth.Ch05Billiard

/-- A regular embedded periodic frontier gives its actual smooth tangent
graph at every unit-speed mark. The one-dimensional inverse function
theorem supplies the branch, while the compact embedded period circle
gives an ambient neighborhood in which that branch is all the frontier. -/
theorem embeddedBoundary_exists_localFrontierGraph
    {L : ℝ} {K : Set Plane} {χ : ℝ → Plane} (H : RegularPeriodicBoundary L K χ)
    (t : ℝ) (ht : ‖deriv χ t‖ = 1) :
    ∃ (g : ℝ → ℝ) (r : ℝ), 0 < r ∧ (∀ s ∈ Icc (-r) r, ContDiffAt ℝ ∞ g s) ∧
      g 0 = 0 ∧ HasDerivAt g 0 0 ∧ FrontierIsGraphAt K (χ t) (deriv χ t) g := by
  let p := χ t
  let a := deriv χ t
  let T := graphTangentCoordinate a
  let N := outwardDetNormal a
  let X := fun q : Plane ↦ T (q-p)
  let x := X ∘ χ
  have hx0 : x t = 0 := by change T (p-p) = 0; rw [sub_self,map_zero]
  have hX : Continuous X := T.continuous.comp (continuous_id.sub continuous_const)
  have hxSmooth : ContDiff ℝ ∞ x := T.contDiff.comp (H.smooth.sub contDiff_const)
  have hγ : HasDerivAt χ a t := (H.smooth.differentiable (by simp) t).hasDerivAt
  have hxD : HasDerivAt x 1 t := by
    have h := T.hasFDerivAt.comp_hasDerivAt t (hγ.sub_const p)
    change HasDerivAt x (T a) t at h
    rwa [graphTangentCoordinate_self a ht] at h
  have hxLin := hxD.hasFDerivAt_equiv one_ne_zero
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := hxSmooth.contDiffAt.toOpenPartialHomeomorph x hxLin hn
  have he (u : ℝ) : e u = x u := rfl
  have heS : t ∈ e.source := hxSmooth.contDiffAt.mem_toOpenPartialHomeomorph_source hxLin hn
  have heT : (0 : ℝ) ∈ e.target := by
    have h := e.map_source heS
    rwa [he t,hx0] at h
  have he0 : e.symm 0 = t := by
    have h := e.left_inv heS
    rwa [he t,hx0] at h
  have he' : (e : ℝ → ℝ) = x := funext he
  have hiD : HasDerivAt (e.symm : ℝ → ℝ) 1 0 := by
    have hAt : HasDerivAt (e : ℝ → ℝ) 1 (e.symm 0) := by rw [he',he0]; exact hxD
    simpa only [inv_one] using e.hasDerivAt_symm heT one_ne_zero hAt
  let g := fun s : ℝ ↦ N (χ (e.symm s)-p)
  have hg0 : g 0 = 0 := by change N (χ (e.symm 0)-p) = 0; rw [he0,sub_self,map_zero]
  have hgD : HasDerivAt g 0 0 := by
    have hγ' : HasDerivAt χ a (e.symm 0) := by rwa [he0]
    have hC := (hγ'.scomp 0 hiD).sub_const p
    have hN := N.hasFDerivAt.comp_hasDerivAt 0 hC
    change HasDerivAt g (N (1 • a)) 0 at hN
    rwa [one_smul,graphNormalCoordinate_tangent a] at hN
  let good := {u : ℝ | deriv x u ≠ 0}
  have hgood : IsOpen good :=
    isOpen_ne_fun (contDiff_infty_iff_deriv.mp hxSmooth).2.continuous continuous_const
  have hGoodO : IsOpen (e.target ∩ e.symm ⁻¹' good) := e.isOpen_inter_preimage_symm hgood
  have h0g : 0 ∈ e.target ∩ e.symm ⁻¹' good := by
    refine ⟨heT,?_⟩
    change deriv x (e.symm 0) ≠ 0
    rw [he0,hxD.deriv]
    exact one_ne_zero
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hGoodO 0 h0g
  let r := ε/2
  have hr : 0 < r := half_pos hε
  have hrGood : Icc (-r) r ⊆ e.target ∩ e.symm ⁻¹' good := by
    intro s hs
    apply hball
    rw [Real.ball_eq_Ioo,zero_sub,zero_add]
    have h₁ : -ε < s := by have hs₁ := hs.1; change -(ε/2) ≤ s at hs₁; linarith
    have h₂ : s < ε := by have hs₂ := hs.2; change s ≤ ε/2 at hs₂; linarith
    exact ⟨h₁,h₂⟩
  have hgs (s : ℝ) (hs : s ∈ Icc (-r) r) : ContDiffAt ℝ ∞ g s := by
    obtain ⟨hsT,hsG⟩ := hrGood hs
    have hdiff : HasDerivAt (e : ℝ → ℝ) (deriv x (e.symm s)) (e.symm s) := by
      rw [he']
      exact (hxSmooth.differentiable (by simp) _).hasDerivAt
    have hsm : ContDiffAt ℝ ∞ (e : ℝ → ℝ) (e.symm s) := by rw [he']; exact hxSmooth.contDiffAt
    have hinv := e.contDiffAt_symm_deriv (show deriv x (e.symm s) ≠ 0 from hsG) hsT hdiff hsm
    have hγs : ContDiffAt ℝ ∞ (fun u : ℝ ↦ χ (e.symm u)-p) s :=
      (H.smooth.contDiffAt.comp s hinv).sub contDiffAt_const
    exact N.contDiff.contDiffAt.comp s hγs
  obtain ⟨W,hW,hpW,hBranch⟩ := boundaryLift_exists_ambient_neighborhood H
    e.source e.open_source t heS
  let V := W ∩ X ⁻¹' e.target
  have hpV : p ∈ V := by
    refine ⟨hpW,?_⟩
    change X p ∈ e.target
    have hz : X p = 0 := by change T (p-p) = 0; rw [sub_self,map_zero]
    rwa [hz]
  have hV : IsOpen V := hW.inter (e.open_target.preimage hX)
  refine ⟨g,r,hr,hgs,hg0,hgD,⟨V,hV,hpV,?_⟩⟩
  intro q hq
  constructor
  · intro hqK
    obtain ⟨s,hs,rfl⟩ := hBranch q hq.1 hqK
    have hInv : e.symm (X (χ s)) = s := by
      change e.symm (x s) = s
      rw [← he s]
      exact e.left_inv hs
    change N (χ s-p) - N (χ (e.symm (X (χ s)))-p) = 0
    rw [hInv,sub_self]
  · intro hφ
    let s := e.symm (X q)
    have hEqX : X (χ s) = X q := by
      change x s = X q
      rw [← he s]
      exact e.right_inv hq.2
    have hEqN : N (q-p) = N (χ s-p) := sub_eq_zero.mp hφ
    have heq : q-p = χ s-p :=
      graphCoordinates_injective a ht hEqX.symm hEqN
    exact (sub_left_inj.mp heq).symm ▸ H.boundary s

end CannasHarness.Smooth.Ch05Billiard
