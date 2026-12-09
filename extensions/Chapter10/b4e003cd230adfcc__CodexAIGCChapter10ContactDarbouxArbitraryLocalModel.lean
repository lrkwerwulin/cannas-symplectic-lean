import CannasHarness.CodexAIGCChapter10ContactDarbouxNormalizedModel
import CannasHarness.CodexAIGCChapter10ContactDarbouxLinearNormalFrame
import CannasHarness.CodexAIGCChapter10ContactDarbouxLocalCovectorGerm

/-!
# Genuine contact Darboux on an arbitrary real finite-dimensional local model

The true differential and covector are normalized by the actual
linear contact frame. A genuine smooth extension agrees locally
with the input, and the verified nonlinear Moser chart applies to
this normalized germ. This module delivers the positive covector
identity on an actual open neighborhood in any finite-dimensional
normed real vector space. The manifold atlas extraction is separate.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10ContactDarbouxArbitraryLocalModel

open CannasHarness.NativeMoserInverse (Dual)
open Ch10StandardContact Ch10ContactDarbouxVerticalIFT
open Ch10ContactMoserRankOne Ch10ContactMoserCenteredInterpolation
open Ch10ContactDarbouxLinearNormalFrame Ch10ContactDarbouxNormalizedModel
open Ch10ContactDarbouxLocalCovectorGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def affineFrame (n : ℕ) (p : E) (e : Model n ≃L[ℝ] E) :
    Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,Model n) E (Model n) ∞ where
  toFun y := e.symm (y-p)
  invFun x := e x+p
  left_inv y := by
    change e (e.symm (y-p))+p = y
    rw [e.apply_symm_apply,sub_add_cancel]
  right_inv x := by
    change e.symm (e x+p-p) = x
    rw [add_sub_cancel_right,e.symm_apply_apply]
  contMDiff_toFun := (e.symm.contDiff.comp (contDiff_id.sub (contDiff_const (c := p)))).contMDiff
  contMDiff_invFun := (e.contDiff.add (contDiff_const (c := p))).contMDiff

set_option maxHeartbeats 1000000 in
/-- The actual local covector on an arbitrary finite-dimensional
real model admits the centered printed Darboux coordinates, with
positive covector rescaling and a smooth inverse on the true range. -/
theorem local_covector_positive_darboux
    (a : E → Dual E) {U : Set E} (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U)
    (p : E) (hp : p ∈ U) (hc : RegularPair (a p) (dCoordinate a p)) :
    ∃ n : ℕ, Module.finrank ℝ E = 2*n+1 ∧
      ∃ g : OpenPartialHomeomorph E (Model n), p ∈ g.source ∧ g p = 0 ∧ g.source ⊆ U ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,Model n) ∞ g g.source ∧
        ContMDiffOn 𝓘(ℝ,Model n) 𝓘(ℝ,E) ∞ g.symm g.target ∧
        ∃ c : E → ℝ, ∀ y ∈ g.source, 0 < c y ∧ ∀ v : E,
          standardCovector n (g y) ((fderiv ℝ g y) v) = c y * a y v := by
  obtain ⟨n,hn,e,hA,hB⟩ := exists_linear_contact_normal_frame (a p) (dCoordinate a p) hc
  let φ : Model n → E := fun x ↦ e x+p
  let T := φ ⁻¹' U
  have hφ : ContDiff ℝ ∞ φ := e.contDiff.add contDiff_const
  have hφ0 : φ 0 = p := by
    change e 0+p = p
    rw [map_zero,zero_add]
  have hT : IsOpen T := hU.preimage hφ.continuous
  have h0T : (0 : Model n) ∈ T := by
    change φ 0 ∈ U
    rwa [hφ0]
  let J : Dual E →L[ℝ] Dual (Model n) :=
    (ContinuousLinearMap.compL ℝ (Model n) E ℝ).flip e.toContinuousLinearMap
  let b : Model n → Dual (Model n) := fun x ↦ J (a (φ x))
  have hJ (L : Dual E) (u : Model n) : J L u = L (e u) := rfl
  have hb : ContDiffOn ℝ ∞ b T :=
    J.contDiff.comp_contDiffOn (ha.comp hφ.contDiffOn (fun _ hx ↦ hx))
  have hb0 (u : Model n) : b 0 u = a p (e u) := by
    change J (a (φ 0)) u = _
    rw [hJ,hφ0]
  have hbA : b 0 = standardCovector n 0 :=
    ContinuousLinearMap.ext (fun u ↦ (hb0 u).trans (hA u))
  have hbFD (u v : Model n) : (fderiv ℝ b 0) u v = (fderiv ℝ a p) (e u) (e v) := by
    have hpAt := (ha.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hAt : HasFDerivAt a (fderiv ℝ a p) (φ 0) := hφ0.symm ▸ hpAt.hasFDerivAt
    have hφAt : HasFDerivAt φ e.toContinuousLinearMap 0 := e.hasFDerivAt.add_const p
    have hd := (J.hasFDerivAt.comp 0 (hAt.comp 0 hφAt)).fderiv
    have hh : fderiv ℝ b 0 =
        J.comp ((fderiv ℝ a p).comp e.toContinuousLinearMap) := hd
    rw [hh]
    rfl
  have hbDC (u v : Model n) :
      dCoordinate b 0 u v = dCoordinate a p (e u) (e v) := by
    change (fderiv ℝ b 0) u v-(fderiv ℝ b 0) v u =
      (fderiv ℝ a p) (e u) (e v)-(fderiv ℝ a p) (e v) (e u)
    rw [hbFD,hbFD]
  have hbB : dCoordinate b 0 = dCoordinate (standardCovector n) 0 := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact (hbDC u v).trans (hB u v)
  have hbReg : RegularPair (b 0) (dCoordinate b 0) := by
    refine ⟨?_,dCoordinate_skew b 0,?_⟩
    · intro hz
      apply hc.1
      apply ContinuousLinearMap.ext
      intro v
      obtain ⟨u,rfl⟩ := e.surjective v
      have he := (hb0 u).symm
      rw [hz,zero_apply] at he
      exact he
    · intro u hu hKer
      apply e.injective
      rw [map_zero]
      apply hc.2.2 (e u) ((hb0 u).symm.trans hu)
      intro v hv
      obtain ⟨w,rfl⟩ := e.surjective v
      exact (hbDC u w).symm.trans (hKer w ((hb0 w).trans hv))
  obtain ⟨P,hP,h0P,hPT,b',hb',hbb',hD,hExt⟩ :=
    exists_smooth_same_covector_germ hT h0T b hb
  have hV : b' 0 = b 0 := hbb' h0P
  have hB'Reg : RegularPair (b' 0) (dCoordinate b' 0) := by rwa [hV,hExt]
  obtain ⟨q,hq0,hqZ,hqP,hq,hqs,c,hc'⟩ :=
    normalized_model_positive_contact_chart n b' hb' 0 (hV.trans hbA) (hExt.trans hbB) hB'Reg hP h0P
  let Q : PartialDiffeomorph 𝓘(ℝ,Model n) 𝓘(ℝ,Model n) (Model n) (Model n) ∞ :=
    { toPartialEquiv := q.toPartialEquiv
      open_source := q.open_source
      open_target := q.open_target
      contMDiffOn_toFun := hq
      contMDiffOn_invFun := hqs }
  let t := affineFrame n p e
  let d := t.toPartialDiffeomorph.trans Q
  let g := d.toOpenPartialHomeomorph
  have hg : (g : E → Model n) = (q : Model n → Model n) ∘ t := rfl
  have ht0 : t p = 0 := by change e.symm (p-p) = 0; rw [sub_self,map_zero]
  have hpG : p ∈ g.source := by
    refine ⟨mem_univ _,?_⟩
    change t p ∈ q.source
    rwa [ht0]
  have hφt (y : E) : φ (t y) = y := t.left_inv y
  refine ⟨n,hn,g,hpG,?_,?_,d.contMDiffOn,d.contMDiffOn_invFun,fun y ↦ c (t y),?_⟩
  · rw [hg]
    exact (congrArg q ht0).trans hqZ
  · intro y hy
    have htY := hPT (hqP hy.2)
    change φ (t y) ∈ U at htY
    rwa [hφt y] at htY
  · intro y hy
    have hyQ : t y ∈ q.source := hy.2
    obtain ⟨hc0,hEq⟩ := hc' (t y) hyQ
    refine ⟨hc0,?_⟩
    intro v
    have htAt : HasFDerivAt t e.symm.toContinuousLinearMap y := by
      have hh := e.symm.hasFDerivAt.comp y
        (hasFDerivAt_sub_const p : HasFDerivAt (fun z : E ↦ z-p) (ContinuousLinearMap.id ℝ E) y)
      rw [ContinuousLinearMap.comp_id] at hh
      exact hh
    have hqAt := ((hq.contMDiffAt (q.open_source.mem_nhds hyQ)).contDiffAt.differentiableAt
      (by simp)).hasFDerivAt
    have hG : fderiv ℝ g y = (fderiv ℝ q (t y)).comp e.symm.toContinuousLinearMap := by
      rw [hg]
      exact (hqAt.comp y htAt).fderiv
    have hGv : g y = q (t y) := congrFun hg y
    rw [hGv,hG]
    have hqEq := hEq (e.symm v)
    change standardCovector n (q (t y)) ((fderiv ℝ q (t y)) (e.symm v)) =
      c (t y) * b' (t y) (e.symm v) at hqEq
    rw [hbb' (hqP hyQ)] at hqEq
    change _ = c (t y) * J (a (φ (t y))) (e.symm v) at hqEq
    rw [hJ,hφt,e.apply_symm_apply] at hqEq
    exact hqEq

end CannasHarness.Smooth.Ch10ContactDarbouxArbitraryLocalModel
