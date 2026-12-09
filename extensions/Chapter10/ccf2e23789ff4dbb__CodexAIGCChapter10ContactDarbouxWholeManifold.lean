import CannasHarness.CodexAIGCChapter10ContactDarbouxArbitraryLocalModel
import CannasHarness.CodexAIGCChapter10ContactDarbouxNativeAtlasCoordinates

/-!
# The book's general Contact Darboux theorem

This is the actual general manifold assembly of the strict native
local-model construction. The original defining one-form is taken
from the book's ContactStructure; the exact original exterior
derivative makes its coordinate pair regular at the base point.
The final chart pulls back the printed form to the same hyperplane
field; the smoothness of that actual pullback is checked on every
overlapping native atlas chart.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10ContactDarbouxWholeManifold

open CannasHarness.NativeMoserInverse (Dual)
open Ch10StandardContact Ch10ContactDarbouxGeneral Ch10ContactDarbouxVerticalIFT
open Ch10ContactDarbouxNativeAtlasCoordinates Ch10ContactDarbouxArbitraryLocalModel

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Evaluate the actual tensor pullback on a singleton tangent vector. -/
private theorem eval₁_pullback {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N]
    (f : M → N) (α : Form F N 1) (x : M) (v : E) :
    Form.eval₁ (Form.pullback (E := E) (F := F) f α) x v =
      Form.eval₁ α (f x) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x v) := by
  let D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x
  change ((α (f x)).compContinuousLinearMap D) ![v] = α (f x) ![D v]
  have hv : (D : E → F) ∘ (![v] : Fin 1 → E) = ![D v] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg (fun u : Fin 1 → F ↦ α (f x) u) hv

private def nativePartialChart (p : M) :
    PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M E ∞ := {
  toPartialEquiv := (chartAt E p).toPartialEquiv
  open_source := (chartAt E p).open_source
  open_target := (chartAt E p).open_target
  contMDiffOn_toFun := contMDiffOn_chart
  contMDiffOn_invFun := contMDiffOn_chart_symm }

omit [FiniteDimensional ℝ E] in
private theorem chartInverse_derivative_on_source (p : M) {x : M}
    (hx : x ∈ (chartAt E p).source) (v : E) :
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm (chartAt E p x))
      ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p) x) v) = v := by
  let e := chartAt E p
  let d := nativePartialChart (E := E) p
  have ht : e x ∈ e.target := e.map_source hx
  have hf := d.mdifferentiableAt (by simp) hx
  have hg := d.symm.mdifferentiableAt (by simp) ht
  have hC := mfderiv_comp x hg hf
  have he : ((e.symm : E → M) ∘ e) =ᶠ[𝓝 x] (id : M → M) := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  have hj : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) ((e.symm : E → M) ∘ e) x =
      ContinuousLinearMap.id ℝ E := by
    calc
      _ = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (id : M → M) x := he.mfderiv_eq
      _ = _ := mfderiv_id
  have hJ : ContinuousLinearMap.id ℝ E =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e x)).comp
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e x) := hj.symm.trans hC
  exact (congrArg (fun L : E →L[ℝ] E ↦ L v) hJ).symm

omit [FiniteDimensional ℝ E] in
/-- Smoothness of the true pulled-back coordinate one-form, checked
in every chart of the original manifold atlas. -/
theorem chartContactForm_isSmoothOn {n : ℕ} (g : OpenPartialHomeomorph M (Model n))
    (hg : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,Model n) ∞ g g.source) :
    Form.IsSmoothOn (chartContactForm (E := E) g) g.source := by
  intro r
  let e := chartAt E r
  let d := nativePartialChart (E := E) r
  let U := e.target ∩ e.symm ⁻¹' g.source
  let q : E → Model n := (g : M → Model n) ∘ e.symm
  have hU : IsOpen U := e.isOpen_inter_preimage_symm g.open_source
  have hq : ContDiffOn ℝ ∞ q U :=
    (hg.comp (d.contMDiffOn_invFun.mono inter_subset_left) fun _ hy ↦ hy.2).contDiffOn
  let ξ : E → Dual E := fun y ↦ (standardCovector n (q y)).comp (fderiv ℝ q y)
  have hξ : ContDiffOn ℝ ∞ ξ U :=
    ((standardCovector_contDiff n).comp_contDiffOn hq).clm_comp (hq.fderiv_of_isOpen hU (by simp))
  let J : Dual E →L[ℝ] Alt1 E := unbundleOne.symm.toContinuousLinearMap
  have hJ : ContDiffOn ℝ ∞ (fun y ↦ J (ξ y)) U := J.contDiff.comp_contDiffOn hξ
  refine hJ.congr ?_
  intro y hy
  have hy' : y ∈ e.target := hy.1
  have hgs := (hg.contMDiffAt (g.open_source.mem_nhds hy.2)).mdifferentiableAt (by simp)
  have heInv := d.symm.mdifferentiableAt (by simp) hy'
  have hC := mfderiv_comp y hgs heInv
  have hD : fderiv ℝ q y =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Model n) g (e.symm y)).comp
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y) := by
    rw [← mfderiv_eq_fderiv]
    exact hC
  apply unbundleOne.injective
  apply ContinuousLinearMap.ext
  intro v
  rw [unbundleOne_apply]
  have hJv : unbundleOne (J (ξ y)) v = ξ y v := by
    change unbundleOne (unbundleOne.symm (ξ y)) v = ξ y v
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [hJv]
  change Form.eval₁ (Form.inChart (chartContactForm g) r) y v =
    standardCovector n (q y) ((fderiv ℝ q y) v)
  rw [Form.inChart,chartContactForm,eval₁_pullback,eval₁_pullback,hD,covector_apply]
  rfl

set_option maxHeartbeats 1200000 in
/-- Original Theorem 10.4: actual centered smooth coordinates for any
real finite-dimensional contact manifold and its prescribed field. -/
theorem contactDarbouxGeneral_proved (H : ContactStructure E M) :
    contactDarbouxGeneralStatement H := by
  intro p
  obtain ⟨U,hU,hp,α,hα⟩ := H.locally_defined p
  let a := chartCovector α p
  let e := chartAt E p
  let d := nativePartialChart (E := E) p
  let T := e.target ∩ e.symm ⁻¹' U
  have hT : IsOpen T := e.isOpen_inter_preimage_symm hU
  have hpS : p ∈ e.source := mem_chart_source E p
  have hpT : e p ∈ T := ⟨e.map_source hpS,by change e.symm (e p) ∈ U; rwa [e.left_inv hpS]⟩
  have ha : ContDiffOn ℝ ∞ a T := chartCovector_contDiffOn α hα.1 p
  have hreg := chartCovector_regularPair H hU α hα p hp
  obtain ⟨n,hn,q,hq0,hqz,hqT,hq,hqs,c,hc⟩ :=
    local_covector_positive_darboux a hT ha (e p) hpT hreg
  let Q : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,Model n) E (Model n) ∞ := {
    toPartialEquiv := q.toPartialEquiv
    open_source := q.open_source
    open_target := q.open_target
    contMDiffOn_toFun := hq
    contMDiffOn_invFun := hqs }
  let z := d.trans Q
  let g := z.toOpenPartialHomeomorph
  have hg : (g : M → Model n) = (q : E → Model n) ∘ e := rfl
  have hgp : p ∈ g.source := ⟨hpS,hq0⟩
  have hg0 : g p = 0 := hqz
  refine ⟨n,hn,g,hgp,hg0,z.contMDiffOn,z.contMDiffOn_invFun,?_⟩
  refine ⟨chartContactForm_isSmoothOn (E := E) g z.contMDiffOn,?_⟩
  intro x hx
  have hxS : x ∈ e.source := hx.1
  have hxQ : e x ∈ q.source := hx.2
  have hxT : e x ∈ T := hqT hxQ
  have hxU : x ∈ U := by
    have hxU : e.symm (e x) ∈ U := hxT.2
    rwa [e.left_inv hxS] at hxU
  have hF := d.mdifferentiableAt (by simp) hxS
  have hG := Q.mdifferentiableAt (by simp) hxQ
  have hC := mfderiv_comp x hG hF
  have hD : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Model n) g x =
      (fderiv ℝ q (e x)).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e x) := by
    rw [hg,← mfderiv_eq_fderiv]
    exact hC
  have hEq (v : E) :
      Form.eval₁ (chartContactForm g) x v = c (e x) * Form.eval₁ α x v := by
    rw [chartContactForm,eval₁_pullback,hD,hg]
    have hc0 := (hc (e x) hxQ).2 ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e x) v)
    rw [covector_apply] at hc0
    change _ = c (e x) * unbundleOne (Form.inChart α p (e x))
      ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e x) v) at hc0
    rw [unbundleOne_apply] at hc0
    change _ = c (e x) * Form.eval₁ (Form.inChart α p) (e x)
      ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e x) v) at hc0
    rw [Form.inChart,eval₁_pullback,e.left_inv hxS] at hc0
    have hInv : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm (e x))
        ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e x) v) = v :=
      chartInverse_derivative_on_source (E := E) p hxS v
    exact hc0.trans (congrArg (fun w : E ↦ c (e x) * Form.eval₁ α x w) hInv)
  have hcN : c (e x) ≠ 0 := (hc (e x) hxQ).1.ne'
  refine ⟨?_,?_⟩
  · intro hz
    apply (hα.2 x hxU).1
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : v = ![v 0] := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    rw [hv]
    have he := hEq (v 0)
    change (chartContactForm g x) ![v 0] = c (e x) * α x ![v 0] at he
    rw [hz] at he
    have hzero : (0 : ℝ) = c (e x) * α x ![v 0] := he
    exact (mul_eq_zero.mp hzero.symm).resolve_left hcN
  · intro v
    rw [(hα.2 x hxU).2 v,hEq v]
    exact ⟨fun h ↦ by rw [h,mul_zero],fun h ↦ (mul_eq_zero.mp h).resolve_left hcN⟩

end CannasHarness.Smooth.Ch10ContactDarbouxWholeManifold
