import CannasHarness.CodexAIGCChapter29NativeHirzebruchIntrinsicSymplectic
import CannasHarness.CodexAIGCChapter24NativeLocalBasicPullback

/-! Actual universal local representative identity for the same
intrinsic reduced form. Any smooth Euclidean-parameter family
in the literal level pulls the intrinsic form back to the
ambient one. The moving slice gauge and original basicness
verify this, not an assumed quotient tensor property. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch24FiniteSlice

namespace CannasHarness.Delzant.Ch29Hirzebruch

local notation "Iₚ" => 𝓘(ℝ,HirzPivotParams)
local notation "Iₜ" => 𝓘(ℝ,HirzLieModel)
local notation "Iₐ" => 𝓘(ℝ,HirzAmbient)
local notation "K[" c "]" => NativeRegularDiskChart.modelSpace c

private theorem hirzReduced_read_corrected (n : ℕ) (c : HirzReducedChart n)
    (z : HirzLevel n) (g : HirzTorus)
    (h : hirzScale n g z.val ∈ hirzGaugeCorrectable n c) :
    c.model.param (hirzReductionDiskRead n c (hirzClass n z)) =
      (hirzNativeAction n).action (c.model.gauge.move (hirzScale n g z.val) * g) z.val := by
  let L := hirzScale n g z.val
  let a := c.model.gauge.move L
  let t := hirzGaugeCorrected n c L
  have hv : t ∈ c.model.visible := h.2
  have hz : c.P (c.model.C.map t) = 0 := c.model.gauge.solves L h.1
  have hL : hirzNativeMoment n t = hirzNativeMoment n c.base.val := by
    rw [c.base.property]
    apply (hirzNativeMoment_zero_iff n t).2
    change hirzConstraint n (hirzScale n a (hirzScale n g z.val)) = 0
    rw [hirzConstraint_scale,hirzConstraint_scale,z.property]
  let u := c.model.read t
  have hu : u ∈ c.model.disk := hv.2
  have hp : c.model.param u = t := c.model.param_read t hv hL hz
  let w := hirzReductionDiskLevel n c ⟨u,hu⟩
  have hrel : hirzOrbitRel n w z := by
    apply (hirzOrbitRel_iff n _ _).2
    refine ⟨a*g,?_⟩
    change hirzScale n (a*g) z.val = c.model.param u
    rw [hirzScale_mul]
    exact hp.symm
  have hExt : hirzReductionDiskExtension n c u = hirzClass n z :=
    (hirzReductionDiskExtension_eq n c u hu).trans (Quotient.sound hrel)
  rw [← hExt,hirzReductionRead_extension n c u hu,hp]
  change hirzScale n a (hirzScale n g z.val) = hirzScale n (a*g) z.val
  rw [hirzScale_mul]

/-- The true reduction relation on all smooth upstairs families,
without installing an unrelated manifold on the level subtype. -/
theorem hirzIntrinsic_pullback_levelFamily
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (n : ℕ) (f : A → HirzLevel n)
    (hf : ContMDiff 𝓘(ℝ,A) Iₐ ∞ (fun v ↦ (f v).val)) :
    Form.pullback (E := A) (hirzClass n ∘ f) (hirzIntrinsicReducedForm n) =
      Form.pullback (E := A) (fun v ↦ (f v).val) hirzAmbientSymplectic.form := by
  let q := hirzClass n ∘ f
  have hq : ContMDiff 𝓘(ℝ,A) Iₚ ∞ q := hirzClass_contMDiff_of_ambient n f hf
  funext x
  obtain ⟨c,hc⟩ := hirzReductionCover_point n (q x)
  let v := hirzReductionDiskRead n c (q x)
  have hv : v ∈ c.model.disk := hirzReductionDiskRead_mem n c _ hc
  let w := hirzReductionDiskLevel n c ⟨v,hv⟩
  have hw : hirzClass n w = hirzClass n (f x) :=
    (hirzReductionDiskExtension_eq n c v hv).symm.trans
      (hirzReductionExtension_read n c (q x) hc)
  have hr : hirzOrbitRel n w (f x) := Quotient.exact hw
  obtain ⟨g,hg⟩ := (hirzOrbitRel_iff n _ _).1 hr
  let L : A → HirzAmbient := fun u ↦ hirzScale n g (f u).val
  have hL : ContMDiff 𝓘(ℝ,A) Iₐ ∞ L := by
    have he : L = (hirzScaleCLM n g) ∘ (fun u ↦ (f u).val) :=
      funext (fun u ↦ (hirzScaleCLM_apply n g (f u).val).symm)
    rw [he]
    exact (hirzScaleCLM n g).contDiff.contMDiff.comp hf
  have hx : L x ∈ hirzGaugeCorrectable n c := by
    change hirzScale n g (f x).val ∈ _
    rw [hg]
    exact hirzReductionDiskLevel_mem_correctable n c ⟨v,hv⟩
  let U := q ⁻¹' hirzReducedChartTarget n c ∩ L ⁻¹' hirzGaugeCorrectable n c
  have hU : IsOpen U :=
    ((hirzReducedChartTarget_open n c).preimage hq.continuous).inter
      ((hirzGaugeCorrectable_open n c).preimage hL.continuous)
  have hxU : x ∈ U := ⟨hc,hx⟩
  let m : A → HirzTorus := fun u ↦ c.model.gauge.move (L u) * g
  have hm : ContMDiffOn 𝓘(ℝ,A) Iₜ ∞ m U :=
    ((c.model.gauge.smooth_move).comp hL.contMDiffOn (fun _ hu ↦ hu.2.1)).mul
      contMDiff_const.contMDiffOn
  let R : A → K[c] := hirzReductionDiskRead n c ∘ q
  have hR : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,K[c]) ∞ R U :=
    (hirzReductionDiskRead_contMDiffOn n c).comp hq.contMDiffOn (fun _ hu ↦ hu.1)
  have hR' := (hR x hxU).contMDiffAt (hU.mem_nhds hxU)
  have hLev : ∀ u ∈ U, hirzNativeMoment n (f u).val = (0:HirzLieDual) :=
    fun u _ ↦ (hirzNativeMoment_zero_iff n (f u).val).2 (f u).property
  have hEq : EqOn (c.model.param ∘ R)
      (fun u ↦ (hirzNativeAction n).action (m u) (f u).val) U :=
    fun u hu ↦ hirzReduced_read_corrected n c (f u) g hu.2
  have hBasic := nativeLevel_basic_pullback_of_eqOn_move (hirzNative_isMomentMap n)
    (hirzNativeAction_symplectic n) 0 U hU (fun u ↦ (f u).val)
    (c.model.param ∘ R) m hf.contMDiffOn hm hLev hEq hxU
  let E := hirzReductionDiskExtension n c
  have hEq' : q =ᶠ[𝓝 x] E ∘ R := by
    filter_upwards [hU.mem_nhds hxU] with u hu
    exact (hirzReductionExtension_read n c (q u) hu.1).symm
  have hRx : R x ∈ c.model.disk := hv
  have hE := ((hirzReductionDiskExtension_contMDiffOn n c _ hRx).contMDiffAt
    (c.model.disk_open.mem_nhds hRx)).mdifferentiableAt (by simp)
  have hS := ((c.model.smooth_param _ hRx).contMDiffAt
    (c.model.disk_open.mem_nhds hRx)).mdifferentiableAt (by simp)
  have hLocal :
      Form.pullback (E := K[c]) E (hirzIntrinsicReducedForm n) (R x) =
        Form.pullback (E := K[c]) c.model.param hirzAmbientSymplectic.form (R x) := by
    rw [hirzIntrinsicReducedForm_pullback_disk n c _ hRx]
    change c.extendTwoCoefficients ((hirzNativeReducedFamily n).coefficients c) (R x) = _
    rw [c.extendTwoCoefficients_apply _ _ hRx]
    exact hirzNativeReducedFamily_coefficients n c ⟨R x,hRx⟩
  change Form.pullback (E := A) q (hirzIntrinsicReducedForm n) x = _
  calc
    _ = Form.pullback (E := A) (E ∘ R) (hirzIntrinsicReducedForm n) x := by
      unfold Form.pullback
      rw [hEq'.eq_of_nhds,hEq'.mfderiv_eq (I := 𝓘(ℝ,A)) (I' := Iₚ)]
    _ = Form.pullback (E := A) R (Form.pullback (E := K[c]) E (hirzIntrinsicReducedForm n)) x :=
      nativeForm_pullback_comp_at R E _ x (hR'.mdifferentiableAt (by simp)) hE
    _ = Form.pullback (E := A) R
        (Form.pullback (E := K[c]) c.model.param hirzAmbientSymplectic.form) x :=
      congrArg (fun v : K[c] [⋀^Fin 2]→L[ℝ] ℝ ↦
        v.compContinuousLinearMap (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,K[c]) R x)) hLocal
    _ = Form.pullback (E := A) (c.model.param ∘ R) hirzAmbientSymplectic.form x :=
      (nativeForm_pullback_comp_at R c.model.param _ x (hR'.mdifferentiableAt (by simp)) hS).symm
    _ = _ := hBasic

end CannasHarness.Delzant.Ch29Hirzebruch
