import CannasHarness.CodexAIGCChapter05BilliardAnnulusSmooth

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter

namespace CannasHarness.Smooth.Ch05Billiard

local notation "Iφ" => 𝓘(ℝ,Phase)

/-- Every member of the actual quotient atlas reads the globally defined
two-form as the same Euclidean signed area, not just the preferred chart. -/
theorem annulusAreaForm_in_annulusChart
    (L : ℝ) [Fact (0 < L)] (a : ℝ) (q : Phase) (hq : q ∈ (annulusChart L a).target) :
    (Form.pullback (annulusChart L a).symm (annulusAreaForm L)) q = generatingCoordinateOmega ℝ := by
  let e := annulusChart L a
  let b := annulusChartCut L (e.symm q)
  have hs : q ∈ (e.symm.trans (annulusChart L b)).source :=
    ⟨hq,mem_annulusChartCut L (e.symm q)⟩
  have hD := annulusChart_transition_hasFDerivAt L a b q hs
  have hcont := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hq)
  have hm : HasMFDerivAt Iφ Iφ e.symm q (ContinuousLinearMap.id ℝ Phase) := by
    refine ⟨hcont,?_⟩
    change HasFDerivWithinAt (e.symm.trans (annulusChart L b) : Phase → Phase)
      (ContinuousLinearMap.id ℝ Phase) (range Iφ) q
    exact hD.hasFDerivWithinAt
  change (generatingCoordinateOmega ℝ).compContinuousLinearMap (mfderiv Iφ Iφ e.symm q) =
    generatingCoordinateOmega ℝ
  rw [hm.mfderiv]
  exact ContinuousAlternatingMap.ext fun _ ↦ rfl

theorem annulusAreaForm_smooth (L : ℝ) [Fact (0 < L)] : (annulusAreaForm L).IsSmooth := by
  intro p
  apply ContDiffOn.congr contDiff_const.contDiffOn
  intro q hq
  exact annulusAreaForm_in_annulusChart L (annulusChartCut L p) q hq

theorem annulusAreaForm_closed (L : ℝ) [Fact (0 < L)] : (annulusAreaForm L).IsClosed := by
  intro p q hq
  erw [extDerivWithin_congr' (ω₂ := fun _ ↦ generatingCoordinateOmega ℝ)
      (fun r hr ↦ annulusAreaForm_in_annulusChart L (annulusChartCut L p) r hr) hq]
  apply ContinuousAlternatingMap.ext
  intro w
  simp [extDerivWithin,ContinuousAlternatingMap.alternatizeUncurryFin_apply]

theorem annulusAreaForm_nondegenerate
    (L : ℝ) [Fact (0 < L)] (p : BilliardAnnulus L) (u : TangentSpace Iφ p)
    (h : ∀ v : TangentSpace Iφ p, (annulusAreaForm L p) ![u,v] = 0) : u = 0 := by
  let a : Phase := (0,ContinuousLinearMap.id ℝ ℝ)
  let b : Phase := (1,0)
  have h₁ := h a
  have h₂ := h b
  change generatingCoordinateOmega ℝ ![u,a] = 0 at h₁
  change generatingCoordinateOmega ℝ ![u,b] = 0 at h₂
  rw [coordinateOmega_eval_real] at h₁ h₂
  have hu₁ : u.1 = 0 := by simpa [a] using h₁
  have hu₂ : u.2 1 = 0 := by simpa [b] using h₂
  refine Prod.ext hu₁ ?_
  apply ContinuousLinearMap.ext
  intro t
  change u.2 t = 0
  rw [realCovector_apply,hu₂,mul_zero]

def phaseFiberFlip (q : Phase) : Phase := (q.1,-q.2)

theorem contDiff_phaseFiberFlip : ContDiff ℝ ∞ phaseFiberFlip :=
  contDiff_fst.prodMk contDiff_snd.neg

theorem annulusFlip_continuous (L : ℝ) : Continuous (annulusFlip L) := by
  have h : Continuous (fun a : BilliardAnnulus L ↦ -a.2.val) :=
    (continuous_subtype_val.comp continuous_snd).neg
  exact continuous_fst.prodMk (h.subtype_mk (fun a ↦ (annulusFlip L a).2.property))

theorem annulusFlip_contMDiff (L : ℝ) [Fact (0 < L)] :
    ContMDiff Iφ Iφ ∞ (annulusFlip L) := by
  intro a
  let e := chartAt Phase a
  have ha : a ∈ e.source := mem_chart_source _ _
  have htarget : chartAt Phase (annulusFlip L a) = e := rfl
  have hG : (e ∘ annulusFlip L ∘ e.symm) =ᶠ[𝓝 (e a)] phaseFiberFlip := by
    have hN : ∀ᶠ q in 𝓝 (e a), q ∈ e.target := e.open_target.mem_nhds (e.map_source ha)
    filter_upwards [hN] with q hq
    have he : e (e.symm q) = q := e.right_inv hq
    have hh : e (annulusFlip L (e.symm q)) = phaseFiberFlip (e (e.symm q)) := rfl
    exact hh.trans (congrArg phaseFiberFlip he)
  refine contMDiffAt_iff.mpr ⟨(annulusFlip_continuous L).continuousAt,?_⟩
  change ContDiffWithinAt ℝ ∞
    ((chartAt Phase (annulusFlip L a)) ∘ annulusFlip L ∘ e.symm) (range Iφ) (e a)
  rw [htarget]
  exact (contDiff_phaseFiberFlip.contDiffAt.congr_of_eventuallyEq hG).contDiffWithinAt

abbrev StrictScalarSpeed := {v : ℝ // |v| < 1}

/-- Evaluation at 1 is the true continuous identification of the
non-grazing covector line and the open interval of scalar speeds. -/
def strictCovectorSpeedHomeomorph : StrictCovector ≃ₜ StrictScalarSpeed where
  toFun p := ⟨p.val 1,p.property⟩
  invFun v := ⟨(phasePoint 0 v.val).2,by simpa [phasePoint] using v.property⟩
  left_inv p := Subtype.ext (congrArg Prod.snd (phasePoint_base (0,p.val)))
  right_inv v := Subtype.ext (annulusPoint_speed 1 0 v.val v.property)
  continuous_toFun := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp
    continuous_subtype_val).subtype_mk fun p ↦ p.property
  continuous_invFun := (continuous_subtype_val.smul
    (continuous_const : Continuous fun _ : StrictScalarSpeed ↦ ContinuousLinearMap.id ℝ ℝ)).subtype_mk
      fun v ↦ by simpa [phasePoint] using v.property

/-- The underlying annulus is literally homeomorphic to the unit-period
additive circle times the open scalar speed interval of the textbook. -/
def annulusHomeomorph_unitPeriod (L : ℝ) [Fact (0 < L)] :
    BilliardAnnulus L ≃ₜ (AddCircle (1 : ℝ) × StrictScalarSpeed) :=
  (AddCircle.homeomorphAddCircle L 1 (ne_of_gt (Fact.out : 0 < L)) one_ne_zero).prodCongr
    strictCovectorSpeedHomeomorph

/-- Global smooth invertible return on the actual quotient annulus.
Its inverse is the geometrically proved J ∘ F ∘ J. -/
def annulusReturnDiffeomorph {L : ℝ} [Fact (0 < L)] {K : Set Plane} {χ : ℝ → Plane}
    (H : PeriodicUnitBoundary L K χ) (hK : IsCompact K) (hcv : StrictConvex ℝ K) :
    BilliardAnnulus L ≃ₘ⟮Iφ,Iφ⟯ BilliardAnnulus L where
  toEquiv := annulusReturnEquiv H hK hcv
  contMDiff_toFun := annulusReturn_contMDiff H hK hcv
  contMDiff_invFun := (annulusFlip_contMDiff L).comp
    ((annulusReturn_contMDiff H hK hcv).comp (annulusFlip_contMDiff L))

theorem annulusReturnDiffeomorph_inverse {L : ℝ} [Fact (0 < L)] {K : Set Plane} {χ : ℝ → Plane}
    (H : PeriodicUnitBoundary L K χ) (hK : IsCompact K) (hcv : StrictConvex ℝ K)
    (q : BilliardAnnulus L) :
    (annulusReturnDiffeomorph H hK hcv).symm q =
      annulusFlip L (annulusReturn H hK hcv (annulusFlip L q)) := rfl

theorem annulusReturnDiffeomorph_pullback_area {L : ℝ} [Fact (0 < L)]
    {K : Set Plane} {χ : ℝ → Plane}
    (H : PeriodicUnitBoundary L K χ) (hK : IsCompact K) (hcv : StrictConvex ℝ K) :
    Form.pullback (annulusReturnDiffeomorph H hK hcv) (annulusAreaForm L) = annulusAreaForm L :=
  annulusReturn_pullback_area H hK hcv

end CannasHarness.Smooth.Ch05Billiard
