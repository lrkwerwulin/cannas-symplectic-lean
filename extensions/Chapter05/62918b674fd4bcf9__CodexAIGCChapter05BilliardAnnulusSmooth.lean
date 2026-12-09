import CannasHarness.CodexAIGCChapter05BilliardAnnulusAtlas
import Mathlib.Geometry.Manifold.Diffeomorph

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter

namespace CannasHarness.Smooth.Ch05Billiard

local notation "Iφ" => 𝓘(ℝ,Phase)

theorem annulusQuotient_of_phasePoint {L : ℝ} {q : Phase} (hq : q ∈ phaseStrip)
    {x v : ℝ} (he : q = phasePoint x v) (hv : |v| < 1) :
    annulusQuotient L q hq = annulusPoint L x v hv := by
  subst q
  rfl

theorem annulusReturn_agrees_localPhase {L : ℝ} {K : Set Plane} {χ : ℝ → Plane}
    (H : PeriodicUnitBoundary L K χ) (hK : IsCompact K) (hcv : StrictConvex ℝ K)
    (P : OpenPartialHomeomorph Phase Phase) (hS : P.source ⊆ phaseStrip)
    (hT : P.target ⊆ phaseStrip)
    (hM : ∀ q ∈ P.source, ∃ (a s : ℝ) (J : BilliardImpact K χ a s),
      q = phasePoint a s ∧
        P q = phasePoint J.arrivalParam (incomingSpeed χ (a,J.arrivalParam))) :
    ∀ q (hq : q ∈ P.source),
      annulusReturn H hK hcv (annulusQuotient L q (hS hq)) =
        annulusQuotient L (P q) (hT (P.map_source hq)) := by
  intro q hq
  obtain ⟨x,v,J,hx,hy⟩ := hM q hq
  have hv' : |incomingSpeed χ (x,J.arrivalParam)| < 1 :=
    chordComponent_abs_lt_one χ x J.arrivalParam _ J.actualChord.1
      (H.oriented.unitTangent _) J.actualChord.2.2
  rw [annulusQuotient_of_phasePoint (hS hq) hx J.phaseStrict,
    annulusQuotient_of_phasePoint (hT (P.map_source hq)) hy hv']
  exact annulusReturn_marked H hK hcv J

/-- At every point of the actual quotient annulus, in the preferred source
and target charts the return map germ is an accepted local map followed
by a single fixed length translation. Its derivative is the approved
local area derivative. -/
theorem annulusReturn_preferred_chart_germ
    {L : ℝ} [Fact (0 < L)] {K : Set Plane} {χ : ℝ → Plane}
    (H : PeriodicUnitBoundary L K χ) (hK : IsCompact K) (hcv : StrictConvex ℝ K)
    (a : BilliardAnnulus L) :
    let F := annulusReturn H hK hcv
    let es := chartAt Phase a
    let et := chartAt Phase (F a)
    let q := es a
    ContinuousAt F a ∧
      ∃ (P : OpenPartialHomeomorph Phase Phase) (n : ℤ), q ∈ P.source ∧
        ContDiffOn ℝ ∞ P P.source ∧
        (et ∘ F ∘ es.symm) =ᶠ[𝓝 q] (phaseTranslate (n • L) ∘ P) ∧
        (generatingCoordinateOmega ℝ).compContinuousLinearMap (fderiv ℝ P q) =
          generatingCoordinateOmega ℝ := by
  let F := annulusReturn H hK hcv
  let ds := annulusChartCut L a
  let dt := annulusChartCut L (F a)
  let es := annulusChart L ds
  let et := annulusChart L dt
  let q := es a
  let s := et (F a)
  have ha : a ∈ es.source := mem_annulusChartCut L a
  have ht : F a ∈ et.source := mem_annulusChartCut L (F a)
  have hq : q ∈ es.target := es.map_source ha
  have hs : s ∈ et.target := et.map_source ht
  have hqStrip : q ∈ phaseStrip := annulusChart_target_phaseStrip ds q hq
  obtain ⟨_,P,hqP,_,hS,hT,hP,_,hArea,hM⟩ :=
    orientedBoundary_firstReturn_locally_preserves_area K hK hcv χ H.oriented q.1 (q.2 1) hqStrip
  rw [phasePoint_base q] at hqP
  have hLocal := annulusReturn_agrees_localPhase H hK hcv P hS hT hM
  have hQa : annulusQuotient L q (hS hqP) = a :=
    (annulusChart_inverse_quotient ds q hq).symm.trans (es.left_inv ha)
  have hQr : annulusQuotient L (P q) (hT (P.map_source hqP)) = F a :=
    (hLocal q hqP).symm.trans (congrArg F hQa)
  have hQs : annulusQuotient L s (annulusChart_target_phaseStrip dt s hs) = F a :=
    (annulusChart_inverse_quotient dt s hs).symm.trans (et.left_inv ht)
  have hbase : (s.1 : AddCircle L) = ((P q).1 : AddCircle L) :=
    congrArg Prod.fst (hQs.trans hQr.symm)
  have hxi : s.2 = (P q).2 := congrArg (fun z : BilliardAnnulus L ↦ z.2.val)
    (hQs.trans hQr.symm)
  obtain ⟨n,hn⟩ := coe_addCircle_eq_iff_zsmul.mp hbase
  let T := phaseTranslate (n • L) ∘ P
  have hsT : T q = s := Prod.ext hn.symm hxi.symm
  have hCP : ContinuousAt P q :=
    (hP.continuousOn).continuousAt (P.open_source.mem_nhds hqP)
  have hCT : ContinuousAt T q := (contDiff_phaseTranslate (n • L)).continuous.continuousAt.comp hCP
  have hE : ∀ᶠ q' in 𝓝 q, q' ∈ es.target ∧ q' ∈ P.source ∧ T q' ∈ et.target := by
    have h1 : ∀ᶠ q' in 𝓝 q, q' ∈ es.target := es.open_target.mem_nhds hq
    have h2 : ∀ᶠ q' in 𝓝 q, q' ∈ P.source := P.open_source.mem_nhds hqP
    have h3 : ∀ᶠ q' in 𝓝 q, T q' ∈ et.target := hCT (et.open_target.mem_nhds (hsT.symm ▸ hs))
    exact h1.and (h2.and h3)
  have hOn : ∀ q' (h1 : q' ∈ es.target) (h2 : q' ∈ P.source) (h3 : T q' ∈ et.target),
      F (es.symm q') = et.symm (T q') := by
    intro q' h1 h2 h3
    calc
      F (es.symm q') = F (annulusQuotient L q' (hS h2)) :=
        congrArg F (annulusChart_inverse_quotient ds q' h1)
      _ = annulusQuotient L (P q') (hT (P.map_source h2)) := hLocal q' h2
      _ = annulusQuotient L (T q') (annulusChart_target_phaseStrip dt _ h3) :=
        (annulusQuotient_translate (P q') (hT (P.map_source h2)) n _).symm
      _ = et.symm (T q') := (annulusChart_inverse_quotient dt _ h3).symm
  have hG : (et ∘ F ∘ es.symm) =ᶠ[𝓝 q] T := by
    filter_upwards [hE] with q' hq'
    change et (F (es.symm q')) = T q'
    rw [hOn q' hq'.1 hq'.2.1 hq'.2.2,et.right_inv hq'.2.2]
  have hCS : ContinuousAt es a :=
    es.continuousOn.continuousAt (es.open_source.mem_nhds ha)
  have hCti : ContinuousAt et.symm (T q) :=
    et.continuousOn_symm.continuousAt (et.open_target.mem_nhds (hsT.symm ▸ hs))
  have hCT' : ContinuousAt (et.symm ∘ T) (es a) := hCti.comp hCT
  have hCtmp : ContinuousAt (et.symm ∘ T ∘ es) a := hCT'.comp hCS
  have hA : F =ᶠ[𝓝 a] (et.symm ∘ T ∘ es) := by
    filter_upwards [hCS.tendsto.eventually hE,es.open_source.mem_nhds ha] with a' ha' hAs
    have hp' : es a' ∈ es.target ∧ es a' ∈ P.source ∧ T (es a') ∈ et.target := ha'
    have h := hOn (es a') hp'.1 hp'.2.1 hp'.2.2
    rw [es.left_inv hAs] at h
    exact h
  exact ⟨hCtmp.congr hA.symm,P,n,hqP,hP,hG,hArea q hqP⟩

/-- The return map is globally smooth on the actual non-grazing quotient. -/
theorem annulusReturn_contMDiff
    {L : ℝ} [Fact (0 < L)] {K : Set Plane} {χ : ℝ → Plane}
    (H : PeriodicUnitBoundary L K χ) (hK : IsCompact K) (hcv : StrictConvex ℝ K) :
    ContMDiff Iφ Iφ ∞ (annulusReturn H hK hcv) := by
  intro a
  obtain ⟨hC,P,n,hqP,hP,hG,_⟩ := annulusReturn_preferred_chart_germ H hK hcv a
  have hp : ContDiffAt ℝ ∞ P (chartAt Phase a a) :=
    (hP _ hqP).contDiffAt (P.open_source.mem_nhds hqP)
  have hT := (contDiff_phaseTranslate (n • L)).contDiffAt.comp _ hp
  refine contMDiffAt_iff.mpr ⟨hC,?_⟩
  change ContDiffWithinAt ℝ ∞
    ((chartAt Phase (annulusReturn H hK hcv a)) ∘ annulusReturn H hK hcv ∘
      (chartAt Phase a).symm) (range Iφ) (chartAt Phase a a)
  exact (hT.congr_of_eventuallyEq hG).contDiffWithinAt

/-- The quotient area two-form descends from the constant signed area
tensor in arclength chart coordinates. Transitions have derivative id. -/
def annulusAreaForm (L : ℝ) [Fact (0 < L)] : Form Phase (BilliardAnnulus L) 2 :=
  fun _ ↦ generatingCoordinateOmega ℝ

/-- True manifold pullback preserves the descended signed area tensor. -/
theorem annulusReturn_pullback_area
    {L : ℝ} [Fact (0 < L)] {K : Set Plane} {χ : ℝ → Plane}
    (H : PeriodicUnitBoundary L K χ) (hK : IsCompact K) (hcv : StrictConvex ℝ K) :
    Form.pullback (annulusReturn H hK hcv) (annulusAreaForm L) = annulusAreaForm L := by
  funext a
  obtain ⟨hC,P,n,hqP,hP,hG,hArea⟩ := annulusReturn_preferred_chart_germ H hK hcv a
  let q := chartAt Phase a a
  have hp : ContDiffAt ℝ ∞ P q := (hP _ hqP).contDiffAt (P.open_source.mem_nhds hqP)
  have hD : DifferentiableAt ℝ P q := hp.differentiableAt (by simp)
  have hdt := (hasFDerivAt_phaseTranslate (n • L) (P q)).comp q hD.hasFDerivAt
  have hder : HasFDerivAt (phaseTranslate (n • L) ∘ P) (fderiv ℝ P q) q := by simpa using hdt
  have hm : HasMFDerivAt Iφ Iφ (annulusReturn H hK hcv) a (fderiv ℝ P q) := by
    refine ⟨hC,?_⟩
    change HasFDerivWithinAt
      ((chartAt Phase (annulusReturn H hK hcv a)) ∘ annulusReturn H hK hcv ∘
        (chartAt Phase a).symm) (fderiv ℝ P q) (range Iφ) q
    exact (hder.congr_of_eventuallyEq hG).hasFDerivWithinAt
  change (generatingCoordinateOmega ℝ).compContinuousLinearMap
    (mfderiv Iφ Iφ (annulusReturn H hK hcv) a) = generatingCoordinateOmega ℝ
  rw [hm.mfderiv]
  exact hArea

end CannasHarness.Smooth.Ch05Billiard
