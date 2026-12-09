import CannasHarness.CodexAIGCChapter30NativeSmoothCircleHaar
import CannasHarness.CodexAIGCChapter30NativeFixedPointAveragingCoordinates

/-! The actual Haar average written in the original manifold chart:
the integration variable is the genuine circle and its derivative
acts on the genuine tangent space at the fixed point. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option maxSynthPendingDepth 7

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Function Bundle
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeCartanExcision.NativeCircleAction

namespace CannasHarness.Smooth.NativeCartanExcision

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The literal image of the invariant core in the old manifold chart. -/
def fixedPointHaarChartDomain (a : NativeCircleAction E M) (p : M) : Set E :=
  (chartAt E p).target ∩ (chartAt E p).symm ⁻¹' (fixedPointAveragingDomain a p : Set M)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem fixedPointHaarChartDomain_isOpen (a : NativeCircleAction E M) (p : M) :
    IsOpen (fixedPointHaarChartDomain a p) := by
  let e := chartAt E p
  exact e.continuousOn_symm.isOpen_inter_preimage e.open_target (fixedPointAveragingDomain a p).isOpen

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem fixedPointHaarChartDomain_mem (a : NativeCircleAction E M) {p : M}
    (hp : p ∈ a.fixedLocus) : chartAt E p p ∈ fixedPointHaarChartDomain a p := by
  let e := chartAt E p
  refine ⟨e.map_source (mem_chart_source E p),?_⟩
  change e.symm (e p) ∈ (fixedPointAveragingDomain a p : Set M)
  rw [e.left_inv (mem_chart_source E p)]
  exact (fixedPointAveragingCenter a hp).property

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem fixedPointHaarChartDomain_map (a : NativeCircleAction E M) (p : M)
    (x : fixedPointAveragingDomain a p) : chartAt E p x.val ∈ fixedPointHaarChartDomain a p := by
  let e := chartAt E p
  have hx : x.val ∈ e.source :=
    circleInvariantCore_subset a (fixedPointBaseChartOpen E p) x.property
  refine ⟨e.map_source hx,?_⟩
  change e.symm (e x.val) ∈ (fixedPointAveragingDomain a p : Set M)
  rw [e.left_inv hx]
  exact x.property

/-- The tangent representation is smoothly operator-valued: its two
tangent fibers are literally fixed at the same point, making all
tangent trivialization transitions identities. -/
theorem fixedPoint_tangent_contMDiff (a : NativeCircleAction E M) {p : M}
    (hp : p ∈ a.fixedLocus) :
    ContMDiff (𝓡 1) 𝓘(ℝ,E →L[ℝ] E) ∞ (fun g : Circle => a.translateD g p) := by
  let J := 𝓘(ℝ,E)
  intro g
  have h := (a.smooth (g,p)).mfderiv a.act (fun _ : Circle => p)
    (contMDiffAt_const (n := ∞)) (by simp)
  have hEq : inTangentCoordinates J J (fun _ : Circle => p) (fun k => a.act k p)
      (fun k => mfderiv J J (a.act k) p) g = (fun k => a.translateD k p) := by
    funext k
    rw [inTangentCoordinates_eq _ _ _ (mem_chart_source E p) (by simpa only [hp k,hp g] using mem_chart_source E p)]
    apply ContinuousLinearMap.ext
    intro v
    let C := (tangentBundleCore J M).coordChange
    change C (achart E (a.act k p)) (achart E (a.act g p)) (a.act k p)
      (a.translateD k p (C (achart E p) (achart E p) p v)) = a.translateD k p v
    rw [hp k,hp g]
    have hC (w : E) : C (achart E p) (achart E p) p w = w :=
      (tangentBundleCore J M).coordChange_self (achart E p) p (mem_achart_source E p) w
    rw [hC,hC]
  rw [hEq] at h
  exact h

/-- Actual summand in a real coordinate of the original manifold chart.
Only its values on the invariant core's chart image are used. -/
def fixedPointTotalChartSummand (a : NativeCircleAction E M) (p : M)
    (g : Circle) (y : E) : E :=
  a.translateD g⁻¹ p (chartAt E p (a.act g ((chartAt E p).symm y)) - chartAt E p p)

def fixedPointTotalChartAverage (a : NativeCircleAction E M) (p : M) (y : E) : E :=
  ∫ g : Circle, fixedPointTotalChartSummand a p g y ∂fixedPointCircleHaar

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem fixedPointTotalChartSummand_on_core (a : NativeCircleAction E M) (p : M)
    (g : Circle) (x : fixedPointAveragingDomain a p) :
    fixedPointTotalChartSummand a p g (chartAt E p x.val) =
      actualFixedPointHaarIntegrand a p (fixedPointAveragingDomain_stable a p)
        (fixedPointRawCenteredCoordinates a p) g x := by
  have hx : x.val ∈ (chartAt E p).source :=
    circleInvariantCore_subset a (fixedPointBaseChartOpen E p) x.property
  simp only [fixedPointTotalChartSummand, (chartAt E p).left_inv hx]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem fixedPointTotalChartAverage_on_core (a : NativeCircleAction E M) (p : M)
    (x : fixedPointAveragingDomain a p) :
    fixedPointTotalChartAverage a p (chartAt E p x.val) = fixedPointActualAveragedCoordinates a p x := by
  apply integral_congr_ae
  exact Eventually.of_forall fun g => fixedPointTotalChartSummand_on_core a p g x

theorem fixedPointTotalChartSummand_smoothOn (a : NativeCircleAction E M) {p : M}
    (hp : p ∈ a.fixedLocus) :
    ContMDiffOn ((𝓡 1).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (uncurry (fixedPointTotalChartSummand a p)) (univ ×ˢ fixedPointHaarChartDomain a p) := by
  let I := 𝓡 1
  let J := 𝓘(ℝ,E)
  let S : Set (Circle × E) := univ ×ˢ fixedPointHaarChartDomain a p
  let e := chartAt E p
  let f : Circle × E → M := fun z => a.act z.1 (e.symm z.2)
  have hinv : ContMDiffOn (I.prod J) J ∞ (fun z : Circle × E => e.symm z.2) S :=
    (contMDiffOn_chart_symm (I := J) (x := p)).comp contMDiff_snd.contMDiffOn (fun _ hz => hz.2.1)
  have ha : ContMDiffOn (I.prod J) J ∞ f S := by
    exact a.smooth.comp_contMDiffOn (contMDiff_fst.contMDiffOn.prodMk hinv)
  have hsource : MapsTo f S e.source := fun z hz => hz.2.2 z.1
  have he : ContMDiffOn (I.prod J) J ∞ (fun z => e (f z) - e p) S := by
    have he' := (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := J) (n := ∞) p)).comp ha hsource
    exact he'.sub contMDiffOn_const
  have hρ : ContMDiff (I.prod J) 𝓘(ℝ,E →L[ℝ] E) ∞ (fun z : Circle × E => a.translateD z.1⁻¹ p) :=
    (fixedPoint_tangent_contMDiff a hp).comp (contMDiff_inv I ∞ |>.comp contMDiff_fst)
  exact hρ.contMDiffOn.clm_apply he

/-- Each actual chart-coordinate summand, defined without any
extension hypothesis, has differential the identity at the center. -/
theorem fixedPointTotalChartSummand_hasFDerivAt (a : NativeCircleAction E M) {p : M}
    (hp : p ∈ a.fixedLocus) (g : Circle) :
    HasFDerivAt (fixedPointTotalChartSummand a p g) (ContinuousLinearMap.id ℝ E)
      (chartAt E p p) := by
  let J := 𝓘(ℝ,E)
  let e := chartAt E p
  let y := e p
  let b : E → M := e.symm
  let s : M → M := a.act g
  let t := e ∘ s ∘ b
  let L := a.translateD g⁻¹ p
  have hb : b y = p := e.left_inv (mem_chart_source E p)
  have hs : s p = p := hp g
  have hby : y ∈ e.target := e.map_source (mem_chart_source E p)
  have hE : MDifferentiableAt J J e p :=
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := J) (n := ∞) p)
      (mem_chart_source E p)).mdifferentiableAt (by simp)
  have hB : MDifferentiableAt J J b y :=
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := J) (n := ∞) p)
      hby).mdifferentiableAt (by simp)
  have hS : MDifferentiableAt J J s (b y) := ((a.translate_smooth g) (b y)).mdifferentiableAt (by simp)
  have hD : (mfderiv J J e p : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
    simpa only [extChartAt_coe,modelWithCornersSelf_coe,Function.id_comp,J,e] using!
      (mfderiv_extChartAt_self (I := J) (x := p))
  have hB' : (mfderiv J J b y : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
    have H := mfderivWithin_range_extChartAt_symm (I := J) (x := p)
    simpa only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm,Function.comp_id,Function.id_comp,Set.range_id,
      mfderivWithin_univ,b,e,y,J] using! H
  have hE' : MDifferentiableAt J J e ((s ∘ b) y) := by
    simpa only [Function.comp_apply,hb,hs] using hE
  have hSB : MDifferentiableAt J J (s ∘ b) y := hS.comp y hB
  have ht : (mfderiv J J t y : E →L[ℝ] E) = a.translateD g p := by
    have H := mfderiv_comp y hE' hSB
    have H' := mfderiv_comp y hS hB
    change (mfderiv J J t y : E →L[ℝ] E) =
      (show E →L[ℝ] E from mfderiv J J e ((s ∘ b) y)).comp
        (mfderiv J J (s ∘ b) y) at H
    rw [H,H']
    change (show E →L[ℝ] E from mfderiv J J e (s (b y))).comp
      ((show E →L[ℝ] E from mfderiv J J s (b y)).comp
       (show E →L[ℝ] E from mfderiv J J b y)) = a.translateD g p
    rw [hb,hs,hD,hB',ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id]
    rfl
  have htf : HasFDerivAt t (a.translateD g p) y := by
    have hh := (mdifferentiableAt_iff_differentiableAt.mp (hE'.comp y hSB)).hasFDerivAt
    rw [mfderiv_eq_fderiv] at ht
    rwa [ht] at hh
  have HL := L.hasFDerivAt.comp y (htf.sub_const (e p))
  change HasFDerivAt (fixedPointTotalChartSummand a p g) (L.comp (a.translateD g p)) y at HL
  simpa only [L,(fixedPoint_tangent_inverse a hp g).1] using HL

variable [FiniteDimensional ℝ E]

theorem fixedPointTotalChartAverage_contDiffOn (a : NativeCircleAction E M) {p : M}
    (hp : p ∈ a.fixedLocus) :
    ContDiffOn ℝ ∞ (fixedPointTotalChartAverage a p) (fixedPointHaarChartDomain a p) :=
  circleHaar_integral_contDiffOn (fixedPointHaarChartDomain_isOpen a p)
    (fixedPointTotalChartSummand_smoothOn a hp)

/-- The derivative of the actual integrated coordinate function is
the identity, not just the derivative of each unintegrated sample. -/
theorem fixedPointTotalChartAverage_hasFDerivAt (a : NativeCircleAction E M) {p : M}
    (hp : p ∈ a.fixedLocus) :
    HasFDerivAt (fixedPointTotalChartAverage a p) (ContinuousLinearMap.id ℝ E) (chartAt E p p) := by
  let s := fixedPointHaarChartDomain a p
  let k := fixedPointTotalChartSummand a p
  let d := fun g y => fderiv ℝ (k g) y
  have hs := fixedPointHaarChartDomain_isOpen a p
  have hk := fixedPointTotalChartSummand_smoothOn a hp
  have hds := circleHaar_partialFDeriv_contMDiffOn hs (n := 0) (f := k) (hk.of_le (by simp))
  have hkd (g : Circle) (x : E) (hx : x ∈ s) : HasFDerivAt (k g) (d g x) x := by
    have hslice : ContMDiffWithinAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (k g) s x :=
      (hk (g,x) ⟨mem_univ g,hx⟩).comp x
        (contMDiffWithinAt_const.prodMk contMDiffWithinAt_id) (fun y hy => ⟨mem_univ g,hy⟩)
    have hc := contMDiffAt_iff_contDiffAt.mp (hslice.contMDiffAt (hs.mem_nhds hx))
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  have H := circleHaar_integral_hasFDerivAt (f := k) (df := d) hs hk.continuousOn hds.continuousOn hkd
    (fixedPointHaarChartDomain_mem a hp)
  have Hd : (fun g => d g (chartAt E p p)) = (fun _ : Circle => ContinuousLinearMap.id ℝ E) :=
    funext fun g => (fixedPointTotalChartSummand_hasFDerivAt a hp g).fderiv
  rw [Hd,integral_const] at H
  change HasFDerivAt (fun y => ∫ g : Circle, k g y ∂fixedPointCircleHaar)
    (ContinuousLinearMap.id ℝ E) (chartAt E p p)
  simpa using H

end CannasHarness.Smooth.NativeCartanExcision
