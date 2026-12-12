import CannasHarness.Chapter12CompatibleSmoothPath
import CannasHarness.CodexAIGCChapter13CompatibleSections
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Genuine polar coordinates with a varying compatible structure
The actual compact-open section evaluation has a merely topological
parameter. Canonical polar continuity is proved on its true positivity
locus and then composed with such parameters. The induced native metric
operator is exactly J-adjoint times the actual alternating operator.
No metric-selection continuity, smooth eigenbasis, or local gauge is
assumed. This is a new reproducible construction, not lost Cayley code. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch13PolarSectionCoordinates
open Ch13PolarOperatorRoot Ch13FixedPolar Ch13VariableMetricPolar
  Ch13NativeMetricOperator Ch13AlmostSymplecticCharts Ch13PairingOperator
  Ch13AlmostSymplecticComplete Ch13Sections

section TopologicalParameters
variable {F X : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace X]

/-- Canonical polar continuity with any topological parameter, when
the actual pairing operators stay in the genuine polar locus locally. -/
theorem continuousAt_metricPolar {G W : X → Op F} {x : X}
    (hG : ContinuousAt G x) (hW : ContinuousAt W x)
    (hx : SymmetricPositive (G x) ∧ SkewOp (W x) ∧ Function.Injective (W x))
    (hL : ∀ᶠ y in 𝓝 x, SymmetricPositive (G y) ∧ SkewOp (W y) ∧ Function.Injective (W y)) :
    ContinuousAt (fun y => metricPolarJ (G y) (W y)) x := by
  let S : Set (Op F × Op F) := {z | SymmetricPositive z.1 ∧ SkewOp z.2 ∧ Function.Injective z.2}
  have hs : ContDiffOn ℝ ∞ (fun z : Op F × Op F => metricPolarJ z.1 z.2) S :=
    metricPolarJ_contDiffOn contDiff_fst.contDiffOn contDiff_snd.contDiffOn
      (fun _ hz => hz.1) (fun _ hz => hz.2.1) (fun _ hz => hz.2.2)
  have hf : Tendsto (fun y => (G y,W y)) (𝓝 x) (𝓝[S] (G x,W x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hG.prodMk hW,hL⟩
  let Phi : Op F × Op F → Op F := fun z => metricPolarJ z.1 z.2
  have hPhi : Tendsto Phi (𝓝[S] (G x,W x)) (𝓝 (Phi (G x,W x))) :=
    hs.continuousOn (G x,W x) hx
  have hcomp : Tendsto (Phi ∘ fun y => (G y,W y)) (𝓝 x) (𝓝 (Phi (G x,W x))) :=
    Filter.Tendsto.comp hPhi hf
  exact hcomp

end TopologicalParameters

section PairMetric
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

def pairMetric (W J : Op F) : Op F := J.adjoint.comp W

theorem pairMetric_pair (W J : Op F) (u v : F) :
    inner ℝ (pairMetric W J u) v = inner ℝ (W u) (J v) :=
  ContinuousLinearMap.adjoint_inner_left J v (W u)

theorem pairMetric_continuous : Continuous (fun z : Op F × Op F => pairMetric z.1 z.2) :=
  (ContinuousLinearMap.adjoint.continuous.comp continuous_snd).clm_comp continuous_fst
end PairMetric

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- Fixed Euclidean coding of an actual model tangent endomorphism. -/
def hilbertEnd (J : E →L[ℝ] E) : Op (Hilbert E) :=
  let L := modelEquiv (E := E)
  L.toContinuousLinearMap.comp (J.comp L.symm.toContinuousLinearMap)

theorem hilbertEnd_continuous : Continuous (hilbertEnd (E := E)) :=
  continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

/-- The literal Hom-bundle coefficient in a native stock chart. -/
def endCoord (a q : M) (D : TangentSpace IE q →L[ℝ] TangentSpace IE q) : E →L[ℝ] E :=
  ContinuousLinearMap.inCoordinates E (TangentSpace IE) E (TangentSpace IE) a q a q D

omit [FiniteDimensional ℝ E] in
/-- Native bundle coefficients and the pre-existing tensor chart readout
are the same, not alternative topologies on formal coefficient families. -/
theorem endCoord_eq_inChart (J : TangentEndomorphism E M) (a q : M)
    (hq : q ∈ (chartAt E a).source) :
    endCoord a q (J q) = TangentEndomorphism.inChart J a (chartAt E a q) := by
  have h1 : (trivializationAt E (TangentSpace IE) a).continuousLinearMapAt ℝ q =
      mfderiv IE IE (chartAt E a) q := by
    simpa only [extChartAt_coe,modelWithCornersSelf_coe,Function.id_comp] using
      (TangentBundle.continuousLinearMapAt_trivializationAt (I := IE) hq)
  have h2 : (trivializationAt E (TangentSpace IE) a).symmL ℝ q =
      mfderiv IE IE (chartAt E a).symm (chartAt E a q) := by
    simpa only [extChartAt_coe_symm,extChartAt_coe,modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm,range_id,mfderivWithin_univ,Function.comp_id,Function.id_comp] using
      (TangentBundle.symmL_trivializationAt (I := IE) hq)
  unfold endCoord ContinuousLinearMap.inCoordinates TangentEndomorphism.inChart
  rw [h1,h2]
  let G : M → E →L[ℝ] E := fun z =>
    (mfderiv IE IE (chartAt E a) z).comp
      ((J z).comp (mfderiv IE IE (chartAt E a).symm (chartAt E a q)))
  exact congrArg G ((chartAt E a).left_inv hq).symm

/-- Actual inverse-chart vectors intertwine the model and native
endomorphisms, including the fixed Euclidean coordinate coding. -/
theorem inverseChart_intertwines (J : TangentEndomorphism E M) (p : M)
    (y : E) (hy : y ∈ (chartAt E p).target) (v : Hilbert E) :
    inverseChartHilbert p y hy (hilbertEnd (TangentEndomorphism.inChart J p y) v) =
      J ((chartAt E p).symm y) (inverseChartHilbert p y hy v) := by
  let e := chartAt E p
  let d := chartDerivativeEquiv p y hy
  let L := modelEquiv (E := E)
  let q := e.symm y
  have hJ : TangentEndomorphism.inChart J p y =
      d.toContinuousLinearMap.comp ((J q).comp d.symm.toContinuousLinearMap) := by
    change (mfderiv IE IE e (e.symm y)).comp ((J (e.symm y)).comp (mfderiv IE IE e.symm y)) =
      (mfderiv IE IE e (e.symm y)).comp ((J (e.symm y)).comp (mfderiv IE IE e.symm (e (e.symm y))))
    rw [e.right_inv hy]
  change d.symm (L.symm (hilbertEnd (TangentEndomorphism.inChart J p y) v)) =
    J q (d.symm (L.symm v))
  rw [hJ]
  change d.symm (L.symm (L (d (J q (d.symm (L.symm v)))))) = _
  rw [L.symm_apply_apply,d.symm_apply_apply]

/-- The actual metric picked by compatibility has a uniquely determined
chart operator. This identifies even an arbitrarily chosen witness
metric with the canonical continuous formula in J and the two-form. -/
theorem chartG_of_compatible (w : Form E M 2) (J : AlmostComplexStructure E M)
    (g : SmoothRiemannianMetric E M)
    (hg : ∀ (q : M) (u v : TangentSpace IE q),
      (g.metric q).bilinear u v = Form.eval₂ w q u (J.endomorphism q v))
    (p : M) (y : E) (hy : y ∈ (chartAt E p).target) :
    chartG g p y = pairMetric (chartW w p y)
      (hilbertEnd (TangentEndomorphism.inChart J.endomorphism p y)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  let S := inverseChartHilbert p y hy
  let j := hilbertEnd (TangentEndomorphism.inChart J.endomorphism p y)
  calc
    inner ℝ (chartG g p y u) v =
        (g.metric ((chartAt E p).symm y)).bilinear (S u) (S v) :=
      (operatorOfBilinear_pair (chartMetricBilin g p y) u v).trans
        (chartMetricBilin_pair g p y hy u v)
    _ = Form.eval₂ w ((chartAt E p).symm y) (S u) (J.endomorphism ((chartAt E p).symm y) (S v)) := hg _ _ _
    _ = inner ℝ (chartW w p y u) (j v) := by
      change _ = inner ℝ (operatorOfBilinear (chartSymplBilin w p y) u) (j v)
      rw [operatorOfBilinear_pair,chartSymplBilin_pair w p y hy]
      exact congrArg (Form.eval₂ w ((chartAt E p).symm y) (S u))
        (inverseChart_intertwines J.endomorphism p y hy v).symm
    _ = inner ℝ (pairMetric (chartW w p y) j u) v := (pairMetric_pair _ _ _ _).symm

end CannasHarness.Smooth.Ch13PolarSectionCoordinates
