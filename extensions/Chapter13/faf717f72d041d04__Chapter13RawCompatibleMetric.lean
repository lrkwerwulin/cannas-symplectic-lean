import CannasHarness.CodexAIGCUnnumbered13
import CannasHarness.Chapter13RawTwoFormPairing
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # The genuine induced smooth metric for a raw alternating form
Scoped reproof/adaptation of the available BookCompatibleMetricFromRawForm,
now using independently checked true alternating currying. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle Filter Topology
open scoped Bundle ContDiff Manifold
namespace CannasHarness.Smooth.Ch13RawCompatibleMetric
open Ch13RawTwoFormPairing
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
private def vectorInChart (X : SmoothVectorField E M) (p : M) (y : E) : E :=
  let q := (chartAt E p).symm y
  mfderiv IE IE (chartAt E p) q (X.atPoint q)

private theorem tangentTriv_snd (p q : M) (hq : q ∈ (chartAt E p).source)
    (v : TangentSpace IE q) :
    (trivializationAt E (TangentSpace IE) p (⟨q,v⟩ : TangentBundle IE M)).2 =
      mfderiv IE IE (chartAt E p) q v := by
  have hd := (mdifferentiable_chart (I := IE) p).mdifferentiableAt hq
  unfold mfderiv
  rw [if_pos hd, TangentBundle.trivializationAt_apply]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, extChartAt_coe, modelWithCornersSelf_coe]; rfl

private theorem vectorInChart_smooth (X : SmoothVectorField E M) (p : M) :
    ContDiffOn ℝ ∞ (vectorInChart X p) (chartAt E p).target := by
  let e := chartAt E p
  let τ := trivializationAt E (TangentSpace IE) p
  let σ : M → TangentBundle IE M := fun q => ⟨q,X.atPoint q⟩
  have hmaps : MapsTo σ e.source τ.source := by
    intro q hq
    change σ q ∈ (trivializationAt E (TangentSpace IE) p).source
    rw [TangentBundle.trivializationAt_source]
    exact hq
  have hσ : ContMDiffOn IE (𝓘(ℝ,E).tangent) ∞ σ e.source := X.smooth.contMDiffOn
  have hf : ContMDiffOn IE IE ∞ (fun q => (τ (σ q)).2) e.source :=
    ((Bundle.Trivialization.contMDiffOn_iff (e := τ) hmaps).mp hσ).2
  have he : ContMDiffOn IE IE ∞ e.symm e.target := contMDiffOn_chart_symm
  have hc := contMDiffOn_iff_contDiffOn.mp (hf.comp he e.symm.mapsTo)
  exact hc.congr (fun y hy =>
    (tangentTriv_snd p (e.symm y) (e.map_target hy) (X.atPoint (e.symm y))).symm)

private theorem quadratic_chart_readout (w : Form E M 2) (J : AlmostComplexStructure E M)
    (X : SmoothVectorField E M) (p : M) {y : E} (hy : y ∈ (chartAt E p).target) :
    Form.inChart w p y
      ![vectorInChart X p y, TangentEndomorphism.inChart J.endomorphism p y (vectorInChart X p y)] =
    Form.eval₂ w ((chartAt E p).symm y) (X.atPoint ((chartAt E p).symm y))
      (J.endomorphism ((chartAt E p).symm y) (X.atPoint ((chartAt E p).symm y))) := by
  let e := chartAt E p
  let q := e.symm y
  let D : E →L[ℝ] E := mfderiv IE IE e q
  let S : E →L[ℝ] E := mfderiv IE IE e.symm y
  have h0 := (mdifferentiable_chart (I := IE) p).symm_comp_deriv (e.map_target hy)
  let Sf : E → E →L[ℝ] E := fun x => mfderiv IE IE e.symm x
  have h1 : Sf (e q) = S := congrArg Sf (e.right_inv hy)
  have hInv : S.comp D = ContinuousLinearMap.id ℝ E :=
    (congrArg (fun L : E →L[ℝ] E => L.comp D) h1).symm.trans h0
  have hSD (u : E) : S (D u) = u := DFunLike.congr_fun hInv u
  let W : TwoForm E := w q
  let v : E := X.atPoint q
  let U : E →L[ℝ] E := J.endomorphism q
  change W (S ∘ ![D v,(D.comp (U.comp S)) (D v)]) = W ![v,U v]
  apply congrArg W
  funext i
  fin_cases i
  · exact hSD v
  · change S (D (U (S (D v)))) = U v
    rw [hSD,hSD]

/-- Actual smooth evaluation on every genuine tangent field. -/
theorem smoothQuadratic_of_rawForm (w : Form E M 2) (hW₀ : w.IsSmooth)
    (J : AlmostComplexStructure E M) (X : SmoothVectorField E M) :
    ContMDiff IE 𝓘(ℝ,ℝ) ∞
      (fun q => Form.eval₂ w q (X.atPoint q) (J.endomorphism q (X.atPoint q))) := by
  intro p
  let e := chartAt E p
  let y := e p
  let H := fun q => Form.eval₂ w q (X.atPoint q) (J.endomorphism q (X.atPoint q))
  let W : E → TwoForm E := Form.inChart w p
  let V := vectorInChart X p
  let JV (z : E) := TangentEndomorphism.inChart J.endomorphism p z (V z)
  let A (z : E) := W z ![V z,JV z]
  have hp : p ∈ e.source := mem_chart_source E p
  have ht : y ∈ e.target := e.map_source hp
  have hn := e.open_target.mem_nhds ht
  have hEq : H ∘ e.symm =ᶠ[𝓝 y] A :=
    eventuallyEq_of_mem hn (fun _ hz => (quadratic_chart_readout w J X p hz).symm)
  have hW : ContDiffOn ℝ ∞ W e.target := hW₀ p
  have hV : ContDiffOn ℝ ∞ V e.target := vectorInChart_smooth X p
  have hJV : ContDiffOn ℝ ∞ JV e.target := (J.smooth p).clm_apply hV
  let P : TwoForm E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := twoFormFlat
  have hB := ((P.contDiff.comp_contDiffOn hW).clm_apply hV).clm_apply hJV
  have hA : ContDiffOn ℝ ∞ A e.target :=
    hB.congr (fun z _ => (twoFormFlat_apply (W z) (V z) (JV z)).symm)
  have hC := ((hA y ht).contDiffAt hn).congr_of_eventuallyEq hEq
  have he : ContMDiffAt IE IE ∞ e p :=
    (contMDiffOn_chart (I := IE) p hp).contMDiffAt (e.open_source.mem_nhds hp)
  have hloc : H =ᶠ[𝓝 p] (H ∘ e.symm) ∘ e :=
    eventuallyEq_of_mem (e.open_source.mem_nhds hp)
      (fun q hq => (congrArg H (e.left_inv hq)).symm)
  exact (hC.contMDiffAt.comp p he).congr_of_eventuallyEq hloc

/-- Fiberwise symmetry and positivity produce the real smooth metric
witness for a smooth, not necessarily closed, alternating form. -/
theorem smoothCompatibleMetric_of_rawForm [FiniteDimensional ℝ E] (w : Form E M 2) (hW : w.IsSmooth)
    (J : AlmostComplexStructure E M)
    (hSym : ∀ (q : M) (u v : TangentSpace IE q),
      Form.eval₂ w q u (J.endomorphism q v) = Form.eval₂ w q v (J.endomorphism q u))
    (hPos : ∀ (q : M) (u : TangentSpace IE q), u ≠ 0 →
      0 < Form.eval₂ w q u (J.endomorphism q u)) :
    ∃ g : SmoothRiemannianMetric E M, ∀ (q : M) (u v : TangentSpace IE q),
      (g.metric q).bilinear u v = Form.eval₂ w q u (J.endomorphism q v) := by
  let B (q : M) : LinearMap.BilinForm ℝ (TangentSpace IE q) :=
    let A : E →L[ℝ] E := J.endomorphism q
    (asBilinear (show TwoForm E from w q)).compl₂ A.toLinearMap
  have hB (q : M) (u v : TangentSpace IE q) :
      B q u v = Form.eval₂ w q u (J.endomorphism q v) :=
    asBilinear_apply (show TwoForm E from w q) u (J.endomorphism q v)
  let g : RiemannianMetric E M := fun q =>
    ⟨B q,
     fun u v => (hB q u v).trans ((hSym q u v).trans (hB q v u).symm),
     fun u hu => lt_of_lt_of_eq (hPos q u hu) (hB q u u).symm⟩
  refine ⟨⟨g,?_⟩,hB⟩
  intro X
  have he : (fun q => (g q).bilinear (X.atPoint q) (X.atPoint q)) =
      (fun q => Form.eval₂ w q (X.atPoint q) (J.endomorphism q (X.atPoint q))) :=
    funext fun q => hB q _ _
  rw [he]
  exact smoothQuadratic_of_rawForm w hW J X


end CannasHarness.Smooth.Ch13RawCompatibleMetric
