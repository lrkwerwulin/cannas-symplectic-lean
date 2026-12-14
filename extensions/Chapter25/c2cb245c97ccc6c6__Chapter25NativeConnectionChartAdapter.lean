import CannasHarness.Chapter25NativeGlobalSmoothTwoFormSplitting
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Cannas §25.2 b003: compare the projection coordinates with the literal
ordinary-chart derivative expression on the true chart target. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch25NativeDirectSum

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IM" => 𝓘(ℝ,E)
local notation "Tan" => TangentSpace IM

private theorem ch25_real_extChart_coe (x : M) :
    ⇑(extChartAt IM x) = ⇑(chartAt E x) := by
  rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]

private theorem ch25_real_extChart_symm_coe (x : M) :
    ⇑(extChartAt IM x).symm = ⇑(chartAt E x).symm := by
  rw [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id]

private theorem ch25_real_extChart_target (x : M) :
    (extChartAt IM x).target = (chartAt E x).target := by
  rw [extChartAt_target, modelWithCornersSelf_coe_symm,
    ModelWithCorners.range_eq_univ IM, Set.preimage_id_eq, id_eq, Set.inter_univ]

variable [IsManifold 𝓘(ℝ,E) 1 M]
local instance ch25ChartAdapterTangentNormedAdd (z : M) : NormedAddCommGroup (Tan z) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance ch25ChartAdapterTangentNormedSpace (z : M) : NormedSpace ℝ (Tan z) :=
  ‹NormedSpace ℝ E›

/-- Literal ordinary-chart derivative formula for the tangent endomorphism. -/
def nativeCh25MfderivChart (H : NativeProjectionOnTangent (E:=E) (M:=M)) (x : M) (q : E) : E →L[ℝ] E :=
  let e := chartAt E x
  let f := mfderiv IM IM e (e.symm q)
  let g := mfderiv IM IM e.symm q
  f.comp ((H (e.symm q)).comp g)

theorem native_preferred_projection_eqOn_ch25_mfderiv (H : NativeProjectionOnTangent (E:=E) (M:=M)) (x : M) :
    Set.EqOn (nativePreferredChartProjField x H) (nativeCh25MfderivChart H x)
      (extChartAt IM x).target := by
  intro q hq
  have hq' : q ∈ (chartAt E x).target := by simpa only [ch25_real_extChart_target (E:=E) x] using hq
  let z := (chartAt E x).symm q
  have hz : z ∈ (chartAt E x).source := (chartAt E x).map_target hq'
  have hr : extChartAt IM x z = q := by
    change extChartAt IM x ((chartAt E x).symm q) = q
    simpa only [ch25_real_extChart_symm_coe x] using (extChartAt IM x).right_inv hq
  have hf : nativeTangentFrame (E:=E) x z = mfderiv IM IM (chartAt E x : M → E) z := by
    unfold nativeTangentFrame
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (I:=IM) hz,
      ch25_real_extChart_coe x]
  have hg : nativeTangentUnframe (E:=E) x z = mfderiv IM IM ((chartAt E x).symm : E → M) q := by
    unfold nativeTangentUnframe
    rw [TangentBundle.symmL_trivializationAt (I:=IM) hz, hr,
      ModelWithCorners.range_eq_univ IM, mfderivWithin_univ, ch25_real_extChart_symm_coe x]
  unfold nativePreferredChartProjField nativeCh25MfderivChart nativeInChartProjection
  rw [ch25_real_extChart_symm_coe x]
  change (nativeTangentFrame (E:=E) x z).comp ((H z).comp (nativeTangentUnframe (E:=E) x z)) =
    (mfderiv IM IM (chartAt E x : M → E) z).comp
      ((H z).comp (mfderiv IM IM ((chartAt E x).symm : E → M) q))
  rw [hf, hg]

theorem native_smooth_projection_from_ch25_mfderiv (H : NativeProjectionOnTangent (E:=E) (M:=M))
    (hH : ∀ x : M, ContDiffOn ℝ ∞ (nativeCh25MfderivChart H x) (chartAt E x).target) :
    nativeSmoothTangentProjection H := by
  intro x
  have h := hH x
  rw [← ch25_real_extChart_target x] at h
  exact h.congr (fun _ hq => native_preferred_projection_eqOn_ch25_mfderiv H x hq)

private theorem ch25_native_chart_complement (H : NativeProjectionOnTangent (E:=E) (M:=M)) (x : M) {q : E}
    (hq : q ∈ (extChartAt IM x).target) :
    nativePreferredChartProjField x (fun z => horizontalComplement (H z)) q =
      ContinuousLinearMap.id ℝ E - nativePreferredChartProjField x H q := by
  let z := (extChartAt IM x).symm q
  have hz : z ∈ (chartAt E x).source := by
    rw [← extChartAt_source IM]
    exact (extChartAt IM x).map_target hq
  have hb : z ∈ (trivializationAt E Tan x).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  apply ContinuousLinearMap.ext
  intro u
  change nativeTangentFrame (E:=E) x z (nativeTangentUnframe (E:=E) x z u - H z (nativeTangentUnframe (E:=E) x z u)) =
    u - nativeTangentFrame (E:=E) x z (H z (nativeTangentUnframe (E:=E) x z u))
  have hfu : nativeTangentFrame (E:=E) x z (nativeTangentUnframe (E:=E) x z u) = u :=
    (trivializationAt E Tan x).continuousLinearMapAt_symmL (R:=ℝ) hb u
  rw [map_sub, hfu]

/-- Transfer smoothness of the actual derivative formula to the vertical complement. -/
theorem native_smooth_complement_from_ch25_mfderiv (H : NativeProjectionOnTangent (E:=E) (M:=M))
    (hH : ∀ x : M, ContDiffOn ℝ ∞ (nativeCh25MfderivChart H x) (chartAt E x).target) :
    nativeSmoothTangentProjection (fun z => horizontalComplement (H z)) := by
  intro x
  have hconst : ContDiffOn ℝ ∞ (fun _ : E => ContinuousLinearMap.id ℝ E)
      (extChartAt IM x).target := contDiffOn_const
  have hh := native_smooth_projection_from_ch25_mfderiv H hH x
  exact (hconst.sub hh).congr (fun _ hq => ch25_native_chart_complement H x hq)

#print axioms native_preferred_projection_eqOn_ch25_mfderiv
#print axioms native_smooth_projection_from_ch25_mfderiv
#print axioms native_smooth_complement_from_ch25_mfderiv
end CannasHarness.Smooth.Ch25NativeDirectSum
