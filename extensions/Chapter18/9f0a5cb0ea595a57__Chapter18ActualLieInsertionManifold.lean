import CannasHarness.Chapter18ActualLieInsertionFlow
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! The intrinsic tangent spaces, native bracket and the actual chart
pullback used to apply the local §18.3 calculation. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
noncomputable section
open Set Filter Bundle ContinuousLinearMap ContinuousAlternatingMap
open scoped ContDiff Manifold Topology

namespace CannasHarness.Ch18ActualLieInsertion

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

abbrev NativeForm (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (n : ℕ) :=
  (p : M) → (TangentSpace 𝓘(ℝ,E) p) [⋀^Fin n]→L[ℝ] ℝ

omit [IsManifold IE ∞ M] in
def nativeInsert {n : ℕ} (Y : (p : M) → TangentSpace IE p) (A : NativeForm E M (n+1)) :
    NativeForm E M n :=
  fun p => (show AlternatingForm E (n+1) from A p).curryLeft (show E from Y p)

omit [IsManifold IE ∞ M] in
def chartForm {n : ℕ} (A : NativeForm E M n) (p : M) (x : E) : AlternatingForm E n :=
  let c := chartAt E p
  (A (c.symm x)).compContinuousLinearMap (mfderiv IE IE c.symm x)

omit [IsManifold IE ∞ M] in
def chartField (Y : (p : M) → TangentSpace IE p) (p : M) (x : E) : E :=
  let c := chartAt E p
  mfderiv IE IE c (c.symm x) (Y (c.symm x))

private theorem inverse_derivatives (p : M) {x : E} (hx : x ∈ (chartAt E p).target) :
    let c := chartAt E p
    (mfderiv IE IE c.symm x : E →L[ℝ] E).comp
      (mfderiv IE IE c (c.symm x)) = .id ℝ E := by
  let c := chartAt E p
  have hd := (mdifferentiable_chart (I := IE) p).symm_comp_deriv (c.map_target hx)
  change (mfderiv IE IE c.symm (c (c.symm x)) : E →L[ℝ] E).comp
      (mfderiv IE IE c (c.symm x)) = .id ℝ E at hd
  rwa [c.right_inv hx] at hd

theorem chartForm_nativeInsert {n : ℕ} (Y : (p : M) → TangentSpace IE p)
    (A : NativeForm E M (n+1)) (p : M) {x : E} (hx : x ∈ (chartAt E p).target) :
    chartForm (nativeInsert Y A) p x = insertField (chartField Y p) (chartForm A p) x := by
  let c := chartAt E p
  let S : E →L[ℝ] E := mfderiv IE IE c.symm x
  let D : E →L[ℝ] E := mfderiv IE IE c (c.symm x)
  let a : AlternatingForm E (n+1) := A (c.symm x)
  let v : E := Y (c.symm x)
  have hSD : S.comp D = .id ℝ E := inverse_derivatives p hx
  have hV : S (D v) = v := congrArg (fun L : E →L[ℝ] E => L v) hSD
  change (a.curryLeft v).compContinuousLinearMap S = (a.compContinuousLinearMap S).curryLeft (D v)
  rw [ContinuousAlternatingMap.curryLeft_compContinuousLinearMap,hV]

theorem chartForm_atCenter {n : ℕ} (A : NativeForm E M n) (p : M) :
    chartForm A p (chartAt E p p) = A p := by
  let c := chartAt E p
  have hq : c.symm (c p) = p := c.left_inv (mem_chart_source E p)
  have hS : (mfderiv IE IE c.symm (c p) : E →L[ℝ] E) = .id ℝ E := by
    let e := extChartAt IE p
    have hf : (⇑e : M → E) = c := rfl
    have hs : (⇑e.symm : E → M) = c.symm := by rw [extChartAt_coe_symm]; rfl
    have hr : range IE = (univ : Set E) := by simp
    have h := mfderivWithin_range_extChartAt_symm (I := IE) (x := p)
    change (mfderivWithin IE IE e.symm (range IE) (e p) : E →L[ℝ] E) = .id ℝ E at h
    rwa [hr,mfderivWithin_univ,hf,hs] at h
  change (show AlternatingForm E n from A (c.symm (c p))).compContinuousLinearMap
      (show E →L[ℝ] E from mfderiv IE IE c.symm (c p)) = A p
  rw [hS,hq]
  ext v
  rfl

theorem chartField_atCenter (Y : (p : M) → TangentSpace IE p) (p : M) :
    chartField Y p (chartAt E p p) = Y p := by
  let c := chartAt E p
  have hp : c.symm (c p) = p := c.left_inv (mem_chart_source E p)
  have hJ : (mfderiv IE IE c p : E →L[ℝ] E) = .id ℝ E := mfderiv_extChartAt_self
  change (show E →L[ℝ] E from mfderiv IE IE c (c.symm (c p))) (Y (c.symm (c p))) = Y p
  rw [hp,hJ,ContinuousLinearMap.id_apply]

theorem chartField_differentiable (Y : (p : M) → TangentSpace IE p)
    (hY : ContMDiff IE (IE).tangent 1 (fun q => (⟨q,Y q⟩ : TangentBundle IE M))) (p : M) :
    DifferentiableAt ℝ (chartField Y p) (chartAt E p p) := by
  let c := chartAt E p
  let τ := trivializationAt E (TangentSpace IE) p
  let σ : M → TangentBundle IE M := fun q => ⟨q,Y q⟩
  have hs : MapsTo σ c.source τ.source := by
    intro q hq
    change σ q ∈ (trivializationAt E (TangentSpace IE) p).source
    rw [TangentBundle.trivializationAt_source]
    exact hq
  have hf : ContMDiffOn IE IE 1 (fun q => (τ (σ q)).2) c.source :=
    ((Bundle.Trivialization.contMDiffOn_iff (e := τ) hs).mp (hY.contMDiffOn)).2
  have hc : ContMDiffOn IE IE 1 c.symm c.target := contMDiffOn_chart_symm
  have hh := contMDiffOn_iff_contDiffOn.mp (hf.comp hc c.symm.mapsTo)
  have h' : ContDiffOn ℝ 1 (chartField Y p) c.target := by
    refine hh.congr ?_
    intro x hx
    let q := c.symm x
    have hq := c.map_target hx
    have H : (τ.continuousLinearMapAt ℝ q : E →L[ℝ] E) = mfderiv IE IE c q :=
      TangentBundle.continuousLinearMapAt_trivializationAt (I := IE) (x₀ := p) hq
    have hbase : q ∈ τ.baseSet := by
      simpa only [τ, TangentBundle.trivializationAt_baseSet] using hq
    exact (congrArg (fun L : E →L[ℝ] E => L (Y q)) H).symm.trans
      (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ τ hbase (Y q))
  have hcp := c.map_source (mem_chart_source E p)
  exact (h' (c p) hcp).contDiffAt (c.open_target.mem_nhds hcp) |>.differentiableAt one_ne_zero

/-- For the genuine tangent bundle and actual manifold Lie bracket,
the center coordinate field bracket is the same vector. -/
theorem native_bracket_chart_center (X Y : (p : M) → TangentSpace IE p) (p : M) :
    (VectorField.mlieBracket IE X Y p : E) =
      VectorField.lieBracket ℝ (chartField X p) (chartField Y p) (chartAt E p p) := by
  let c := chartAt E p
  let e := extChartAt IE p
  have hs : (⇑e.symm : E → M) = c.symm := by rw [extChartAt_coe_symm]; rfl
  have hr : range IE = (univ : Set E) := by simp
  have hV (V : (q : M) → TangentSpace IE q) :
      VectorField.mpullbackWithin IE IE e.symm V (range IE) =ᶠ[𝓝 (c p)] chartField V p := by
    filter_upwards [c.open_target.mem_nhds (c.map_source (mem_chart_source E p))] with z hz
    rw [VectorField.mpullbackWithin_apply,hr,mfderivWithin_univ,hs]
    let q := c.symm z
    let S : E →L[ℝ] E := mfderiv IE IE c.symm z
    let D : E →L[ℝ] E := mfderiv IE IE c q
    have hSD : S.comp D = .id ℝ E := inverse_derivatives p hz
    have hDS : D.comp S = .id ℝ E := (mdifferentiable_chart (I := IE) p).comp_symm_deriv hz
    change S.inverse (V q) = D (V q)
    rw [ContinuousLinearMap.inverse_eq hSD hDS]
  rw [VectorField.mlieBracket,VectorField.mlieBracketWithin_apply,mfderiv_extChartAt_self]
  change (ContinuousLinearMap.id ℝ E).inverse
    (VectorField.lieBracketWithin ℝ (VectorField.mpullbackWithin IE IE e.symm X (range IE))
      (VectorField.mpullbackWithin IE IE e.symm Y (range IE)) (e.symm ⁻¹' (univ : Set M) ∩ range IE)
      (c p)) = _
  rw [ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply,
    show e.symm ⁻¹' (univ : Set M) ∩ range IE = univ by rw [hr]; simp,
    VectorField.lieBracketWithin_univ]
  exact (hV X).lieBracket_vectorField_eq (hV Y)

#print axioms chartForm_nativeInsert
#print axioms chartForm_atCenter
#print axioms chartField_differentiable
#print axioms native_bracket_chart_center

end CannasHarness.Ch18ActualLieInsertion
