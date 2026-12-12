import CannasHarness.Chapter25ActualHW19UnitaryBase
import CannasHarness.CodexAIGCMomentMaps
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Translated logarithm charts give the actual matrix unitary subtype
its Lie manifold structure and its native skew-Hermitian identity tangent. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology
open Set Filter Function ChartedSpace IsManifold NormedSpace
namespace CannasHarness.Smooth.Ch25HW19Unitary
open Ch21HW16
open scoped CannasHarness.Smooth.Ch25HW19Unitary

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "K" => UnitaryModel ι
local notation "IK" => 𝓘(ℝ,K)
local notation "IM" => 𝓘(ℝ,M)
attribute [local instance] hw16MatrixContinuousStar

theorem unitaryLeftMul_continuous (a : U) : Continuous (fun b : U => a*b) := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous (fun b : U => (a:M)*(b:M))
  exact continuous_const.mul continuous_subtype_val

def unitaryTranslatedChart (a : U) : OpenPartialHomeomorph U K :=
  let P := unitaryBaseChart ι
  { toFun := fun b => P (a⁻¹*b)
    invFun := fun X => a*unitaryExp X
    source := (fun b => a⁻¹*b) ⁻¹' P.source
    target := P.target
    map_source' := fun _ h => P.map_source h
    map_target' := by
      intro X hX
      change a⁻¹ * (a * P.symm X) ∈ P.source
      rw [inv_mul_cancel_left]
      exact P.map_target hX
    left_inv' := by
      intro b hb
      change a * P.symm (P (a⁻¹*b)) = b
      rw [P.left_inv hb,mul_inv_cancel_left]
    right_inv' := by
      intro X hX
      change P (a⁻¹ * (a * P.symm X)) = X
      rw [inv_mul_cancel_left,P.right_inv hX]
    open_source := P.open_source.preimage (unitaryLeftMul_continuous a⁻¹)
    open_target := P.open_target
    continuousOn_toFun := P.continuousOn.comp (unitaryLeftMul_continuous a⁻¹).continuousOn
      (fun _ h => h)
    continuousOn_invFun := (unitaryLeftMul_continuous a).comp_continuousOn P.symm.continuousOn }

theorem unitaryTranslatedChart_center (a : U) : a ∈ (unitaryTranslatedChart a).source := by
  change a⁻¹*a ∈ (unitaryBaseChart ι).source
  rw [inv_mul_cancel]
  exact unitaryBaseChart_one_mem

def unitaryAmbientCoord (a : U) (B : M) : K :=
  skewProject ι ((ambientUnitaryLog ι).expChart.symm (((a⁻¹ : U) : M) * B))

theorem unitaryTranslatedChart_eq (a b : U) :
    unitaryTranslatedChart a b = unitaryAmbientCoord a (b:M) := rfl

theorem unitaryTranslatedChart_source (a b : U) :
    b ∈ (unitaryTranslatedChart a).source ↔
      ((a⁻¹ : U) : M) * (b:M) ∈ (ambientUnitaryLog ι).expChart.target := Iff.rfl

theorem unitaryTranslatedChart_symm_val (a : U) (X : K) :
    ((unitaryTranslatedChart a).symm X : M) = (a:M) * exp (X:M) := rfl

theorem unitaryTranslatedChart_symm_val_smooth (a : U) :
    ContDiff ℝ ∞ (fun X : K => ((unitaryTranslatedChart a).symm X : M)) :=
  (contDiff_const : ContDiff ℝ ∞ (fun _ : K => (a:M))).mul unitaryExp_val_smooth

theorem unitaryAmbientCoord_smoothAt_of_mem (a : U) {B : M}
    (hB : ((a⁻¹ : U) : M) * B ∈ (ambientUnitaryLog ι).expChart.target) :
    ContDiffAt ℝ ∞ (unitaryAmbientCoord a) B := by
  let P := ambientUnitaryLog ι
  have h := (unitaryLogChart_extend_smooth _ hB).contDiffAt (P.expChart.open_target.mem_nhds hB)
  exact h.comp B (contDiff_const.mul contDiff_id).contDiffAt

theorem unitaryTransition_smooth (a b : U) :
    ContDiffOn ℝ ∞ (unitaryTranslatedChart b ∘ (unitaryTranslatedChart a).symm)
      (((unitaryTranslatedChart a).symm.trans (unitaryTranslatedChart b)).source) := by
  intro X hX
  let A := unitaryTranslatedChart a
  let B := unitaryTranslatedChart b
  change X ∈ A.target ∧ A.symm X ∈ B.source at hX
  have hL := unitaryAmbientCoord_smoothAt_of_mem b
    ((unitaryTranslatedChart_source b (A.symm X)).mp hX.2)
  have hR : ContDiffAt ℝ ∞ (fun k : K => (A.symm k : M)) X :=
    (unitaryTranslatedChart_symm_val_smooth a).contDiffAt
  change ContDiffWithinAt ℝ ∞ (unitaryAmbientCoord b ∘ (fun k : K => (A.symm k : M)))
    (((A.symm.trans B)).source) X
  exact (hL.comp (f := fun k : K => (A.symm k : M)) X hR).contDiffWithinAt

variable (ι) in
scoped instance unitaryCharted :
    ChartedSpace K U where
  atlas := range (unitaryTranslatedChart (ι := ι))
  chartAt := unitaryTranslatedChart
  mem_chart_source := unitaryTranslatedChart_center
  chart_mem_atlas := fun a => mem_range_self a

variable (ι) in
scoped instance unitaryIsManifold :
    IsManifold IK ∞ U := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  simpa [mfld_simps,OpenPartialHomeomorph.coe_trans] using unitaryTransition_smooth a b

theorem unitaryChart_inMaximalAtlas (a : U) :
    unitaryTranslatedChart a ∈ maximalAtlas IK ∞ U :=
  subset_maximalAtlas ⟨a,rfl⟩

variable (ι) in
def unitaryIncl : U → M := Subtype.val

theorem unitaryIncl_smooth : ContMDiff IK IM ∞ (unitaryIncl ι) := by
  intro a
  let e := unitaryTranslatedChart a
  let i := unitaryIncl ι
  have ha : a ∈ e.source := unitaryTranslatedChart_center a
  have he : ContMDiffAt IK IK ∞ e a :=
    contMDiffAt_of_mem_maximalAtlas (unitaryChart_inMaximalAtlas a) ha
  have h : ContMDiffAt IK IM ∞ (i ∘ e.symm) (e a) :=
    (unitaryTranslatedChart_symm_val_smooth a).contDiffAt.contMDiffAt
  apply (h.comp a he).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds ha] with b hb
  change i b = i (e.symm (e b))
  rw [e.left_inv hb]

theorem unitarySmooth_of_ambient
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    (I : ModelWithCorners ℝ E H) {f : N → U}
    (hf : ContMDiff I IM ∞ (unitaryIncl ι ∘ f)) : ContMDiff I IK ∞ f := by
  intro x
  let a := f x
  let e := unitaryTranslatedChart a
  have hx : a ∈ e.source := unitaryTranslatedChart_center a
  have he := contMDiffAt_symm_of_mem_maximalAtlas
    (unitaryChart_inMaximalAtlas a) (e.map_source hx)
  have hC : ContMDiffAt IM IK ∞ (unitaryAmbientCoord a) (a:M) :=
    (unitaryAmbientCoord_smoothAt_of_mem a ((unitaryTranslatedChart_source a a).mp hx)).contMDiffAt
  have hfc : Continuous f := Topology.IsInducing.subtypeVal.continuous_iff.mpr hf.continuous
  have hN := hfc.continuousAt (e.open_source.mem_nhds hx)
  have h' := hC.comp (f := unitaryIncl ι ∘ f) x hf.contMDiffAt
  have h : ContMDiffAt I IK ∞ (e ∘ f) x := h' 
  apply (he.comp x h).congr_of_eventuallyEq
  filter_upwards [hN] with y hy
  exact (e.left_inv hy).symm

variable (ι) in
scoped instance actualUnitaryLieGroup :
    LieGroup IK ∞ U := by
  let i := unitaryIncl ι
  have hs := unitaryIncl_smooth (ι := ι)
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · apply unitarySmooth_of_ambient (ModelWithCorners.prod IK IK)
    change ContMDiff (ModelWithCorners.prod IK IK) IM ∞ (fun p : U × U => i p.1 * i p.2)
    have hL : ContMDiff (ModelWithCorners.prod IK IK) IM ∞ (fun p : U × U => i p.1) :=
      hs.comp contMDiff_fst
    have hR : ContMDiff (ModelWithCorners.prod IK IK) IM ∞ (fun p : U × U => i p.2) :=
      hs.comp contMDiff_snd
    have hMul : ContMDiff IM 𝓘(ℝ,M →L[ℝ] M) ∞ (ContinuousLinearMap.mul ℝ M) :=
      (ContinuousLinearMap.mul ℝ M).contDiff.contMDiff
    exact (hMul.comp hL).clm_apply hR
  · apply unitarySmooth_of_ambient IK
    change ContMDiff IK IM ∞ (fun a : U => star (i a))
    let s : M →L[ℝ] M := (starL' ℝ : M ≃L[ℝ] M).toContinuousLinearMap
    exact s.contDiff.contMDiff.comp hs

theorem unitaryExp_native_smooth : ContMDiff IK IK ∞ (unitaryExp (ι := ι)) :=
  unitarySmooth_of_ambient IK unitaryExp_val_smooth.contMDiff

theorem unitaryExp_mfderiv_zero :
    mfderiv IK IK (unitaryExp (ι := ι)) 0 = (1 : K →L[ℝ] K) := by
  have h := mfderivWithin_range_extChartAt_symm (I := IK) (x := (1 : U))
  change mfderivWithin IK IK (unitaryTranslatedChart (1 : U)).symm (range (id : K → K))
    (unitaryTranslatedChart (1 : U) 1) = _ at h
  have hz : unitaryTranslatedChart (1 : U) 1 = 0 := by
    change unitaryBaseChart ι ((1 : U)⁻¹*1) = 0
    rw [inv_mul_cancel,unitaryBaseChart_at_one]
  have hs : ((unitaryTranslatedChart (1 : U)).symm : K → U) = unitaryExp := by
    funext X
    change (1 : U) * unitaryExp X = unitaryExp X
    rw [one_mul]
  rw [hs,hz,Set.range_id,mfderivWithin_univ] at h
  exact h

/-- The chart tangent is identified with the real skew submodule by
the derivative of the actual matrix inclusion, with no scale change. -/
theorem unitaryIncl_derivative_at_one (X : K) :
    mfderiv IK IM (unitaryIncl ι) (1 : U) X = (X:M) := by
  let q : ℝ → K := fun t => t • X
  let e : K → U := unitaryExp
  let i : U → M := unitaryIncl ι
  have hq : HasMFDerivAt 𝓘(ℝ,ℝ) IK q 0 (ContinuousLinearMap.toSpanSingleton ℝ X) :=
    by simpa only [id_eq,one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const X).hasFDerivAt.hasMFDerivAt)
  have q0 : q 0 = 0 := zero_smul _ _
  have e0 : e (q 0) = 1 := by simp only [q0,e,unitaryExp_zero]
  have he : MDifferentiableAt IK IK e (q 0) :=
    unitaryExp_native_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hi : MDifferentiableAt IK IM i (e (q 0)) :=
    unitaryIncl_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have h := (hi.hasMFDerivAt.comp (q 0) he.hasMFDerivAt).comp (0 : ℝ) hq
  have d := h.hasFDerivAt.hasDerivAt.unique (unitaryExp_ambientDerivAt_zero X)
  change mfderiv IK IM i (e (q 0)) (mfderiv IK IK e (q 0) ((1 : ℝ) • X)) = (X:M) at d
  rw [e0,q0,one_smul,unitaryExp_mfderiv_zero] at d
  exact d

theorem unitaryNativeAdjoint_value (g : U) (X : K) :
    ((show K from adjointAtOne (D := K) g X) : M) = (g:M) * (X:M) * ((g⁻¹ : U):M) := by
  let c : U → U := fun h => g*h*g⁻¹
  let i : U → M := unitaryIncl ι
  have hc : ContMDiff IK IK ∞ c := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have h : c 1 = 1 := by dsimp only [c]; rw [mul_one,mul_inv_cancel]
  have h1 := mfderiv_comp (1 : U)
    (unitaryIncl_smooth.contMDiffAt.mdifferentiableAt (by simp))
    (hc.contMDiffAt.mdifferentiableAt (by simp))
  have h2 : (i ∘ c) = (fun A : M => (g:M)*A*((g⁻¹:U):M)) ∘ i := rfl
  have hL : ContDiff ℝ ∞ (fun A : M => (g:M)*A*((g⁻¹:U):M)) :=
    (contDiff_const.mul contDiff_id).mul contDiff_const
  have h3 := mfderiv_comp (1 : U)
    (hL.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    (unitaryIncl_smooth.contMDiffAt.mdifferentiableAt (by simp))
  change mfderiv IK IM ((fun A : M => (g:M)*A*((g⁻¹:U):M)) ∘ i) 1 = _ at h3
  rw [h2,h,h3] at h1
  have h4 := congrArg (fun L : K →L[ℝ] M => L X) h1
  change mfderiv IM IM (fun A : M => (g:M)*A*((g⁻¹:U):M)) (i 1)
      (mfderiv IK IM i 1 X) = mfderiv IK IM i 1 (adjointAtOne (D := K) g X) at h4
  rw [unitaryIncl_derivative_at_one,unitaryIncl_derivative_at_one,mfderiv_eq_fderiv] at h4
  let L : M →L[ℝ] M := ((ContinuousLinearMap.mul ℝ M).flip ((g⁻¹:U):M)).comp
    (ContinuousLinearMap.mul ℝ M (g:M))
  change fderiv ℝ L (i 1) (X:M) = _ at h4
  rw [L.hasFDerivAt.fderiv] at h4
  exact h4.symm

#print axioms unitaryIsManifold
#print axioms unitaryIncl_smooth
#print axioms unitarySmooth_of_ambient
#print axioms actualUnitaryLieGroup
#print axioms unitaryIncl_derivative_at_one
#print axioms unitaryNativeAdjoint_value
end CannasHarness.Smooth.Ch25HW19Unitary
