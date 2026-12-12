import CannasHarness.Chapter18NativeLocalFlowGermRepair
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-! A TRUE native smooth left-invariant group trajectory, constructed
from original Lie multiplication and checked local ODE existence. No
stabilizer curve or one-parameter/exponential witness is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeLeftInvariantGroupCurve
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch06CompactFlowUniformization
open CannasHarness.Smooth.Ch18NativeLocalFlowGermRepair
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Actual C∞, not just the standard finite-C² wrapper. -/
theorem nativeLeftInvariantSection_smooth (b : D) :
    ContMDiff ID (ID).tangent ∞
      (fun g : G ↦ (⟨g,mfderiv ID ID (fun h : G ↦ g*h) 1 b⟩ : TangentBundle ID G)) := by
  let fg : G→TangentBundle ID G := fun g ↦ TotalSpace.mk' D g 0
  have sfg : ContMDiff ID (ID).tangent ∞ fg := contMDiff_zeroSection _ _
  let fv : G→TangentBundle ID G := fun _ ↦ TotalSpace.mk' D 1 b
  have sfv : ContMDiff ID (ID).tangent ∞ fv := contMDiff_const
  let F1 : G→(TangentBundle ID G×TangentBundle ID G) := fun g ↦ (fg g,fv g)
  have S1 := sfg.prodMk sfv
  let F2 : (TangentBundle ID G×TangentBundle ID G)→TangentBundle ((ID).prod ID) (G×G) :=
    (equivTangentBundleProd ID G ID G).symm
  have S2 : ContMDiff ((ID).tangent.prod (ID).tangent) ((ID).prod ID).tangent ∞ F2 :=
    contMDiff_equivTangentBundleProd_symm
  let F3 : TangentBundle ((ID).prod ID) (G×G)→TangentBundle ID G :=
    tangentMap ((ID).prod ID) ID (fun z : G×G ↦ z.1*z.2)
  have S3 : ContMDiff ((ID).prod ID).tangent (ID).tangent ∞ F3 := by
    apply ContMDiff.contMDiff_tangentMap _ (m := ∞) le_rfl
    simpa using contMDiff_mul ID ∞
  have hs := (S3.comp S2).comp S1
  convert! hs with g
  · simp [F2,F3,fg,fv]
  · simp only [comp_apply,tangentMap,F3,F2,fg,fv]
    rw [mfderiv_prod_eq_add_apply ((contMDiff_mul ID ∞).mdifferentiableAt (by simp))]
    simp +instances [equivTangentBundleProd]

/-- Literal original left-invariant field, not a chosen chart model. -/
def nativeLeftInvariantField (b : D) : SmoothVectorField D G where
  atPoint g := mfderiv ID ID (fun h : G ↦ g*h) 1 b
  smooth := nativeLeftInvariantSection_smooth b

theorem nativeLeftInvariantField_at_unit (b : D) :
    (nativeLeftInvariantField (G := G) b).atPoint 1=b := by
  change mfderiv ID ID (fun h : G ↦ 1*h) 1 b=b
  have hFun : (fun h : G ↦ 1*h)=id := funext one_mul
  rw [hFun,mfderiv_id]
  rfl

/-- Genuine native local integral curve with the prescribed ORIGINAL
unit tangent. No full group law or H-membership is asserted here. -/
theorem exists_native_leftInvariant_group_curve [FiniteDimensional ℝ D] (b : D) :
    ∃ (eps : ℝ) (gamma : ℝ→G),0<eps ∧ gamma 0=1 ∧
      ContMDiffOn IR ID ∞ gamma (Ioo (-eps) eps) ∧
      IsMIntegralCurveOn (I := ID) gamma (nativeLeftInvariantField (G := G) b).atPoint (Ioo (-eps) eps) ∧
      mfderiv IR ID gamma 0 (1 : ℝ)=b := by
  obtain ⟨L⟩ := exists_localFlowGerm (nativeLeftInvariantField (G := G) b) (1 : G)
  let gamma : ℝ→G := fun t ↦ L.timeMap (t,1)
  have hg0 : gamma 0=1 := L.initial 1 L.mem_neighborhood
  have hCurve := L.equation 1 L.mem_neighborhood
  have h0 : (0 : ℝ)∈Ioo (-L.radius) L.radius := ⟨neg_lt_zero.mpr L.positive,L.positive⟩
  refine ⟨L.radius,gamma,L.positive,hg0,?_,hCurve,?_⟩
  · exact L.smooth.comp ((contMDiff_id.prodMk contMDiff_const).contMDiffOn)
      (fun t ht ↦ ⟨ht,L.mem_neighborhood⟩)
  · have hd := (hCurve 0 h0).hasMFDerivAt (isOpen_Ioo.mem_nhds h0)
    rw [hd.mfderiv]
    change (1 : ℝ)•(nativeLeftInvariantField (G := G) b).atPoint (gamma 0)=b
    rw [one_smul,hg0,nativeLeftInvariantField_at_unit]

end CannasHarness.Chapter28NativeLeftInvariantGroupCurve
