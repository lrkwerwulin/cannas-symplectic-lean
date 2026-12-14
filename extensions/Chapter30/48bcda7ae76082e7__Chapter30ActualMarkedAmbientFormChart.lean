import CannasHarness.Chapter30ActualCoisotropicHaarBundleIntegrand
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! The original two-form in an actual ambient-induced
trivialization of the marked tangent pullback: its flat operator
is smooth, and its coordinates use exactly the inverse of that
trivialization, not an arbitrary identification of tangent vectors. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Bundle Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles

section Flat
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous-linear currying of the actual stock two-slot tensor
into its operator to the continuous dual. -/
def actualTwoFlatCurry :
    (E [⋀^Fin 2]→L[ℝ]ℝ) →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ)) :=
  let U := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ)
    (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap
  (ContinuousLinearMap.compL ℝ E (E [⋀^Fin 1]→L[ℝ]ℝ) (E→L[ℝ]ℝ) U).comp
    (ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=E) (F:=ℝ) (n:=1)).toContinuousLinearMap

theorem actual_twoFlatCurry_apply (T : E [⋀^Fin 2]→L[ℝ]ℝ) (u v : E) :
    actualTwoFlatCurry E T u v = T ![u,v] := by
  change T.curryLeft u (fun _ : Fin 1 ↦ v) = T ![u,v]
  rw [ContinuousAlternatingMap.curryLeft_apply_apply]
  apply congrArg T
  funext j
  fin_cases j <;> rfl
end Flat

variable {W Z E M : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)

variable [IsManifold 𝓘(ℝ,E) ∞ M]

abbrev actualMarkedAmbientFrame (i : C^∞⟮IZ,Z;IM,M⟯) (p : M) :
    Bundle.Trivialization E (Bundle.TotalSpace.proj : ActualMarkedTangentBundle i→Z) :=
  (trivializationAt E (TangentSpace IM) p).pullback i

theorem actual_markedAmbientFrame_memAtlas (i : C^∞⟮IZ,Z;IM,M⟯) (p : M) :
    MemTrivializationAtlas (actualMarkedAmbientFrame i p) :=
  ⟨⟨trivializationAt E (TangentSpace IM) p,
    ⟨FiberBundle.trivialization_mem_atlas E (TangentSpace IM) p⟩,rfl⟩⟩

theorem actual_markedAmbientFrame_mem_iff (i : C^∞⟮IZ,Z;IM,M⟯) (p : M) (z : Z) :
    z ∈ (actualMarkedAmbientFrame i p).baseSet ↔ i z ∈ (chartAt E p).source := Iff.rfl

theorem actual_markedAmbientFrame_symmL_eq_inverseChart
    (i : C^∞⟮IZ,Z;IM,M⟯) (p : M) (z : Z) (hz : z ∈ (actualMarkedAmbientFrame i p).baseSet) :
    (show E→L[ℝ]E from (actualMarkedAmbientFrame i p).symmL ℝ z) =
      (show E→L[ℝ]E from mfderiv IM IM (chartAt E p).symm ((chartAt E p) (i z))) := by
  let e := trivializationAt E (TangentSpace IM) p
  have h : i z ∈ (chartAt E p).source := (actual_markedAmbientFrame_mem_iff i p z).1 hz
  have hL : (show E→L[ℝ]E from (actualMarkedAmbientFrame i p).symmL ℝ z) =
      (show E→L[ℝ]E from e.symmL ℝ (i z)) := by
    ext u
    change (actualMarkedAmbientFrame i p).symm z u = e.symm (i z) u
    have hM := (actualMarkedAmbientFrame i p).mk_symm hz u
    change (⟨z,(actualMarkedAmbientFrame i p).symm z u⟩ : ActualMarkedTangentBundle i) =
      ⟨z,e.symm (i z) u⟩ at hM
    exact Bundle.TotalSpace.mk_inj.mp hM
  rw [hL]
  have he := TangentBundle.symmL_trivializationAt (I:=IM) h
  rw [show range IM = (univ : Set E) by simp, mfderivWithin_univ] at he
  have heq : (extChartAt IM p).symm = ((chartAt E p).symm : E→M) := rfl
  have hval : (extChartAt IM p) (i z) = chartAt E p (i z) := rfl
  change (show E→L[ℝ]E from (trivializationAt E (TangentSpace IM) p).symmL ℝ (i z)) = _
  rw [he,heq,hval]

/-- Literal coefficients of the original ambient form evaluated
at the actual common base mark. -/
def actualMarkedChartTwo (om : Form E M 2) (i : C^∞⟮IZ,Z;IM,M⟯) (p : M) (z : Z) :
    E [⋀^Fin 2]→L[ℝ]ℝ :=
  Form.inChart om p ((chartAt E p) (i z))

theorem actual_markedChartTwo_eval
    (om : Form E M 2) (i : C^∞⟮IZ,Z;IM,M⟯) (p : M) (z : Z)
    (hz : z ∈ (actualMarkedAmbientFrame i p).baseSet) (u v : E) :
    actualMarkedChartTwo om i p z ![u,v] =
      Form.eval₂ om (i z) ((actualMarkedAmbientFrame i p).symmL ℝ z u)
        ((actualMarkedAmbientFrame i p).symmL ℝ z v) := by
  have h : i z ∈ (chartAt E p).source := (actual_markedAmbientFrame_mem_iff i p z).1 hz
  let d : E→L[ℝ]E := mfderiv IM IM (chartAt E p).symm ((chartAt E p) (i z))
  have hEq := actual_markedAmbientFrame_symmL_eq_inverseChart i p z hz
  change om ((chartAt E p).symm ((chartAt E p) (i z))) (fun j ↦ d (![u,v] j)) =
    om (i z) ![(actualMarkedAmbientFrame i p).symmL ℝ z u,(actualMarkedAmbientFrame i p).symmL ℝ z v]
  rw [(chartAt E p).left_inv h]
  apply congrArg (om (i z))
  funext j
  fin_cases j
  · exact (DFunLike.congr_fun hEq u).symm
  · exact (DFunLike.congr_fun hEq v).symm

/-- Genuine smoothness of the actual chartwise covariant two-tensor
on the full chart base of the original pullback. -/
theorem actual_markedChartTwo_contMDiffOn
    (om : Form E M 2) (hom : Form.IsSmooth om) (i : C^∞⟮IZ,Z;IM,M⟯) (p : M) :
    ContMDiffOn IZ 𝓘(ℝ,E [⋀^Fin 2]→L[ℝ]ℝ) ∞ (actualMarkedChartTwo om i p)
      (actualMarkedAmbientFrame i p).baseSet := by
  have hChart : ContMDiffOn IM IM ∞ (chartAt E p) (chartAt E p).source := contMDiffOn_chart
  have hBase : MapsTo i (actualMarkedAmbientFrame i p).baseSet (chartAt E p).source :=
    fun z hz ↦ (actual_markedAmbientFrame_mem_iff i p z).1 hz
  have hInto : MapsTo (fun z ↦ chartAt E p (i z))
      (actualMarkedAmbientFrame i p).baseSet (chartAt E p).target :=
    fun _ hz ↦ (chartAt E p).map_source (hBase hz)
  exact (hom p).contMDiffOn.comp (hChart.comp i.contMDiff.contMDiffOn hBase) hInto

/-- The true coefficient operator from coordinate tangents to the
continuous dual, under the same ambient-induced frame. -/
def actualMarkedChartFlat (om : Form E M 2) (i : C^∞⟮IZ,Z;IM,M⟯) (p : M) (z : Z) :
    E→L[ℝ](E→L[ℝ]ℝ) :=
  actualTwoFlatCurry E (actualMarkedChartTwo om i p z)

theorem actual_markedChartFlat_contMDiffOn
    (om : Form E M 2) (hom : Form.IsSmooth om) (i : C^∞⟮IZ,Z;IM,M⟯) (p : M) :
    ContMDiffOn IZ 𝓘(ℝ,E→L[ℝ](E→L[ℝ]ℝ)) ∞ (actualMarkedChartFlat om i p)
      (actualMarkedAmbientFrame i p).baseSet := by
  let V := E [⋀^Fin 2]→L[ℝ]ℝ
  let V' := E→L[ℝ](E→L[ℝ]ℝ)
  let C : V→L[ℝ]V' := actualTwoFlatCurry E
  have h : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V') ∞ (fun T : V ↦ C T) :=
    ContinuousLinearMap.contMDiff (𝕜:=ℝ) (E:=V) (F:=V') (n:=∞) C
  exact h.comp_contMDiffOn (actual_markedChartTwo_contMDiffOn om hom i p)

theorem actual_markedChartFlat_eval
    (om : Form E M 2) (i : C^∞⟮IZ,Z;IM,M⟯) (p : M) (z : Z)
    (hz : z ∈ (actualMarkedAmbientFrame i p).baseSet) (u v : E) :
    actualMarkedChartFlat om i p z u v =
      Form.eval₂ om (i z) ((actualMarkedAmbientFrame i p).symmL ℝ z u)
        ((actualMarkedAmbientFrame i p).symmL ℝ z v) :=
  (actual_twoFlatCurry_apply E _ u v).trans (actual_markedChartTwo_eval om i p z hz u v)

#print axioms actual_twoFlatCurry_apply
#print axioms actual_markedAmbientFrame_symmL_eq_inverseChart
#print axioms actual_markedChartTwo_eval
#print axioms actual_markedChartFlat_contMDiffOn
#print axioms actual_markedChartFlat_eval
end CannasHarness.Smooth.Ch30ActualMarkedBundles
