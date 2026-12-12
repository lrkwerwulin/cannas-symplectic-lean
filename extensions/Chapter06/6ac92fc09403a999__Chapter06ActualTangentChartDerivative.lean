import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The actual derivative of a native smooth map in two fixed original
charts and its identity with tangent chart derivatives. Smoothness is
on the whole common chart patch, not only at the center. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1850000
noncomputable section
open Set Function Filter Topology Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Ch06NormalQuotient
variable {E F X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [TopologicalSpace Y] [ChartedSpace E Y]
local notation "IX" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,E)

def derivativeChartPatch (f : X→Y) (p : X) (q : Y) : Set X :=
  (chartAt F p).source ∩ f ⁻¹' (chartAt E q).source

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem derivativeChartPatch_open {f : X→Y} (hf : Continuous f) (p : X) (q : Y) :
    IsOpen (derivativeChartPatch (F:=F) (E:=E) f p q) :=
  (chartAt F p).open_source.inter ((chartAt E q).open_source.preimage hf)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem derivativeChartPatch_center (f : X→Y) (p : X) :
    p∈derivativeChartPatch (F:=F) (E:=E) f p (f p) :=
  ⟨mem_chart_source F p,mem_chart_source E (f p)⟩

def actualChartDerivative (f : X→Y) (p : X) (q : Y) (x : X) : F→L[ℝ] E :=
  fderiv ℝ ((chartAt E q) ∘ f ∘ (chartAt F p).symm) ((chartAt F p) x)

variable [IsManifold 𝓘(ℝ,F) ∞ X] [IsManifold 𝓘(ℝ,E) ∞ Y]

theorem actualChartDerivative_native {f : X→Y} (hf : ContMDiff IX IY ∞ f) (p : X) (q : Y)
    {x : X} (hx : x∈derivativeChartPatch (F:=F) (E:=E) f p q) :
    actualChartDerivative (F:=F) (E:=E) f p q x =
      (show E→L[ℝ]E from mfderiv IY IY (chartAt E q) (f x)).comp
        ((show F→L[ℝ]E from mfderiv IX IY f x).comp
          (show F→L[ℝ]F from mfderiv IX IX (chartAt F p).symm ((chartAt F p) x))) := by
  let c := chartAt F p
  let d := chartAt E q
  have hcx : x∈c.source := hx.1
  have hdx : f x∈d.source := hx.2
  have hc : ContMDiffOn IX IX ∞ c.symm c.target := contMDiffOn_chart_symm
  have hd : ContMDiffOn IY IY ∞ d d.source := contMDiffOn_chart
  have hi := hc.contMDiffAt (c.open_target.mem_nhds (c.map_source hcx))
  have hf' : ContMDiffAt IX IY ∞ f (c.symm (c x)) := hf.contMDiffAt
  have hpt : (f ∘ c.symm) (c x)=f x := congrArg f (c.left_inv hcx)
  have hda : ContMDiffAt IY IY ∞ d ((f ∘ c.symm) (c x)) := by
    rw [hpt]
    exact hd.contMDiffAt (d.open_source.mem_nhds hdx)
  have hdi := (hda.mdifferentiableAt (by simp))
  have hfi := (hf'.mdifferentiableAt (by simp))
  have hci := hi.mdifferentiableAt (by simp)
  have hOuter := mfderiv_comp (c x) hdi (hfi.comp (c x) hci)
  have hInner := mfderiv_comp (c x) hfi hci
  change fderiv ℝ (d ∘ f ∘ c.symm) (c x) = _
  rw [← mfderiv_eq_fderiv,hOuter,hInner,hpt,c.left_inv hcx]
  rfl

theorem actualChartDerivative_smooth {f : X→Y} (hf : ContMDiff IX IY ∞ f) (p : X) (q : Y) :
    ContMDiffOn IX 𝓘(ℝ,F→L[ℝ]E) ∞ (actualChartDerivative (F:=F) (E:=E) f p q) (derivativeChartPatch (F:=F) (E:=E) f p q) := by
  let c := chartAt F p
  let d := chartAt E q
  let g : F→Y := f ∘ c.symm
  let U := c.target ∩ g ⁻¹' d.source
  have hc : ContMDiffOn IX IX ∞ c.symm c.target := contMDiffOn_chart_symm
  have hcf : ContMDiffOn IX IX ∞ c c.source := contMDiffOn_chart
  have hd : ContMDiffOn IY IY ∞ d d.source := contMDiffOn_chart
  have hg : ContMDiffOn IX IY ∞ g c.target := hf.comp_contMDiffOn hc
  have hU : IsOpen U := hg.continuousOn.isOpen_inter_preimage c.open_target d.open_source
  have hgU : ContMDiffOn IX IY ∞ g U := hg.mono inter_subset_left
  have hD : ContDiffOn ℝ ∞ (d ∘ g) U :=
    (hd.comp hgU (fun _ hx=>hx.2)).contDiffOn
  have hDer : ContDiffOn ℝ ∞ (fderiv ℝ (d ∘ g)) U := hD.fderiv_of_isOpen hU (by simp)
  have hMap : MapsTo c (derivativeChartPatch (F:=F) (E:=E) f p q) U := by
    intro x hx
    exact ⟨c.map_source hx.1,by change f (c.symm (c x))∈d.source; rw [c.left_inv hx.1]; exact hx.2⟩
  exact hDer.contMDiffOn.comp (hcf.mono inter_subset_left) hMap

/-- The actual canonical tangent frame determined by a fixed original
chart, on that chart's full source. -/
def actualTangentChart (q x : Y) (hx : x∈(chartAt E q).source) :
    TangentSpace IY x ≃L[ℝ] E :=
  (mdifferentiable_chart (I:=IY) q).mfderiv hx

theorem actualTangentChart_symm (q x : Y) (hx : x∈(chartAt E q).source) (v : E) :
    (actualTangentChart q x hx).symm v =
      (mfderiv IY IY (chartAt E q).symm ((chartAt E q) x)) v := rfl

theorem actualTangentChart_bundle (q x : Y) (hx : x∈(chartAt E q).source) (v : TangentSpace IY x) :
    ((trivializationAt E (TangentSpace IY) q) (⟨x,v⟩ : TangentBundle IY Y)).2 =
      actualTangentChart q x hx v := by
  rw [TangentBundle.trivializationAt_apply]
  exact DFunLike.congr_fun (mfderiv_chartAt_eq_tangentCoordChange (I:=IY) hx).symm v

theorem chartDerivative_intertwines_actual (f : X→Y) (hf : ContMDiff IX IY ∞ f)
    (p : X) (q : Y) {x : X} (hx : x∈derivativeChartPatch (F:=F) (E:=E) f p q) (v : TangentSpace IX x) :
    actualChartDerivative (F:=F) (E:=E) f p q x (actualTangentChart p x hx.1 v) =
      actualTangentChart q (f x) hx.2 ((mfderiv IX IY f x) v) := by
  rw [actualChartDerivative_native hf p q hx]
  change (mfderiv IY IY (chartAt E q) (f x)) ((mfderiv IX IY f x)
    ((actualTangentChart p x hx.1).symm (actualTangentChart p x hx.1 v)))=_
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem chartDerivative_id_transition (p q : Y) {x : Y}
    (hp : x∈(chartAt E p).source) (hq : x∈(chartAt E q).source) (v : E) :
    actualChartDerivative (F:=E) (E:=E) (id : Y→Y) p q x v =
      actualTangentChart q x hq ((actualTangentChart p x hp).symm v) := by
  have h := chartDerivative_intertwines_actual (id : Y→Y) contMDiff_id p q ⟨hp,hq⟩
    ((actualTangentChart p x hp).symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply,mfderiv_id] at h
  exact h

#print axioms actualChartDerivative_native
#print axioms actualChartDerivative_smooth
#print axioms actualTangentChart_bundle
#print axioms chartDerivative_intertwines_actual
end CannasHarness.Ch06NormalQuotient
