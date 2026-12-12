import CannasHarness.Chapter30ActualVectorBandPulledSymplectic
import CannasHarness.Chapter30NativeCouplingContraction
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-! Actual mixed normal covectors of a smooth native two-form on
the genuine vector product. This proves smoothness in the original
level atlas, rather than treating pointwise covectors as smooth. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

section OpenChart
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "IY" => 𝓘(ℝ,Y)

/-- At the genuine base of an inherited chart on an open part of
the model, the actual inverse chart derivative is the identity. -/
theorem actual_native_model_opens_inverse_chart_jet (A : Opens Y) (t : A) :
    let c := chartAt Y t
    (show Y→L[ℝ]Y from mfderiv IY IY c.symm (c t))=ContinuousLinearMap.id ℝ Y := by
  let c := chartAt Y t
  have ht : c t∈c.target := c.map_source (mem_chart_source Y t)
  have hd : MDifferentiableAt IY IY c.symm (c t) :=
    ((contMDiffOn_chart_symm (I:=IY) (n:=∞) (c t) ht).contMDiffAt
      (c.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  have hc : c t=(t:Y) := rfl
  have h := A.chartAt_subtype_val_symm_eventuallyEq (H:=Y) (x:=t)
  have hEq : (id : Y→Y)=ᶠ[𝓝 (c t)] ((Subtype.val : A→Y) ∘ c.symm) := by
    simpa only [chartAt_self_eq,OpenPartialHomeomorph.refl_symm,OpenPartialHomeomorph.refl_apply,hc,id_eq,c] using h
  let U : Y→L[ℝ]Y := mfderiv IY IY ((Subtype.val : A→Y) ∘ c.symm) (c t)
  let D : Y→L[ℝ]Y := mfderiv IY IY c.symm (c t)
  let L : Y→L[ℝ]Y := mfderiv IY IY (Subtype.val : A→Y) (c.symm (c t))
  have hC : U=L.comp D := mfderiv_comp (c t)
    ((contMDiff_subtype_val (I:=IY) (U:=A) (n:=∞)).mdifferentiableAt (by simp)) hd
  have hL : L=ContinuousLinearMap.id ℝ Y := actual_vector_open_subtype_val_mfderiv A (c.symm (c t))
  have hU : U=ContinuousLinearMap.id ℝ Y := hEq.mfderiv_eq.symm.trans mfderiv_id
  rw [hL,ContinuousLinearMap.id_comp] at hC
  exact hC.symm.trans hU
end OpenChart

variable {F Y Z : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace Z] [ChartedSpace F Z] {A : Opens Y}
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "IZ" => ModelWithCorners.prod IF IY
local notation "N" => Z×A
local notation "Alt2" => ((F×Y) [⋀^Fin 2]→L[ℝ]ℝ)
local notation "Alt1" => (F [⋀^Fin 1]→L[ℝ]ℝ)

/-- The actual bounded linear mixed-hyperplane coefficient with the
book's order (level tangent, normal tangent). -/
def actualNativeVectorBandMixedCLM (η : Y) : Alt2→L[ℝ]Alt1 :=
  -((ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ F Y)).comp
    ((ContinuousLinearMap.apply ℝ ((F×Y) [⋀^Fin 1]→L[ℝ]ℝ) ((0,η):F×Y)).comp
      ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap))

theorem actual_native_vector_band_mixed_clm_eval (η : Y) (S : Alt2) (u : F) :
    actualNativeVectorBandMixedCLM η S ![u]=S ![(u,0),(0,η)] := by
  have h : nativePairContraction S (0,η) (u,0)= -nativePairContraction S (u,0) (0,η) :=
    nativePairContraction_swap S _ _
  rw [nativePairContraction_eval,nativePairContraction_eval] at h
  have h0 : actualNativeVectorBandMixedCLM η S ![u]= -S ![(0,η),(u,0)] := by
    change -(S.curryLeft (0,η) (fun j => ( (![u] j,0) : F×Y)))=_
    rw [ContinuousAlternatingMap.curryLeft_apply_apply]
    congr 2
    funext j
    fin_cases j <;> rfl
  rw [h0,h,neg_neg]

def actualNativeVectorBandMixedForm (σ : Form (F×Y) N 2) (t : A) (η : Y) : Form F Z 1 :=
  fun z => actualNativeVectorBandMixedCLM (F:=F) η (σ (z,t))

theorem actual_native_vector_band_mixed_form_eval
    (σ : Form (F×Y) N 2) (t : A) (η : Y) (z : Z) (u : F) :
    Form.eval₁ (actualNativeVectorBandMixedForm σ t η) z u=
      Form.eval₂ σ (z,t) (u,0) (0,η) := by
  change actualNativeVectorBandMixedCLM (F:=F) η (σ (z,t)) ![u]=σ (z,t) ![(u,0),(0,η)]
  exact actual_native_vector_band_mixed_clm_eval η (σ (z,t)) u

variable [IsManifold 𝓘(ℝ,F) ∞ Z]

/-- Recover the actual mixed-normal covectors in each original
level coordinate chart using the true native product chart jet. -/
theorem actual_native_vector_band_mixed_form_smooth
    (σ : Form (F×Y) N 2) (hσ : σ.IsSmooth) (t : A) (η : Y) :
    (actualNativeVectorBandMixedForm σ t η).IsSmooth := by
  intro z
  let c := chartAt F z
  let d := chartAt Y t
  let e := chartAt (F×Y) (z,t)
  let L : Alt2→L[ℝ]Alt1 := actualNativeVectorBandMixedCLM η
  let i : F→F×Y := fun y => (y,d t)
  have hi : ContDiff ℝ ∞ i := contDiff_id.prodMk contDiff_const
  have hdt : d t∈d.target := d.map_source (mem_chart_source Y t)
  have hMaps : MapsTo i c.target e.target := fun _ hy => ⟨hy,hdt⟩
  have hSmooth : ContDiffOn ℝ ∞ (fun y => L (Form.inChart σ (z,t) (i y))) c.target :=
    L.contDiff.comp_contDiffOn ((hσ (z,t)).comp hi.contDiffOn hMaps)
  apply hSmooth.congr
  intro y hy
  let U : F→L[ℝ]F := mfderiv IF IF c.symm y
  let W : (F×Y)→L[ℝ](F×Y) := mfderiv IH IH e.symm (i y)
  have hc : MDifferentiableAt IF IF c.symm y :=
    ((contMDiffOn_chart_symm (I:=IF) (n:=∞) y hy).contMDiffAt (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt IY IY d.symm (d t) :=
    ((contMDiffOn_chart_symm (I:=IY) (n:=∞) (d t) hdt).contMDiffAt (d.open_target.mem_nhds hdt)).mdifferentiableAt (by simp)
  have hW : W=U.prodMap (ContinuousLinearMap.id ℝ Y) := by
    change mfderiv IH IH (Prod.map c.symm d.symm) (y,d t)=_
    rw [modelWithCornersSelf_prod,←chartedSpaceSelf_prod,mfderiv_prodMap hc hd,
      show mfderiv IY IY d.symm (d t)=ContinuousLinearMap.id ℝ Y from
        actual_native_model_opens_inverse_chart_jet A t]
  have he : e.symm (i y)=(c.symm y,t) := by
    change (c.symm y,d.symm (d t))=(c.symm y,t)
    rw [d.left_inv (mem_chart_source Y t)]
  apply ContinuousAlternatingMap.ext
  intro vs
  let u := vs 0
  have hv : (![u] : Fin 1→F)=vs := by funext j; fin_cases j; rfl
  rw [←hv]
  have hR : L (Form.inChart σ (z,t) (i y)) ![u]=
      Form.inChart σ (z,t) (i y) ![(u,0),(0,η)] :=
    actual_native_vector_band_mixed_clm_eval η _ u
  rw [hR]
  have hB : Form.inChart σ (z,t) (i y) ![(u,0),(0,η)]=
      Form.eval₂ σ (c.symm y,t) (U u,0) (0,η) := by
    change σ (e.symm (i y)) (fun j => W ((![(u,0),(0,η)] : Fin 2→F×Y) j))=_
    rw [he,hW]
    congr 1
    funext j
    fin_cases j <;> simp
  have hA : Form.inChart (actualNativeVectorBandMixedForm σ t η) z y ![u]=
      Form.eval₁ (actualNativeVectorBandMixedForm σ t η) (c.symm y) (U u) := by
    change (actualNativeVectorBandMixedForm σ t η) (c.symm y) (fun j => U (![u] j))=_
    congr 1
    funext j
    fin_cases j
    rfl
  rw [hA,hB,actual_native_vector_band_mixed_form_eval]

#print axioms actual_native_model_opens_inverse_chart_jet
#print axioms actual_native_vector_band_mixed_clm_eval
#print axioms actual_native_vector_band_mixed_form_eval
#print axioms actual_native_vector_band_mixed_form_smooth
end CannasHarness.Smooth.Ch30BookCircle
