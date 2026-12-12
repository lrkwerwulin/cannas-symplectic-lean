import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section

open scoped ContDiff Manifold Topology
open Set Function Filter
namespace CannasHarness.Smooth.HW10Actual

universe u w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
variable [IsScalarTower ℝ ℂ E]
variable {M : Type w} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem actualComplexTransition_contDiffOn (e a : OpenPartialHomeomorph M E)
    (he : e∈atlas E M) (ha : a∈atlas E M) :
    ContDiffOn ℂ ∞ (e.symm ≫ₕ a : E→E) (e.symm ≫ₕ a).source := by
  have hg := StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ,E)) he ha
  have h := ((mem_groupoid_of_pregroupoid (PG := contDiffPregroupoid ∞ 𝓘(ℂ,E))).mp hg).1
  change ContDiffOn ℂ ∞
    (𝓘(ℂ,E) ∘ (e.symm ≫ₕ a : E→E) ∘ (𝓘(ℂ,E)).symm)
      ((𝓘(ℂ,E)).symm ⁻¹' (e.symm ≫ₕ a).source ∩ range (𝓘(ℂ,E))) at h
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,id_comp,comp_id,
    preimage_id,range_id,inter_univ] using h

/-- Same native charted space, its original complex transitions restricted
to real scalars. The real smooth atlas is not assumed as another datum. -/
theorem actualComplexAtlas_realManifold : IsManifold 𝓘(ℝ,E) ∞ M := by
  apply isManifold_of_contDiffOn
  intro e a he ha
  have h := (actualComplexTransition_contDiffOn e a he ha).restrict_scalars ℝ
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,id_comp,comp_id,
    preimage_id,range_id,inter_univ] using h

/-- The actual real manifold derivative of a complex chart is the
restriction of the true complex derivative of its coordinate transition. -/
theorem actualComplexChart_real_mfderiv_restrict (p q : M) (hq : q ∈ (chartAt E p).source) :
    letI : IsManifold 𝓘(ℝ,E) ∞ M := actualComplexAtlas_realManifold
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p : M→E) q : E→L[ℝ] E) =
      (fderiv ℂ ((chartAt E p : M→E) ∘ (chartAt E q).symm) (chartAt E q q)).restrictScalars ℝ := by
  letI : IsManifold 𝓘(ℝ,E) ∞ M := actualComplexAtlas_realManifold
  let e := chartAt E p
  let a := chartAt E q
  let t := a.symm ≫ₕ e
  have ha : q ∈ a.source := mem_chart_source E q
  have hpt : a q ∈ t.source := by
    change a q∈a.target ∧ a.symm (a q)∈e.source
    exact ⟨a.map_source ha,by rw [a.left_inv ha]; exact hq⟩
  have hc : ContDiffOn ℂ ∞ (t : E→E) t.source :=
    actualComplexTransition_contDiffOn a e (chart_mem_atlas E q) (chart_mem_atlas E p)
  have hc' : DifferentiableAt ℂ (t : E→E) (a q) :=
    (hc.differentiableOn (by simp) _ hpt).differentiableAt (t.open_source.mem_nhds hpt)
  have hr : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (e : M→E) q := by
    simpa only [extChartAt_coe,modelWithCornersSelf_coe,id_comp] using
      (mdifferentiableAt_extChartAt (I := 𝓘(ℝ,E)) (x := p) hq)
  have hU : range (𝓘(ℝ,E))=univ := by rw [modelWithCornersSelf_coe,range_id]
  change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (e : M→E) q : E→L[ℝ] E)=
    (fderiv ℂ (t : E→E) (a q)).restrictScalars ℝ
  rw [mfderiv,if_pos hr,hU,fderivWithin_univ]
  change fderiv ℝ (t : E→E) (a q)=(fderiv ℂ (t : E→E) (a q)).restrictScalars ℝ
  exact hc'.fderiv_restrictScalars (𝕜 := ℝ)

theorem actualComplexChart_preserves_mulI (p q : M) (hq : q ∈ (chartAt E p).source) (v : E) :
    letI : IsManifold 𝓘(ℝ,E) ∞ M := actualComplexAtlas_realManifold
    let D : E→L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p : M→E) q
    D (Complex.I • v)=Complex.I • D v := by
  letI : IsManifold 𝓘(ℝ,E) ∞ M := actualComplexAtlas_realManifold
  let D : E→L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p : M→E) q
  let C := fderiv ℂ ((chartAt E p : M→E) ∘ (chartAt E q).symm) (chartAt E q q)
  have hD : D=C.restrictScalars ℝ := actualComplexChart_real_mfderiv_restrict p q hq
  change D (Complex.I • v)=Complex.I • D v
  rw [hD]
  exact C.map_smul Complex.I v

#print axioms actualComplexAtlas_realManifold
#print axioms actualComplexChart_real_mfderiv_restrict
#print axioms actualComplexChart_preserves_mulI
end CannasHarness.Smooth.HW10Actual
