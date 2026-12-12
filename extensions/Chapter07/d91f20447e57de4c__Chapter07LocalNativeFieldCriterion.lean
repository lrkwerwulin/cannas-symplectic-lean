import CannasHarness.Chapter06TimeChartPushback
import CannasHarness.Chapter10GrayNativeAtlasRepair
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch07LocalNativeFieldCriterion
open Ch06TimeChartPushback Ch10GrayNativeAtlasRepair
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => ModelWithCorners.prod IR IE

/-- A genuine local coordinate-field germ determines a genuinely
smooth map into native TM. Only an actual pointwise germ and local
coefficient smoothness are used, not any fictitious product topology
on original tangent fibres or supplied native section smoothness. -/
theorem native_section_smoothAt_of_chart_germ
    (X : ℝ→(x : M)→TangentSpace IE x) (p : M) (z : ℝ×M)
    (hx : z.2∈(chartAt E p).source) (g : ℝ×E→E)
    (hg : ContDiffAt ℝ ∞ g (z.1,chartAt E p z.2))
    (hX : ∀ᶠ q : ℝ×M in 𝓝 z,
      chartDerivative (E := E) p q.2 (X q.1 q.2)=g (q.1,chartAt E p q.2)) :
    ContMDiffAt IS (IE).tangent ∞
      (fun q : ℝ×M=>(⟨q.2,X q.1 q.2⟩ : TangentBundle IE M)) z := by
  let e := chartAt E p
  have he : ContMDiffAt IE IE ∞ e z.2 :=
    (contMDiffOn_chart (I := IE) (x := p) z.2 hx).contMDiffAt (e.open_source.mem_nhds hx)
  have hA : ContMDiffAt IS IE ∞ (fun q : ℝ×M=>e q.2) z :=
    he.comp z contMDiffAt_snd
  have hpair : ContMDiffAt IS 𝓘(ℝ,ℝ×E) ∞ (fun q : ℝ×M=>(q.1,e q.2)) z :=
    contMDiffAt_fst.prodMk_space hA
  have hB : ContMDiffAt IS IE ∞ (fun q : ℝ×M=>g (q.1,e q.2)) z :=
    hg.contMDiffAt.comp z hpair
  let Q (q : ℝ×M) : TangentBundle IE E := ⟨e q.2,g (q.1,e q.2)⟩
  have hQ : ContMDiffAt IS (IE).tangent ∞ Q z := by
    change ContMDiffAt IS (IE).tangent ∞
      ((tangentBundleModelSpaceDiffeomorph IE (⊤ : ℕ∞)).symm ∘
        fun q : ℝ×M=>(e q.2,g (q.1,e q.2))) z
    apply (tangentBundleModelSpaceDiffeomorph IE (⊤ : ℕ∞)).symm.contMDiffAt.comp z
    rw [←modelWithCornersSelf_prod]
    exact hA.prodMk_space hB
  have hInv : ContMDiffOn IE IE ∞ e.symm e.target := contMDiffOn_chart_symm
  have hT := hInv.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    e.open_target.uniqueMDiffOn
  have hzQ : (Q z).proj∈e.target := e.map_source hx
  have hopen : IsOpen ((TotalSpace.proj : TangentBundle IE E→E)⁻¹' e.target) :=
    e.open_target.preimage (FiberBundle.continuous_proj E (TangentSpace IE (M := E)))
  have hTA : ContMDiffAt (IE).tangent (IE).tangent ∞
      (tangentMapWithin IE IE e.symm e.target) (Q z) :=
    (hT (Q z) hzQ).contMDiffAt (hopen.mem_nhds hzQ)
  apply (hTA.comp z hQ).congr_of_eventuallyEq
  have hchart : ∀ᶠ q : ℝ×M in 𝓝 z,q.2∈e.source :=
    (e.open_source.preimage continuous_snd).mem_nhds hx
  filter_upwards [hX,hchart] with q hq hsrc
  have hpush : X q.1 q.2=chartPushback p g q.1 q.2 := by
    rw [chartPushback_eq g q.1 hsrc]
    change (show E from X q.1 q.2)=chartInverseDerivative (E := E) p (e q.2) (g (q.1,e q.2))
    rw [←hq]
    exact (chartDerivative_left_inv p hsrc (show E from X q.1 q.2)).symm
  exact (congrArg (fun v : TangentSpace IE q.2=>(⟨q.2,v⟩ : TangentBundle IE M)) hpush).trans
    (chartPushback_total_eq_tangentMapWithin g q.1 hsrc)

#print axioms native_section_smoothAt_of_chart_germ
end CannasHarness.Smooth.Ch07LocalNativeFieldCriterion
