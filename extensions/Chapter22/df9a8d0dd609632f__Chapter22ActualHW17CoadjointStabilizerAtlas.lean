import CannasHarness.Chapter22ActualHW17CoadjointStabilizerBaseChart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! The actual coadjoint stabilizer gets its genuine embedded smooth
Lie subgroup structure from translated vertical slices. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function Filter ChartedSpace IsManifold
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local notation "D" => (E →L[ℝ] ℝ)
local notation "St[" η "]" => (actualCoadjointStabilizer (G := G) I η : Type _)
local notation "K[" η "]" => stabilizerHorzKernelAtOne (G := G) I η
local notation "J[" η "]" => 𝓘(ℝ,K[η])

def actualBaseStabilizerChart (ξ : E →L[ℝ] ℝ) : NativeStabilizerBaseChart (G := G) I ξ :=
  Classical.choice (actualNativeStabilizerBaseChart (G := G) I ξ)

def nativeTranslatedStabilizerChart (ξ : E →L[ℝ] ℝ) (a : St[ξ]) :
    OpenPartialHomeomorph St[ξ] K[ξ] := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let P := actualBaseStabilizerChart (G := G) I ξ
  exact
    { toFun := fun b => P.chart (a⁻¹*b)
      invFun := fun k => a * P.chart.symm k
      source := (fun b : St[ξ] => a⁻¹*b) ⁻¹' P.chart.source
      target := P.chart.target
      map_source' := by intro b hb; exact P.chart.map_source hb
      map_target' := by
        intro k hk
        change a⁻¹ * (a * P.chart.symm k) ∈ P.chart.source
        rw [inv_mul_cancel_left]
        exact P.chart.map_target hk
      left_inv' := by
        intro b hb
        rw [P.chart.left_inv hb,mul_inv_cancel_left]
      right_inv' := by
        intro k hk
        rw [inv_mul_cancel_left,P.chart.right_inv hk]
      open_source := P.chart.open_source.preimage (continuous_const_mul _)
      open_target := P.chart.open_target
      continuousOn_toFun := P.chart.continuousOn.comp (continuous_const_mul _).continuousOn (fun _ h => h)
      continuousOn_invFun := (continuous_const_mul _).comp_continuousOn P.chart.symm.continuousOn }

theorem nativeTranslatedStabilizerChart_base (ξ : D) (a : St[ξ]) :
    a ∈ (nativeTranslatedStabilizerChart I ξ a).source := by
  change a⁻¹*a ∈ (actualBaseStabilizerChart (G := G) I ξ).chart.source
  rw [inv_mul_cancel]
  exact (actualBaseStabilizerChart (G := G) I ξ).baseMem

theorem nativeTranslatedStabilizerChart_exactSource (ξ : D) (a b : St[ξ]) :
    b ∈ (nativeTranslatedStabilizerChart I ξ a).source ↔
      a.val⁻¹*b.val ∈ (actualBaseStabilizerChart (G := G) I ξ).ambientSource := by
  let P := actualBaseStabilizerChart (G := G) I ξ
  change a⁻¹*b ∈ P.chart.source ↔ _
  rw [P.exactSource]
  rfl

theorem nativeTranslatedStabilizerChart_apply (ξ : D) (a b : St[ξ])
    (hb : b ∈ (nativeTranslatedStabilizerChart I ξ a).source) :
    nativeTranslatedStabilizerChart I ξ a b =
      (actualBaseStabilizerChart (G := G) I ξ).ambientForward (a.val⁻¹*b.val) :=
  ((actualBaseStabilizerChart (G := G) I ξ).agreeForward (a⁻¹*b) hb).symm

theorem nativeTranslatedStabilizerChart_symm_apply (ξ : D) (a : St[ξ]) (k : K[ξ]) :
    ((nativeTranslatedStabilizerChart I ξ a).symm k).val =
      a.val * ((actualBaseStabilizerChart (G := G) I ξ).chart.symm k).val := rfl

abbrev nativeStabilizerChartedSpace (ξ : D) : ChartedSpace K[ξ] St[ξ] where
  atlas := range (nativeTranslatedStabilizerChart I ξ)
  chartAt := nativeTranslatedStabilizerChart I ξ
  mem_chart_source := nativeTranslatedStabilizerChart_base I ξ
  chart_mem_atlas := fun a => mem_range_self a

theorem nativeStabilizerTransition_smooth (ξ : D) (a b : St[ξ]) :
    ContDiffOn ℝ ∞ ((nativeTranslatedStabilizerChart I ξ b) ∘ (nativeTranslatedStabilizerChart I ξ a).symm)
      ((nativeTranslatedStabilizerChart I ξ a).symm.trans (nativeTranslatedStabilizerChart I ξ b)).source := by
  let P := actualBaseStabilizerChart (G := G) I ξ
  let A := nativeTranslatedStabilizerChart I ξ a
  let B := nativeTranslatedStabilizerChart I ξ b
  let U := (A.symm.trans B).source
  let v : K[ξ] → G := fun k => b.val⁻¹ * (a.val * (P.chart.symm k).val)
  have ha : ContMDiff I I ∞ (fun g : G => a.val*g) := contMDiff_mul_left (I := I) (n := ∞)
  have hb : ContMDiff I I ∞ (fun g : G => b.val⁻¹*g) := contMDiff_mul_left (I := I) (n := ∞)
  have hv : ContMDiffOn J[ξ] I ∞ v U :=
    (hb.comp_contMDiffOn (ha.comp_contMDiffOn P.smoothInverse)).mono (fun _ h => h.1)
  have hm : MapsTo v U P.ambientSource := by
    intro k hk
    exact (nativeTranslatedStabilizerChart_exactSource I ξ b (A.symm k)).mp hk.2
  have h := (P.smoothForward.comp hv hm).contDiffOn
  apply h.congr
  intro k hk
  exact nativeTranslatedStabilizerChart_apply I ξ b (A.symm k) hk.2

theorem nativeStabilizerIsManifold (ξ : D) :
    letI : ChartedSpace K[ξ] St[ξ] := nativeStabilizerChartedSpace (G := G) I ξ
    IsManifold J[ξ] ∞ St[ξ] := by
  letI : ChartedSpace K[ξ] St[ξ] := nativeStabilizerChartedSpace (G := G) I ξ
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  simpa [mfld_simps,OpenPartialHomeomorph.coe_trans] using nativeStabilizerTransition_smooth I ξ a b

#print axioms nativeTranslatedStabilizerChart_apply
#print axioms nativeStabilizerTransition_smooth
#print axioms nativeStabilizerIsManifold
end CannasHarness.Smooth.Ch22HW17.NativeGroup
