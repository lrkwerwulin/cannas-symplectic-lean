import CannasHarness.Chapter30ActualSameWindowLabelIsotropyAlgebra

/-! A discrepancy between labels at the same actual representatives
belongs to the actual target isotropy, hence to the target chart's
stabilizer. The two actual lifts have the precise same source and
differ there by that stabilizer's true derivative action. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSameWindowLabelAmbiguity
open Ch30ActualLevelIsotropyLinearization Ch30ActualSameWindowIsotropyOverlap Ch30FiniteStabilizerChart

variable {H E L : Type*} [Group H] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [MulAction H L]
local notation "IE" => 𝓘(ℝ,E)

def ActualOverlapLabelGermModuloAt {x₁ x₂ : L}
    (C₁ : ActualSeparatedIsotropyLinearization H E x₁)
    (C₂ : ActualSeparatedIsotropyLinearization H E x₂) (h k : H) (u v : L)
    (T S : Diffeomorph IE IE L L ∞) (d : MulAction.stabilizer H x₂) : Prop :=
  let F := actualIsotropyChartOverlapLift C₁.chart C₂.chart T
  let G := actualIsotropyChartOverlapLift C₁.chart C₂.chart S
  let J := actualStabilizerNativeJet (E:=E) x₂ d
  d.val=k*h⁻¹ ∧ d.val∈MulAction.stabilizer H v ∧ F.source=G.source ∧
    C₁.chart u∈F.source ∧ J (C₂.chart v)=C₂.chart v ∧
    EqOn (G : E→E) (fun z=>J (F z)) F.source ∧
    (G : E→E)=ᶠ[𝓝 (C₁.chart u)](fun z=>J (F z))

theorem actual_overlap_label_germ_modulo_target_at {x₁ x₂ : L}
    (C₁ : ActualSeparatedIsotropyLinearization H E x₁)
    (C₂ : ActualSeparatedIsotropyLinearization H E x₂) (h k : H) (u v : L)
    (hu : u∈C₁.neighborhood.carrier) (hv : v∈C₂.neighborhood.carrier)
    (hh : h•u=v) (hk : k•u=v)
    (T S : Diffeomorph IE IE L L ∞)
    (hT : (T : L→L)=fun z=>h•z) (hS : (S : L→L)=fun z=>k•z) :
    ∃ d : MulAction.stabilizer H x₂,ActualOverlapLabelGermModuloAt C₁ C₂ h k u v T S d := by
  let F := actualIsotropyChartOverlapLift C₁.chart C₂.chart T
  let G := actualIsotropyChartOverlapLift C₁.chart C₂.chart S
  let a := k*h⁻¹
  have ha : a∈MulAction.stabilizer H v := (actual_overlap_label_target_difference_iff hh k).mp hk
  let d : MulAction.stabilizer H x₂ :=
    ⟨a,actual_overlap_point_stabilizer_le_chart_center C₂.neighborhood hv ha⟩
  let J := actualStabilizerNativeJet (E:=E) x₂ d
  have he (z : L) : S z=d.val•T z := by
    calc
      S z=k•z := congrFun hS z
      _ = d.val•(h•z) := by
        change k•z=(k*h⁻¹)•(h•z)
        rw [mul_smul,inv_smul_smul]
      _ = d.val•T z := congrArg (fun w : L=>d.val•w) (congrFun hT z).symm
  have hd (z : L) : T z∈C₂.chart.source ↔ S z∈C₂.chart.source := by
    rw [C₂.source_eq,he z]
    exact (C₂.neighborhood.invariant d (T z)).symm
  have hDom : F.source=G.source := by
    rw [actual_isotropy_overlap_lift_source,actual_isotropy_overlap_lift_source]
    apply Set.ext
    intro z
    exact and_congr Iff.rfl (hd (C₁.chart.symm z))
  have hBase : C₁.chart u∈F.source :=
    (actual_isotropy_overlap_lift_rep C₁.chart C₂.chart T u v
      (C₁.source_eq.symm ▸ hu) (C₂.source_eq.symm ▸ hv) ((congrFun hT u).trans hh)).1
  have hFix : J (C₂.chart v)=C₂.chart v := by
    have hs : d.val•v=v := MulAction.mem_stabilizer_iff.mp ha
    have he' := (C₂.forwards d v (C₂.source_eq.symm ▸ hv)).2
    exact he'.symm.trans (congrArg (fun y : L=>C₂.chart y) hs)
  have hEq : EqOn (G : E→E) (fun z=>J (F z)) F.source := by
    intro z hz
    rw [actual_isotropy_overlap_lift_source] at hz
    change C₂.chart (S (C₁.chart.symm z))=J (C₂.chart (T (C₁.chart.symm z)))
    exact (congrArg (fun y : L=>C₂.chart y) (he (C₁.chart.symm z))).trans
      (C₂.forwards d (T (C₁.chart.symm z)) hz.2).2
  exact ⟨d,rfl,ha,hDom,hBase,hFix,hEq,Filter.eventuallyEq_of_mem (F.open_source.mem_nhds hBase) hEq⟩

#print axioms actual_overlap_label_germ_modulo_target_at
end CannasHarness.Smooth.Ch30ActualSameWindowLabelAmbiguity
