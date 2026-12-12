import CannasHarness.Chapter30ActualFreeOriginalQuotientCharts
import CannasHarness.Chapter30ActualNativeOpenCoverRestrictions

/-! A genuine smooth transition on the actual free quotient
is forced by the native local branch between the two actual
slice levels. The pointwise coordinate beta pulls back by
that same transition, from the signed ambient form identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualPhaseHaar
open Ch30ActualCoarseBetaAgreement Ch30ActualBetaBorelGluing Ch30ActualNativeOrbitWindow
open CannasHarness.Chapter29StandardCircleProductManifold

section Derivative
variable {E F K X Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]
  [TopologicalSpace Z] [ChartedSpace K Z]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IK" => 𝓘(ℝ,K)

theorem actual_free_form_pullback_comp_at
    {f : X→Y} {g : Y→Z} {x : X}
    (hf : MDifferentiableAt IE IF f x) (hg : MDifferentiableAt IF IK g (f x))
    {k : ℕ} (β : Form K Z k) :
    Form.pullback (E:=E) (F:=K) (g∘f) β x=
      Form.pullback (E:=E) (F:=F) f (Form.pullback (E:=F) (F:=K) g β) x := by
  unfold Form.pullback
  rw [mfderiv_comp x hg hf]
  ext v
  rfl

omit [NormedAddCommGroup K] [NormedSpace ℝ K] [TopologicalSpace Z] [ChartedSpace K Z] in
theorem actual_free_form_pullback_eventuallyEq
    {f g : X→Y} {x : X} (h : f=ᶠ[𝓝 x]g) {k : ℕ} (β : Form F Y k) :
    Form.pullback (E:=E) (F:=F) f β x=Form.pullback (E:=E) (F:=F) g β x := by
  unfold Form.pullback
  rw [h.eq_of_nhds,h.mfderiv_eq (I:=IE) (I':=IF)]
end Derivative

attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.hausdorffSlice
  ActualOriginalCoarseBetaWindow.finiteH ActualOriginalCoarseBetaWindow.actionH

variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension I n)
local notation "IF" => 𝓘(ℝ,EF)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I
local notation "hᵐ" => (actualStockPhaseMulSmooth (I:=I))
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  {hμ : IsMomentMap ψ w μ} {c : CircleProductModel I→L[ℝ]ℝ}
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c

def ActualFreeOriginalQuotientPatch.coordinateBeta (P : ActualFreeOriginalQuotientPatch hμ c)
    (hω : ψ.IsSymplectic w) : Form EF EF 2 :=
  letI := P.val.window.levelChart μ c hμ hᵐ
  letI := P.val.window.levelIsManifold μ c hμ hᵐ
  Form.pullback (P.coordinate.symm : EF→P.val.window.Level μ c)
    (actualOriginalWindowBeta hω μ hμ hᵐ P.val.window c).form

namespace ActualFreeOriginalQuotientPatch

theorem exists_native_signed_transition
    (P₁ P₂ : ActualFreeOriginalQuotientPatch hμ c) (hω : ψ.IsSymplectic w)
    (u : EF) (hu : u∈(P₁.chart.symm.trans P₂.chart).source) :
    ∃ T : PartialDiffeomorph IF IF EF EF ∞,
      u∈T.source ∧ EqOn (P₁.chart.symm.trans P₂.chart) T T.source ∧
      Form.pullback (T : EF→EF) (P₂.coordinateBeta hω) u=P₁.coordinateBeta hω u := by
  let W₁ := P₁.val.window
  let W₂ := P₂.val.window
  let L₁ := W₁.Level μ c
  let L₂ := W₂.Level μ c
  let E₁ := ActualStandardLevelCoordinates P₁.val.model TD
  let E₂ := ActualStandardLevelCoordinates P₂.val.model TD
  letI := W₁.levelChart μ c hμ hᵐ
  letI := W₂.levelChart μ c hμ hᵐ
  letI := W₁.levelIsManifold μ c hμ hᵐ
  letI := W₂.levelIsManifold μ c hμ hᵐ
  let C₁ := P₁.coordinate
  let C₂ := P₂.coordinate
  let x := C₁.symm u
  let p₁ : L₁→Q := W₁.originalOrbitAnchor μ hμ c
  let p₂ : L₂→Q := W₂.originalOrbitAnchor μ hμ c
  have hu₁ : u∈P₁.chart.target := hu.1
  have hx : u∈C₁.target := (P₁.chart_target_mem u hu₁).2
  have hyq : P₁.chart.symm u∈(P₂.val.openImage:Set Q) := by
    rw [←P₂.chart_source]
    exact hu.2
  obtain ⟨y,hy,heq⟩ := hyq
  have hq : p₁ x=p₂ y := (P₁.chart_symm_apply u).symm.trans heq.symm
  obtain ⟨g,A,hA,hSigned,hOrb⟩ :=
    exists_actual_cross_window_same_original_orbit_class_symplectic_overlap hω μ hμ hᵐ W₁ W₂ c x y hq
  let xA : A.domain := ⟨x,A.center_mem⟩
  let j₁ := actualNativeOpenInclusionPartial (E:=E₁) A.domain xA
  have hJSource : xA∈j₁.source := by
    change xA∈(actualNativeOpenInclusionPartial (E:=E₁) A.domain xA).source
    rw [actual_native_open_inclusion_partial_source]
    exact mem_univ _
  have hJTarget : x∈j₁.target := j₁.map_source hJSource
  have hJInv : j₁.symm x=xA := j₁.left_inv hJSource
  obtain ⟨B,hB,hBA⟩ := hA xA
  have hBy : B xA=y := (hBA hB).symm.trans A.lift_center
  have hyC : y∈C₂.source := by
    change y∈P₂.coordinate.source
    rw [P₂.coordinate_source]
    exact P₂.val.chart_in hy
  let N := (C₁.symm.trans j₁.symm).trans (B.trans C₂)
  have hNu : u∈N.source := by
    refine ⟨⟨hx,hJTarget⟩,?_⟩
    change j₁.symm x∈B.source ∧ B (j₁.symm x)∈C₂.source
    rw [hJInv,hBy]
    exact ⟨hB,hyC⟩
  let S : EF→A.domain := j₁.symm ∘ C₁.symm
  have hBval (t : EF) (ht : t∈N.source) : B (S t)=A.lift (S t) :=
    (hBA ht.2.1).symm
  have hSval (t : EF) (ht : t∈N.source) : (S t).val=C₁.symm t :=
    j₁.right_inv ht.1.2
  have hqval (t : EF) (ht : t∈N.source) : p₂ (B (S t))=p₁ (C₁.symm t) := by
    have h := (hOrb (S t)).2
    change p₁ (S t).val=p₂ (A.lift (S t)) at h
    rw [hBval t ht,←h]
    exact congrArg p₁ (hSval t ht)
  have hTrans : EqOn (P₁.chart.symm.trans P₂.chart) N N.source := by
    intro t ht
    change P₂.chart (P₁.chart.symm t)=C₂ (B (S t))
    rw [P₁.chart_symm_apply]
    change P₂.chart (p₁ (C₁.symm t))=C₂ (B (S t))
    rw [←hqval t ht]
    exact P₂.chart_apply_on_anchor (B (S t))
  refine ⟨N,hNu,hTrans,?_⟩
  let α := actualOriginalWindowBeta hω μ hμ hᵐ W₁ c
  let β := actualOriginalWindowBeta hω μ hμ hᵐ W₂ c
  have hC₁ := (C₁.symm.contMDiffOn.contMDiffAt (C₁.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have hJ := (j₁.symm.contMDiffOn.contMDiffAt (j₁.open_target.mem_nhds hJTarget)).mdifferentiableAt (by simp)
  have hS : MDifferentiableAt IF 𝓘(ℝ,E₁) S u := hJ.comp u hC₁
  have hN := (N.contMDiffOn.contMDiffAt (N.open_source.mem_nhds hNu)).mdifferentiableAt (by simp)
  have hNuC : N u∈C₂.target := C₂.map_source hNu.2.2
  have hC₂ := (C₂.symm.contMDiffOn.contMDiffAt (C₂.open_target.mem_nhds hNuC)).mdifferentiableAt (by simp)
  have hEq₁ : (C₂.symm : EF→L₂)∘N =ᶠ[𝓝 u] A.lift∘S :=
    Filter.eventuallyEq_of_mem (N.open_source.mem_nhds hNu) fun t ht=>
      (C₂.left_inv ht.2.2).trans (hBval t ht)
  have hEq₂ : ((Subtype.val : A.domain→L₁)∘S)=ᶠ[𝓝 u] C₁.symm :=
    Filter.eventuallyEq_of_mem (N.open_source.mem_nhds hNu) hSval
  calc
    Form.pullback (N:EF→EF) (P₂.coordinateBeta hω) u =
      Form.pullback ((C₂.symm:EF→L₂)∘N) β.form u :=
        (actual_free_form_pullback_comp_at hN hC₂ β.form).symm
    _=Form.pullback (A.lift∘S) β.form u := actual_free_form_pullback_eventuallyEq hEq₁ β.form
    _=Form.pullback S (Form.pullback A.lift β.form) u :=
      actual_free_form_pullback_comp_at hS (hA.contMDiff.mdifferentiableAt (by simp)) β.form
    _=Form.pullback S (Form.pullback (Subtype.val : A.domain→L₁) α.form) u :=
      congrArg (fun γ : Form E₁ A.domain 2=>Form.pullback S γ u) hSigned
    _=Form.pullback ((Subtype.val : A.domain→L₁)∘S) α.form u :=
      (actual_free_form_pullback_comp_at hS
        ((contMDiff_subtype_val (I:=𝓘(ℝ,E₁)) (n:=∞) (U:=A.domain)).mdifferentiableAt (by simp)) α.form).symm
    _=P₁.coordinateBeta hω u := actual_free_form_pullback_eventuallyEq hEq₂ α.form

theorem transition_contDiffOn
    (P₁ P₂ : ActualFreeOriginalQuotientPatch hμ c) (hω : ψ.IsSymplectic w) :
    ContDiffOn ℝ ∞ (P₁.chart.symm.trans P₂.chart) (P₁.chart.symm.trans P₂.chart).source := by
  intro u hu
  obtain ⟨T,hT,hE,_⟩ := P₁.exists_native_signed_transition P₂ hω u hu
  have hEq := Filter.eventuallyEq_of_mem (T.open_source.mem_nhds hT) hE
  exact ((T.contMDiffOn.contMDiffAt (T.open_source.mem_nhds hT)).contDiffAt.congr_of_eventuallyEq
    hEq).contDiffWithinAt

theorem coordinateBeta_transition
    (P₁ P₂ : ActualFreeOriginalQuotientPatch hμ c) (hω : ψ.IsSymplectic w)
    (u : EF) (hu : u∈(P₁.chart.symm.trans P₂.chart).source) :
    Form.pullback (P₁.chart.symm.trans P₂.chart : EF→EF) (P₂.coordinateBeta hω) u=
      P₁.coordinateBeta hω u := by
  obtain ⟨T,hT,hE,hF⟩ := P₁.exists_native_signed_transition P₂ hω u hu
  have hEq := Filter.eventuallyEq_of_mem (T.open_source.mem_nhds hT) hE
  exact (actual_free_form_pullback_eventuallyEq hEq (P₂.coordinateBeta hω)).trans hF

end ActualFreeOriginalQuotientPatch

#print axioms actual_free_form_pullback_comp_at
#print axioms ActualFreeOriginalQuotientPatch.exists_native_signed_transition
#print axioms ActualFreeOriginalQuotientPatch.transition_contDiffOn
#print axioms ActualFreeOriginalQuotientPatch.coordinateBeta_transition
end CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
