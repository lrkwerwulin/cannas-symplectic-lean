import CannasHarness.Chapter30ActualSameWindowLabelGermModulo
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Actual unmodded germs coincide exactly when the discrepancy
has identity native linear action. Faithfulness is a separate
condition, never inferred from the size of a point stabilizer. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4350000
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSameWindowLabelAmbiguity
open Ch30ActualLevelIsotropyLinearization Ch30ActualSameWindowIsotropyOverlap Ch30FiniteStabilizerChart

section Derivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "IE" => 𝓘(ℝ,E)

theorem actual_overlap_linear_postcomp_same_germ_iff
    (F : PartialDiffeomorph IE IE E E ∞) (p : E) (hp : p∈F.source) (J : E→L[ℝ]E) :
    ((fun x=>J (F x))=ᶠ[𝓝 p](F : E→E)) ↔ J=ContinuousLinearMap.id ℝ E := by
  constructor
  · intro h
    have hD : MDifferentiableAt IE IE (F : E→E) p := F.mdifferentiableAt (by simp) hp
    have hJ : MDifferentiableAt IE IE (J : E→E) (F p) := J.differentiableAt.mdifferentiableAt
    have hJ' : (mfderiv IE IE (J : E→E) (F p) : E→L[ℝ]E)=J :=
      (mfderiv_eq_fderiv (f:=J)).trans J.fderiv
    have hed := h.mfderiv_eq (I:=IE) (I':=IE)
    change (mfderiv IE IE ((J : E→E)∘(F : E→E)) p : E→L[ℝ]E)=mfderiv IE IE (F : E→E) p at hed
    rw [mfderiv_comp p hJ hD,hJ'] at hed
    have hF : IsLocalDiffeomorphAt IE IE ∞ (F : E→E) p := ⟨F,hp,fun _ _=>rfl⟩
    let D : E≃L[ℝ]E := hF.mfderivToContinuousLinearEquiv (by simp)
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨z,rfl⟩ := D.surjective y
    exact DFunLike.congr_fun hed z
  · intro he
    subst J
    exact Filter.EventuallyEq.rfl
end Derivative

section Literal
variable {H E L : Type*} [Group H] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [MulAction H L]
local notation "IE" => 𝓘(ℝ,E)

def ActualSameWindowLabelAmbiguityAt {x₁ x₂ : L}
    (C₁ : ActualSeparatedIsotropyLinearization H E x₁)
    (C₂ : ActualSeparatedIsotropyLinearization H E x₂) (h k : H) (u v : L) : Prop :=
  ∃ T S : Diffeomorph IE IE L L ∞,
    (T : L→L)=(fun z=>h•z) ∧ (S : L→L)=(fun z=>k•z) ∧
    h⁻¹*k∈MulAction.stabilizer H u ∧
    (MulAction.stabilizer H v)=(MulAction.stabilizer H u).map (MulAut.conj h).toMonoidHom ∧
    ∃ d : MulAction.stabilizer H x₂,
      ActualOverlapLabelGermModuloAt C₁ C₂ h k u v T S d ∧
      let F := actualIsotropyChartOverlapLift C₁.chart C₂.chart T
      let G := actualIsotropyChartOverlapLift C₁.chart C₂.chart S
      let Same := (F : E→E)=ᶠ[𝓝 (C₁.chart u)](G : E→E)
      (Same ↔ actualStabilizerNativeJet (E:=E) x₂ d=ContinuousLinearMap.id ℝ E) ∧
      ((∀ a : MulAction.stabilizer H x₂,
          a.val∈MulAction.stabilizer H v →
          actualStabilizerNativeJet (E:=E) x₂ a=ContinuousLinearMap.id ℝ E → a=1) →
        (Same ↔ h=k))

theorem actual_same_window_label_ambiguity_at {x₁ x₂ : L}
    (C₁ : ActualSeparatedIsotropyLinearization H E x₁)
    (C₂ : ActualSeparatedIsotropyLinearization H E x₂) (h k : H) (u v : L)
    (hu : u∈C₁.neighborhood.carrier) (hv : v∈C₂.neighborhood.carrier)
    (hh : h•u=v) (hk : k•u=v)
    (T S : Diffeomorph IE IE L L ∞)
    (hT : (T : L→L)=fun z=>h•z) (hS : (S : L→L)=fun z=>k•z) :
    ActualSameWindowLabelAmbiguityAt C₁ C₂ h k u v := by
  obtain ⟨d,hd⟩ := actual_overlap_label_germ_modulo_target_at C₁ C₂ h k u v hu hv hh hk T S hT hS
  have hdData := hd
  obtain ⟨hDiff,hdv,_,hBase,_,_,hMod⟩ := hdData
  let F := actualIsotropyChartOverlapLift C₁.chart C₂.chart T
  let G := actualIsotropyChartOverlapLift C₁.chart C₂.chart S
  let J := actualStabilizerNativeJet (E:=E) x₂ d
  let z := C₁.chart u
  have hKernel : ((F : E→E)=ᶠ[𝓝 z](G : E→E)) ↔ J=ContinuousLinearMap.id ℝ E := by
    have hI := actual_overlap_linear_postcomp_same_germ_iff F z hBase J
    exact ⟨fun h=>hI.mp (hMod.symm.trans h.symm),fun h=>(hMod.trans (hI.mpr h)).symm⟩
  refine ⟨T,S,hT,hS,(actual_overlap_label_source_difference_iff hh k).mp hk,
    actual_overlap_point_stabilizer_conjugate hh,d,hd,hKernel,?_⟩
  intro hFaith
  change ((F : E→E)=ᶠ[𝓝 z](G : E→E)) ↔ h=k
  constructor
  · intro he
    have h1 : d=1 := hFaith d hdv (hKernel.mp he)
    have hk1 : k*h⁻¹=1 := hDiff.symm.trans (congrArg (fun a : MulAction.stabilizer H x₂=>a.val) h1)
    calc
      h=1*h := (one_mul h).symm
      _ = (k*h⁻¹)*h := congrArg (fun a : H=>a*h) hk1.symm
      _ = k := by simp [mul_assoc]
  · intro he
    have hd1 : d=1 := Subtype.ext (hDiff.trans (by
      rw [he,mul_inv_cancel]
      rfl))
    apply hKernel.mpr
    change actualStabilizerNativeJet (E:=E) x₂ d=ContinuousLinearMap.id ℝ E
    rw [hd1,actual_stabilizer_jet_one]
end Literal

#print axioms actual_overlap_linear_postcomp_same_germ_iff
#print axioms actual_same_window_label_ambiguity_at
end CannasHarness.Smooth.Ch30ActualSameWindowLabelAmbiguity
