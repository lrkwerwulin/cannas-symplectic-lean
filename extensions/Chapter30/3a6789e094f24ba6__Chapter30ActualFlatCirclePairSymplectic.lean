import CannasHarness.Chapter30ActualFlatCirclePairTensor
import CannasHarness.Chapter06AlternatingPullbackSmooth

/-! The actual compact flat two-torus is symplectic in its own
native product atlas. All chartwise covectors are true pullbacks
of the genuine smooth period-one angle differential. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle Ch06AlternatingPullbackSmooth

local notation "EC" => StockCircleModel
local notation "E₂" => (EC×EC)
local notation "T₂" => (Circle×Circle)
local notation "IC" => 𝓘(ℝ,EC)
local notation "I₂" => 𝓘(ℝ,E₂)

attribute [local instance] actualFlatNativeCirclePairChartedSpace

theorem actual_flat_circle_pair_isManifold : IsManifold I₂ ∞ T₂ := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=IC) (I':=IC) Circle Circle

def actualFlatCircleChartCovector (p : Circle) (x : EC) : EC→L[ℝ]ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=EC) (F:=ℝ) (0:Fin 1)).symm
    (Form.inChart actualFlatPeriodOneCircleCovector p x)

theorem actual_flat_circle_chart_covector_eq (p : Circle) (x v : EC) :
    actualFlatCircleChartCovector p x v =
      actualFlatCircleLinearCovector ((chartAt EC p).symm x)
        ((show EC→L[ℝ]EC from mfderiv IC IC (chartAt EC p).symm x) v) :=
  rfl

theorem actual_flat_circle_chart_covector_smooth (p : Circle) :
    ContDiffOn ℝ ∞ (actualFlatCircleChartCovector p) (chartAt EC p).target := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=EC) (F:=ℝ) (0:Fin 1)).symm
  exact (L.toContinuousLinearEquiv.contDiff).comp_contDiffOn (actual_flat_period_one_circle_covector_smooth p)

theorem actual_flat_circle_pair_form_smooth : actualFlatCirclePairForm.IsSmooth := by
  intro p
  let U := (chartAt EC p.1).target ×ˢ (chartAt EC p.2).target
  change ContDiffOn ℝ ∞ (Form.inChart actualFlatCirclePairForm p) U
  let K (y : E₂) : E₂→L[ℝ](ℝ×ℝ) :=
    ((actualFlatCircleChartCovector p.1 y.1).comp (ContinuousLinearMap.fst ℝ EC EC)).prod
      ((actualFlatCircleChartCovector p.2 y.2).comp (ContinuousLinearMap.snd ℝ EC EC))
  have hK : ContDiffOn ℝ ∞ K U := by
    apply contDiffOn_clm_apply.mpr
    intro v
    change ContDiffOn ℝ ∞ (fun y : E₂=>
      (actualFlatCircleChartCovector p.1 y.1 v.1,actualFlatCircleChartCovector p.2 y.2 v.2)) U
    have h₁ : ContDiffOn ℝ ∞ (fun y : E₂=>actualFlatCircleChartCovector p.1 y.1) U :=
      (actual_flat_circle_chart_covector_smooth p.1).comp contDiffOn_fst (fun (_ : E₂) hy=>hy.1)
    have h₂ : ContDiffOn ℝ ∞ (fun y : E₂=>actualFlatCircleChartCovector p.2 y.2) U :=
      (actual_flat_circle_chart_covector_smooth p.2).comp contDiffOn_snd (fun (_ : E₂) hy=>hy.2)
    exact (h₁.clm_apply contDiffOn_const).prodMk (h₂.clm_apply contDiffOn_const)
  apply (tensor_pullback_smoothOn (S:=U) 2 (fun _ : E₂=>actualFlatStandardPlaneDet) K
    contDiffOn_const hK).congr
  intro y hy
  let c₁ := chartAt EC p.1
  let c₂ := chartAt EC p.2
  have h₁ : MDifferentiableAt IC IC c₁.symm y.1 :=
    ((contMDiffOn_chart_symm (I:=IC) (n:=∞) (x:=p.1)).contMDiffAt
      (c₁.open_target.mem_nhds hy.1)).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt IC IC c₂.symm y.2 :=
    ((contMDiffOn_chart_symm (I:=IC) (n:=∞) (x:=p.2)).contMDiffAt
      (c₂.open_target.mem_nhds hy.2)).mdifferentiableAt (by simp)
  let D : E₂→L[ℝ]E₂ := mfderiv I₂ I₂ (chartAt E₂ p).symm y
  have hChart : ((chartAt E₂ p).symm:E₂→T₂)=Prod.map (c₁.symm:EC→Circle) (c₂.symm:EC→Circle) := by
    funext z
    rfl
  let jet (A : ChartedSpace (ModelProd EC EC) E₂) : E₂→L[ℝ]E₂ :=
    letI := A
    mfderiv ((IC).prod IC) ((IC).prod IC) (Prod.map (c₁.symm:EC→Circle) (c₂.symm:EC→Circle)) y
  have h₀ : jet (chartedSpaceSelf E₂)=D := by
    unfold jet D
    rw [hChart,modelWithCornersSelf_prod]
  have hP : jet (prodChartedSpace EC EC EC EC)=
      (show EC→L[ℝ]EC from mfderiv IC IC c₁.symm y.1).prodMap
      (show EC→L[ℝ]EC from mfderiv IC IC c₂.symm y.2) :=
    mfderiv_prodMap h₁ h₂
  have hSame : jet (prodChartedSpace EC EC EC EC)=jet (chartedSpaceSelf E₂) :=
    congrArg jet chartedSpaceSelf_prod
  have hD := h₀.symm.trans (hSame.symm.trans hP)
  apply ContinuousAlternatingMap.ext
  intro v
  change actualFlatStandardPlaneDet (actualFlatCirclePairCoframe ((chartAt E₂ p).symm y) ∘ (D ∘ v))=
    actualFlatStandardPlaneDet (K y ∘ v)
  apply congrArg actualFlatStandardPlaneDet
  funext a
  have hv := DFunLike.congr_fun hD (v a)
  apply Prod.ext
  · have hv₁ : (D (v a)).1 = (show EC→L[ℝ]EC from mfderiv IC IC c₁.symm y.1) (v a).1 :=
      congrArg Prod.fst hv
    change actualFlatCircleLinearCovector (c₁.symm y.1) (D (v a)).1=
      actualFlatCircleChartCovector p.1 y.1 (v a).1
    rw [hv₁]; exact (actual_flat_circle_chart_covector_eq p.1 y.1 (v a).1).symm
  · have hv₂ : (D (v a)).2 = (show EC→L[ℝ]EC from mfderiv IC IC c₂.symm y.2) (v a).2 :=
      congrArg Prod.snd hv
    change actualFlatCircleLinearCovector (c₂.symm y.2) (D (v a)).2=
      actualFlatCircleChartCovector p.2 y.2 (v a).2
    rw [hv₂]; exact (actual_flat_circle_chart_covector_eq p.2 y.2 (v a).2).symm

attribute [local instance] actual_flat_circle_pair_isManifold

def actualFlatCirclePairSymplectic : SymplecticForm E₂ T₂ :=
  ⟨actualFlatCirclePairForm,actual_flat_circle_pair_form_smooth,
    actual_flat_circle_pair_form_closed,actual_flat_circle_pair_form_nondegenerate⟩

#print axioms actual_flat_circle_chart_covector_smooth
#print axioms actual_flat_circle_pair_form_smooth
#print axioms actualFlatCirclePairSymplectic
end CannasHarness.Smooth.Ch30NativeChern
