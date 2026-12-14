import CannasHarness.Chapter30ActualFlatCirclePairSymplectic
import CannasHarness.Chapter30ActualNativeCouplingLeibniz

/-! Actual product symplectic form of the nonempty flat counterexample
on the original period-one three torus times the whole real line.
This file builds the tangent tensor; action/quotient comparison is
separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle Ch30ActualBasicBand Ch27NativePullback Ch16LocalExteriorCalculus

local notation "EC" => StockCircleModel
local notation "E₂" => (EC×EC)
local notation "T₂" => (Circle×Circle)
local notation "IC" => 𝓘(ℝ,EC)
local notation "I₂" => 𝓘(ℝ,E₂)
local notation "IR" => 𝓘(ℝ,ℝ)

abbrev ActualFlatPrincipalThreeTorus := T₂×Circle
abbrev ActualFlatPrincipalThreeModel := E₂×EC
abbrev ActualFlatFreeProduct := ActualFlatPrincipalThreeTorus×ℝ
abbrev ActualFlatFreeProductModel := ActualFlatPrincipalThreeModel×ℝ
local notation "P" => ActualFlatPrincipalThreeTorus
local notation "EP" => ActualFlatPrincipalThreeModel
local notation "IP" => 𝓘(ℝ,EP)
local notation "M" => ActualFlatFreeProduct
local notation "EM" => ActualFlatFreeProductModel
local notation "IM" => 𝓘(ℝ,EM)

attribute [local instance] actualFlatNativeCirclePairChartedSpace actual_flat_circle_pair_isManifold

abbrev actualFlatPrincipalThreeChartedSpace : ChartedSpace EP P :=
  prodChartedSpace E₂ T₂ EC Circle

attribute [local instance] actualFlatPrincipalThreeChartedSpace

theorem actual_flat_principal_three_isManifold : IsManifold IP ∞ P := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=I₂) (I':=IC) T₂ Circle

attribute [local instance] actual_flat_principal_three_isManifold

abbrev actualFlatFreeProductChartedSpace : ChartedSpace EM M :=
  prodChartedSpace EP P ℝ ℝ

attribute [local instance] actualFlatFreeProductChartedSpace

theorem actual_flat_free_product_isManifold : IsManifold IM ∞ M := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=IP) (I':=IR) P ℝ

attribute [local instance] actual_flat_free_product_isManifold

def actualFlatTorusBaseProjection (p : M) : T₂ := p.1.1
def actualFlatTorusPhaseProjection (p : M) : Circle := p.1.2
def actualFlatTorusNegativeClock (p : M) : ℝ := -p.2

theorem actual_flat_torus_base_projection_smooth :
    ContMDiff IM I₂ ∞ actualFlatTorusBaseProjection := by
  simp only [modelWithCornersSelf_prod]
  exact contMDiff_fst.comp contMDiff_fst

theorem actual_flat_torus_phase_projection_smooth :
    ContMDiff IM IC ∞ actualFlatTorusPhaseProjection := by
  simp only [modelWithCornersSelf_prod]
  exact contMDiff_snd.comp contMDiff_fst

theorem actual_flat_torus_negative_clock_smooth :
    ContMDiff IM IR ∞ actualFlatTorusNegativeClock := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd.neg

theorem actual_flat_torus_base_projection_jet (p : M) (v : EM) :
    (show EM→L[ℝ]E₂ from mfderiv IM I₂ actualFlatTorusBaseProjection p) v=v.1.1 := by
  have hs₁ : MDifferentiableAt IM IP (Prod.fst : M→P) p := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_fst
  have hs₂ : MDifferentiableAt IP I₂ (Prod.fst : P→T₂) p.1 := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_fst
  rw [show actualFlatTorusBaseProjection=(Prod.fst:P→T₂) ∘ (Prod.fst:M→P) from rfl,
    mfderiv_comp p hs₂ hs₁]
  have h₁ : (show EM→L[ℝ]EP from mfderiv IM IP (Prod.fst:M→P) p)=
      ContinuousLinearMap.fst ℝ EP ℝ := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_fst
  have h₂ : (show EP→L[ℝ]E₂ from mfderiv IP I₂ (Prod.fst:P→T₂) p.1)=
      ContinuousLinearMap.fst ℝ E₂ EC := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_fst
  let A : EM→L[ℝ]EP := mfderiv IM IP (Prod.fst:M→P) p
  let B : EP→L[ℝ]E₂ := mfderiv IP I₂ (Prod.fst:P→T₂) p.1
  change B (A v)=v.1.1
  rw [show A=ContinuousLinearMap.fst ℝ EP ℝ from h₁,
    show B=ContinuousLinearMap.fst ℝ E₂ EC from h₂]
  rfl

theorem actual_flat_torus_phase_projection_jet (p : M) (v : EM) :
    (show EM→L[ℝ]EC from mfderiv IM IC actualFlatTorusPhaseProjection p) v=v.1.2 := by
  have hs₁ : MDifferentiableAt IM IP (Prod.fst : M→P) p := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_fst
  have hs₂ : MDifferentiableAt IP IC (Prod.snd : P→Circle) p.1 := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_snd
  rw [show actualFlatTorusPhaseProjection=(Prod.snd:P→Circle) ∘ (Prod.fst:M→P) from rfl,
    mfderiv_comp p hs₂ hs₁]
  have h₁ : (show EM→L[ℝ]EP from mfderiv IM IP (Prod.fst:M→P) p)=
      ContinuousLinearMap.fst ℝ EP ℝ := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_fst
  have h₂ : (show EP→L[ℝ]EC from mfderiv IP IC (Prod.snd:P→Circle) p.1)=
      ContinuousLinearMap.snd ℝ E₂ EC := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_snd
  let A : EM→L[ℝ]EP := mfderiv IM IP (Prod.fst:M→P) p
  let B : EP→L[ℝ]EC := mfderiv IP IC (Prod.snd:P→Circle) p.1
  change B (A v)=v.1.2
  rw [show A=ContinuousLinearMap.fst ℝ EP ℝ from h₁,
    show B=ContinuousLinearMap.snd ℝ E₂ EC from h₂]
  rfl

theorem actual_flat_torus_negative_clock_jet (p : M) (v : EM) :
    (show EM→L[ℝ]ℝ from mfderiv IM IR actualFlatTorusNegativeClock p) v=-v.2 := by
  let L : ℝ→L[ℝ]ℝ := -ContinuousLinearMap.id ℝ ℝ
  have hLsmart : ContMDiff IR IR ∞ (L:ℝ→ℝ) := L.contDiff.contMDiff
  have hL : MDifferentiableAt IR IR (L:ℝ→ℝ) p.2 := hLsmart.mdifferentiableAt (by simp)
  have hs : MDifferentiableAt IM IR (Prod.snd:M→ℝ) p := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_snd
  have hL' : (show ℝ→L[ℝ]ℝ from mfderiv IR IR L p.2)=L := by
    rw [mfderiv_eq_fderiv,L.hasFDerivAt.fderiv]
  rw [show actualFlatTorusNegativeClock=(L:ℝ→ℝ) ∘ (Prod.snd:M→ℝ) from rfl,
    mfderiv_comp p hL hs]
  let A : EM→L[ℝ]ℝ := mfderiv IM IR (Prod.snd:M→ℝ) p
  let B : ℝ→L[ℝ]ℝ := mfderiv IR IR L p.2
  have hS : A=ContinuousLinearMap.snd ℝ EP ℝ := by
    unfold A
    rw [modelWithCornersSelf_prod]
    exact mfderiv_snd
  change B (A v)=-v.2
  rw [show B=L from hL',hS]
  rfl

def actualFlatTorusPhaseOne : Form EM M 1 :=
  Form.pullback actualFlatTorusPhaseProjection actualFlatPeriodOneCircleCovector

theorem actual_flat_torus_phase_one_smooth : actualFlatTorusPhaseOne.IsSmooth :=
  native_pullback_smooth _ actual_flat_torus_phase_projection_smooth _ actual_flat_period_one_circle_covector_smooth

theorem actual_flat_torus_phase_one_exterior : Form.exteriorDerivative actualFlatTorusPhaseOne=0 := by
  funext p
  unfold actualFlatTorusPhaseOne
  rw [exteriorDerivative_pullback_onOpen _ isOpen_univ
    actual_flat_torus_phase_projection_smooth.contMDiffOn actualFlatPeriodOneCircleCovector
    actual_flat_period_one_circle_covector_smooth p (mem_univ _),
    actual_flat_period_one_circle_covector_exact_derivative_zero]
  ext v
  rfl

def actualFlatTorusClockPotential : Form EM M 1 :=
  fun p=>actualFlatTorusNegativeClock p • actualFlatTorusPhaseOne p

def actualFlatTorusProductTwoForm : Form EM M 2 :=
  Form.pullback actualFlatTorusBaseProjection actualFlatCirclePairForm +
    Form.exteriorDerivative actualFlatTorusClockPotential

theorem actual_flat_torus_product_two_smooth_closed :
    actualFlatTorusProductTwoForm.IsSmooth ∧ actualFlatTorusProductTwoForm.IsClosed := by
  have hPot : actualFlatTorusClockPotential.IsSmooth :=
    actual_native_coupling_scaled_one_smooth _ actual_flat_torus_negative_clock_smooth _
      actual_flat_torus_phase_one_smooth
  exact actual_native_coupling_add_closed _ _
    (native_pullback_smooth _ actual_flat_torus_base_projection_smooth _ actual_flat_circle_pair_form_smooth)
    (exteriorDerivative_isSmooth _ hPot)
    (native_pullback_closed _ actual_flat_torus_base_projection_smooth _ actual_flat_circle_pair_form_smooth
      actual_flat_circle_pair_form_closed)
    (exteriorDerivative_isClosed _ hPot)

theorem actual_flat_torus_product_two_eval (p : M) (v w : EM) :
    Form.eval₂ actualFlatTorusProductTwoForm p v w =
      Form.eval₂ actualFlatCirclePairForm p.1.1 v.1.1 w.1.1 +
        Form.eval₁ actualFlatPeriodOneCircleCovector p.1.2 v.1.2*w.2 -
        Form.eval₁ actualFlatPeriodOneCircleCovector p.1.2 w.1.2*v.2 := by
  have h :=
    actual_native_coupling_scaled_one_leibniz _ actual_flat_torus_negative_clock_smooth _
      actual_flat_torus_phase_one_smooth p v w
  change Form.eval₂ (Form.exteriorDerivative actualFlatTorusClockPotential) p v w=_ at h
  rw [actual_flat_torus_phase_one_exterior,actual_flat_torus_negative_clock_jet,
    actual_flat_torus_negative_clock_jet] at h
  have hα (u : EM) : Form.eval₁ actualFlatTorusPhaseOne p u =
      Form.eval₁ actualFlatPeriodOneCircleCovector p.1.2 u.1.2 := by
    unfold actualFlatTorusPhaseOne
    rw [book_native_eval_one_pullback,actual_flat_torus_phase_projection_jet]
    rfl
  change Form.eval₂ (Form.pullback actualFlatTorusBaseProjection actualFlatCirclePairForm) p v w+
    Form.eval₂ (Form.exteriorDerivative actualFlatTorusClockPotential) p v w=_
  rw [book_native_eval_two_form_pullback,actual_flat_torus_base_projection_jet,
    actual_flat_torus_base_projection_jet,h,hα,hα,
    show actualFlatTorusBaseProjection p=p.1.1 from rfl]
  change _ + (_ - _ + actualFlatTorusNegativeClock p * 0)=_
  ring

theorem actual_flat_torus_product_two_nondegenerate :
    actualFlatTorusProductTwoForm.IsNondegenerate := by
  intro p v h
  have hα₀ : Form.eval₁ actualFlatPeriodOneCircleCovector p.1.2 0=0 := by
    change actualFlatPeriodOneCircleCovector p.1.2 ![(0:EC)]=0
    exact (actualFlatPeriodOneCircleCovector p.1.2).toAlternatingMap.map_coord_zero (0:Fin 1) rfl
  have hB₀ (u : E₂) : Form.eval₂ actualFlatCirclePairForm p.1.1 0 u=0 := by
    rw [actual_flat_circle_pair_form_eval]
    simp
  have hq : v.1.1=0 := actual_flat_circle_pair_form_nondegenerate p.1.1 v.1.1 (by
    intro u
    have H := h ((u,0),0)
    rw [actual_flat_torus_product_two_eval] at H
    change Form.eval₂ actualFlatCirclePairForm p.1.1 v.1.1 u+
      Form.eval₁ actualFlatPeriodOneCircleCovector p.1.2 v.1.2*0-
      Form.eval₁ actualFlatPeriodOneCircleCovector p.1.2 0*v.2=0 at H
    simpa only [hα₀,zero_mul,mul_zero,add_zero,sub_zero] using H)
  have ha : Form.eval₁ actualFlatPeriodOneCircleCovector p.1.2 v.1.2=0 := by
    have H := h (0,1)
    rw [actual_flat_torus_product_two_eval,hq] at H
    change Form.eval₂ actualFlatCirclePairForm p.1.1 0 0+
      Form.eval₁ actualFlatPeriodOneCircleCovector p.1.2 v.1.2*1-
      Form.eval₁ actualFlatPeriodOneCircleCovector p.1.2 0*v.2=0 at H
    simpa only [hα₀,hB₀,zero_mul,mul_one,zero_add,sub_zero] using H
  have hc : v.1.2=0 := by
    apply (actualFlatCircleCoframe p.1.2).injective
    have hl := (actual_flat_circle_linear_covector_apply p.1.2 v.1.2).trans ha
    exact hl.trans ((actualFlatCircleCoframe p.1.2).map_zero).symm
  have ht : v.2=0 := by
    have H := h ((0,actualFlatCircleOrbitJet p.1.2),0)
    rw [actual_flat_torus_product_two_eval,hq,ha,actual_flat_period_one_circle_covector_on_generator] at H
    change Form.eval₂ actualFlatCirclePairForm p.1.1 0 0+0*0-1*v.2=0 at H
    simpa only [hB₀,mul_zero,add_zero,one_mul,zero_sub,neg_eq_zero] using H
  exact Prod.ext (Prod.ext hq hc) ht

def actualFlatTorusProductSymplectic : SymplecticForm EM M :=
  ⟨actualFlatTorusProductTwoForm,actual_flat_torus_product_two_smooth_closed.1,
    actual_flat_torus_product_two_smooth_closed.2,actual_flat_torus_product_two_nondegenerate⟩

#print axioms actual_flat_torus_product_two_eval
#print axioms actualFlatTorusProductSymplectic
end CannasHarness.Smooth.Ch30NativeChern
