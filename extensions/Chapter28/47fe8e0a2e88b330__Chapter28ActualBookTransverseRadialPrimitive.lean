import CannasHarness.Chapter28ActualOpenRadialPrimitive
import CannasHarness.Chapter28ActualBookTransverseBasicDifference

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
open Set Function MeasureTheory
open scoped Manifold ContDiff Interval Topology
namespace CannasHarness.Chapter28ActualBookTransverseRadialPrimitive
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualHamiltonianComparisonHorizontal
open CannasHarness.Chapter28ActualMixedComparisonSectionJets
open CannasHarness.Chapter28ActualTransverseComparisonForm
open CannasHarness.Chapter28ActualBookTransverseBasicDifference
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualOpenRadialPrimitive

variable {L D G A E F Y M N:Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [CommGroup L] [TopologicalSpace L] [ChartedSpace D L] [LieGroup 𝓘(ℝ,D) ∞ L]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace A G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "X" => (L×Y)
local notation "V" => (D×Y)
local notation "Iₗ" => 𝓘(ℝ,D)
local notation "Iɢ" => 𝓘(ℝ,A)
local notation "Iᵧ" => 𝓘(ℝ,Y)
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iₙ" => 𝓘(ℝ,F)
local notation "A₁" => (Y [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (Y [⋀^Fin 2]→L[ℝ]ℝ)
local instance radialMixedAtlas : ChartedSpace V X := prodChartedSpace D L Y Y

/-- The genuine original cross-section has an actual relative
primitive, given by integration over the literal radial paths.
Its full first jet is zero at the center, and the full mixed
comparison tensor is the pullback of its exterior derivative,
including at the collapsed orbits. -/
theorem exists_actualBookTransverseRadialPrimitive
    (ψ₀:SmoothAction A G E M) (η₀:SymplecticForm E M) (μ₀:M→A→L[ℝ]ℝ)
    (hs₀:ψ₀.IsSymplectic η₀) (hm₀:IsMomentMap ψ₀ η₀ μ₀)
    (ψ₁:SmoothAction A G F N) (η₁:SymplecticForm F N) (μ₁:N→A→L[ℝ]ℝ)
    (hs₁:ψ₁.IsSymplectic η₁) (hm₁:IsMomentMap ψ₁ η₁ μ₁)
    (C:PartialDiffeomorph Iₘ Iₙ M N ∞)
    (hComp:∀g:G,∀p∈C.source,ψ₀.action g p∈C.source ∧ C (ψ₀.action g p)=ψ₁.action g (C p))
    (hM:∀p∈C.source,μ₁ (C p)=μ₀ p)
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞)
    (r:L→*G) (hr:ContMDiff Iₗ Iɢ ∞ r)
    (hInvDomain:∀l:L,∀x∈e.source,(l*x.1,x.2)∈e.source)
    (hEq:∀l:L,∀x∈e.source,e (l*x.1,x.2)=ψ₀.action (r l) (e x))
    (hZ:(1,0)∈e.source ∧ e (1,0)∈C.source ∧
      Form.pullback (E:=E) (F:=F) (C:M→N) η₁.form (e (1,0))=η₀.form (e (1,0))) :
    ∃s>0,
    let W := Metric.ball (0:Y) s
    let j : Y→M := fun y↦e (1,y)
    let ξ : Y→A₂ := actualTransverseComparisonForm C η₀.form η₁.form j
    let b : Y→A₁ := actualConvexRadialOneForm ξ 0
    ContDiffOn ℝ ∞ b W ∧ b 0=0 ∧ HasFDerivAt b (0:Y→L[ℝ]A₁) 0 ∧
      (∀y∈W,extDeriv b y=ξ y) ∧
      (∀t:L,∀y∈Metric.closedBall (0:Y) s,(t,y)∈e.source ∧ e (t,y)∈C.source) ∧
      ∀t:L,∀y∈W,∀u v:V,
        Form.eval₂ (Form.pullback (E:=V) (e:X→M) (Form.pullback (C:M→N) η₁.form-η₀.form))
          (t,y) u v=extDeriv b y ![u.2,v.2] := by
  obtain ⟨U,B,hU,h0,hB0,_,_,hSrc,hTensor⟩ := exists_actualBookTransverseBasicDifference
    ψ₀ η₀ μ₀ hs₀ hm₀ ψ₁ η₁ μ₁ hs₁ hm₁ C hComp hM e r hr hInvDomain hEq hZ
  let j₀ : Y→X := fun y↦(1,y)
  let j : Y→M := fun y↦e (1,y)
  let ξ : Y→A₂ := actualTransverseComparisonForm C η₀.form η₁.form j
  let Δ : Form E M 2 := Form.pullback (C:M→N) η₁.form-η₀.form
  have hJ₀ : ContMDiff Iᵧ Iₓ ∞ j₀ := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_const.prodMk contMDiff_id
  have hJ : ContMDiffOn Iᵧ Iₘ ∞ j U :=
    e.contMDiffOn_toFun.comp hJ₀.contMDiffOn (fun y hy↦(hSrc 1 y hy).1)
  have hJM : MapsTo j U C.source := fun y hy↦(hSrc 1 y hy).2
  have hS := actualTransverseComparisonForm_smooth_closed C η₀.form η₁.form
    η₀.isSymplectic.1 η₀.isSymplectic.2.1 η₁.isSymplectic.1 η₁.isSymplectic.2.1 j U hU hJ hJM
  have hLit (y:Y) (hy:y∈U) : B y=ξ y := by
    let T : V→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) (1,y)
    let J : Y→L[ℝ]E := mfderiv Iᵧ Iₘ j y
    have hJv (v:Y) : J v=T (0,v) := actualNativeMixedChart_fiber_jet e 1 y (hSrc 1 y hy).1 v
    have hP : Form.pullback (E:=Y) j Δ y=ξ y :=
      actualTransverseComparisonForm_eq_pullback_at C η₀.form η₁.form j U hU hJ hJM y hy
    apply ContinuousAlternatingMap.ext
    intro w
    have hw : w=![w 0,w 1] := by funext i; fin_cases i <;> rfl
    rw [hw]
    let u := w 0
    let v := w 1
    change B y ![u,v]=ξ y ![u,v]
    calc
      B y ![u,v]=Form.eval₂ (Form.pullback (E:=V) (e:X→M) Δ) (1,y) (0,u) (0,v) :=
        (hTensor 1 y hy (0,u) (0,v)).symm
      _=Form.eval₂ Δ (j y) (T (0,u)) (T (0,v)) := actualLocalPullback_eval₂ Δ (e:X→M) (1,y) (0,u) (0,v)
      _=Form.eval₂ Δ (j y) (J u) (J v) := by rw [hJv u,hJv v]
      _=(Form.pullback (E:=Y) j Δ y) ![u,v] := (actualLocalPullback_eval₂ Δ j y u v).symm
      _=ξ y ![u,v] := congrArg (fun Q:A₂↦Q ![u,v]) hP
  have hξ0 : ξ 0=0 := (hLit 0 h0).symm.trans hB0
  obtain ⟨s,hs,hD,hB,hC,hJet,hExt⟩ := exists_actualOpenRadialPrimitive U hU ξ hS.1 hS.2 0 h0 hξ0
  refine ⟨s,hs,hB,hC,hJet,hExt,fun t y hy↦hSrc t y (hD hy),?_⟩
  intro t y hy u v
  have hyU : y∈U := hD (Metric.ball_subset_closedBall hy)
  exact (hTensor t y hyU u v).trans
    (congrArg (fun Q:A₂↦Q ![u.2,v.2]) ((hLit y hyU).trans (hExt y hy).symm))

end CannasHarness.Chapter28ActualBookTransverseRadialPrimitive
