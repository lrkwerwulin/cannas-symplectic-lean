import CannasHarness.Chapter28ActualPrimitiveBasicFromReadout

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
open Set Function MeasureTheory
open scoped Manifold ContDiff Interval Topology
namespace CannasHarness.Chapter28ActualOriginalBookAmbientPrimitive
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualHamiltonianComparisonHorizontal
open CannasHarness.Chapter28ActualMixedComparisonSectionJets
open CannasHarness.Chapter28ActualTransverseComparisonForm
open CannasHarness.Chapter28ActualBookTransverseBasicDifference
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualOpenRadialPrimitive
open CannasHarness.Chapter28ActualBookTransverseRadialPrimitive
open CannasHarness.Chapter28ActualBookAmbientPrimitiveFromChart
open CannasHarness.Chapter28ActualMarkedAmbientExactPrimitive
open CannasHarness.Chapter28ActualPrimitiveBasicFromReadout
open CannasHarness.Chapter28ActualMomentRestrictionAlongTorus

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
local instance actualAmbientPrimitiveMixedAtlas : ChartedSpace V X := prodChartedSpace D L Y Y

/-- The actual original ambient comparison difference has a native
one-form primitive on an actual open neighborhood of the whole
marked center orbit. Its pointwise values are the literal radial
primitive pulled through the unchanged inverse product chart.
The neighborhood and its transverse readout are preserved by
the true angular subgroup. Full-group invariance is a separate step. -/
theorem exists_actualOriginalBookAmbientPrimitive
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
      let q := actualMarkedChartTransverseReadout e
      let O := e.target ∩ q ⁻¹' Metric.ball (0:Y) s
      let j : Y→M := fun y↦e (1,y)
      let ξ : Y→A₂ := actualTransverseComparisonForm C η₀.form η₁.form j
      let b : Y→A₁ := actualConvexRadialOneForm ξ 0
      let T : Form E M 2 := Form.pullback (C:M→N) η₁.form-η₀.form
      IsOpen O ∧ O⊆C.source ∧
      (∀l:L,∀p∈O,ψ₀.action (r l) p∈O ∧ q (ψ₀.action (r l) p)=q p) ∧
      ∃a:Form E M 1,
        (∀t:L,e (t,0)∈O ∧ a (e (t,0))=0) ∧
        (∀p∈O,a p=Form.pullback (E:=E) q (show Form Y Y 1 from b) p) ∧
        (∀p:M, ContDiffOn ℝ ∞ (Form.inChart a p) ((chartAt E p).target ∩ (chartAt E p).symm ⁻¹' O)) ∧
        (∀l:L,∀p∈O,Form.pullback (ψ₀.action (r l)) a p=a p) ∧
        (∀p∈O,∀u:D,Form.eval₁ a p ((actualMomentRestrictedAction r hr ψ₀).fundamental u p)=0) ∧
        ∀p∈O, Form.exteriorDerivative a p=T p := by
  obtain ⟨aR,haR,hB,hB0,_,_,hS,hMdl⟩ := exists_actualBookTransverseRadialPrimitive
    ψ₀ η₀ μ₀ hs₀ hm₀ ψ₁ η₁ μ₁ hs₁ hm₁ C hComp hM e r hr hInvDomain hEq hZ
  let j : Y→M := fun y↦e (1,y)
  let ξ : Y→A₂ := actualTransverseComparisonForm C η₀.form η₁.form j
  let b : Y→A₁ := actualConvexRadialOneForm ξ 0
  let T : Form E M 2 := Form.pullback (C:M→N) η₁.form-η₀.form
  obtain ⟨s,hs,hsR,hO,a,hCen,hGerm,hSm,hExt⟩ := exists_actualMarkedAmbientExactPrimitive
    e T b aR haR hB hB0 (fun t y hy↦(hS t y (Metric.ball_subset_closedBall hy)).1) hMdl
  let q := actualMarkedChartTransverseReadout e
  let O := e.target ∩ q ⁻¹' Metric.ball (0:Y) s
  have hAll (p:M) (hp:p∈O) : e (e.symm p)=p ∧
      (e.symm p).2∈Metric.closedBall (0:Y) aR :=
    ⟨e.right_inv hp.1,Metric.ball_subset_closedBall (Metric.ball_subset_ball hsR.le hp.2)⟩
  have hSub : O⊆C.source := by
    intro p hp
    have h := (hS (e.symm p).1 (e.symm p).2 (hAll p hp).2).2
    rw [Prod.mk.eta,(hAll p hp).1] at h
    exact h
  have hAct (l:L) (p:M) (hp:p∈O) : ψ₀.action (r l) p∈O ∧ q (ψ₀.action (r l) p)=q p := by
    let x := e.symm p
    let z := (l*x.1,x.2)
    have hX : x∈e.source := e.symm.map_source hp.1
    have hZ' : z∈e.source := hInvDomain l x hX
    have hEZ : e z=ψ₀.action (r l) p := (hEq l x hX).trans (congrArg (ψ₀.action (r l)) (hAll p hp).1)
    have hq : q (e z)=q p := by
      calc
        q (e z)=z.2 := congrArg (@Prod.snd L Y) (e.left_inv hZ')
        _=q p := rfl
    rw [←hEZ]
    exact ⟨⟨e.map_source hZ',by change q (e z)∈Metric.ball (0:Y) s; rw [hq]; exact hp.2⟩,hq⟩
  have hq : ContMDiffOn Iₘ Iᵧ ∞ q O := (actualMarkedChartTransverseReadout_smooth e).mono inter_subset_left
  have hBasic := actualNativePrimitive_basicOn_of_invariantReadout (actualMomentRestrictedAction r hr ψ₀)
    q O hO hq hAct (show Form Y Y 1 from b) a hGerm
  exact ⟨s,hs,hO,hSub,hAct,a,hCen,hGerm,hSm,hBasic.1,hBasic.2,hExt⟩

end CannasHarness.Chapter28ActualOriginalBookAmbientPrimitive
