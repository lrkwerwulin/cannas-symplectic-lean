import CannasHarness.Chapter28ActualTransverseComparisonForm

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualBookTransverseBasicDifference
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualMomentRestrictionAlongTorus
open CannasHarness.Chapter28ActualHamiltonianComparisonHorizontal
open CannasHarness.Chapter28ActualHamiltonianComparisonInvariant
open CannasHarness.Chapter28ActualMixedComparisonTensorDescends
open CannasHarness.Chapter28ActualTransverseComparisonForm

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
local instance mixedAtlas : ChartedSpace V X := prodChartedSpace D L Y Y

/-- The actual native comparison difference over a genuine
marked product is the pullback of one actual transverse closed
smooth vector-space form on a genuine open domain. This holds
all the way to the singular slice. The angular map, its derivative,
and the transverse coefficient form are the actual ones, not a
new quotient form supplied as an assumption. -/
theorem exists_actualBookTransverseBasicDifference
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
    ∃U:Set Y,∃ ξ:Y→Y [⋀^Fin 2]→L[ℝ]ℝ,
      IsOpen U ∧ (0:Y)∈U ∧ ξ 0=0 ∧ ContDiffOn ℝ ∞ ξ U ∧
      (∀y∈U,extDeriv ξ y=0) ∧
      (∀t:L,∀y∈U,(t,y)∈e.source ∧ e (t,y)∈C.source) ∧
      ∀t:L,∀y∈U,∀u v:V,
        Form.eval₂ (Form.pullback (E:=V) (e:X→M) (Form.pullback (C:M→N) η₁.form-η₀.form))
          (t,y) u v=ξ y ![u.2,v.2] := by
  let j : Y→X := fun y↦(1,y)
  let j0 : Y→M := (e:X→M) ∘ j
  let U0 : Set Y := j ⁻¹' e.source
  let U : Set Y := U0∩j0⁻¹' C.source
  let Δ : Form E M 2 := Form.pullback (C:M→N) η₁.form-η₀.form
  let ξ : Y→Y [⋀^Fin 2]→L[ℝ]ℝ := actualTransverseComparisonForm C η₀.form η₁.form j0
  let ψr := actualMomentRestrictedAction r hr ψ₀
  have hj : ContMDiff Iᵧ Iₓ ∞ j := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_const.prodMk contMDiff_id
  have hJ0 : ContMDiffOn Iᵧ Iₘ ∞ j0 U0 := e.contMDiffOn_toFun.comp hj.contMDiffOn (fun _ hx↦hx)
  have hU0 : IsOpen U0 := e.open_source.preimage hj.continuous
  have hU : IsOpen U := hJ0.continuousOn.isOpen_inter_preimage hU0 C.open_source
  have h0 : (0:Y)∈U := ⟨hZ.1,hZ.2.1⟩
  have hJ : ContMDiffOn Iᵧ Iₘ ∞ j0 U := hJ0.mono inter_subset_left
  have hMap : MapsTo j0 U C.source := fun _ hx↦hx.2
  have hξ := actualTransverseComparisonForm_smooth_closed C η₀.form η₁.form
    η₀.isSymplectic.1 η₀.isSymplectic.2.1 η₁.isSymplectic.1 η₁.isSymplectic.2.1 j0 U hU hJ hMap
  have hSrc (t:L) (y:Y) (hy:y∈U) : (t,y)∈e.source ∧ e (t,y)∈C.source := by
    have hs := hInvDomain t (1,y) hy.1
    have he := hEq t (1,y) hy.1
    rw [mul_one] at hs he
    refine ⟨hs,?_⟩
    rw [he]
    exact (hComp (r t) (j0 y) hy.2).1
  have hCompξ (y:Y) (hy:y∈U) : Form.pullback (E:=Y) j0 Δ y=ξ y :=
    actualTransverseComparisonForm_eq_pullback_at C η₀.form η₁.form j0 U hU hJ hMap y hy
  have hξ0 : ξ 0=0 := by
    have hΔ : Δ (j0 0)=0 := sub_eq_zero.mpr hZ.2.2
    have hd : Form.pullback (E:=Y) j0 Δ 0=0 := by
      change (Δ (j0 0)).compContinuousLinearMap (mfderiv Iᵧ Iₘ j0 0)=0
      rw [hΔ]
      rfl
    exact (hCompξ 0 h0).symm.trans hd
  refine ⟨U,ξ,hU,h0,hξ0,hξ.1,hξ.2,hSrc,?_⟩
  intro t y hy u v
  have hOrbit (l:L) : e (l*t,y)=ψr.action l (e (t,y)) := hEq l (t,y) (hSrc t y hy).1
  have hHor (a:D) (w:E) : Form.eval₂ Δ (e (t,y)) (ψr.fundamental a (e (t,y))) w=0 := by
    rw [actualMomentRestrictedAction_fundamental r hr ψ₀ a (e (t,y))]
    exact actualHamiltonianComparisonDifference_horizontal ψ₀ η₀ μ₀ hm₀ ψ₁ η₁ μ₁ hm₁ C
      (fun g p hp↦(hComp g p hp).2) hM (e (t,y)) (hSrc t y hy).2
      ((mfderiv Iₗ Iɢ r (1:L):D→L[ℝ]A) a) w
  have hP (a b:E) : let P : E→L[ℝ]E := mfderiv Iₘ Iₘ (ψr.action t) (e (1,y))
      Form.eval₂ Δ (ψr.action t (e (1,y))) (P a) (P b)=Form.eval₂ Δ (e (1,y)) a b :=
    actualHamiltonianComparisonDifference_invariant ψ₀ η₀ hs₀ ψ₁ η₁ hs₁ C hComp
      (r t) (e (1,y)) hy.2 a b
  have he := actualNativeMixedFixedAngle_eq_identity ψr e Δ U hU (fun w hw↦hw.1)
    t y hy (fun w hw↦by
      change e (t,w)=ψ₀.action (r t) (e (1,w))
      simpa only [mul_one] using hEq t (1,w) hw.1) hP
  have htf := actualNativeMixedTensor_eq_at_fixedAngle ψr e Δ t y (hSrc t y hy).1 hOrbit hHor u v
  exact htf.trans (congrArg (fun b:Y [⋀^Fin 2]→L[ℝ]ℝ↦b ![u.2,v.2]) (he.trans (hCompξ y hy)))

end CannasHarness.Chapter28ActualBookTransverseBasicDifference
