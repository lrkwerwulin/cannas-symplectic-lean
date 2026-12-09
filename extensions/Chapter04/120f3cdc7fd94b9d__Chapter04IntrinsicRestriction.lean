import CannasHarness.Chapter04DistanceEnvelope
import CannasHarness.CannasSix.Ch19.ManifoldActionRestrictionMinimum

/-! # Intrinsic collar restrictions of actual distance realizers

The original metric test on smooth vector fields yields a continuous
kinetic density on the actual tangent bundle via the already verified
chart density. The accepted intrinsic Lemma 19.2 then applies without
any new gluing assumptions: each time subinterval of a constant-speed
distance realizer minimizes its own true metric action. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Bundle FiberBundle
open CannasHarness.Smooth.Ch04ArcLength
open CannasHarness.Smooth.Ch04RegularizedAction
open CannasHarness.Smooth.Ch04ChartKinetic
open CannasHarness.Smooth.Ch04DistanceEnvelope
open CannasHarness.Variation.Ch19
open CannasHarness.Variation.Ch19CornerRounding

namespace CannasHarness.Smooth.Ch04IntrinsicRestriction

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "IBase" => 𝓘(ℝ, E)
local notation "IReal" => 𝓘(ℝ, ℝ)
local notation "TM" => TangentBundle IBase M

/-- Density of the actual intrinsic action, on the true tangent bundle. -/
def kineticDensity (g : RiemannianMetric E M) (w : TM) : ℝ :=
  (metricNorm (E := E) g w.proj w.snd) ^ 2

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem kineticDensity_eq_quadratic (g : RiemannianMetric E M) (w : TM) :
    kineticDensity g w = (g w.proj).bilinear w.snd w.snd := by
  have hn : 0 ≤ (g w.proj).bilinear w.snd w.snd := by
    by_cases hv : w.snd = 0
    · rw [hv]
      simp
    · exact ((g w.proj).positive w.snd hv).le
  exact Real.sq_sqrt hn

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The density integrated along the actual bundled velocity gives the
same intervalAction used by Homework 4, not a coordinate surrogate. -/
theorem kinetic_manifoldAction (g : RiemannianMetric E M) (gamma : ℝ → M) (a b : ℝ) :
    manifoldAction (kineticDensity g) gamma a b = intervalAction g gamma a b := rfl

private theorem tangentCoordinate (p q : M) (hq : q ∈ (chartAt E p).source)
    (v : TangentSpace IBase q) :
    (trivializationAt E (TangentSpace IBase) p (⟨q,v⟩ : TM)).2 =
      mfderiv IBase IBase (chartAt E p) q v := by
  have hd := (mdifferentiable_chart (I := IBase) p).mdifferentiableAt hq
  unfold mfderiv
  rw [if_pos hd,TangentBundle.trivializationAt_apply]
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
    Function.id_comp,extChartAt_coe,modelWithCornersSelf_coe]
  rfl

variable [FiniteDimensional ℝ E] [T2Space M]

/-- Continuity on the full tangent bundle, including zero velocities.
The fixed chart formula comes from the verified metric coefficients;
the genuine derivative of the inverse chart cancels the derivative
of the forward chart appearing in the tangent trivialization. -/
theorem kineticDensity_continuous (g : SmoothRiemannianMetric E M) :
    Continuous (kineticDensity g.metric : TM → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro w
  let p : M := w.proj
  let e := chartAt E p
  let tau := trivializationAt E (TangentSpace IBase (M := M)) p
  let coord (v : TM) : E × E := (e v.proj,(tau v).2)
  have hp : w.proj ∈ e.source := mem_chart_source E p
  have ht : w ∈ tau.source := by
    change w ∈ (trivializationAt E (TangentSpace IBase (M := M)) p).source
    rw [TangentBundle.trivializationAt_source]
    exact hp
  have hproj : Continuous (fun v : TM ↦ v.proj) :=
    FiberBundle.continuous_proj E (TangentSpace IBase (M := M))
  have hbase : ContinuousAt e w.proj := e.continuousOn.continuousAt (e.open_source.mem_nhds hp)
  have htau : ContinuousAt tau w := tau.continuousOn.continuousAt (tau.open_source.mem_nhds ht)
  have hcoord : ContinuousAt coord w := (hbase.comp hproj.continuousAt).prodMk htau.snd
  have hAt : coord w ∈ e.target ×ˢ (univ : Set E) := ⟨e.map_source hp,mem_univ _⟩
  have hK : ContinuousAt (chartKineticEnergy g p) (coord w) :=
    (chartKineticEnergy_smooth g p).continuousOn.continuousAt
      ((e.open_target.prod isOpen_univ).mem_nhds hAt)
  have hEq : kineticDensity g.metric =ᶠ[𝓝 w] chartKineticEnergy g p ∘ coord := by
    filter_upwards [hproj.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hp)] with v hv
    let q : M := v.proj
    let D : E →L[ℝ] E := mfderiv IBase IBase e q
    let S : E →L[ℝ] E := mfderiv IBase IBase e.symm (e q)
    have hc : (tau v).2 = D v.snd := tangentCoordinate p q hv v.snd
    have hSD : S.comp D = ContinuousLinearMap.id ℝ E :=
      (mdifferentiable_chart (I := IBase) p).symm_comp_deriv hv
    have hVec : S ((tau v).2) = v.snd :=
      (congrArg S hc).trans (DFunLike.congr_fun hSD v.snd)
    rw [kineticDensity_eq_quadratic]
    change (g.metric q).bilinear v.snd v.snd =
      (g.metric (e.symm (e q))).bilinear (S ((tau v).2)) (S ((tau v).2))
    rw [e.left_inv hv,hVec]
  exact (hK.comp hcoord).congr_of_eventuallyEq hEq

/-- A constant-speed realizer of the genuine book distance minimizes
its original energy on every nondegenerate time subinterval. Uses
the exact verified intrinsic restriction result, not an added
hypothesis about local minimizers. -/
theorem distanceRealizer_restrict_actionMinimizer (g : SmoothRiemannianMetric E M)
    (gamma : ℝ → M) (hs : ContMDiffOn IReal IBase ∞ gamma (Icc (0 : ℝ) 1))
    (hLen : riemannianLength g gamma = riemannianDistance g (gamma 0) (gamma 1))
    (hSpeed : ∀ t ∈ Ioo (0 : ℝ) 1,
      intervalSpeed g.metric gamma 0 1 t = riemannianLength g gamma)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Ch04HW2.IsActionMinimizer g.metric gamma a b := by
  have hE : intervalAction g.metric gamma 0 1 = riemannianDistance g (gamma 0) (gamma 1) ^ 2 := calc
    _ = ∫ _ in (0 : ℝ)..1, (riemannianLength g gamma) ^ 2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro t ht
      exact congrArg (fun r : ℝ ↦ r ^ 2) (hSpeed t ht)
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul,hLen]
  have hFull : CannasHarness.Variation.Ch19.IsActionMinimizer (kineticDensity g.metric)
      0 1 (gamma 0) (gamma 1) gamma := by
    refine ⟨⟨hs,rfl,rfl⟩,?_⟩
    rintro eta ⟨hEta,h0,h1⟩
    rw [kinetic_manifoldAction,kinetic_manifoldAction,hE,← h0,← h1]
    exact squaredDistance_le_actualAction g eta hEta
  have hSub := manifoldAction_minimizer_restrict (kineticDensity g.metric)
    (kineticDensity_continuous g) hFull ha hab hb
  intro eta hEta
  have hI := hSub.2 eta hEta
  rwa [kinetic_manifoldAction,kinetic_manifoldAction] at hI

end CannasHarness.Smooth.Ch04IntrinsicRestriction
