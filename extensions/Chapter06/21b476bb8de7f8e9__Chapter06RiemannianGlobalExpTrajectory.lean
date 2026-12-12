import CannasHarness.Chapter06RiemannianNativePhaseFrame
import CannasHarness.Chapter06RiemannianCompactNativeExp
import CannasHarness.Chapter06RiemannianNormalizedMinimizer

/-! Every point of the native exponential domain comes with its actual
constant-speed original geodesic and actual initial tangent vector.
Equality on the closed unit interval determines this initial vector. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1040000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal
open CannasHarness.Ch06NormalQuotient
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "TM" => TangentBundle IE M
local notation "T" => Icc (0:ℝ) 1
local notation "J" => Ioo (-2:ℝ) 2

theorem CompactNativeExponential.actual_geodesic_of_domain
    {G : SmoothRiemannianMetric E M} {K : Set M} (g : CompactNativeExponential G K)
    {z : TM} (hz : z ∈ g.domain) :
    ∃ γ : ℝ → M, ContMDiffOn IR IE ∞ γ J ∧ γ 0 = z.proj ∧ γ 1 = g.toFun z ∧
      tangentMap IR IE γ (⟨0,(1:ℝ)⟩ : TangentBundle IR ℝ) = z ∧
      (∀ t ∈ Ioo (0:ℝ) 1, intrinsicSpeed G γ t = Real.sqrt (originalTangentSquare G z)) ∧
      intrinsicELength G γ 0 1 = ENNReal.ofReal (Real.sqrt (originalTangentSquare G z)) := by
  obtain ⟨p,A,hP,hE⟩ := g.agrees_with_actual_local_branch z hz
  let c := extChartAt IE p
  let w := nativePhaseChart (E := E) p z
  have hx := (nativePhaseChart_source p z).1 hP.1
  have hS : w ∈ A.unitDomain := hP.2
  have hB : c.symm w.1 = z.proj := by
    change c.symm (nativePhaseChart p z).1 = _
    rw [nativePhaseChart_apply p z hx]
    exact c.left_inv hx
  have hx' : z.proj ∈ (chartAt E p).source := by
    simpa only [extChartAt_source] using hx
  have hW : w.2 = actualTangentChart p z.proj hx' z.snd := by
    change (nativePhaseChart p z).2 = _
    rw [nativePhaseChart_apply p z hx]
    exact actualTangentChart_bundle p z.proj hx' z.snd
  have hI (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : t ∈ J := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let γ := nativeGeodesicInChart A w
  have hAt₀ := nativeGeodesicInChart_initial A hS
  have h0 : γ 0 = z.proj := hAt₀.1.trans hB
  have h1 : γ 1 = g.toFun z := hE.eq_of_nhds.symm
  have hD : mfderiv IR IE γ 0 (1:ℝ) = z.snd := by
    trans chartFrame p w.2 (c.symm w.1)
    · exact hAt₀.2
    · rw [hB,hW]
      exact chartFrame_actual_inverse p z.proj _ z.snd
  have hV (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      intrinsicSpeed G γ t = Real.sqrt (originalTangentSquare G z) := by
    have hEnergy := nativeGeodesicInChart_metric_energy A hS (hI t ht)
    change intrinsicSpeed G γ t = _
    unfold intrinsicSpeed originalTangentSquare
    apply congrArg Real.sqrt
    change (G.metric (γ t)).bilinear (mfderiv IR IE γ t (1:ℝ)) (mfderiv IR IE γ t (1:ℝ)) = _
    rw [hEnergy,hB,hW,chartFrame_actual_inverse]
  have hL : intrinsicELength G γ 0 1 = ENNReal.ofReal (Real.sqrt (originalTangentSquare G z)) := by
    simpa only [sub_zero,one_mul] using intrinsicELength_of_ae_constant_speed G γ zero_le_one
      ((ae_restrict_mem measurableSet_Ioo).mono hV)
  refine ⟨γ,nativeGeodesicInChart_smooth A hS,h0,h1,?_,hV,hL⟩
  change (⟨γ 0,mfderiv IR IE γ 0 (1:ℝ)⟩ : TM) = z
  exact Bundle.TotalSpace.ext h0 (heq_of_eq hD)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold IE ∞ M] in
theorem original_initial_tangent_eq_of_eqOn_unit {γ η : ℝ → M}
    (hγ : MDifferentiableAt IR IE γ 0) (hη : MDifferentiableAt IR IE η 0) (he : EqOn γ η T) :
    tangentMap IR IE γ (⟨0,(1:ℝ)⟩ : TangentBundle IR ℝ) =
      tangentMap IR IE η (⟨0,(1:ℝ)⟩ : TangentBundle IR ℝ) := by
  let z : TangentBundle IR ℝ := ⟨0,(1:ℝ)⟩
  have hz : z.proj ∈ T := ⟨le_rfl,zero_le_one⟩
  have hU : UniqueMDiffWithinAt IR T z.proj :=
    (uniqueDiffOn_Icc_zero_one.uniqueMDiffOn) _ hz
  have hE := tangentMapWithin_congr (I := IR) (I' := IE) he z hz
  rwa [tangentMapWithin_eq_tangentMap hU hγ,tangentMapWithin_eq_tangentMap hU hη] at hE

theorem CompactNativeExponential.actual_forward_minimizer_of_equal_magnitude
    {G : SmoothRiemannianMetric E M} {K : Set M} (g : CompactNativeExponential G K)
    {z : TM} (hz : z ∈ g.domain)
    (hMin : originalPiecewiseEDist G z.proj (g.toFun z) =
      ENNReal.ofReal (Real.sqrt (originalTangentSquare G z))) :
    ∃ γ : ℝ → M, ContMDiffOn IR IE ∞ γ J ∧
      OriginalNormalizedMinimizer G z.proj (g.toFun z) γ ∧
      tangentMap IR IE γ (⟨0,(1:ℝ)⟩ : TangentBundle IR ℝ) = z := by
  obtain ⟨γ,hS,h0,h1,hV,hSpeed,hL⟩ := g.actual_geodesic_of_domain hz
  have hT : T ⊆ J := fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact ⟨γ,hS,⟨(hS.of_le (by simp)).mono hT,h0,h1,⟨_,hSpeed⟩,hL.trans hMin.symm⟩,hV⟩

#print axioms CompactNativeExponential.actual_geodesic_of_domain
#print axioms original_initial_tangent_eq_of_eqOn_unit
#print axioms CompactNativeExponential.actual_forward_minimizer_of_equal_magnitude
end CannasHarness.Smooth.Ch06RiemannianCoordinates
