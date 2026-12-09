import CannasHarness.Chapter04ArcLength
import CannasHarness.CodexAIGCChapter19ManifoldAction
import CannasHarness.BookMetricChartCoefficients
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Actual intrinsic speed for Cannas da Silva HW4.1. Apply the
shared native metric chart coefficients to the coordinates of a smooth
tangent-bundle curve. Then apply this to the actual bundled velocity,
including the endpoints of the interval. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Filter Bundle FiberBundle
open CannasHarness.Smooth.Ch04ArcLength
open CannasHarness.Smooth.BookMetricChartCoefficients

namespace CannasHarness.Smooth.Ch04MetricSpeed

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "IBase" => 𝓘(ℝ, E)
local notation "IReal" => 𝓘(ℝ, ℝ)
local notation "TM" => TangentBundle 𝓘(ℝ, E) M

private theorem tangentCoord (p q : M) (hq : q ∈ (chartAt E p).source)
    (v : TangentSpace IBase q) :
    (trivializationAt E (TangentSpace IBase) p (⟨q,v⟩ : TM)).2 =
      mfderiv IBase IBase (chartAt E p) q v := by
  have hd := (mdifferentiable_chart (I := IBase) p).mdifferentiableAt hq
  unfold mfderiv
  rw [if_pos hd, TangentBundle.trivializationAt_apply]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, extChartAt_coe, modelWithCornersSelf_coe]
  rfl

/-- Evaluate the frozen smooth metric on an actual smooth tangent curve.
The coefficients come from the shared chart metric proof, not from an
extra assumption of smoothness along all curves. -/
theorem metricSquare_along [FiniteDimensional ℝ E] [T2Space M]
    (g : SmoothRiemannianMetric E M) (eta : ℝ → TM) {s : Set ℝ}
    (heta : ContMDiffOn IReal (ModelWithCorners.tangent IBase) ∞ eta s) :
    ContDiffOn ℝ ∞ (fun t ↦ (g.metric (eta t).proj).bilinear (eta t).snd (eta t).snd) s := by
  intro t ht
  let path : ℝ → M := fun u ↦ (eta u).proj
  let p := path t
  let e := chartAt E p
  let tau := trivializationAt E (TangentSpace IBase (M := M)) p
  have hp : p ∈ e.source := mem_chart_source E p
  have he : eta t ∈ tau.source := by
    change eta t ∈ (trivializationAt E (TangentSpace IBase (M := M)) p).source
    rw [TangentBundle.trivializationAt_source]
    exact hp
  letI : MemTrivializationAtlas tau := inferInstanceAs
    (MemTrivializationAtlas (trivializationAt E (TangentSpace IBase (M := M)) p))
  have hcoords := (tau.contMDiffWithinAt_iff he).mp (heta t ht)
  let w : ℝ → E := fun u ↦ (tau (eta u)).2
  have hw : ContDiffWithinAt ℝ ∞ w s t := hcoords.2.contDiffWithinAt
  have hchart : ContMDiffAt IBase IBase ∞ e p :=
    (show ContMDiffOn IBase IBase ∞ e e.source from
      contMDiffOn_chart).contMDiffAt (e.open_source.mem_nhds hp)
  have hy : ContDiffWithinAt ℝ ∞ (fun u ↦ e (path u)) s t :=
    (hchart.comp_contMDiffWithinAt t hcoords.1).contDiffWithinAt
  let b := Module.finBasis ℝ E
  let coord (i : Fin (Module.finrank ℝ E)) : ℝ → ℝ := fun u ↦ b.repr (w u) i
  have hc (i : Fin (Module.finrank ℝ E)) : ContDiffWithinAt ℝ ∞ (coord i) s t := by
    let L : E →L[ℝ] ℝ := ⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩
    exact L.contDiff.contDiffAt.comp_contDiffWithinAt t hw
  let B (i j : Fin (Module.finrank ℝ E)) : ℝ → ℝ :=
    fun u ↦ metricChartEval g p (e (path u)) (b i) (b j)
  have hB (i j : Fin (Module.finrank ℝ E)) : ContDiffWithinAt ℝ ∞ (B i j) s t := by
    have hCoeff : ContDiffOn ℝ ∞ (fun y : E ↦ metricChartEval g p y (b i) (b j)) e.target :=
      metricChartEval_smooth g p (b i) (b j)
    have hAt : ContDiffAt ℝ ∞ (fun y : E ↦ metricChartEval g p y (b i) (b j)) (e (path t)) :=
      hCoeff.contDiffAt (e.open_target.mem_nhds (e.map_source hp))
    change ContDiffWithinAt ℝ ∞
      ((fun y : E ↦ metricChartEval g p y (b i) (b j)) ∘ (fun u : ℝ ↦ e (path u))) s t
    exact hAt.comp_contDiffWithinAt t hy
  let F : ℝ → ℝ := fun u ↦ ∑ i, ∑ j, coord i u * coord j u * B i j u
  have hF : ContDiffWithinAt ℝ ∞ F s t :=
    ContDiffWithinAt.sum (fun i _ ↦ ContDiffWithinAt.sum (fun j _ ↦ ((hc i).mul (hc j)).mul (hB i j)))
  have hnear : ∀ᶠ u in 𝓝[s] t, path u ∈ e.source :=
    hcoords.1.continuousWithinAt.preimage_mem_nhdsWithin (e.open_source.mem_nhds hp)
  have heq : (fun u ↦ (g.metric (eta u).proj).bilinear (eta u).snd (eta u).snd) =ᶠ[𝓝[s] t] F := by
    filter_upwards [hnear] with u hu
    let q := path u
    let D : E →L[ℝ] E := mfderiv IBase IBase e q
    let S : E →L[ℝ] E := mfderiv IBase IBase e.symm (e q)
    have hSD : S.comp D = ContinuousLinearMap.id ℝ E :=
      (mdifferentiable_chart (I := IBase) p).symm_comp_deriv hu
    have hW : S (w u) = (eta u).snd :=
      (congrArg S (tangentCoord p q hu (eta u).snd)).trans (DFunLike.congr_fun hSD (eta u).snd)
    let G : LinearMap.BilinForm ℝ E :=
      (g.metric (e.symm (e q))).bilinear.compl₁₂ S.toLinearMap S.toLinearMap
    have hsum : (∑ i, coord i u • b i) = w u := b.sum_repr (w u)
    calc
      _ = G (w u) (w u) := by
        change (g.metric q).bilinear (eta u).snd (eta u).snd =
          (g.metric (e.symm (e q))).bilinear (S (w u)) (S (w u))
        rw [e.left_inv hu, hW]
      _ = G (∑ i, coord i u • b i) (∑ j, coord j u • b j) :=
        congrArg₂ (fun a b' : E ↦ G a b') hsum.symm hsum.symm
      _ = F u := by
        change G (∑ i, coord i u • b i) (∑ j, coord j u • b j) =
          ∑ i, ∑ j, coord i u * coord j u * G (b i) (b j)
        rw [LinearMap.map_sum₂]
        apply Finset.sum_congr rfl
        intro i _
        rw [LinearMap.map_smul₂, map_sum]
        simp only [map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]
  exact hF.congr_of_eventuallyEq_of_mem heq ht

/-- The actual squared metric speed is smooth even at zeros of velocity.
It is the common geometric input for both parts of Homework 4. -/
theorem intervalMetricSquare_smooth [FiniteDimensional ℝ E] [T2Space M]
    (g : SmoothRiemannianMetric E M) (gamma : ℝ → M) {a b : ℝ} (hab : a < b)
    (hgamma : ContMDiffOn IReal IBase ∞ gamma (Icc a b)) :
    ContDiffOn ℝ ∞ (fun t ↦ (g.metric (gamma t)).bilinear
      (intervalVelocity (E := E) gamma a b t) (intervalVelocity (E := E) gamma a b t)) (Icc a b) :=
  metricSquare_along g (CannasHarness.Variation.Ch19.velocityLift (E := E) gamma a b)
    (CannasHarness.Variation.Ch19.velocityLift_contMDiffOn gamma hab hgamma)

/-- Regular smooth paths have smooth literal speed for the original
native Riemannian metric, with no supplied speed profile or extension. -/
theorem intervalSpeed_smooth [FiniteDimensional ℝ E] [T2Space M]
    (g : SmoothRiemannianMetric E M) (gamma : ℝ → M) {a b : ℝ} (hab : a < b)
    (hgamma : ContMDiffOn IReal IBase ∞ gamma (Icc a b))
    (hreg : ∀ t ∈ Icc a b, intervalVelocity (E := E) gamma a b t ≠ 0) :
    ContDiffOn ℝ ∞ (intervalSpeed g.metric gamma a b) (Icc a b) :=
  (intervalMetricSquare_smooth g gamma hab hgamma).sqrt
    (fun t ht ↦ ((g.metric (gamma t)).positive _ (hreg t ht)).ne')

end CannasHarness.Smooth.Ch04MetricSpeed
