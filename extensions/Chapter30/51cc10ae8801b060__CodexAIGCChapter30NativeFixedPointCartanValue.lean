import CannasHarness.CodexAIGCChapter30NativeWeightedExcisionCanonical

/-! The zeroth model coefficient is literally the original zeroth
coefficient at the fixed point, even when the given comparison was
only on the true moving portion of the chart. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5700000
set_option maxSynthPendingDepth 7

noncomputable section
open scoped Manifold ContDiff Topology BigOperators
open Metric Set Filter MeasureTheory Module
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeCartanBoundary
open CannasHarness.Smooth.NativeOrientedIntegration
open CannasHarness.Smooth.NativeCutoffStokes

namespace CannasHarness.Smooth.NativeCartanExcision

section Scalar

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]

/-- Literal evaluation of a zeroth ordinary form on the empty tuple. -/
def nativeZeroScalar (A : Form E M 0) (x : M) : ℝ :=
  (show NativeAlt E 0 from A x) (fun i => Fin.elim0 i)

theorem nativeZeroScalar_pullback (f : M → N) (B : Form F N 0) (x : M) :
    nativeZeroScalar (Form.pullback (E := E) f B) x = nativeZeroScalar B (f x) := by
  let L := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x
  let B₀ : NativeAlt F 0 := B (f x)
  change B₀ (fun i => L (Fin.elim0 i)) = B₀ (fun i => Fin.elim0 i)
  exact congrArg (fun v : Fin 0 → F => B₀ v) (funext fun i => Fin.elim0 i)

theorem nativeZeroScalar_inChart (A : Form E M 0) (p : M) (y : E) :
    (Form.inChart A p y) (fun i => Fin.elim0 i) =
      nativeZeroScalar A ((chartAt E p).symm y) :=
  nativeZeroScalar_pullback (E := E) (chartAt E p).symm A y

/-- A smooth native zero-form has continuous scalar evaluation in the
actual carrier topology, obtained from its genuine native charts. -/
theorem nativeZeroScalar_continuous (A : Form E M 0) (hA : A.IsSmooth) :
    Continuous (nativeZeroScalar A) := by
  rw [continuous_iff_continuousAt]
  intro p
  let e := chartAt E p
  let y := e p
  let v : Fin 0 → E := fun i => Fin.elim0 i
  have hp : p ∈ e.source := mem_chart_source E p
  have hy : y ∈ e.target := e.map_source hp
  have hc : ContinuousAt (fun z : E => (Form.inChart A p z) v) y :=
    (ContinuousAlternatingMap.apply ℝ E ℝ v).continuous.continuousAt.comp
      (((hA p y hy).contDiffAt (e.open_target.mem_nhds hy)).continuousAt)
  apply (hc.comp (e.continuousAt hp)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with x hx
  change nativeZeroScalar A x = (Form.inChart A p (e x)) v
  rw [nativeZeroScalar_inChart,e.left_inv hx]

end Scalar

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (ConePi m) M] [IsManifold 𝓘(ℝ,ConePi m) ∞ M]
  {a : NativeCircleAction (ConePi m) M} {p : M}
  (P : NativePrescribedWeightedChart a p)

/-- The real Cartan coefficient at a fixed point is recovered uniquely
from comparison on its punctured weighted chart. Neither the identity
at the fixed point nor an arbitrary continuation principle is assumed. -/
theorem weightedChart_fixed_zeroScalar (α : NativeEvenInvariantForms a)
    (A : NativeEvenInvariantForms (blockAction P.weights))
    (h0 : Form.pullback (E := ConePi m) (Subtype.val : weightedChartMovingDomain P → a.movingLocus)
        (a.movingRestrict (α 0)).val =
      Form.pullback (E := ConePi m) (weightedChartMovingTarget P)
        ((blockAction P.weights).movingRestrict (A 0)).val) :
    nativeZeroScalar (α 0).val p = ambientZeroCoeff (fun k => (A k).val) := by
  let E := Model (m+1)
  let e := chartAt (ConePi m) p
  let L := blockCoordinatesEquiv m
  let f : E → M := fun z => e.symm (L z)
  let g : M → ℝ := nativeZeroScalar (α 0).val
  let b : E → ℝ := nativeZeroScalar (A 0).val
  have hL0 : L 0 = e p := by
    have h := (P.centered : L.symm (e p) = 0)
    exact (L.symm_apply_eq.mp h).symm
  have hp : p ∈ e.source := mem_chart_source (ConePi m) p
  have hcen : f 0 = p := by
    change e.symm (L 0) = p
    rw [hL0,e.left_inv hp]
  have hf : ContinuousAt f (0 : E) :=
    (e.continuousAt_symm (show L 0 ∈ e.target by rw [hL0]; exact e.map_source hp)).comp
      L.continuous.continuousAt
  have hg : Continuous g := nativeZeroScalar_continuous (α 0).val (α 0).property.1
  have hb : Continuous b := nativeZeroScalar_continuous (A 0).val (A 0).property.1
  obtain ⟨R,hR,hfit⟩ :=
    weightedExcision_small_closedBall (m := m) P.domain P.center P.chart_source P.centered
  have hm : (g ∘ f) =ᶠ[𝓝[≠] (0 : E)] b := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:E) hR)] with z hz hzR
    have hz0 : z ≠ 0 := hz
    obtain ⟨hy,hV⟩ := hfit z (ball_subset_closedBall hzR)
    have hcoord : weightedExcisionChartCoord (m := m) p (f z) = z := by
      change L.symm (e (e.symm (L z))) = z
      rw [e.right_inv hy,L.symm_apply_apply]
    have hmove : f z ∈ a.movingLocus := by
      intro hfix
      have hzfix : z ∈ (blockAction P.weights).fixedLocus := by
        intro t
        have H := P.equivariant t (f z) hV
        rw [hfix t,hcoord] at H
        exact H.symm
      exact hz0 ((blockAction_fixed_iff_zero P.weights P.nonzero_weights z).mp hzfix)
    let q : a.movingLocus := ⟨f z,hmove⟩
    let x : weightedChartMovingDomain P := ⟨q,hV⟩
    have h := congrArg (fun C : Form (ConePi m) (weightedChartMovingDomain P) 0 => nativeZeroScalar C x) h0
    rw [nativeZeroScalar_pullback,nativeZeroScalar_pullback] at h
    change nativeZeroScalar (Form.pullback (E := ConePi m) (Subtype.val : a.movingLocus → M)
      (α 0).val) q = nativeZeroScalar
      (Form.pullback (E := E) (Subtype.val : Moving P.weights → E) (A 0).val)
      (weightedChartMovingTarget P x) at h
    rw [nativeZeroScalar_pullback,nativeZeroScalar_pullback] at h
    change g (f z) = b (weightedExcisionChartCoord (m := m) p (f z)) at h
    rwa [hcoord] at h
  have hg₀ : Tendsto (g ∘ f) (𝓝[≠] (0:E)) (𝓝 (g p)) := by
    have h := (hg.continuousAt.comp hf).continuousWithinAt (s := ({(0:E)}ᶜ : Set E))
    change Tendsto (g ∘ f) _ (𝓝 (g (f 0))) at h
    rwa [hcen] at h
  have hb₀ : Tendsto b (𝓝[≠] (0:E)) (𝓝 (b 0)) := hb.continuousAt.continuousWithinAt
  exact tendsto_nhds_unique_of_eventuallyEq hg₀ hb₀ hm

section Finite

variable {ι : Type*} [Fintype ι] [CompactSpace M]

/-- Conditional finite excision written in terms of the original
Cartan function at the genuine fixed points, not values of a supplied
model extension. The same chart and closed-extension hypotheses apply. -/
theorem nativeWeightedExcision_fixedPointValues
    (ho : PositiveAtlas (Pi.basisFun ℝ (Fin ((m*2+1)+1))) M)
    (p₀ : ι → M) (Q : ∀ i, NativePrescribedWeightedChart a (p₀ i))
    (hfixed : (a.movingLocus : Set M)ᶜ = range p₀)
    (hdisj : Pairwise (fun i j => Disjoint ((Q i).domain : Set M) ((Q j).domain : Set M)))
    (θ₀ : NativeCircleConnection a.movingAction)
    (α : NativeEvenInvariantForms a) (hα : NativeEvenCartanEquations a (m+1) α)
    (A : ∀ i, NativeEvenInvariantForms (blockAction (Q i).weights))
    (hA : ∀ i, NativeEvenCartanEquations (blockAction (Q i).weights) (m+1) (A i))
    (hcoeff : ∀ i k,
      Form.pullback (E := ConePi m) (Subtype.val : weightedChartMovingDomain (Q i) → a.movingLocus)
          (a.movingRestrict (α k)).val =
        Form.pullback (E := ConePi m) (weightedChartMovingTarget (Q i))
          ((blockAction (Q i).weights).movingRestrict ((A i) k)).val) :
    compactTopIntegral volume (Pi.basisFun ℝ (Fin ((m*2+1)+1)))
      (regradeForm (by omega : 2*(m+1)=(m*2+1)+1) (α (m+1)).val) =
      ∑ i, nativeZeroScalar (α 0).val (p₀ i) *
        ((2*Real.pi)^(m+1) / ∏ j, ((Q i).weights j : ℝ)) := by
  rw [nativeWeightedExcision_from_originalCoefficients ho p₀ Q hfixed hdisj θ₀ α hα A hA hcoeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [weightedChart_fixed_zeroScalar (Q i) α (A i) (hcoeff i 0)]

end Finite

end CannasHarness.Smooth.NativeCartanExcision
