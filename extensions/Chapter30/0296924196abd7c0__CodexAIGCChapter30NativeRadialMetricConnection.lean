import CannasHarness.CodexAIGCChapter30NativeRadialEquivariantChart

/-! Compare the true normalized connection in a specified equivariant
flat chart, directly from the metric and infinitesimal generator. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set TopologicalSpace Module MeasureTheory
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.CompactEuclideanStokes
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeCutoffStokes

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Coordinates 1) M]
  [IsManifold 𝓘(ℝ,Coordinates 1) ∞ M]

/-- In a supplied equivariant chart where the actual metric pulls back
to the linear flat metric, the canonical normalized covectors agree.
The hypotheses are on the chart and metric, not on the already normalized
one-form or the final residue. This also compares the zero at a fixed point. -/
theorem nativeCartesianChartConnection_of_flatMetric
    (a : NativeCircleAction (Coordinates 1) M) (g : NativeInvariantRiemannianMetric a)
    (p : M) (V : Opens M)
    (hV : (V : Set M) ⊆ (chartAt (Coordinates 1) p).source)
    (w : ℤ) (hw : w ≠ 0)
    (hAct : ∀ k x, x ∈ V → a.act k x ∈ V)
    (hEq : ∀ k x, x ∈ V →
      nativePlaneChartCoord p (a.act k x) = (nativeWeightAction w).act k (nativePlaneChartCoord p x))
    (y : Coordinates 1) (hy : y ∈ (chartAt (Coordinates 1) p).target)
    (hx : (chartAt (Coordinates 1) p).symm y ∈ V)
    (hmetric : ∀ u v, nativeMetricInChart g.tensor p y u v =
      (nativeWeightMetric w).tensor (nativePlaneCoordComplex y)
        (nativePlaneCoordComplex u) (nativePlaneCoordComplex v)) :
    Form.inChart (nativeOpenFormExtend a.movingLocus g.movingConnection.oneForm) p y =
      nativeCartesianChartConnection (nativeWeightMetric w).movingConnection y := by
  let e := chartAt (Coordinates 1) p
  let x := e.symm y
  let L := nativePlaneCoordComplex
  let z := L y
  let U := (nativeWeightAction w).movingLocus
  have hs : x ∈ e.source := e.map_target hy
  have hey : e x = y := e.right_inv hy
  have hcoord : nativePlaneChartCoord p x = z := congrArg L hey
  have hfixed : x ∈ a.fixedLocus ↔ z ∈ (nativeWeightAction w).fixedLocus := by
    rw [nativeWeight_fixed_iff_zero w hw, ← hcoord]
    exact nativePlaneChart_equivariant_fixed_iff a p V hV w hw hAct hEq x hx
  by_cases hmov : x ∈ a.movingLocus
  · let q : a.movingLocus := ⟨x,hmov⟩
    have hmovz : z ∈ U := fun hz => hmov (hfixed.mpr hz)
    let qz : U := ⟨z,hmovz⟩
    let J : Coordinates 1 →L[ℝ] Coordinates 1 := mfderiv 𝓘(ℝ,Coordinates 1) 𝓘(ℝ,Coordinates 1) e x
    let D : Coordinates 1 →L[ℝ] Coordinates 1 := mfderiv 𝓘(ℝ,Coordinates 1) 𝓘(ℝ,Coordinates 1) e.symm y
    have hDJ : D.comp J = ContinuousLinearMap.id ℝ (Coordinates 1) := by
      have H := chart_inv_comp_deriv p hs
      change ((mfderiv 𝓘(ℝ,Coordinates 1) 𝓘(ℝ,Coordinates 1) e.symm (e x) :
        Coordinates 1 →L[ℝ] Coordinates 1).comp J) = _ at H
      rw [hey] at H
      exact H
    have hL : (mfderiv 𝓘(ℝ,Coordinates 1) 𝓘(ℝ,ℂ) L y :
        Coordinates 1 →L[ℝ] ℂ) = L.toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv]
      exact L.toContinuousLinearMap.fderiv
    have heD := ((contMDiffOn_chart (I := 𝓘(ℝ,Coordinates 1)) (n := ∞) (x := p)) x hs).contMDiffAt
      (e.open_source.mem_nhds hs)
    have hLs : ContMDiff 𝓘(ℝ,Coordinates 1) 𝓘(ℝ,ℂ) ∞ L := L.contDiff.contMDiff
    have hLD := mfderiv_comp_of_eq
      ((hLs y).mdifferentiableAt (by simp))
      (heD.mdifferentiableAt (by simp)) hey
    change (mfderiv 𝓘(ℝ,Coordinates 1) 𝓘(ℝ,ℂ) (nativePlaneChartCoord p) x :
        Coordinates 1 →L[ℝ] ℂ) =
      (mfderiv 𝓘(ℝ,Coordinates 1) 𝓘(ℝ,ℂ) L (e x)).comp J at hLD
    rw [hey,hL] at hLD
    have hJ := nativePlaneChart_equivariant_generator a p V hV w hEq x hx
    rw [hLD,hcoord,← nativeWeightGenerator] at hJ
    let X := a.generator x
    let Y := (nativeWeightAction w).generator z
    have hX : D (J X) = X := DFunLike.congr_fun hDJ X
    have hY : L (J X) = Y := hJ
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : (![v 0] : Fin 1 → Coordinates 1) = v := by
      funext j
      fin_cases j
      rfl
    rw [← hv]
    unfold Form.inChart Form.pullback nativeCartesianChartConnection
    rw [nativeOpenFormExtend_apply a.movingLocus g.movingConnection.oneForm q,
      nativeOpenFormExtend_apply U (nativeWeightMetric w).movingConnection.oneForm qz]
    change Form.eval₁ g.movingConnection.oneForm q (D (v 0)) =
      Form.eval₁ (nativeWeightMetric w).movingConnection.oneForm qz (L (v 0))
    rw [g.movingConnection_eval,(nativeWeightMetric w).movingConnection_eval]
    have hd (u v : Coordinates 1) : g.tensor x (D u) (D v) =
        (nativeWeightMetric w).tensor z (L u) (L v) := hmetric u v
    change g.tensor x (D (v 0)) X / g.tensor x X X =
      (nativeWeightMetric w).tensor z (L (v 0)) Y / (nativeWeightMetric w).tensor z Y Y
    rw [← hX,hd,hd,hY]
  · have hxF : x ∈ a.fixedLocus := Classical.byContradiction hmov
    have hzF : z ∉ U := fun hz => hz (hfixed.mp hxF)
    have h0 : nativeOpenFormExtend a.movingLocus g.movingConnection.oneForm x = 0 :=
      nativeOpenFormExtend_off _ _ hmov
    have h1 : nativeOpenFormExtend U (nativeWeightMetric w).movingConnection.oneForm z = 0 :=
      nativeOpenFormExtend_off _ _ hzF
    unfold nativeCartesianChartConnection
    rw [h1]
    exact inChart_eq_zero _ p h0

/-- Actual signed surface formula when the supplied disjoint charts are
genuinely equivariant and the metric is the indicated flat weight
metric there. The exact compact integral and canonical connection are
used, not abstract integration or pointwise residue hypotheses. -/
theorem nativeBookCartan_surface_flatChartResidue
    {ι : Type*} [Fintype ι] [CompactSpace M]
    (a : NativeCircleAction (Coordinates 1) M) (g : NativeInvariantRiemannianMetric a)
    (A : NativeEvenInvariantForms a) (hA : NativeEvenCartanEquations a 1 A)
    (μ : M → ℝ) (hμ : (A 0).val = nativeFunctionForm μ)
    (ho : PositiveAtlas (Pi.basisFun ℝ (Fin 2)) M)
    (p : ι → M) (V : ι → Opens M)
    (hfixed : a.fixedLocus = range p) (hp : ∀ i, p i ∈ V i)
    (hV : ∀ i, (V i : Set M) ⊆ (chartAt (Coordinates 1) (p i)).source)
    (h0 : ∀ i, nativePlaneChartCoord (p i) (p i) = 0)
    (hD : Pairwise fun i j => Disjoint (V i : Set M) (V j : Set M))
    (w : ι → ℤ) (hw : ∀ i, w i ≠ 0)
    (hAct : ∀ i k x, x ∈ V i → a.act k x ∈ V i)
    (hEq : ∀ i k x, x ∈ V i →
      nativePlaneChartCoord (p i) (a.act k x) =
        (nativeWeightAction (w i)).act k (nativePlaneChartCoord (p i) x))
    (hmetric : ∀ i (y : Coordinates 1), y ∈ (chartAt (Coordinates 1) (p i)).target →
      (chartAt (Coordinates 1) (p i)).symm y ∈ V i →
      ∀ u v, nativeMetricInChart g.tensor (p i) y u v =
        (nativeWeightMetric (w i)).tensor (nativePlaneCoordComplex y)
          (nativePlaneCoordComplex u) (nativePlaneCoordComplex v))
    (m : ι → ℂ → ℝ) (hm : ∀ i, Continuous (m i))
    (hscalar : ∀ i (y : Coordinates 1), y ∈ (chartAt (Coordinates 1) (p i)).target →
      (chartAt (Coordinates 1) (p i)).symm y ∈ V i →
      μ ((chartAt (Coordinates 1) (p i)).symm y) = m i (nativePlaneCoordComplex y)) :
    compactTopIntegral volume (Pi.basisFun ℝ (Fin 2)) (A 1).val =
      ∑ i, (2*Real.pi)*μ (p i)/(w i : ℝ) := by
  exact nativeBookCartan_surface_radialResidue a g A hA μ hμ ho p V hfixed hp hV h0 hD
    w hw (fun i => (nativeWeightMetric (w i)).movingConnection) m hm hscalar
    (fun i y hy hx => nativeCartesianChartConnection_of_flatMetric a g (p i) (V i) (hV i)
      (w i) (hw i) (hAct i) (hEq i) y hy hx (hmetric i y hy hx))

end CannasHarness.Smooth.NativeCutoffStokes
