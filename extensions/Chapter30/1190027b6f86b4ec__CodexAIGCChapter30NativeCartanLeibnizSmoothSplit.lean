import CannasHarness.CodexAIGCChapter30NativeCartanLeibnizManifold

/-! Smooth insertion by the genuine radian generator, and actual
smooth connection splitting into uniquely specified quotient forms. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000

noncomputable section

open scoped ContDiff Manifold Topology
open Set Filter ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {E F M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]

namespace NativeCircleAction
variable (a : NativeCircleAction E M)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Actual circle time flow, measured in one fixed chart. -/
def coordinateFlow (p : M) (z : ℝ×E) : E :=
  let c := chartAt E p
  c (a.act (Circle.exp z.1) (c.symm z.2))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
def coordinateGenerator (p : M) (y : E) : E :=
  let c := chartAt E p
  let q := c.symm y
  (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c q : E →L[ℝ] E) (a.generator q)

theorem coordinateFlow_smoothAt (p : M) {y : E} (hy : y ∈ (chartAt E p).target) :
    ContDiffAt ℝ ∞ (a.coordinateFlow p) (0,y) := by
  let c := chartAt E p
  let z : ℝ×E := (0,y)
  let U : ℝ×E → M := fun w => a.act (Circle.exp w.1) (c.symm w.2)
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) p) hy
  have h1 : ContMDiffAt 𝓘(ℝ,ℝ×E) 𝓘(ℝ,ℝ) ∞ (Prod.fst : ℝ×E → ℝ) z :=
    (ContinuousLinearMap.fst ℝ ℝ E).contDiff.contDiffAt.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ,ℝ×E) 𝓘(ℝ,E) ∞ (Prod.snd : ℝ×E → E) z :=
    (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contDiffAt.contMDiffAt
  have hp := ((contMDiff_circleExp (m := ∞) (0:ℝ)).comp z h1).prodMk (hc.comp z h2)
  have hU : ContMDiffAt 𝓘(ℝ,ℝ×E) 𝓘(ℝ,E) ∞ U z :=
    (a.smooth _).comp z hp
  have hz : U z ∈ c.source := by
    change a.orbitCurve (c.symm y) 0 ∈ c.source
    rw [a.orbitCurve_zero]
    exact c.map_target hy
  have hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c (U z) :=
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) p) hz
  exact (hf.comp z hU).contDiffAt

theorem coordinateGenerator_eq_fderiv (p : M) {y : E} (hy : y ∈ (chartAt E p).target) :
    a.coordinateGenerator p y = fderiv ℝ (a.coordinateFlow p) (0,y) (1,0) := by
  let c := chartAt E p
  let l : ℝ → ℝ×E := fun t => (ContinuousLinearMap.inl ℝ ℝ E) t + (0,y)
  have hL : HasFDerivAt l (ContinuousLinearMap.inl ℝ ℝ E) 0 :=
    (ContinuousLinearMap.inl ℝ ℝ E).hasFDerivAt.add_const _
  have hL0 : l 0 = (0,y) := by simp [l]
  have hG : DifferentiableAt ℝ (a.coordinateFlow p) (l 0) := by
    rw [hL0]
    exact (a.coordinateFlow_smoothAt p hy).differentiableAt (by simp)
  have hD := (hG.hasFDerivAt.comp 0 hL).fderiv
  have hcomp : a.coordinateFlow p ∘ l = (c : M → E) ∘ a.orbitCurve (c.symm y) := by
    funext t
    simp [coordinateFlow, orbitCurve, l, c]
  rw [hcomp,hL0, ← mfderiv_eq_fderiv] at hD
  have hq : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c (c.symm y) :=
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) p) (c.map_target hy)
  have hO0 := a.orbitCurve_zero (c.symm y)
  have hO := ((a.orbitCurve_smooth (c.symm y)) 0).mdifferentiableAt (by simp)
  rw [mfderiv_comp_of_eq (hq.mdifferentiableAt (by simp)) hO hO0] at hD
  have H := congrArg (fun D : ℝ →L[ℝ] E => D (1 : ℝ)) hD
  let Q : M → E →L[ℝ] E := fun p' => mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p'
  change Q (a.orbitCurve (c.symm y) 0) (a.generator (c.symm y)) =
    fderiv ℝ (a.coordinateFlow p) (0,y) (1,0) at H
  rwa [hO0] at H

theorem coordinateGenerator_smoothAt (p : M) {y : E} (hy : y ∈ (chartAt E p).target) :
    ContDiffAt ℝ ∞ (a.coordinateGenerator p) y := by
  let j : E → ℝ×E := ContinuousLinearMap.inr ℝ ℝ E
  have hl : ContDiffAt ℝ ∞ (fun z : E => fderiv ℝ (a.coordinateFlow p) (j z)) y :=
    ((a.coordinateFlow_smoothAt p hy).fderiv_right (m := ∞) (by simp)).comp y
      (ContinuousLinearMap.inr ℝ ℝ E).contDiff.contDiffAt
  have h := hl.clm_apply (contDiffAt_const (c := ((1,0) : ℝ×E)))
  apply h.congr_of_eventuallyEq
  exact Filter.eventuallyEq_of_mem ((chartAt E p).open_target.mem_nhds hy)
    (fun _ hz => a.coordinateGenerator_eq_fderiv p hz)

theorem inChart_insert {k : ℕ} (α : Form E M (k+1))
    (p : M) {y : E} (hy : y ∈ (chartAt E p).target) :
    Form.inChart (a.insert α) p y = (Form.inChart α p y).curryLeft (a.coordinateGenerator p y) := by
  let c := chartAt E p
  let q := c.symm y
  let Ip : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm y
  let Dp : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c q
  let A : NativeAlt E (k+1) := α q
  have he : c q = y := c.right_inv hy
  have h := chart_inv_comp_deriv p (c.map_target hy)
  change (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm (c q)).comp Dp = _ at h
  have H : Ip.comp Dp = ContinuousLinearMap.id ℝ E := by rwa [he] at h
  change (A.curryLeft (a.generator q)).compContinuousLinearMap Ip =
    (A.compContinuousLinearMap Ip).curryLeft (Dp (a.generator q))
  rw [curryLeft_compContinuousLinearMap]
  have hi : Ip (Dp (a.generator q)) = a.generator q := DFunLike.congr_fun H _
  rw [hi]

/-- Actual insertion by the genuine infinitesimal action preserves smoothness. -/
theorem insert_isSmooth {k : ℕ} (α : Form E M (k+1)) (hα : α.IsSmooth) :
    (a.insert α).IsSmooth := by
  intro p y hy
  let C : NativeAlt E (k+1) →L[ℝ] E →L[ℝ] NativeAlt E k :=
    curryLeftLI.toContinuousLinearMap
  have h := (C.contDiff.contDiffAt.comp y
    ((hα p y hy).contDiffAt ((chartAt E p).open_target.mem_nhds hy))).clm_apply
      (a.coordinateGenerator_smoothAt p hy)
  exact (h.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    ((chartAt E p).open_target.mem_nhds hy) (fun _ hz => a.inChart_insert α p hz))).contDiffWithinAt

end NativeCircleAction

variable {a : NativeCircleAction E M}

theorem horizontalPart_isSmooth (θ : NativeCircleConnection a) {k : ℕ}
    (α : Form E M (k+1)) (hα : α.IsSmooth) : (θ.horizontalPart α).IsSmooth := by
  have hW : (θ.wedge (a.insert α)).IsSmooth :=
    nativeWedgeOne_isSmooth θ.oneForm (a.insert α) θ.smooth (a.insert_isSmooth α hα)
  intro p y hy
  change ContDiffWithinAt ℝ ∞ (Form.inChart (α - θ.wedge (a.insert α)) p)
    (chartAt E p).target y
  rw [nativeInChart_sub]
  exact (hα p y hy).sub (hW p y hy)

/-- The actual smooth basic components descend and reconstruct the form.
Their uniqueness is the proved tensor uniqueness, not a separate hypothesis. -/
theorem nativeSmoothSplit_into_pullbacks (P : NativeCircleProjection (F := F) a B)
    (H : P.SectionsSmoothOnOpen) (θ : NativeCircleConnection a) {k : ℕ}
    (β : Form E M (k+1)) (hβ : β.IsSmooth) (hI : a.Invariant β) :
    ∃! pair : Form F B (k+1) × Form F B k,
      pair.1.IsSmooth ∧ pair.2.IsSmooth ∧
      β = Form.pullback (E := E) P.proj pair.1 + θ.wedge (Form.pullback P.proj pair.2) := by
  obtain ⟨z,hz,hu⟩ := P.existsUnique_split_into_pullbacks θ β hI
  have hcan := P.split_into_pullbacks θ β hI
  let u := P.descend (θ.horizontalPart β)
  let v := P.descend (a.insert β)
  have hp : (u,v) = z := hu (u,v) hcan
  refine ⟨(u,v), ?_, ?_⟩
  · exact ⟨P.descend_isSmooth H _ (horizontalPart_isSmooth θ β hβ)
      (θ.horizontalPart_invariant β hI) (θ.horizontalPart_isHorizontal β),
      P.descend_isSmooth H _ (a.insert_isSmooth β hβ) (a.insert_invariant β hI)
        (a.insert_horizontal β), hcan⟩
  · intro w hw
    exact (hu w hw.2.2).trans hp.symm

end CannasHarness.Smooth.Ch30CartanPrincipal
