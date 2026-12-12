import CannasHarness.Chapter16VariableModelPotential

/-! Genuine local native two-form smoothness/closedness under actual
smooth maps from a normed model into the original real manifold. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch16LocalTwoFormTransport
open Ch16LocalExteriorCalculus
open CannasHarness.Chapter28AlternatingPrimitiveBridge
variable {D F X : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]

def skewBilinToTwo : (D →L[ℝ] D →L[ℝ] ℝ) →L[ℝ] (D [⋀^Fin 2]→L[ℝ] ℝ) :=
  let O := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := D) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  (1/2 : ℝ) • (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ D ℝ).comp
    ((ContinuousLinearMap.compL ℝ D (D →L[ℝ] ℝ) (D [⋀^Fin 1]→L[ℝ] ℝ)) O)

theorem skewBilinToTwo_pair (B : D →L[ℝ] D →L[ℝ] ℝ) (v w : D) :
    skewBilinToTwo B ![v,w] = (1/2 : ℝ) * (B v w - B w v) := by
  unfold skewBilinToTwo
  change (1/2 : ℝ) * ContinuousAlternatingMap.alternatizeUncurryFin _ ![v,w] = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have h0 : Fin.removeNth (0 : Fin 2) ![v,w] = ![w] := by funext i; fin_cases i; rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![v,w] = ![v] := by funext i; fin_cases i; rfl
  rw [h0,h1]
  change (1/2 : ℝ) * ((1 : ℤ) • B v w + (-1 : ℤ) • B w v) = _
  simp [sub_eq_add_neg]

def pullbackBilinear (A : F [⋀^Fin 2]→L[ℝ] ℝ) (L : D →L[ℝ] F) : D →L[ℝ] D →L[ℝ] ℝ :=
  (((ContinuousLinearMap.compL ℝ D F ℝ).flip L).comp (twoToBilin A)).comp L

theorem pullbackBilinear_pair (A : F [⋀^Fin 2]→L[ℝ] ℝ) (L : D →L[ℝ] F) (v w : D) :
    pullbackBilinear A L v w = A ![L v,L w] := twoToBilin_apply A (L v) (L w)

theorem pullback_reconstruction (A : F [⋀^Fin 2]→L[ℝ] ℝ) (L : D →L[ℝ] F) :
    skewBilinToTwo (pullbackBilinear A L) = A.compContinuousLinearMap L := by
  ext vs
  let v := vs 0
  let w := vs 1
  have hvs : vs = ![v,w] := by funext i; fin_cases i <;> rfl
  rw [hvs,skewBilinToTwo_pair,pullbackBilinear_pair,pullbackBilinear_pair]
  have hs := twoToBilin_skew A (L v) (L w)
  rw [twoToBilin_apply,twoToBilin_apply] at hs
  have hvec : (L ∘ ![v,w]) = ![L v,L w] := by
    funext j; fin_cases j <;> rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,hvec]
  change (1/2 : ℝ) * (A ![L v,L w] - A ![L w,L v]) = A ![L v,L w]
  linarith

/-- Genuine smoothness of tensor pullback with BOTH tensor and linear
map varying; the native alternating output is reconstructed, not assumed smooth. -/
theorem twoForm_comp_contDiffAt (A : X → F [⋀^Fin 2]→L[ℝ] ℝ) (L : X → D →L[ℝ] F)
    (x : X) (hA : ContDiffAt ℝ ∞ A x) (hL : ContDiffAt ℝ ∞ L x) :
    ContDiffAt ℝ ∞ (fun y => (A y).compContinuousLinearMap (L y)) x := by
  have hT : ContDiff ℝ ∞ (twoToBilin (F := F)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := F [⋀^Fin 2]→L[ℝ] ℝ)
      (F := F →L[ℝ] F →L[ℝ] ℝ) (twoToBilin (F := F))
  have hB : ContDiffAt ℝ ∞ (fun y => twoToBilin (A y)) x := hT.contDiffAt.comp x hA
  have hQ0 : ContDiff ℝ ∞ ((ContinuousLinearMap.compL ℝ D F ℝ).flip) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := D →L[ℝ] F)
      (F := (F →L[ℝ] ℝ) →L[ℝ] (D →L[ℝ] ℝ)) (ContinuousLinearMap.compL ℝ D F ℝ).flip
  have hQ : ContDiffAt ℝ ∞ (fun y => (ContinuousLinearMap.compL ℝ D F ℝ).flip (L y)) x :=
    hQ0.contDiffAt.comp x hL
  have hPull : ContDiffAt ℝ ∞ (fun y => pullbackBilinear (A y) (L y)) x :=
    (hQ.clm_comp hB).clm_comp hL
  have hS0 : ContDiff ℝ ∞ (skewBilinToTwo (D := D)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := D →L[ℝ] D →L[ℝ] ℝ)
      (F := D [⋀^Fin 2]→L[ℝ] ℝ) (skewBilinToTwo (D := D))
  have hSkew : ContDiffAt ℝ ∞ (fun y => skewBilinToTwo (pullbackBilinear (A y) (L y))) x :=
    hS0.contDiffAt.comp x hPull
  have he : (fun y => skewBilinToTwo (pullbackBilinear (A y) (L y))) =
      (fun y => (A y).compContinuousLinearMap (L y)) := funext fun y => pullback_reconstruction (A y) (L y)
  rw [he] at hSkew
  exact hSkew

variable {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]

/-- Actual native pulled-back two-form is smooth on the TRUE open
source of a smooth local map, without a global map/extension hypothesis. -/
theorem pullback_twoForm_smoothOn (f : D → M) {S : Set D} (hS : IsOpen S)
    (hf : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,F) ∞ f S) (A : Form F M 2) (hA : A.IsSmooth) :
    ContDiffOn ℝ ∞ (show D → D [⋀^Fin 2]→L[ℝ] ℝ from Form.pullback f A) S := by
  intro x hx
  let c := chartAt F (f x)
  let l : D → F := c ∘ f
  let a := Form.inChart A (f x)
  have hcSource : f x ∈ c.source := mem_chart_source F (f x)
  have hcTarget : c (f x) ∈ c.target := c.map_source hcSource
  have hfAt (y : D) (hy : y ∈ S) := (hf y hy).contMDiffAt (hS.mem_nhds hy)
  have hcAt (q : M) (hq : q ∈ c.source) : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ c q :=
    (contMDiffOn_chart (I := 𝓘(ℝ,F)) q hq).contMDiffAt (c.open_source.mem_nhds hq)
  have hciAt (z : F) (hz : z ∈ c.target) : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ c.symm z :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,F)) z hz).contMDiffAt (c.open_target.mem_nhds hz)
  have hlMAt (y : D) (hy : y ∈ S) (hfy : f y ∈ c.source) :
      ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,F) ∞ l y := (hcAt (f y) hfy).comp y (hfAt y hy)
  have hlAt (y : D) (hy : y ∈ S) (hfy : f y ∈ c.source) : ContDiffAt ℝ ∞ l y :=
    (hlMAt y hy hfy).contDiffAt
  have hlx := hlAt x hx hcSource
  have hax : ContDiffAt ℝ ∞ a (l x) :=
    (hA (f x) _ hcTarget).contDiffAt (c.open_target.mem_nhds hcTarget)
  have hLx := hlx.fderiv_right (show ∞+1 ≤ (∞ : ℕ∞ω) by simp)
  have hSmooth := twoForm_comp_contDiffAt (fun y => a (l y)) (fderiv ℝ l) x (hax.comp x hlx) hLx
  have hNear : (show D → D [⋀^Fin 2]→L[ℝ] ℝ from Form.pullback f A) =ᶠ[𝓝 x]
      (fun y => (a (l y)).compContinuousLinearMap (fderiv ℝ l y)) := by
    have hnS : ∀ᶠ y in 𝓝 x, y ∈ S := hS.mem_nhds hx
    have hn : ∀ᶠ y in 𝓝 x, y ∈ S ∧ f y ∈ c.source :=
      hnS.and ((hfAt x hx).continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hcSource))
    filter_upwards [hn] with y hy
    have hEq : c.symm ∘ l =ᶠ[𝓝 y] f := by
      filter_upwards [(hfAt y hy.1).continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hy.2)] with z hz
      exact c.left_inv hz
    have hd := hEq.mfderiv_eq (I := 𝓘(ℝ,D)) (I' := 𝓘(ℝ,F))
    rw [mfderiv_comp y ((hciAt (l y) (c.map_source hy.2)).mdifferentiableAt (by simp))
      ((hlMAt y hy.1 hy.2).mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at hd
    ext vs
    change (A (f y)) (fun j => mfderiv 𝓘(ℝ,D) 𝓘(ℝ,F) f y (vs j)) =
      (A (c.symm (l y))) (fun j => mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) c.symm (l y) (fderiv ℝ l y (vs j)))
    have hp' : c.symm (l y) = f y := c.left_inv hy.2
    have hv := congrArg (fun L : D →L[ℝ] F => fun j => L (vs j)) hd
    exact (congrArg₂ (fun pt : M => fun ts : Fin 2 → F => A pt ts) hp' hv).symm
  exact (hSmooth.congr_of_eventuallyEq hNear).contDiffWithinAt

omit [IsManifold 𝓘(ℝ,F) ∞ M] in
/-- Genuine globally chart-closed native forms have zero actual exterior derivative. -/
theorem exteriorDerivative_of_closed {k : ℕ} (A : Form F M k) (hA : A.IsClosed) (q : M) :
    Form.exteriorDerivative A q = 0 := by
  have hz := hA q _ ((chartAt F q).map_source (mem_chart_source F q))
  ext vs
  exact congrArg (fun B : F [⋀^Fin (k+1)]→L[ℝ] ℝ =>
    B (fun j => mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) (chartAt F q) q (vs j))) hz

/-- Actual native exterior closedness transported on the true open source. -/
theorem pullback_closed_onOpen {k : ℕ} (f : D → M) {S : Set D} (hS : IsOpen S)
    (hf : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,F) ∞ f S) (A : Form F M k) (hA : A.IsSmooth) (hc : A.IsClosed)
    (x : D) (hx : x ∈ S) : extDeriv (Form.pullback f A) x = 0 := by
  have h := exteriorDerivative_pullback_onOpen f hS hf A hA x hx
  rw [exteriorDerivative_model,exteriorDerivative_of_closed A hc (f x)] at h
  exact h.trans (by ext vs; rfl)

#print axioms twoForm_comp_contDiffAt
#print axioms pullback_twoForm_smoothOn
#print axioms exteriorDerivative_of_closed
#print axioms pullback_closed_onOpen
end CannasHarness.Smooth.Ch16LocalTwoFormTransport
