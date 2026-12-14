import CannasHarness.Chapter28ActualBookSignedAmbientChartClock

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold ContinuousLinearMap
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookSignedAmbientClockPullback
open CannasHarness.Ch18ActualLieInsertion
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28ActualBookVertexExposingCircleFiber
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport
open CannasHarness.Chapter28SignedHamiltonianClosedLocalClock
open CannasHarness.Chapter28ActualBookSignedAmbientChartClock

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "V" => ActualBookUnitMoment n
local notation "IT" => 𝓘(ℝ,D)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => ModelWithCorners.prod IR IE
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- The physical two slots pulled back under the original actual
time map, using its actual native derivative at the input point. -/
def actualBookAmbientClockPullbackPair (z : Fin n → ℤ)
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (p : M) (u v : E) (t : ℝ) : ℝ :=
  let φ := fun q : M => actualBookUnitCircleRealAction z (t,q)
  let J : E →L[ℝ] E := mfderiv IE IE φ p
  Ω (φ p) (J u) (J v)

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M]

omit [IsManifold IE ∞ M] in
theorem actualBookAmbientClockTimeMap_contMDiff (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) (t : ℝ) :
    ContMDiff IE IE ∞ (fun q : M => actualBookUnitCircleRealAction z (t,q)) :=
  (actualBookUnitCircleRealAction_contMDiff z hAct).comp (contMDiff_const.prodMk contMDiff_id)

/-- Near time zero, the physical pullback evaluated in the original
native tangent equals the two-slot Euclidean pullback by the actual
chart clock. Only the true preferred-chart window is used. -/
theorem actualBookAmbientClockPullbackPair_same_chart_germ (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (p : M) (u v : E) :
    let c := chartAt E p
    let x := c p
    let ρ : ℝ × E → E := actualBookAmbientClockInChart z p
    let B := cyclicNativeBilinearInChart Ω c
    actualBookAmbientClockPullbackPair z Ω p u v =ᶠ[𝓝 (0:ℝ)]
      (fun t => B (ρ (t,x)) (spatialDerivative ρ t x u) (spatialDerivative ρ t x v)) := by
  let c := chartAt E p
  let x := c p
  let ρ : ℝ × E → E := actualBookAmbientClockInChart z p
  let φ := fun (t : ℝ) (q : M) => actualBookUnitCircleRealAction z (t,q)
  let J₀ : E →L[ℝ] E := mfderiv IE IE c.symm x
  have hp : p ∈ c.source := mem_chart_source E p
  have hx : x ∈ c.target := c.map_source hp
  have h0x : c.symm x = p := c.left_inv hp
  have hC₀ : (mfderiv IE IE c p : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
    mfderiv_extChartAt_self
  have hJ₀ : J₀ = ContinuousLinearMap.id ℝ E := by
    have hInv := (mdifferentiable_chart (I:=IE) p).symm_comp_deriv hp
    change J₀.comp (mfderiv IE IE c p) = ContinuousLinearMap.id ℝ E at hInv
    have hAux := (congrArg (fun D₀ : E →L[ℝ] E => J₀.comp D₀) hC₀).symm.trans hInv
    exact (ContinuousLinearMap.comp_id J₀).symm.trans hAux
  have hΦ : ContMDiff IP IE ∞ (actualBookUnitCircleRealAction (M:=M) z) :=
    actualBookUnitCircleRealAction_contMDiff z hAct
  have hγ : ContMDiff IR IE ∞ (fun t => φ t p) :=
    hΦ.comp (contMDiff_id.prodMk contMDiff_const)
  have hP₀ : φ 0 p ∈ c.source := by
    change actualBookUnitCircleRealAction z (0,p) ∈ c.source
    rw [actualBookUnitCircleRealAction_zero]
    exact hp
  filter_upwards [hγ.continuous.continuousAt.tendsto.eventually (c.open_source.mem_nhds hP₀)] with t ht
  let q := φ t p
  let A : E →L[ℝ] E := mfderiv IE IE (φ t) p
  let C : E →L[ℝ] E := mfderiv IE IE c q
  let K : E →L[ℝ] E := mfderiv IE IE c.symm (c q)
  have hq : q ∈ c.source := ht
  have hφ := (actualBookAmbientClockTimeMap_contMDiff z hAct t).mdifferentiableAt (x:=p) (by simp)
  have hφ' : MDifferentiableAt IE IE (φ t) (c.symm x) := h0x.symm ▸ hφ
  have hi := (mdifferentiable_chart (I:=IE) p).mdifferentiableAt_symm hx
  have hc := (mdifferentiable_chart (I:=IE) p).mdifferentiableAt hq
  have hco : MDifferentiableAt IE IE c ((φ t ∘ c.symm) x) := by
    change MDifferentiableAt IE IE c (φ t (c.symm x))
    rw [h0x]
    exact hc
  have hLin : spatialDerivative ρ t x = C.comp A := by
    have h₁ := mfderiv_comp x hφ' hi
    have h₂ := mfderiv_comp x hco (hφ'.comp x hi)
    rw [mfderiv_eq_fderiv,h₁] at h₂
    change spatialDerivative ρ t x =
      (mfderiv IE IE c (φ t (c.symm x)) : E →L[ℝ] E).comp
        ((mfderiv IE IE (φ t) (c.symm x)).comp J₀) at h₂
    have hC : (mfderiv IE IE c (φ t (c.symm x)) : E →L[ℝ] E) = C :=
      congrArg (fun y : M => (show E →L[ℝ] E from mfderiv IE IE c (φ t y))) h0x
    have hA : (mfderiv IE IE (φ t) (c.symm x) : E →L[ℝ] E) = A :=
      congrArg (fun y : M => (show E →L[ℝ] E from mfderiv IE IE (φ t) y)) h0x
    have he := congrArg₂ (fun D₁ D₂ : E →L[ℝ] E => D₁.comp (D₂.comp J₀)) hC hA
    have hId := (congrArg (fun D₀ : E →L[ℝ] E => A.comp D₀) hJ₀).trans
      (ContinuousLinearMap.comp_id A)
    exact h₂.trans (he.trans (congrArg (fun L : E →L[ℝ] E => C.comp L) hId))
  have hInv : K.comp C = ContinuousLinearMap.id ℝ E :=
    (mdifferentiable_chart (I:=IE) p).symm_comp_deriv hq
  have hSlots (w : E) : K (spatialDerivative ρ t x w) = A w := by
    have h := congrArg (fun B : E →L[ℝ] E => B (A w)) hInv
    change K (C (A w)) = A w at h
    exact (congrArg K (congrArg (fun B : E →L[ℝ] E => B w) hLin)).trans h
  have hRead : ρ (t,x) = c q := congrArg (fun y : M => c (φ t y)) h0x
  let B := cyclicNativeBilinearInChart Ω c
  change Ω q (A u) (A v) = B (ρ (t,x)) (spatialDerivative ρ t x u) (spatialDerivative ρ t x v)
  rw [hRead]
  change Ω q (A u) (A v) = Ω (c.symm (c q))
    (K (spatialDerivative ρ t x u)) (K (spatialDerivative ρ t x v))
  rw [c.left_inv hq,hSlots u,hSlots v]

/-- Minimum cyclic-closeness premise on the original tensor: the
literal exterior derivative equation at the center of every true
native chart. No decay, compactness or action invariance is built in. -/
def ActualBookOriginalPairingCyclicallyClosed
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  ∀ p : M, signedPairingCyclicallyClosedAt (cyclicNativeBilinearInChart Ω (chartAt E p)) (chartAt E p p)

/-- For the exact original native clock, the real derivative at time
zero of the actual physical pullback vanishes. Only the evaluated
signed moment equation, true chart coefficient smoothness and cyclic
closure of the original form enter this calculation. -/
theorem actualBookAmbientClockPullbackPair_hasDerivAt_zero
    (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : M) (u v : E) :
    HasDerivAt (actualBookAmbientClockPullbackPair z Ω p u v) 0 0 := by
  let c := chartAt E p
  let x := c p
  let ρ : ℝ × E → E := actualBookAmbientClockInChart z p
  let B := cyclicNativeBilinearInChart Ω c
  let H := actualBookScalarMomentAlong μ z ∘ c.symm
  have hp : p ∈ c.source := mem_chart_source E p
  have hx : x ∈ c.target := c.map_source hp
  have hcx : c.symm x = p := c.left_inv hp
  have hρ : ContDiffAt ℝ 2 ρ (0,x) := by
    have hS : actualBookUnitCircleRealAction z (0,c.symm x) ∈ c.source := by
      rw [hcx,actualBookUnitCircleRealAction_zero]
      exact hp
    exact (actualBookAmbientClockInChart_smoothAt z hAct p 0 x hx hS).of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)
  have hH' : ContMDiff IE IR ∞ (actualBookScalarMomentAlong μ z) :=
    actualBookScalarMomentAlong_native_contMDiff z μ hμ
  have hc : ContMDiffAt IE IE ∞ c.symm x :=
    (contMDiffOn_chart_symm (I:=IE) (n:=∞)).contMDiffAt (c.open_target.mem_nhds hx)
  have hH : ContDiffAt ℝ 2 H x := ((hH'.contMDiffAt.comp x hc).contDiffAt).of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)
  have hB : DifferentiableAt ℝ B x :=
    ((hSmooth p).contDiffAt (c.open_target.mem_nhds hx)).differentiableAt (by simp)
  have h0 : (fun y : E => ρ (0,y)) =ᶠ[𝓝 x] id := by
    filter_upwards [c.open_target.mem_nhds hx] with y hy
    change c (actualBookUnitCircleRealAction z (0,c.symm y)) = y
    rw [actualBookUnitCircleRealAction_zero,c.right_inv hy]
  have hHam' : ∀ᶠ y in 𝓝 x, ∀ b, B y (initialVelocity ρ y) b = fderiv ℝ H y b := by
    filter_upwards [c.open_target.mem_nhds hx] with y hy b
    exact actualBookAmbientClockInChart_signedHamiltonian z hAct μ hμ Ω hHam p y hy b
  have hAlt' : ∀ᶠ y in 𝓝 x, ∀ b, B y b b = 0 :=
    Filter.Eventually.of_forall fun y b =>
      hAlt (c.symm y) ((mfderiv IE IE c.symm y : E →L[ℝ] E) b)
  have h := signedHamiltonian_closed_localClock_pullback_hasDerivAt_zero
    hρ h0 hB hH hAlt' hHam' (hClosed p) u v
  exact h.congr_of_eventuallyEq (actualBookAmbientClockPullbackPair_same_chart_germ z hAct Ω p u v)

#print axioms actualBookAmbientClockTimeMap_contMDiff
#print axioms actualBookAmbientClockPullbackPair_same_chart_germ
#print axioms ActualBookOriginalPairingCyclicallyClosed
#print axioms actualBookAmbientClockPullbackPair_hasDerivAt_zero
end CannasHarness.Chapter28ActualBookSignedAmbientClockPullback
