import CannasHarness.Chapter30ActualFreeOriginalQuotientAtlas
import CannasHarness.Chapter16LocalExteriorCalculus

/-! Construct the true reduced symplectic form on the actual
free level orbit quotient. In every constructed quotient chart
its coefficients are precisely the signed slice coefficient
form. Smoothness and closedness follow on the actual chart
targets; nondegeneracy uses the two actual invertible jets. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualPhaseHaar
open Ch30ActualCoarseBetaAgreement Ch30ActualBetaBorelGluing
open Ch27ActualPullback Ch16LocalExteriorCalculus
open CannasHarness.Chapter29StandardCircleProductManifold

attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.hausdorffSlice
  ActualOriginalCoarseBetaWindow.finiteH ActualOriginalCoarseBetaWindow.actionH

variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension I n)
local notation "IF" => 𝓘(ℝ,EF)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I
local notation "hᵐ" => (actualStockPhaseMulSmooth (I:=I))
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  {hμ : IsMomentMap ψ w μ} {c : CircleProductModel I→L[ℝ]ℝ}
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c

namespace ActualFreeOriginalQuotientPatch
variable (P : ActualFreeOriginalQuotientPatch hμ c) (hω : ψ.IsSymplectic w)

theorem coordinateBeta_smoothOn :
    ContDiffOn ℝ ∞ (fun y : EF => (show EF [⋀^Fin 2]→L[ℝ]ℝ from P.coordinateBeta hω y)) P.chart.target := by
  letI := P.val.window.levelChart μ c hμ hᵐ
  letI := P.val.window.levelIsManifold μ c hμ hᵐ
  let C := P.coordinate
  let β := actualOriginalWindowBeta hω μ hμ hᵐ P.val.window c
  intro y hy
  exact (actual_local_pullback_contDiffAt β.form β.isSymplectic.1 C.symm C.open_target
    C.symm.contMDiffOn y (P.chart_target_mem y hy).2).contDiffWithinAt

theorem coordinateBeta_closedWithin (y : EF) (hy : y∈P.chart.target) :
    extDerivWithin (P.coordinateBeta hω) P.chart.target y=0 := by
  let W := P.val.window
  let LP := W.Level μ c
  let EP := ActualStandardLevelCoordinates P.val.model TD
  letI := W.levelChart μ c hμ hᵐ
  letI := W.levelIsManifold μ c hμ hᵐ
  let C := P.coordinate
  let f := (C.symm : EF→LP)
  let β := actualOriginalWindowBeta hω μ hμ hᵐ W c
  let p := f y
  let e := chartAt EP p
  have hz : Form.exteriorDerivative β.form p=0 := by
    have hh := β.isSymplectic.2.1 p (e p) (e.map_source (mem_chart_source EP p))
    let L : EP →L[ℝ] EP := mfderiv 𝓘(ℝ,EP) 𝓘(ℝ,EP) (e : LP→EP) p
    change (extDerivWithin (Form.inChart β.form p) e.target (e p)).compContinuousLinearMap L = 0
    calc
      _ = (0 : EP [⋀^Fin 3]→L[ℝ]ℝ).compContinuousLinearMap L :=
        congrArg (fun a : EP [⋀^Fin 3]→L[ℝ]ℝ=>a.compContinuousLinearMap L) hh
      _ = 0 := by ext v; rfl
  have h := exteriorDerivative_pullback_onOpen f C.open_target C.symm.contMDiffOn β.form
    β.isSymplectic.1 y (P.chart_target_mem y hy).2
  rw [exteriorDerivative_model] at h
  change extDeriv (P.coordinateBeta hω) y=Form.pullback f (Form.exteriorDerivative β.form) y at h
  unfold extDerivWithin
  rw [fderivWithin_of_mem_nhds (P.chart.open_target.mem_nhds hy)]
  change extDeriv (P.coordinateBeta hω) y=0
  rw [h,Form.pullback,hz]
  ext v
  rfl

end ActualFreeOriginalQuotientPatch

variable [T2Space M] (hμ) (c)
  (hω : ψ.IsSymplectic w)
  (hR : ∀ x : ActualNativeFixedLevel μ c,Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*n))
    𝓘(ℝ,CircleProductModel I→L[ℝ]ℝ) μ x.val : RealCoordinates (2*n)→L[ℝ](CircleProductModel I→L[ℝ]ℝ)))
  (hFree : ∀ x : ActualNativeFixedLevel μ c,ψ.stabilizer x.val=⊥)

def actualFreeOriginalReducedForm :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    Form EF Q 2 :=
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  fun q =>
    let P := actualFreeOriginalQuotientPatchAt hμ c hω hR hFree q
    Form.pullback (E:=EF) (F:=EF) (P.chart:Q→EF) (P.coordinateBeta hω) q

theorem actual_free_original_reduced_form_in_patch
    (P : ActualFreeOriginalQuotientPatch hμ c) (y : EF) (hy : y∈P.chart.target) :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    Form.pullback (E:=EF) (F:=EF) (P.chart.symm:EF→Q)
      (actualFreeOriginalReducedForm hμ c hω hR hFree) y=P.coordinateBeta hω y := by
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI : IsManifold IF ∞ Q := actual_free_original_quotient_isManifold hμ c hω hR hFree
  let q := P.chart.symm y
  let R := actualFreeOriginalQuotientPatchAt hμ c hω hR hFree q
  let χ := P.ordinaryChart hμ c hω hR hFree
  let κ := R.ordinaryChart hμ c hω hR hFree
  have hq : q∈R.chart.source := actual_free_original_quotient_patchAt_mem hμ c hω hR hFree q
  have hχ : MDifferentiableAt IF IF (P.chart.symm:EF→Q) y :=
    (χ.symm.contMDiffOn.contMDiffAt (χ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hκ : MDifferentiableAt IF IF (R.chart:Q→EF) q :=
    (κ.contMDiffOn.contMDiffAt (κ.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have h := P.coordinateBeta_transition R hω y ⟨hy,hq⟩
  change Form.pullback (E:=EF) (F:=EF) ((R.chart:Q→EF)∘(P.chart.symm:EF→Q))
    (R.coordinateBeta hω) y=P.coordinateBeta hω y at h
  calc
    Form.pullback (E:=EF) (F:=EF) (P.chart.symm:EF→Q) (actualFreeOriginalReducedForm hμ c hω hR hFree) y =
      Form.pullback (P.chart.symm:EF→Q) (Form.pullback (R.chart:Q→EF) (R.coordinateBeta hω)) y := rfl
    _=Form.pullback ((R.chart:Q→EF)∘(P.chart.symm:EF→Q)) (R.coordinateBeta hω) y :=
      (actual_free_form_pullback_comp_at hχ hκ (R.coordinateBeta hω)).symm
    _=P.coordinateBeta hω y := h

theorem actual_free_original_reduced_form_nondegenerate :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    (actualFreeOriginalReducedForm hμ c hω hR hFree).IsNondegenerate := by
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI : IsManifold IF ∞ Q := actual_free_original_quotient_isManifold hμ c hω hR hFree
  intro q u hu
  let P := actualFreeOriginalQuotientPatchAt hμ c hω hR hFree q
  let LP := P.val.window.Level μ c
  let EP := ActualStandardLevelCoordinates P.val.model TD
  letI := P.val.window.levelChart μ c hμ hᵐ
  letI := P.val.window.levelIsManifold μ c hμ hᵐ
  let χ := P.ordinaryChart hμ c hω hR hFree
  let C := P.coordinate
  let y := P.chart q
  let x := C.symm y
  let β := actualOriginalWindowBeta hω μ hμ hᵐ P.val.window c
  have hq : q∈P.chart.source := actual_free_original_quotient_patchAt_mem hμ c hω hR hFree q
  have hy : y∈P.chart.target := P.chart.map_source hq
  have hLy : y∈C.target := (P.chart_target_mem y hy).2
  have hχ : IsLocalDiffeomorphAt IF IF ∞ (P.chart:Q→EF) q := ⟨χ,hq,fun _ _=>rfl⟩
  have hC : IsLocalDiffeomorphAt IF 𝓘(ℝ,EP) ∞ (C.symm:EF→LP) y := ⟨C.symm,hLy,fun _ _=>rfl⟩
  let J₁ : EF≃L[ℝ]EF := hχ.mfderivToContinuousLinearEquiv (by simp)
  let J₂ : EF≃L[ℝ]EP := hC.mfderivToContinuousLinearEquiv (by simp)
  let J := J₁.trans J₂
  have hEval (a b : EF) :
      Form.eval₂ (actualFreeOriginalReducedForm hμ c hω hR hFree) q a b =
        Form.eval₂ β.form x (J a) (J b) := by
    change β.form x (fun i=>J (![a,b] i))=β.form x ![J a,J b]
    congr 1
    funext i
    fin_cases i <;> rfl
  apply J.injective
  rw [J.map_zero]
  apply β.isSymplectic.2.2 x (J u)
  intro v
  obtain ⟨a,rfl⟩ := J.surjective v
  exact (hEval u a).symm.trans (hu a)

def actualFreeOriginalReducedSymplectic :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    SymplecticForm EF Q := by
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  refine ⟨actualFreeOriginalReducedForm hμ c hω hR hFree,?_,?_,
    actual_free_original_reduced_form_nondegenerate hμ c hω hR hFree⟩
  · intro q
    let P := actualFreeOriginalQuotientPatchAt hμ c hω hR hFree q
    exact (P.coordinateBeta_smoothOn hω).congr (fun y hy=>
      actual_free_original_reduced_form_in_patch hμ c hω hR hFree P y hy)
  · intro q y hy
    let P := actualFreeOriginalQuotientPatchAt hμ c hω hR hFree q
    have he : EqOn (Form.inChart (actualFreeOriginalReducedForm hμ c hω hR hFree) q)
      (P.coordinateBeta hω) P.chart.target :=
      fun z hz=>actual_free_original_reduced_form_in_patch hμ c hω hR hFree P z hz
    have hy' : y∈P.chart.target := hy
    change extDerivWithin (Form.inChart (actualFreeOriginalReducedForm hμ c hω hR hFree) q)
      P.chart.target y=0
    rw [extDerivWithin_congr' he hy']
    exact P.coordinateBeta_closedWithin hω y hy'

namespace ActualFreeOriginalQuotientPatch
variable (P : ActualFreeOriginalQuotientPatch hμ c)
local notation "LP" => P.val.window.Level μ c
local notation "EP" => ActualStandardLevelCoordinates P.val.model TD

/-- Exact signed comparison by the actual original slice
orbit anchor, not merely equality of coordinate determinants. -/
theorem reducedSymplectic_pullback_at (x : LP) (hx : x∈P.val.carrier) :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    letI := P.val.window.levelChart μ c hμ hᵐ
    letI := P.val.window.levelIsManifold μ c hμ hᵐ
    Form.pullback (P.val.window.originalOrbitAnchor μ hμ c)
      (actualFreeOriginalReducedSymplectic hμ c hω hR hFree).form x =
      (actualOriginalWindowBeta hω μ hμ hᵐ P.val.window c).form x := by
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  letI := P.val.window.levelChart μ c hμ hᵐ
  letI := P.val.window.levelIsManifold μ c hμ hᵐ
  let N := P.nativeOrbitBranch hμ c hω hR hFree
  let p := P.val.window.originalOrbitAnchor μ hμ c
  let ωred := actualFreeOriginalReducedSymplectic hμ c hω hR hFree
  let β := actualOriginalWindowBeta hω μ hμ hᵐ P.val.window c
  let C := P.coordinate
  let χ := P.ordinaryChart hμ c hω hR hFree
  let y := C x
  have hxN : x∈N.source :=
    (congrArg (fun U : Set LP=>x∈U) (P.nativeOrbitBranch_source hμ c hω hR hFree)).mpr hx
  have hE := Filter.eventuallyEq_of_mem (N.open_source.mem_nhds hxN)
    (P.nativeOrbitBranch_agrees hμ c hω hR hFree)
  have hy : y∈P.chart.target := hxN.2
  have hC := (C.contMDiffOn.contMDiffAt (C.open_source.mem_nhds hxN.1)).mdifferentiableAt (by simp)
  have hχ := (χ.symm.contMDiffOn.contMDiffAt (χ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hyC : y∈C.target := C.map_source hxN.1
  have hc := (C.symm.contMDiffOn.contMDiffAt (C.open_target.mem_nhds hyC)).mdifferentiableAt (by simp)
  have hs : (C.symm : EF→LP)∘C=ᶠ[𝓝 x](id : LP→LP) :=
    Filter.eventuallyEq_of_mem (C.open_source.mem_nhds hxN.1) fun _ hz=>C.left_inv hz
  calc
    Form.pullback p ωred.form x=Form.pullback N ωred.form x :=
      actual_free_form_pullback_eventuallyEq hE ωred.form
    _=Form.pullback C (Form.pullback (P.chart.symm:EF→Q) ωred.form) x :=
      actual_free_form_pullback_comp_at hC hχ ωred.form
    _=Form.pullback C (P.coordinateBeta hω) x :=
      congrArg (fun b : EF [⋀^Fin 2]→L[ℝ]ℝ =>
        b.compContinuousLinearMap (mfderiv 𝓘(ℝ,EP) IF C x))
        (actual_free_original_reduced_form_in_patch hμ c hω hR hFree P y hy)
    _=Form.pullback ((C.symm:EF→LP)∘C) β.form x :=
      (actual_free_form_pullback_comp_at hC hc β.form).symm
    _=Form.pullback (id : LP→LP) β.form x := actual_free_form_pullback_eventuallyEq hs β.form
    _=β.form x := by
      unfold Form.pullback
      rw [mfderiv_id]
      ext v
      rfl

end ActualFreeOriginalQuotientPatch

#print axioms ActualFreeOriginalQuotientPatch.coordinateBeta_smoothOn
#print axioms ActualFreeOriginalQuotientPatch.coordinateBeta_closedWithin
#print axioms actual_free_original_reduced_form_in_patch
#print axioms actual_free_original_reduced_form_nondegenerate
#print axioms actualFreeOriginalReducedSymplectic
#print axioms ActualFreeOriginalQuotientPatch.reducedSymplectic_pullback_at
end CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
