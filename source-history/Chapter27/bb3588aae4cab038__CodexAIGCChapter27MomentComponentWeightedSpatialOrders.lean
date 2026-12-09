import CannasHarness.CodexAIGCChapter27MomentComponentNativeHessianRadical

/-! Cannas da Silva, January 2006, Homework 21(2–3), pp.174–175,
PDF182:b004 and PDF183:b001–b002. On the genuine invariant chart
image the actual weighted Haar integrand has jointly continuous
iterated spatial derivatives of every order. All orders have
compact domination on one and the same closed coordinate ball. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open Set Filter ChartedSpace
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27MomentComponentWeightedSpatialOrders

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentTangentRepresentation Ch27MomentComponentClosedTangentKernel
open Ch27MomentComponentInvariantChartNeighborhood Ch27MomentComponentAveragedChartEquivariance
open Ch27MomentComponentWeightedChartSpatialBound

section PartialOrders

variable {Q B P E F : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [TopologicalSpace B] {I : ModelWithCorners ℝ Q B}
  [TopologicalSpace P] [ChartedSpace B P] [IsManifold I ∞ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Partial Fréchet differentiation in the Euclidean input preserves the
full local joint manifold regularity; the parameter manifold is not
differentiated in this partial operation. -/
theorem ambientPartialFDeriv_contMDiffAt {f : P → E → F} {a : P × E}
    (hf : ContMDiffAt (I.prod 𝓘(ℝ,E)) 𝓘(ℝ,F) ∞ (Function.uncurry f) a) :
    ContMDiffAt (I.prod 𝓘(ℝ,E)) 𝓘(ℝ,E →L[ℝ] F) ∞
      (fun b : P × E ↦ fderiv ℝ (f b.1) b.2) a := by
  let J := (I.prod 𝓘(ℝ,E))
  let P₀ : (P × E) × E → P × E := fun b ↦ (b.1.1,b.2)
  let f₀ : (P × E) → E → F := fun b ↦ f b.1
  have hfst : ContMDiffAt (J.prod 𝓘(ℝ,E)) J ∞
      (Prod.fst : (P × E) × E → P × E) (a,a.2) := contMDiffAt_fst
  have hsnd : ContMDiffAt (J.prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (Prod.snd : (P × E) × E → E) (a,a.2) := contMDiffAt_snd
  have hfirst : ContMDiffAt J I ∞ (Prod.fst : P × E → P) a := contMDiffAt_fst
  have hP₀ : ContMDiffAt (J.prod 𝓘(ℝ,E)) J ∞ P₀ (a,a.2) :=
    (hfirst.comp (a,a.2) hfst).prodMk hsnd
  have hf₀ : ContMDiffAt (J.prod 𝓘(ℝ,E)) 𝓘(ℝ,F) ∞
      (Function.uncurry f₀) (a,a.2) := hf.comp (a,a.2) hP₀
  have hy : ContMDiffAt J 𝓘(ℝ,E) ∞ (Prod.snd : P × E → E) a := contMDiffAt_snd
  have hd : ContMDiffAt J 𝓘(ℝ,E →L[ℝ] F) ∞
      (inTangentCoordinates 𝓘(ℝ,E) 𝓘(ℝ,F) Prod.snd (fun b ↦ f₀ b b.2)
        (fun b ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (f₀ b) b.2) a) a :=
    hf₀.mfderiv f₀ Prod.snd hy ENat.coe_top_add_one.le
  rw [inTangentCoordinates_model_space] at hd
  simpa only [f₀,mfderiv_eq_fderiv] using hd

/-- All actual ordinary spatial orders are jointly smooth on the same
ambient parameter-coordinate germs. -/
theorem ambientIteratedSpatialFDeriv_contMDiffAt {f : P → E → F} {a : P × E}
    (hf : ContMDiffAt (I.prod 𝓘(ℝ,E)) 𝓘(ℝ,F) ∞ (Function.uncurry f) a)
    (k : ℕ) :
    ContMDiffAt (I.prod 𝓘(ℝ,E)) 𝓘(ℝ,E [×k]→L[ℝ] F) ∞
      (fun b : P × E ↦ iteratedFDeriv ℝ k (f b.1) b.2) a := by
  induction k with
  | zero =>
    let L : F →L[ℝ] (E [×0]→L[ℝ] F) :=
      (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearIsometry.toContinuousLinearMap
    have hL : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E [×0]→L[ℝ] F) ∞
        L (Function.uncurry f a) := L.contDiff.contDiffAt.contMDiffAt
    exact hL.comp a hf
  | succ k ih =>
    let g : P → E → (E [×k]→L[ℝ] F) := fun b y ↦ iteratedFDeriv ℝ k (f b) y
    have hG : ContMDiffAt (I.prod 𝓘(ℝ,E)) 𝓘(ℝ,E [×k]→L[ℝ] F) ∞
        (Function.uncurry g) a := ih
    have hd := ambientPartialFDeriv_contMDiffAt hG
    let L : (E →L[ℝ] (E [×k]→L[ℝ] F)) →L[ℝ] (E [×(k+1)]→L[ℝ] F) :=
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) ↦ E) F).symm).toLinearIsometry.toContinuousLinearMap
    let V := (E →L[ℝ] (E [×k]→L[ℝ] F))
    let W := (E [×(k+1)]→L[ℝ] F)
    let z : V := fderiv ℝ (g a.1) a.2
    have hLstd : ContDiff ℝ ∞ (L : V → W) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V) (F := W) (n := ∞) L
    have hL : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,W) ∞ (L : V → W) z :=
      (contMDiffAt_iff_contDiffAt (f := (L : V → W)) (x := z)).2 hLstd.contDiffAt
    exact hL.comp a hd

end PartialOrders

section ActualWeights

variable {D G E M : Type*} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace G] [ChartedSpace D G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Add the continuous operator as a separate ambient coordinate. The
subgroup itself is not given a manifold structure and its operator
parameter is not assumed differentiable in the subgroup variable. -/
def weightedChartAmbient (ψ : SmoothAction D G E M) (p : M)
    (b : G × (E →L[ℝ] E)) (y : E) : E :=
  b.2 (preferredChartAction ψ p b.1 y - (chartAt E p) p)

private theorem weightedChartAmbient_contMDiffAt (ψ : SmoothAction D G E M) (p : M)
    (a : (G × (E →L[ℝ] E)) × E) (hy : a.2 ∈ (chartAt E p).target)
    (hg : ψ.action a.1.1 ((chartAt E p).symm a.2) ∈ (chartAt E p).source) :
    ContMDiffAt ((𝓘(ℝ,D).prod 𝓘(ℝ,E →L[ℝ] E)).prod 𝓘(ℝ,E))
      𝓘(ℝ,E) ∞ (Function.uncurry (weightedChartAmbient ψ p)) a := by
  let V := (E →L[ℝ] E)
  let J₀ := (𝓘(ℝ,D).prod 𝓘(ℝ,V))
  let J := (J₀.prod 𝓘(ℝ,E))
  let e := chartAt E p
  let A : (G × V) × E → M := fun b ↦ ψ.action b.1.1 (e.symm b.2)
  have hfst : ContMDiffAt J J₀ ∞ (Prod.fst : (G × V) × E → G × V) a := contMDiffAt_fst
  have hsnd : ContMDiffAt J 𝓘(ℝ,E) ∞ (Prod.snd : (G × V) × E → E) a := contMDiffAt_snd
  have hgroup : ContMDiffAt J₀ 𝓘(ℝ,D) ∞ (Prod.fst : G × V → G) a.1 := contMDiffAt_fst
  have hweight : ContMDiffAt J₀ 𝓘(ℝ,V) ∞ (Prod.snd : G × V → V) a.1 := contMDiffAt_snd
  have hQ₀ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hQ : ContMDiffAt J 𝓘(ℝ,E) ∞ (fun b : (G × V) × E ↦ e.symm b.2) a :=
    ((hQ₀ a.2 hy).contMDiffAt (e.open_target.mem_nhds hy)).comp a hsnd
  have hA : ContMDiffAt J 𝓘(ℝ,E) ∞ A a :=
    ψ.smooth.contMDiffAt.comp a ((hgroup.comp a hfst).prodMk hQ)
  have he₀ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source := contMDiffOn_chart
  have he : ContMDiffAt J 𝓘(ℝ,E) ∞ (e ∘ A) a :=
    ((he₀ (A a) hg).contMDiffAt (e.open_source.mem_nhds hg)).comp a hA
  have hs : ContDiff ℝ ∞ (fun z : E ↦ z - e p) := contDiff_id.sub contDiff_const
  have hsub : ContMDiffAt J 𝓘(ℝ,E) ∞ (fun b : (G × V) × E ↦ e (A b) - e p) a :=
    hs.contDiffAt.contMDiffAt.comp a he
  exact (hweight.comp a hfst).clm_apply hsub

variable [IsManifold 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G]

/-- In the original chart image, each genuine weighted operator order
is jointly continuous on actual subgroup × coordinates. This is an
all-orders statement for the integrand, not yet for its integral. -/
theorem weightedChartIteratedSpatial_continuousAt
    (ψ : SmoothAction D G E M) (H : Subgroup G) (R : H →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g : H ↦ (show E →L[ℝ] E from R g))) (p : M)
    (k : ℕ) (a : H × E)
    (ha : a.2 ∈ (chartAt E p) '' (subgroupActionCore ψ H (chartAt E p).source)) :
    ContinuousAt (fun b : H × E ↦ iteratedFDeriv ℝ k
      (weightedChartInCoordinates ψ H R p b.1) b.2) a := by
  let e := chartAt E p
  let V := (E →L[ℝ] E)
  let B : V := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  let C : V := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e p)
  let Q : H → V := fun g ↦ R g
  let W : H → V := fun g ↦ B.comp ((Q g⁻¹).comp C)
  let i : H × E → (G × V) × E := fun b ↦ (((b.1 : G),W b.1),b.2)
  have hQ : Continuous (fun g : H ↦ Q g⁻¹) := hR.comp continuous_inv
  have hB : Continuous (fun _ : H ↦ B) := continuous_const
  have hC : Continuous (fun _ : H ↦ C) := continuous_const
  have hW : Continuous W := hB.clm_comp (hQ.clm_comp hC)
  have hi : Continuous i :=
    ((continuous_subtype_val.prodMk hW).comp continuous_fst).prodMk continuous_snd
  obtain ⟨q,hq,hqe⟩ := ha
  have hqs : q ∈ e.source := subgroupActionCore_subset ψ H e.source hq
  have hy : a.2 ∈ e.target := hqe ▸ e.map_source hqs
  have hread : e.symm a.2 = q := by rw [← hqe,e.left_inv hqs]
  have hg : ψ.action (a.1 : G) (e.symm a.2) ∈ e.source := by
    rw [hread]
    exact hq a.1
  let J₀ : ModelWithCorners ℝ (D × V) (ModelProd D V) := (𝓘(ℝ,D).prod 𝓘(ℝ,V))
  let L : (G × V) × E → (E [×k]→L[ℝ] E) :=
    fun b ↦ iteratedFDeriv ℝ k (weightedChartAmbient ψ p b.1) b.2
  have hs : ContMDiffAt (J₀.prod 𝓘(ℝ,E)) 𝓘(ℝ,E [×k]→L[ℝ] E) ∞ L (i a) :=
    ambientIteratedSpatialFDeriv_contMDiffAt (I := J₀)
      (weightedChartAmbient_contMDiffAt ψ p (i a) hy hg) k
  have hL : ContinuousAt L (i a) := hs.continuousAt
  have hia : ContinuousAt i a := hi.continuousAt
  exact hL.comp_of_eq hia rfl

end ActualWeights

private theorem compactProduct_normBound {P E F : Type*}
    [TopologicalSpace P] [CompactSpace P] [TopologicalSpace E] [NormedAddCommGroup F]
    (L : P × E → F) (S : Set E) (hS : IsCompact S)
    (hL : ∀ a : P × E, a.2 ∈ S → ContinuousAt L a) :
    ∃ K : ℝ, ∀ (g : P) (y : E), y ∈ S → ‖L (g,y)‖ ≤ K := by
  let U : Set (P × E) := univ ×ˢ S
  have hU : IsCompact U := isCompact_univ.prod hS
  have hLU : ContinuousOn L U := fun a ha ↦ (hL a ha.2).continuousWithinAt
  obtain ⟨K,hK⟩ := (hU.image_of_continuousOn hLU).isBounded.exists_norm_le
  exact ⟨K, fun g y hy ↦ hK _ (mem_image_of_mem L ⟨mem_univ g,hy⟩)⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- Fix one true compact coordinate ball inside the invariant image.
For each order, its own finite bound works on the same ball for
every actual subgroup element. No intersection of infinitely many
neighborhoods is taken. -/
theorem actualMomentWeightedChart_allOrders_uniformBound (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (hm : IsMomentMap ψ w μ) (X : TorusVector n) (p : M)
      (hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0),
      let H := torusGeneratedClosedSubgroup X
      let e := chartAt E p
      let R := criticalTorusTangentRepresentation n ψ w μ hm X p hp
      ∃ r > 0, Metric.closedBall (e p) r ⊆ e '' subgroupActionCore ψ H e.source ∧
        ∀ k : ℕ, ∃ K : ℝ, ∀ (g : H) (y : E), y ∈ Metric.closedBall (e p) r →
          ‖iteratedFDeriv ℝ k (weightedChartInCoordinates ψ H R p g) y‖ ≤ K := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm X p hp
  let H := torusGeneratedClosedSubgroup X
  let e := chartAt E p
  let x := e p
  let U : Set M := subgroupActionCore ψ H e.source
  let R := criticalTorusTangentRepresentation n ψ w μ hm X p hp
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  letI : CompactSpace (PeriodOneGroup n) :=
    (show CompactSpace (Fin n → AddCircle (1 : ℝ)) from inferInstance)
  have hclosed : IsClosed (torusGeneratedClosedSubgroup X : Set (PeriodOneGroup n)) := by
    rw [torusGeneratedClosedSubgroup_coe]
    exact isClosed_closure
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hclosed.isCompact
  obtain ⟨r,hr,_,hball,_⟩ := actualMomentWeightedChart_uniformSpatialBound n ψ w μ hm X p hp
  have hR : Continuous (fun g : H ↦ (show E →L[ℝ] E from R g)) :=
    criticalTorusTangentRepresentation_coe_continuous n ψ w μ hm X p hp
  change ∃ rr > 0, Metric.closedBall x rr ⊆ e '' U ∧
    ∀ k : ℕ, ∃ K : ℝ, ∀ (g : H) (y : E), y ∈ Metric.closedBall x rr →
      ‖iteratedFDeriv ℝ k (weightedChartInCoordinates ψ H R p g) y‖ ≤ K
  refine ⟨r,hr,hball,?_⟩
  intro k
  let L : H × E → (E [×k]→L[ℝ] E) :=
    fun b ↦ iteratedFDeriv ℝ k (weightedChartInCoordinates ψ H R p b.1) b.2
  have hL : ∀ a : H × E, a.2 ∈ Metric.closedBall x r → ContinuousAt L a :=
    fun a ha ↦ weightedChartIteratedSpatial_continuousAt ψ H R hR p k a (hball ha)
  exact compactProduct_normBound L (Metric.closedBall x r) (isCompact_closedBall x r) hL

end CannasHarness.Smooth.Ch27MomentComponentWeightedSpatialOrders
