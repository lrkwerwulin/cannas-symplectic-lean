import CannasHarness.Chapter27ActualToricHamiltonianOrbit
import CannasHarness.Chapter27ActualHW21OriginalMomentRankDrop
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Exact bridge between independence of the original torus moment
components and the genuine surjective differential on the original
manifold. The full-rank source locus itself is open. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function ContinuousLinearMap
open scoped ContDiff Manifold Topology BigOperators
namespace CannasHarness.Smooth.Ch27ActualToricIntegrability
open Ch27HW21Ineffective
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet

section ManifoldRank
variable {E F M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Surjections onto an actual finite-dimensional target form an open
subset of bounded linear maps, using a continuous linear right inverse. -/
theorem actualToric_surjectiveCLM_isOpen :
    IsOpen {A : E →L[ℝ] F | Surjective A} := by
  apply isOpen_iff_mem_nhds.mpr
  intro A hA
  obtain ⟨l,hl⟩ := A.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hA)
  let B : F →L[ℝ] E := l.toContinuousLinearMap
  have hB : A.comp B = ContinuousLinearMap.id ℝ F := by
    ext x
    exact LinearMap.congr_fun hl x
  let R : (E →L[ℝ] F) → (F →L[ℝ] F) := fun P => P.comp B
  have hR : Continuous R := (isBoundedBilinearMap_comp (𝕜 := ℝ)).continuous_left
  let V := Set.range ((↑) : (F ≃L[ℝ] F) → (F →L[ℝ] F))
  have hV : IsOpen V := ContinuousLinearEquiv.isOpen
  have hAV : A ∈ R ⁻¹' V := ⟨ContinuousLinearEquiv.refl ℝ F,hB.symm⟩
  filter_upwards [(hV.preimage hR).mem_nhds hAV] with P hP
  obtain ⟨L,hL⟩ := hP
  have h : Surjective (P ∘ B) := by
    intro y
    obtain ⟨x,hx⟩ := L.surjective y
    exact ⟨x,(DFunLike.congr_fun hL x).symm.trans hx⟩
  exact h.of_comp

/-- This is an open source locus for the genuine manifold derivative;
we do not substitute a dense set of *target* regular values. -/
theorem actualToric_manifold_surjective_mfderiv_isOpen {f : M → F}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) :
    IsOpen {p : M | Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  let e := extChartAt 𝓘(ℝ,E) p
  let a : E → F := f ∘ e.symm
  have heT : IsOpen e.target := isOpen_extChartAt_target p
  have hsinv : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm (I := 𝓘(ℝ,E)) p
  have ha : ContDiffOn ℝ ∞ a e.target := (hf.comp_contMDiffOn hsinv).contDiffOn
  have hd : ContinuousOn (fderiv ℝ a) e.target := ha.continuousOn_fderiv_of_isOpen heT (by simp)
  have hqEq (q : M) (hq : q ∈ e.source) :
      Surjective (fderiv ℝ a (e q)) ↔ Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f q) := by
    have hqT : e q ∈ e.target := e.map_source hq
    have hi := ((hsinv _ hqT).contMDiffAt (heT.mem_nhds hqT)).mdifferentiableAt (by simp)
    have hjoin := mfderiv_comp (e q) (hf.mdifferentiableAt (by simp)) hi
    rw [mfderiv_eq_fderiv,e.left_inv hq] at hjoin
    have hInv := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ,E)) hqT
    rw [show Set.range (𝓘(ℝ,E)) = (Set.univ : Set E) by simp,mfderivWithin_univ] at hInv
    have hIE : Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e q)) :=
      hInv.surjective
    rw [hjoin]
    constructor
    · intro h y
      obtain ⟨x,hx⟩ := h y
      exact ⟨mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e q) x,hx⟩
    · intro h y
      obtain ⟨a',ha'⟩ := h y
      obtain ⟨x,hx⟩ := hIE a'
      refine ⟨x,?_⟩
      change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f q) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e q) x) = y
      rw [hx,ha']
  have hq : p ∈ e.source := mem_extChartAt_source p
  have hqT : e p ∈ e.target := e.map_source hq
  have hOpen := actualToric_surjectiveCLM_isOpen (E := E) (F := F)
  have hKind : {y : E | Surjective (fderiv ℝ a y)} ∈ 𝓝 (e p) :=
    ((hd _ hqT).continuousAt (heT.mem_nhds hqT)).preimage_mem_nhds
      (hOpen.mem_nhds ((hqEq p hq).mpr hp))
  have hc : ContinuousAt e p := (contMDiffAt_extChartAt (I := 𝓘(ℝ,E)) (n := ∞)).continuousAt
  filter_upwards [hc.preimage_mem_nhds hKind,extChartAt_source_mem_nhds (I := 𝓘(ℝ,E)) p] with q ha' hqe
  exact (hqEq q hqe).mp ha'

end ManifoldRank

section TorusRank
variable {K E M : Type} [Fintype K] [DecidableEq K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (K → Circle)
local notation "B" => CircleProductModel K
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "C" => (B →L[ℝ] ℝ)
local instance toricRankAtlas : ChartedSpace B T := standardCircleProductChartedSpace K

omit [DecidableEq K] [FiniteDimensional ℝ E] in
/-- Evaluation of an actual finite-dimensional continuous dual detects
the full rank of the genuine original derivative.
No choice of coordinates on the source is involved. -/
theorem actualToric_continuousDual_surjective_iff (A : E →L[ℝ] C) :
    Surjective A ↔ ∀ X : B, (∀ z : E, A z X = 0) → X = 0 := by
  let V : Module.Dual ℝ B ≃ₗ[ℝ] C := LinearMap.toContinuousLinearMap
  let Q := Module.evalEquiv ℝ B
  let L : E →ₗ[ℝ] Module.Dual ℝ B := V.symm.toLinearMap.comp A.toLinearMap
  have hV (z : E) : V (L z) = A z := V.apply_symm_apply (A z)
  constructor
  · intro h X hX
    apply Q.injective
    simp only [map_zero]
    ext ℓ
    obtain ⟨z,hz⟩ := h (V ℓ)
    have hv := hX z
    rw [hz] at hv
    exact hv
  · intro h
    have hIn : Injective L.dualMap := by
      apply LinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_eq_bot']
      intro l hl
      obtain ⟨X,rfl⟩ := Q.surjective l
      have hzero (z : E) : A z X = 0 := by
        have hz := DFunLike.congr_fun hl z
        change (L z) X = 0 at hz
        exact (congrArg (fun r : C => r X) (hV z)).symm.trans hz
      rw [h X hzero,map_zero]
    intro a
    obtain ⟨z,hz⟩ := (LinearMap.dualMap_injective_iff.mp hIn) (V.symm a)
    exact ⟨z,(hV z).symm.trans ((congrArg V hz).trans (V.apply_symm_apply a))⟩

/-- The pointwise equivalence of the two literal descriptions of
independence, in the period-one basis from the original exponential. -/
theorem actualToricMoment_independent_iff_surjective
    (ψ : SmoothAction B T E M) (w : SymplecticForm E M)
    (μ : M → C) (hμ : IsMomentMap ψ w μ) (p : M) :
    LinearIndependent (M := E →ₗ[ℝ] ℝ) ℝ (fun i : K =>
      (mfderiv IM IR (hw21OriginalMomentComponent μ i) p : E →L[ℝ] ℝ).toLinearMap) ↔
    Surjective (hw21OriginalMomentDerivative (E := E) μ p) := by
  rw [Fintype.linearIndependent_iff,actualToric_continuousDual_surjective_iff]
  let D : K → E →L[ℝ] ℝ := fun i => mfderiv IM IR (hw21OriginalMomentComponent μ i) p
  let A : E →L[ℝ] C := hw21OriginalMomentDerivative μ p
  let J : (K → ℝ) →L[ℝ] B := actualStockPeriodExponentialJet
  have hDiff (x : K → ℝ) (z : E) : (∑ i, x i • D i) z = A z (J x) := by
    rw [← hw21MomentDirection_diffCoordinates ψ w μ hμ x p]
    exact hw21MomentDirection_diffEval ψ w μ hμ (J x) p z
  have hSum (x : K → ℝ) : ((∑ i, x i • D i) : E →L[ℝ] ℝ).toLinearMap =
      ∑ i, x i • (D i).toLinearMap := by
    let W : (E →L[ℝ] ℝ) →ₗ[ℝ] (E →ₗ[ℝ] ℝ) :=
      { toFun := ContinuousLinearMap.toLinearMap
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change W (∑ i, x i • D i) = ∑ i, W (x i • D i)
    exact map_sum W (fun i : K => x i • D i) Finset.univ
  constructor
  · intro h X hX
    obtain ⟨x,rfl⟩ := (actualStockPeriodExponentialJet_bijective (K := K)).2 X
    have hd : (∑ i, x i • D i) = 0 := by ext z; exact (hDiff x z).trans (hX z)
    have hn : ∑ i, x i • (D i).toLinearMap = 0 := by rw [←hSum,hd]; rfl
    have hx : x = 0 := funext (h x hn)
    rw [hx,map_zero]
  · intro h x hx i
    have hd : (∑ i, x i • D i) = 0 := by
      ext z
      rw [← hSum] at hx
      exact congrArg (fun L : E →ₗ[ℝ] ℝ => L z) hx
    have hzero : J x = 0 := h (J x) (fun z => by rw [←hDiff,hd]; rfl)
    have hz : x = 0 := (actualStockPeriodExponentialJet_bijective (K := K)).1
      (hzero.trans (map_zero J).symm)
    rw [hz]
    rfl

end TorusRank

#print axioms actualToric_surjectiveCLM_isOpen
#print axioms actualToric_manifold_surjective_mfderiv_isOpen
#print axioms actualToric_continuousDual_surjective_iff
#print axioms actualToricMoment_independent_iff_surjective
end CannasHarness.Smooth.Ch27ActualToricIntegrability
