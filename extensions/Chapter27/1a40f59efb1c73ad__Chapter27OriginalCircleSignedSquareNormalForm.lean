import CannasHarness.Chapter27ActualSignedSquareNormalCoordinates
import CannasHarness.Chapter27OriginalCircleQuadraticNormalForm
import CannasHarness.Chapter27OriginalSpectralIndexNotOne
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Smooth.Ch27OriginalSignedNormal
open Ch27NonlinearNormal Ch27HaarNormal Ch27MorseFixed Ch27MorseGenerator
open Ch27InvariantMetric Ch27MetricHessian Ch27MetricCopy Ch27OriginalSignedSpaces
open Ch27HaarNormalSpectrum Ch27OriginalSpectralIndex
open CannasHarness.Chapter28CompactFixedTangentAverage
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- SAME original native chart and Hessian for the genuine nonlinear
normal form and genuine spectral dimensions. The new signed normed
models are ACTUAL positive/negative half-Hessian metric copies, not
abstract vector spaces with postulated inertia. -/
def OriginalCircleSignedNormalForm (ψ : SmoothAction D G E M)
    (μ : M → D →L[ℝ] ℝ) (X : D) (p : M) (hpFix : ∀ a : G, ψ.action a p = p)
    (c : OpenPartialHomeomorph M E) : Prop :=
  let R := fixedTangentRepresentation ψ p hpFix
  let hR := (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
  let F := fixedVectorSubspace R
  let N := actualHaarNormal R hR
  let B := fderiv ℝ (fderiv ℝ (fun y => μ (c.symm y) X)) 0
  let g := actualHaarMetric R hR
  OriginalCircleQuadraticNormalForm ψ μ X p hpFix c ∧
  ∃ hB : ∀ u v : E, B u v = B v u,
    N = negativeHessianSpace g B hB ⊔ positiveHessianSpace g B hB ∧
    let Wm := MetricCopy (actualNegativeSquareMetric g B hB)
    let Wp := MetricCopy (actualPositiveSquareMetric g B hB)
    Module.finrank ℝ Wm = nativeNegativeIndex g B hB ∧
    Module.finrank ℝ Wp = nativePositiveIndex g B hB ∧
    Module.finrank ℝ Wm ≠ 1 ∧ Module.finrank ℝ Wp ≠ 1 ∧
    ∃ e : OpenPartialHomeomorph M (F × (Wm × Wp)),
      p ∈ e.source ∧ e p = 0 ∧ e.source ⊆ c.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × (Wm × Wp)) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,F × (Wm × Wp)) 𝓘(ℝ,E) ∞ e.symm e.target ∧
      (∀ q ∈ e.source, μ q X = μ p X + ‖(e q).2.2‖^2 - ‖(e q).2.1‖^2) ∧
      ∀ q ∈ e.source, q ∈ momentCriticalSet (E := E) μ X ↔ (e q).2.1 = 0 ∧ (e q).2.2 = 0

/-- ORIGINAL circle component: actual native smooth signed-square
normal form on the SAME original native Hessian used for the true
signed spectral dimensions. Both signed model dimensions are not1.
No chart, metric, signed basis, normal space, derivative or inertia
witness is assumed. Compact connected abelian Lie dimension1 is the
circle scope of the genuine prior spectral proof. -/
theorem exists_original_circle_signed_square_normal_form
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ hpFix : ∀ a : G, ψ.action a p = p,
    ∃ c : OpenPartialHomeomorph M E, p ∈ c.source ∧ c p = 0 ∧
      OriginalCircleSignedNormalForm ψ μ X p hpFix c := by
  obtain ⟨hpFix,c,hpc,hc0,he,hi,hl,hker,hB,_hg,hComm,_hNeg,_hPos,_hNegInv,_hPosInv,hN,hP⟩ :=
    exists_original_circle_spectral_indices_not_one ψ w μ hμ hdim X hX p hp
  let R := fixedTangentRepresentation ψ p hpFix
  let hR := (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
  let F := fixedVectorSubspace R
  let N := actualHaarNormal R hR
  let B := fderiv ℝ (fderiv ℝ (fun y => μ (c.symm y) X)) 0
  let g := actualHaarMetric R hR
  have hNS : N = negativeHessianSpace g B hB ⊔ positiveHessianSpace g B hB :=
    actual_haar_normal_eq_signed_sup R hR g B hB hker hComm
  have hNF := original_critical_chart_to_quadratic_normal_form ψ w μ hμ X p hpFix c hpc hc0 he hi hl hker hB
  have hNF' := hNF
  obtain ⟨_hce,_hci,d,hdp,hd0,hds,hd,hdi,_hSym,_hND,hQuad,hCrit⟩ := hNF'
  let Wm := MetricCopy (actualNegativeSquareMetric g B hB)
  let Wp := MetricCopy (actualPositiveSquareMetric g B hB)
  have hm : Module.finrank ℝ Wm = nativeNegativeIndex g B hB := copy_finrank _
  have hp' : Module.finrank ℝ Wp = nativePositiveIndex g B hB := copy_finrank _
  let s : N ≃L[ℝ] Wm × Wp := actualNormalSignedSquareEquiv g B hB N hNS
  let L : (F × N) ≃L[ℝ] F × (Wm × Wp) := (ContinuousLinearEquiv.refl ℝ F).prodCongr s
  let a := L.toHomeomorph.toOpenPartialHomeomorph
  let e := d.trans a
  have hep : p ∈ e.source := ⟨hdp,mem_univ _⟩
  have he0 : e p = 0 := by
    change L (d p) = 0
    rw [hd0,map_zero]
  have hes : e.source ⊆ d.source := fun _ h => h.1
  have hE : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × (Wm × Wp)) ∞ e e.source :=
    L.contDiff.contMDiff.comp_contMDiffOn (hd.mono hes)
  have hEI : ContMDiffOn 𝓘(ℝ,F × (Wm × Wp)) 𝓘(ℝ,E) ∞ e.symm e.target :=
    hdi.comp L.symm.contDiff.contMDiff.contMDiffOn (fun _ h => h.2)
  have hE20 (q : M) : (e q).2 = s (d q).2 := rfl
  refine ⟨hpFix,c,hpc,hc0,hNF,hB,hNS,hm,hp',(fun h => hN (hm.symm.trans h)),(fun h => hP (hp'.symm.trans h)),e,hep,he0,hes.trans hds,hE,hEI,?_,?_⟩
  · intro q hq
    have hh := hQuad q (hes hq)
    have hs := actual_normal_half_hessian_signed_squares g B hB N hNS (s (d q).2)
    change (1/2 : ℝ) * B (↑(s.symm (s (d q).2))) (↑(s.symm (s (d q).2))) =
      ‖(s (d q).2).2‖^2 - ‖(s (d q).2).1‖^2 at hs
    rw [s.symm_apply_apply,← hE20 q] at hs
    change μ q X = μ p X + (1/2 : ℝ) * B ((d q).2 : E) ((d q).2 : E) at hh
    rw [hh,hs]
    ring
  · intro q hq
    rw [hCrit q (hes hq)]
    change (d q).2 = 0 ↔ (e q).2.1 = 0 ∧ (e q).2.2 = 0
    rw [hE20]
    constructor
    · intro hz
      simp only [hz,map_zero,Prod.fst_zero,Prod.snd_zero,true_and]
    · intro hz
      apply s.injective
      rw [map_zero]
      exact Prod.ext hz.1 hz.2

#print axioms OriginalCircleSignedNormalForm
#print axioms exists_original_circle_signed_square_normal_form
end CannasHarness.Smooth.Ch27OriginalSignedNormal
