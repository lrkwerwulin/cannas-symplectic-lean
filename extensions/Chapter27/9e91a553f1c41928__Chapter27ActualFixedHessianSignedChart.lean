import CannasHarness.Chapter27ActualFixedHessianChart
import CannasHarness.Chapter27OriginalCircleSignedSquareNormalForm
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Smooth.Ch27ActualRealMorse
open Ch27OriginalSignedNormal Ch27NoDefiniteLine
open Ch27NonlinearNormal Ch27HaarNormal Ch27MorseFixed Ch27MorseGenerator
open Ch27InvariantMetric Ch27MetricHessian Ch27MetricCopy Ch27OriginalSignedSpaces
open Ch27HaarNormalSpectrum Ch27OriginalSpectralIndex
open CannasHarness.Chapter28CompactFixedTangentAverage
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Construct the true signed quadratic coordinates of the same Hessian
in a native fixed-action chart. This helper allows any compact connected
abelian Lie dimension. In particular, no separately prescribed inertia or
dimension-one group is used. Both spectral dimensions are proved not one. -/
theorem actual_signed_normal_form_of_fixed_hessian_chart
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (X : D) (p : M) (hpFix : ∀ a : G, ψ.action a p = p)
    (c : OpenPartialHomeomorph M E) (hc : ActualFixedHessianChart ψ μ X p hpFix c) :
    OriginalCircleSignedNormalForm ψ μ X p hpFix c := by
  have hker := hc.hessian_kernel
  have hB := hc.hessian_symmetric
  let R := fixedTangentRepresentation ψ p hpFix
  let hR := (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
  let F := fixedVectorSubspace R
  let N := actualHaarNormal R hR
  let B := fderiv ℝ (fderiv ℝ (fun y => μ (c.symm y) X)) 0
  let g := actualHaarMetric R hR
  have hg (a : G) (u v : E) : g.bilinear (R a u) (R a v) = g.bilinear u v :=
    actualHaarMetric_invariant R hR a u v
  have hComm (a : G) (u : E) : actualMetricHessian g B (R a u) = R a (actualMetricHessian g B u) :=
    actualMetricHessian_commutes R g hg B hc.hessian_invariant a u
  have hNegInv (a : G) (x : E) (hx : x ∈ negativeHessianSpace g B hB) :
      R a x ∈ negativeHessianSpace g B hB :=
    negativeHessianSpace_mapsTo g B hB (R a).toLinearEquiv.toLinearMap (hComm a) hx
  have hPosInv (a : G) (x : E) (hx : x ∈ positiveHessianSpace g B hB) :
      R a x ∈ positiveHessianSpace g B hB :=
    positiveHessianSpace_mapsTo g B hB (R a).toLinearEquiv.toLinearMap (hComm a) hx
  have hN : nativeNegativeIndex g B hB ≠ 1 := by
    apply no_invariant_nondegenerate_line R hR B hc.hessian_invariant (fun u hu => (hker u).mpr hu)
      (negativeHessianSpace g B hB) hNegInv
    intro u hu
    have hne : (u : E) ≠ 0 := fun hz => hu (Subtype.ext hz)
    exact ne_of_lt (negativeHessianSpace_negative g B hB u u.2 hne)
  have hP : nativePositiveIndex g B hB ≠ 1 := by
    apply no_invariant_nondegenerate_line R hR B hc.hessian_invariant (fun u hu => (hker u).mpr hu)
      (positiveHessianSpace g B hB) hPosInv
    intro u hu
    have hne : (u : E) ≠ 0 := fun hz => hu (Subtype.ext hz)
    exact ne_of_gt (positiveHessianSpace_positive g B hB u u.2 hne)
  have hNS : N = negativeHessianSpace g B hB ⊔ positiveHessianSpace g B hB :=
    actual_haar_normal_eq_signed_sup R hR g B hB hker hComm
  have hNF := original_critical_chart_to_quadratic_normal_form ψ w μ hμ X p hpFix c hc.mem_source hc.center hc.smooth_forward hc.smooth_inverse hc.critical_slice hker hB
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
  refine ⟨hNF,hB,hNS,hm,hp',(fun h => hN (hm.symm.trans h)),(fun h => hP (hp'.symm.trans h)),e,hep,he0,hes.trans hds,hE,hEI,?_,?_⟩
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

#print axioms actual_signed_normal_form_of_fixed_hessian_chart
end CannasHarness.Smooth.Ch27ActualRealMorse
