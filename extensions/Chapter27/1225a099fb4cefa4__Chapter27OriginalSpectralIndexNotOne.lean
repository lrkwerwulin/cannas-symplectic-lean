import CannasHarness.Chapter27OriginalSignedHessianSpaces
import CannasHarness.Chapter27NoInvariantDefiniteLine
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Module Filter Topology
open scoped InnerProductSpace Manifold ContDiff
namespace CannasHarness.Smooth.Ch27OriginalSpectralIndex
open Ch27InvariantMetric Ch27MetricHessian Ch27OriginalSignedSpaces
open Ch27MorseFixed Ch27MorseGenerator Ch27OriginalInvariantHessian Ch27NoDefiniteLine
open CannasHarness.Chapter28CompactFixedTangentAverage

section Index
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- Native negative spectral dimension of the ACTUAL metric-Hessian.
No index or negative subspace is supplied. -/
def nativeNegativeIndex (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (hH : ∀ u v, H u v = H v u) : ℕ := Module.finrank ℝ (negativeHessianSpace g H hH)
/-- Native positive spectral dimension of the same metric-Hessian. -/
def nativePositiveIndex (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (hH : ∀ u v, H u v = H v u) : ℕ := Module.finrank ℝ (positiveHessianSpace g H hH)
end Index

section Original
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Original circle moment components: CONSTRUCTS actual Haar invariant
positive metric, true metric-Hessian and its genuine positive/negative
spectral spaces on ORIGINAL E, proves actual strict definiteness and
original action invariance, and proves BOTH native signed spectral
dimensions are not1. All are on the SAME actual native critical/Hessian
chart. No metric/J/eigenbasis/spectral block/definiteness/index or
commutation identity is assumed.

This is the actual finite-dimensional NO-INDEX1 prerequisite for A1,
not the stronger even-index exercise and not yet the global Morse-Bott
atlas/connected-level theorem. -/
theorem exists_original_circle_spectral_indices_not_one
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ hpFix : ∀ g : G, ψ.action g p = p,
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target ∧
      (∀ q ∈ e.source, q ∈ momentCriticalSet (E := E) μ X ↔
        e q ∈ fixedVectorSubspace (fixedTangentRepresentation ψ p hpFix)) ∧
      (∀ u : E, fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u = 0 ↔
        u ∈ fixedVectorSubspace (fixedTangentRepresentation ψ p hpFix)) ∧
      let R := fixedTangentRepresentation ψ p hpFix
      let H : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0
      let g := actualHaarMetric R (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
      ∃ hSymm : ∀ u v, H u v = H v u,
        (∀ a u v, g.bilinear (R a u) (R a v) = g.bilinear u v) ∧
        (∀ a u, actualMetricHessian g H (R a u) = R a (actualMetricHessian g H u)) ∧
        (∀ x ∈ negativeHessianSpace g H hSymm, x ≠ 0 → H x x < 0) ∧
        (∀ x ∈ positiveHessianSpace g H hSymm, x ≠ 0 → 0 < H x x) ∧
        (∀ a x, x ∈ negativeHessianSpace g H hSymm → R a x ∈ negativeHessianSpace g H hSymm) ∧
        (∀ a x, x ∈ positiveHessianSpace g H hSymm → R a x ∈ positiveHessianSpace g H hSymm) ∧
        nativeNegativeIndex g H hSymm ≠ 1 ∧ nativePositiveIndex g H hSymm ≠ 1 := by
  obtain ⟨hpFix,e,hpE,he0,he,hi,hl,hker,hSymm,hHInv⟩ :=
    exists_original_circle_invariant_hessian ψ w μ hμ hdim X hX p hp
  let R := fixedTangentRepresentation ψ p hpFix
  let H : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0
  have hR : Continuous (fun a => (R a).toContinuousLinearMap) :=
    (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
  let g := actualHaarMetric R hR
  have hg (a : G) (u v : E) : g.bilinear (R a u) (R a v) = g.bilinear u v :=
    actualHaarMetric_invariant R hR a u v
  have hComm (a : G) (u : E) : actualMetricHessian g H (R a u) = R a (actualMetricHessian g H u) :=
    actualMetricHessian_commutes R g hg H hHInv a u
  have hNeg (x : E) (hx : x ∈ negativeHessianSpace g H hSymm) (hne : x ≠ 0) : H x x < 0 :=
    negativeHessianSpace_negative g H hSymm x hx hne
  have hPos (x : E) (hx : x ∈ positiveHessianSpace g H hSymm) (hne : x ≠ 0) : 0 < H x x :=
    positiveHessianSpace_positive g H hSymm x hx hne
  have hNegInv (a : G) (x : E) (hx : x ∈ negativeHessianSpace g H hSymm) :
      R a x ∈ negativeHessianSpace g H hSymm :=
    negativeHessianSpace_mapsTo g H hSymm (R a).toLinearEquiv.toLinearMap (hComm a) hx
  have hPosInv (a : G) (x : E) (hx : x ∈ positiveHessianSpace g H hSymm) :
      R a x ∈ positiveHessianSpace g H hSymm :=
    positiveHessianSpace_mapsTo g H hSymm (R a).toLinearEquiv.toLinearMap (hComm a) hx
  have hN : nativeNegativeIndex g H hSymm ≠ 1 := by
    apply no_invariant_nondegenerate_line R hR H hHInv (fun u hu => (hker u).mpr hu)
      (negativeHessianSpace g H hSymm) hNegInv
    intro u hu
    have hne : (u : E) ≠ 0 := fun hz => hu (Subtype.ext hz)
    exact ne_of_lt (hNeg u u.2 hne)
  have hP : nativePositiveIndex g H hSymm ≠ 1 := by
    apply no_invariant_nondegenerate_line R hR H hHInv (fun u hu => (hker u).mpr hu)
      (positiveHessianSpace g H hSymm) hPosInv
    intro u hu
    have hne : (u : E) ≠ 0 := fun hz => hu (Subtype.ext hz)
    exact ne_of_gt (hPos u u.2 hne)
  exact ⟨hpFix,e,hpE,he0,he,hi,hl,hker,hSymm,hg,hComm,hNeg,hPos,hNegInv,hPosInv,hN,hP⟩

#print axioms nativeNegativeIndex
#print axioms nativePositiveIndex
#print axioms exists_original_circle_spectral_indices_not_one
end Original
end CannasHarness.Smooth.Ch27OriginalSpectralIndex
