import CannasHarness.Chapter06RiemannianActualChartTransitions

/-! Chart-independence of the actual first-order geodesic equation:
both the position and the physical tangent velocity are transformed. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 690000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

def actualPhaseChange (p q : M) (z : E × E) : E × E :=
  (actualChange (E := E) p q z.1, fderiv ℝ (actualChange p q) z.1 z.2)

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem actualPhaseChange_contDiffOn (p q : M) :
    ContDiffOn ℝ ∞ (actualPhaseChange (E := E) p q) (actualOverlap (E := E) p q ×ˢ (univ : Set E)) := by
  let T := actualOverlap (E := E) p q ×ˢ (univ : Set E)
  have hφ := actualChange_smooth (E := E) p q
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (actualChange (E := E) p q)) (actualOverlap (E := E) p q) :=
    hφ.fderiv_of_isOpen (actualOverlap_open p q) (by simp)
  have hP : MapsTo (Prod.fst : E × E → E) T (actualOverlap (E := E) p q) := fun _ hz => hz.1
  exact (hφ.comp contDiffOn_fst hP).prodMk ((hD.comp contDiffOn_fst hP).clm_apply contDiffOn_snd)

/-- No geodesic supply or matching velocity is assumed in the second
chart. They are both forced by the genuine coordinate change. -/
theorem actualPhaseChange_solves (G : SmoothRiemannianMetric E M) (p q : M)
    {z : ℝ → E × E} {t : ℝ} (hz : (z t).1 ∈ actualOverlap (E := E) p q)
    (hZ : HasDerivAt z (spray (chartGram G p) (z t)) t) :
    HasDerivAt (actualPhaseChange (E := E) p q ∘ z)
      (spray (chartGram G q) (actualPhaseChange (E := E) p q (z t))) t := by
  let φ := actualChange (E := E) p q
  let D := fderiv ℝ φ
  let y := (z t).1
  let w := (z t).2
  let a := christoffel (chartGram G p) y w w
  have hdφ : HasFDerivAt φ (D y) y :=
    ((actualChange_smooth (E := E) p q).contDiffAt ((actualOverlap_open p q).mem_nhds hz)).differentiableAt (by simp) |>.hasFDerivAt
  have hSmoothD : ContDiffOn ℝ ∞ D (actualOverlap (E := E) p q) :=
    (actualChange_smooth (E := E) p q).fderiv_of_isOpen (actualOverlap_open p q) (by simp)
  have hdD : HasFDerivAt D (fderiv ℝ D y) y :=
    ((hSmoothD.contDiffAt ((actualOverlap_open p q).mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hy : HasDerivAt (fun s => (z s).1) w t := hZ.fst
  have hw : HasDerivAt (fun s => (z s).2) (-a) t := hZ.snd
  have hA : HasDerivAt (fun s => φ (z s).1) (D y w) t :=
    hdφ.comp_hasDerivAt_of_eq t hy (rfl : y = (z t).1)
  have hB : HasDerivAt (fun s => D (z s).1) (fderiv ℝ D y w) t :=
    hdD.comp_hasDerivAt_of_eq t hy (rfl : y = (z t).1)
  have hC : HasDerivAt (fun s => D (z s).1 (z s).2) (fderiv ℝ D y w w + D y (-a)) t :=
    hB.clm_apply hw
  have hΓ : D y a = christoffel (chartGram G q) (φ y) (D y w) (D y w) + fderiv ℝ D y w w :=
    original_christoffel_chart_change G p q hz w w
  have hval : fderiv ℝ D y w w + D y (-a) =
      -christoffel (chartGram G q) (φ y) (D y w) (D y w) := by
    rw [map_neg,hΓ]
    abel
  rw [hval] at hC
  exact hA.prodMk hC

#print axioms actualPhaseChange_contDiffOn
#print axioms actualPhaseChange_solves
end CannasHarness.Smooth.Ch06RiemannianCoordinates
