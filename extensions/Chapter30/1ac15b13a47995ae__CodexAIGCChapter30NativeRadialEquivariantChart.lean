import CannasHarness.CodexAIGCChapter30NativeRadialCartanSurface

/-! The infinitesimal consequence of a supplied genuine equivariant
linear chart, independent of proving existence of such charts. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000

noncomputable section
open scoped ContDiff Manifold Topology
open Set TopologicalSpace
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.CompactEuclideanStokes

namespace CannasHarness.Smooth.NativeCutoffStokes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates 1) M]
  [IsManifold 𝓘(ℝ,Coordinates 1) ∞ M]

/-- The derivative of an actual equivariant chart intertwines the native
radian generator with the signed complex weight generator. -/
theorem nativePlaneChart_equivariant_generator
    (a : NativeCircleAction (Coordinates 1) M) (p : M) (V : Opens M)
    (hV : (V : Set M) ⊆ (chartAt (Coordinates 1) p).source)
    (w : ℤ)
    (hEq : ∀ g x, x ∈ V →
      nativePlaneChartCoord p (a.act g x) = (nativeWeightAction w).act g (nativePlaneChartCoord p x))
    (x : M) (hx : x ∈ V) :
    (mfderiv 𝓘(ℝ,Coordinates 1) 𝓘(ℝ,ℂ) (nativePlaneChartCoord p) x :
      Coordinates 1 →L[ℝ] ℂ) (a.generator x) =
      (w:ℂ)*Complex.I*(nativePlaneChartCoord p x) := by
  let F := nativePlaneChartCoord p
  have hF := ((nativePlaneChartCoord_smooth p) x (hV hx)).contMDiffAt
    ((chartAt (Coordinates 1) p).open_source.mem_nhds (hV hx))
  have he : F ∘ a.orbitCurve x = (nativeWeightAction w).orbitCurve (F x) :=
    funext fun t => hEq (Circle.exp t) x hx
  have H := mfderiv_comp_of_eq
    (hF.mdifferentiableAt (by simp)) ((a.orbitCurve_smooth x 0).mdifferentiableAt (by simp))
    (a.orbitCurve_zero x)
  rw [he] at H
  have h := congrArg (fun A : ℝ →L[ℝ] ℂ => A 1) H
  rw [a.orbitCurve_zero] at h
  change (nativeWeightAction w).generator (F x) =
    (mfderiv 𝓘(ℝ,Coordinates 1) 𝓘(ℝ,ℂ) F x : Coordinates 1 →L[ℝ] ℂ) (a.generator x) at h
  rw [nativeWeightGenerator] at h
  exact h.symm

omit [IsManifold 𝓘(ℝ, Coordinates 1) ∞ M] in
/-- With a genuine invariant chart domain, the actual fixed locus in
that chart is precisely the zero of the nonzero-weight coordinate. -/
theorem nativePlaneChart_equivariant_fixed_iff
    (a : NativeCircleAction (Coordinates 1) M) (p : M) (V : Opens M)
    (hV : (V : Set M) ⊆ (chartAt (Coordinates 1) p).source)
    (w : ℤ) (hw : w ≠ 0)
    (hAct : ∀ g x, x ∈ V → a.act g x ∈ V)
    (hEq : ∀ g x, x ∈ V →
      nativePlaneChartCoord p (a.act g x) = (nativeWeightAction w).act g (nativePlaneChartCoord p x))
    (x : M) (hx : x ∈ V) :
    x ∈ a.fixedLocus ↔ nativePlaneChartCoord p x = 0 := by
  let e := chartAt (Coordinates 1) p
  let F := nativePlaneChartCoord p
  rw [← nativeWeight_fixed_iff_zero w hw]
  constructor
  · intro h g
    change (nativeWeightAction w).act g (F x) = F x
    rw [← hEq g x hx, h g]
  · intro h g
    apply e.injOn (hV (hAct g x hx)) (hV hx)
    apply nativePlaneCoordComplex.injective
    exact (hEq g x hx).trans (h g)

end CannasHarness.Smooth.NativeCutoffStokes
