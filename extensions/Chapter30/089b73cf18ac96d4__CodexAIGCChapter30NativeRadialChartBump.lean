import CannasHarness.CodexAIGCChapter30NativeCutoffFiniteLimit
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Actual flat radial cutoff in one specified oriented planar chart,
with a smooth compactly supported complement on the ambient manifold. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Filter TopologicalSpace MeasureTheory Module
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.CompactEuclideanStokes
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeCutoffStokes

/-- The scalar cutoff equals zero near the origin and one outside the
radius 2ε, using the same flat profile as the verified polar annulus. -/
def nativeFlatRadialPlane (ε : ℝ) (z : ℂ) : ℝ := nativeFlatAnnulusProfile (‖z‖/ε)

theorem nativeFlatRadialPlane_zero {ε : ℝ} (hε : 0 < ε) {z : ℂ}
    (hz : ‖z‖ ≤ ε) : nativeFlatRadialPlane ε z = 0 :=
  nativeFlatAnnulusProfile_eq_zero ((div_le_iff₀ hε).mpr (by simpa only [one_mul] using hz))

theorem nativeFlatRadialPlane_one {ε : ℝ} (hε : 0 < ε) {z : ℂ}
    (hz : 2*ε ≤ ‖z‖) : nativeFlatRadialPlane ε z = 1 :=
  nativeFlatAnnulusProfile_eq_one ((le_div_iff₀ hε).mpr hz)

theorem nativeFlatRadialPlane_bounds (ε : ℝ) (z : ℂ) :
    nativeFlatRadialPlane ε z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

/-- In particular there is no norm differentiability assumption at zero:
the actual function is locally zero there. -/
theorem nativeFlatRadialPlane_smooth {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (nativeFlatRadialPlane ε) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hε] with z hz
    exact nativeFlatRadialPlane_zero hε (le_of_lt (by simpa [Metric.mem_ball,dist_zero_right] using hz))
  · exact nativeFlatAnnulusProfile_smooth.contDiffAt.comp z ((contDiffAt_norm ℂ hz).div_const ε)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates 1) M]

/-- The physical radial coordinate, in the standard oriented plane
model. It is used only inside the specified chart source. -/
def nativePlaneChartCoord (p x : M) : ℂ :=
  nativePlaneCoordComplex (chartAt (Coordinates 1) p x)

theorem nativePlaneChartCoord_smooth [IsManifold 𝓘(ℝ,Coordinates 1) ∞ M] (p : M) :
    ContMDiffOn 𝓘(ℝ,Coordinates 1) 𝓘(ℝ,ℂ) ∞ (nativePlaneChartCoord p)
      (chartAt (Coordinates 1) p).source :=
  nativePlaneCoordComplex.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_chart

/-- The literal chart bump, one minus the radial cutoff inside the chart,
and exactly zero outside. Its use below comes with a compact chart core. -/
def nativeFlatRadialChartBump (p : M) (ε : ℝ) (x : M) : ℝ := by
  classical
  exact if x ∈ (chartAt (Coordinates 1) p).source then
    1 - nativeFlatRadialPlane ε (nativePlaneChartCoord p x) else 0

theorem nativeFlatRadialChartBump_in {p x : M} (ε : ℝ)
    (hx : x ∈ (chartAt (Coordinates 1) p).source) :
    nativeFlatRadialChartBump p ε x = 1 - nativeFlatRadialPlane ε (nativePlaneChartCoord p x) := by
  classical
  exact if_pos hx

theorem nativeFlatRadialChartBump_off {p x : M} (ε : ℝ)
    (hx : x ∉ (chartAt (Coordinates 1) p).source) :
    nativeFlatRadialChartBump p ε x = 0 := by
  classical
  exact if_neg hx

theorem nativeFlatRadialChartBump_bounds (p x : M) (ε : ℝ) :
    nativeFlatRadialChartBump p ε x ∈ Icc (0:ℝ) 1 := by
  by_cases h : x ∈ (chartAt (Coordinates 1) p).source
  · rw [nativeFlatRadialChartBump_in ε h]
    obtain ⟨h0,h1⟩ := nativeFlatRadialPlane_bounds ε (nativePlaneChartCoord p x)
    exact ⟨sub_nonneg.mpr h1,sub_le_self _ h0⟩
  · rw [nativeFlatRadialChartBump_off ε h]
    exact ⟨le_rfl,zero_le_one⟩

theorem nativeFlatRadialChartBump_core {p : M} {K : Set M} {ε : ℝ} (hε : 0 < ε)
    (hK : ∀ x ∈ (chartAt (Coordinates 1) p).source,
      ‖nativePlaneChartCoord p x‖ ≤ 2*ε → x ∈ K) {x : M} (hx : x ∉ K) :
    nativeFlatRadialChartBump p ε x = 0 := by
  by_cases h : x ∈ (chartAt (Coordinates 1) p).source
  · rw [nativeFlatRadialChartBump_in ε h, nativeFlatRadialPlane_one hε, sub_self]
    exact le_of_not_ge (fun h' => hx (hK x h h'))
  · exact nativeFlatRadialChartBump_off ε h

theorem nativeFlatRadialChartBump_smooth [IsManifold 𝓘(ℝ,Coordinates 1) ∞ M]
    {p : M} {K : Set M} {ε : ℝ} (hε : 0 < ε)
    (hc : IsClosed K) (hs : K ⊆ (chartAt (Coordinates 1) p).source)
    (hK : ∀ x ∈ (chartAt (Coordinates 1) p).source,
      ‖nativePlaneChartCoord p x‖ ≤ 2*ε → x ∈ K) :
    ContMDiff 𝓘(ℝ,Coordinates 1) 𝓘(ℝ,ℝ) ∞ (nativeFlatRadialChartBump p ε) := by
  intro x
  let e := chartAt (Coordinates 1) p
  by_cases hx : x ∈ e.source
  · have H := (contMDiffOn_const (c := (1:ℝ))).sub
      ((nativeFlatRadialPlane_smooth hε).contMDiff.comp_contMDiffOn (nativePlaneChartCoord_smooth p))
    exact ((H.congr (fun _ hy => nativeFlatRadialChartBump_in ε hy)) x hx).contMDiffAt
      (e.open_source.mem_nhds hx)
  · apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hc.isOpen_compl.mem_nhds (show x ∈ Kᶜ from fun h => hx (hs h))] with y hy
    exact nativeFlatRadialChartBump_core hε hK hy

/-- A compact actual chart core absorbs all small closed model balls.
This is derived from chart topology inside any prescribed open V. -/
theorem nativePlaneCompactChartCore {p : M} (V : Opens M) (hp : p ∈ V)
    (hs : (V : Set M) ⊆ (chartAt (Coordinates 1) p).source)
    (h0 : nativePlaneChartCoord p p = 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ K : Set M, IsCompact K ∧ K ⊆ V ∧
      (∀ x ∈ (chartAt (Coordinates 1) p).source, ‖nativePlaneChartCoord p x‖ ≤ r → x ∈ K) ∧
      (∀ y : Coordinates 1, ‖nativePlaneCoordComplex y‖ ≤ r →
        y ∈ (chartAt (Coordinates 1) p).target ∧ (chartAt (Coordinates 1) p).symm y ∈ K) := by
  let e := chartAt (Coordinates 1) p
  let L := nativePlaneCoordComplex
  let T : Set ℂ := L '' (e '' (V : Set M))
  have hT : IsOpen T := L.toHomeomorph.isOpenMap (e '' (V : Set M))
    (e.isOpen_image_of_subset_source V.isOpen hs)
  have hpT : (0:ℂ) ∈ T := ⟨e p,⟨p,hp,rfl⟩,h0⟩
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds hpT)
  let r := R/2
  have hR' : 0 < r := by dsimp [r]; linarith
  let C := L ⁻¹' Metric.closedBall (0:ℂ) r
  let K := e.symm '' C
  have hCT (y : Coordinates 1) (hy : y ∈ C) : y ∈ e.target ∧ e.symm y ∈ V := by
    have hz : L y ∈ T := hr (by
      change dist (L y) 0 < R
      have hy' : dist (L y) 0 ≤ r := hy
      dsimp [r] at hy'
      linarith)
    obtain ⟨u,⟨x,hx,he⟩,hu⟩ := hz
    have hxy : e x = y := he.trans (L.injective hu)
    exact ⟨hxy ▸ e.map_source (hs hx),by rw [← hxy,e.left_inv (hs hx)]; exact hx⟩
  have hC : IsCompact C := by
    have he : C = L.symm '' Metric.closedBall (0:ℂ) r := by
      ext y
      constructor
      · intro hy
        exact ⟨L y,hy,L.symm_apply_apply y⟩
      · rintro ⟨z,hz,rfl⟩
        change L (L.symm z) ∈ Metric.closedBall (0:ℂ) r
        rwa [L.apply_symm_apply]
    rw [he]
    exact (isCompact_closedBall (0:ℂ) r).image L.symm.continuous
  have hK : IsCompact K := hC.image_of_continuousOn (e.continuousOn_symm.mono fun y hy => (hCT y hy).1)
  refine ⟨r,hR',K,hK,?_,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (hCT y hy).2
  · intro x hx hn
    refine ⟨e x,?_,e.left_inv hx⟩
    simpa [C,Metric.mem_closedBall,dist_zero_right,nativePlaneChartCoord,L,e] using hn
  · intro y hy
    have hyC : y ∈ C := by simpa [C,Metric.mem_closedBall,dist_zero_right,L] using hy
    exact ⟨(hCT y hyC).1,⟨y,hyC,rfl⟩⟩

end CannasHarness.Smooth.NativeCutoffStokes
