import CannasHarness.CodexAIGCChapter30NativeRadialChartBump

/-! A single genuine global scalar cutoff simultaneously realizes the
chosen flat radial profile on all specified disjoint plane charts. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Filter TopologicalSpace MeasureTheory Module
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.CompactEuclideanStokes
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeCutoffStokes

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (Coordinates 1) M] [IsManifold 𝓘(ℝ,Coordinates 1) ∞ M]

/-- A verified simultaneous smooth radial family on a finite collection
of normalized charts. A core is a compact subset of its own chart, not
an abstract placeholder for a cutoff identity. -/
structure NativeFlatRadialPacking
    (U : Opens M) (p : ι → M) (V : ι → Opens M) where
  radius : ι → ℝ
  radius_pos : ∀ i, 0 < radius i
  K : ι → Set M
  compact : ∀ i, IsCompact (K i)
  subordinate : ∀ i, K i ⊆ V i
  coord_core : ∀ i (x : M), x ∈ (chartAt (Coordinates 1) (p i)).source →
    ‖nativePlaneChartCoord (p i) x‖ ≤ radius i → x ∈ K i
  coord_image : ∀ i (y : Coordinates 1), ‖nativePlaneCoordComplex y‖ ≤ radius i →
    y ∈ (chartAt (Coordinates 1) (p i)).target ∧ (chartAt (Coordinates 1) (p i)).symm y ∈ K i
  χ : ℝ → M → ℝ
  smooth : ∀ ε, ContMDiff 𝓘(ℝ,Coordinates 1) 𝓘(ℝ,ℝ) ∞ (χ ε)
  support : ∀ ε, tsupport (χ ε) ⊆ U
  bounds : ∀ ε x, χ ε x ∈ Icc (0 : ℝ) 1
  locally_radial : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    0 < ε ∧ (∀ i, 2*ε ≤ radius i) ∧
    (∀ i x, x ∈ V i → χ ε x = nativeFlatRadialPlane ε (nativePlaneChartCoord (p i) x)) ∧
    (∀ x ∉ ⋃ i, K i, χ ε x = 1)
  eventually_one : ∀ x ∈ U, ∀ᶠ ε : ℝ in 𝓝[>] 0, χ ε x = 1

/-- Compatibility is achieved by subtracting the finite sum of the
disjoint compactly supported complementary bumps from one.
The equality with the flat radial profile is simultaneous and exact. -/
theorem nativeFlatRadialPacking_exists
    (U : Opens M) (p : ι → M) (V : ι → Opens M)
    (hU : (U : Set M)ᶜ = range p) (hp : ∀ i, p i ∈ V i)
    (hV : ∀ i, (V i : Set M) ⊆ (chartAt (Coordinates 1) (p i)).source)
    (h0 : ∀ i, nativePlaneChartCoord (p i) (p i) = 0)
    (hD : Pairwise fun i j => Disjoint (V i : Set M) (V j : Set M)) :
    Nonempty (NativeFlatRadialPacking U p V) := by
  classical
  choose r hr K hK hKV hcoord himage using
    fun i => nativePlaneCompactChartCore (V i) (hp i) (hV i) (h0 i)
  let Good (ε : ℝ) := 0 < ε ∧ ∀ i, 2*ε ≤ r i
  let B (i : ι) (ε : ℝ) := nativeFlatRadialChartBump (p i) ε
  let F (ε : ℝ) (x : M) := 1 - ∑ i, B i ε x
  let χ (ε : ℝ) : M → ℝ := if Good ε then F ε else fun _ => 0
  have hG : ∀ᶠ ε : ℝ in 𝓝[>] 0, Good ε := by
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, 2*ε ≤ r i := by
      rw [Filter.eventually_all]
      intro i
      have hi : 0 < r i / 2 := div_pos (hr i) (by norm_num)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hi)] with ε he
      change ε < r i / 2 at he
      linarith
    have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    exact hpos.and hsmall
  have hbzero {ε : ℝ} (he : Good ε) (i : ι) {x : M} (hx : x ∉ K i) : B i ε x = 0 :=
    nativeFlatRadialChartBump_core he.1
      (fun y hy hnorm => hcoord i y hy (hnorm.trans (he.2 i))) hx
  have heq {ε : ℝ} (he : Good ε) (i : ι) (x : M) (hx : x ∈ V i) :
      χ ε x = nativeFlatRadialPlane ε (nativePlaneChartCoord (p i) x) := by
    change (if Good ε then F ε else fun _ => 0) x = _
    rw [if_pos he]
    unfold F
    rw [Finset.sum_eq_single i]
    · rw [show B i ε x = 1 - nativeFlatRadialPlane ε (nativePlaneChartCoord (p i) x)
        from nativeFlatRadialChartBump_in ε (hV i hx)]
      ring
    · intro j _ hji
      exact hbzero he j fun h => Set.disjoint_left.mp (hD hji) (hKV j h) hx
    · simp
  have hoff {ε : ℝ} (he : Good ε) (x : M) (hx : x ∉ ⋃ i, K i) : χ ε x = 1 := by
    change (if Good ε then F ε else fun _ => 0) x = _
    rw [if_pos he]
    have hz : (∑ i, B i ε x) = 0 :=
      Finset.sum_eq_zero fun i _ => hbzero he i (fun h => hx (mem_iUnion.mpr ⟨i,h⟩))
    simp [F,hz]
  refine ⟨⟨r,hr,K,hK,hKV,hcoord,himage,χ,?_,?_,?_,?_,?_⟩⟩
  · intro ε
    by_cases he : Good ε
    · change ContMDiff _ _ _ (if Good ε then F ε else fun _ => 0)
      rw [if_pos he]
      exact (contMDiff_const (c := (1:ℝ))).sub
        (contMDiff_finsetSum fun i _ => nativeFlatRadialChartBump_smooth he.1
          (hK i).isClosed ((hKV i).trans (hV i))
          (fun y hy hnorm => hcoord i y hy (hnorm.trans (he.2 i))))
    · simp only [χ,if_neg he]
      exact contMDiff_const
  · intro ε x hx
    by_contra hxU
    have hxR : x ∈ range p := hU ▸ hxU
    obtain ⟨i,rfl⟩ := hxR
    by_cases he : Good ε
    · let e := chartAt (Coordinates 1) (p i)
      let N : Set M := (V i : Set M) ∩ {x | ‖nativePlaneChartCoord (p i) x‖ < ε}
      have hopen : IsOpen N :=
        ((continuous_norm.comp_continuousOn (nativePlaneChartCoord_smooth (p i)).continuousOn).mono
          (hV i)).isOpen_inter_preimage (V i).isOpen isOpen_Iio
      have hpN : p i ∈ N := by
        refine ⟨hp i,?_⟩
        change ‖nativePlaneChartCoord (p i) (p i)‖ < ε
        rw [h0 i,norm_zero]
        exact he.1
      have hsupp : Function.support (χ ε) ⊆ Nᶜ := by
        intro y hy hyN
        exact hy ((heq he i y hyN.1).trans (nativeFlatRadialPlane_zero he.1 hyN.2.le))
      exact (closure_minimal hsupp hopen.isClosed_compl hx) hpN
    · have hz : χ ε = 0 := by rw [show χ ε = (if Good ε then F ε else fun _ => 0) from rfl, if_neg he]; rfl
      simp [hz] at hx
  · intro ε x
    by_cases he : Good ε
    · by_cases hx : x ∈ ⋃ i, V i
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        rw [heq he i x hi]
        exact nativeFlatRadialPlane_bounds ε _
      · have hx' : x ∉ ⋃ i, K i := fun h => by
          obtain ⟨i,hi⟩ := mem_iUnion.mp h
          exact hx (mem_iUnion.mpr ⟨i,hKV i hi⟩)
        rw [hoff he x hx']
        exact ⟨zero_le_one,le_rfl⟩
    · simp [χ,if_neg he]
  · filter_upwards [hG] with ε he
    exact ⟨he.1,he.2,heq he,hoff he⟩
  · intro x hx
    have hxp (i : ι) : x ≠ p i := by
      intro h
      have hp' : p i ∈ (U : Set M)ᶜ := hU.symm ▸ (mem_range_self i)
      exact hp' (show p i ∈ (U : Set M) from h ▸ hx)
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, B i ε x = 0 := by
      rw [Filter.eventually_all]
      intro i
      let e := chartAt (Coordinates 1) (p i)
      by_cases hxE : x ∈ e.source
      · have hne : nativePlaneChartCoord (p i) x ≠ 0 := by
          intro he
          apply hxp i
          apply e.injOn hxE (mem_chart_source (Coordinates 1) (p i))
          exact nativePlaneCoordComplex.injective (he.trans (h0 i).symm)
        have hn : 0 < ‖nativePlaneChartCoord (p i) x‖ / 2 :=
          div_pos (norm_pos_iff.mpr hne) (by norm_num)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hn)] with ε he hle
        change ε < ‖nativePlaneChartCoord (p i) x‖ / 2 at hle
        change nativeFlatRadialChartBump (p i) ε x = 0
        rw [nativeFlatRadialChartBump_in ε hxE, nativeFlatRadialPlane_one he (by linarith),sub_self]
      · exact Eventually.of_forall fun ε => nativeFlatRadialChartBump_off ε hxE
    filter_upwards [hG,hsmall] with ε he hz
    change (if Good ε then F ε else fun _ => 0) x = _
    rw [if_pos he]
    have hsum : (∑ i, B i ε x) = 0 := Finset.sum_eq_zero fun i _ => hz i
    simp [F,hsum]

end CannasHarness.Smooth.NativeCutoffStokes
