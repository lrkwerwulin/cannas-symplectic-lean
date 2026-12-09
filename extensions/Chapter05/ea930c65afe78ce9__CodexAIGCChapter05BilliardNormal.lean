import CannasHarness.CodexAIGCChapter05BilliardRay
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace Topology
open Set Filter

namespace CannasHarness.Smooth.Ch05Billiard

def outwardDetNormal (a : Plane) : Plane →L[ℝ] ℝ :=
  a 1 • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ) -
    a 0 • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ)

@[simp] theorem outwardDetNormal_apply (a v : Plane) :
    outwardDetNormal a v = chordDet v a := by
  simp [outwardDetNormal,chordDet]
  ring

theorem exists_pos_outwardDetNormal (a : Plane) (ha : a ≠ 0) :
    ∃ v : Plane, 0 < outwardDetNormal a v := by
  let r : Plane := WithLp.toLp 2 ![a 1,-a 0]
  refine ⟨r,?_⟩
  have hm : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply ha
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  rw [outwardDetNormal_apply]
  change 0 < (a 1) * (a 1) - (-a 0) * (a 0)
  rcases hm with h0|h1
  · nlinarith [sq_pos_of_ne_zero h0,sq_nonneg (a 1)]
  · nlinarith [sq_pos_of_ne_zero h1,sq_nonneg (a 0)]

/-- An oriented local defining chart for the actual table: locally the table
is its nonpositive side, and the boundary derivative is a positive multiple
of the signed normal associated to the marked tangent. -/
def HasOutwardBoundaryChart (K : Set Plane) (p a : Plane) : Prop :=
  ∃ (U : Set Plane) (φ : Plane → ℝ) (c : ℝ), IsOpen U ∧ p ∈ U ∧
    ContinuousOn φ U ∧ φ p = 0 ∧ 0 < c ∧ HasFDerivAt φ (c • outwardDetNormal a) p ∧
    ∀ q ∈ U, (q ∈ K ↔ φ q ≤ 0)

theorem hasDerivAt_flightRay_zero (p u : Plane) :
    HasDerivAt (flightRay p u) u 0 := by
  have hh : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
  exact hh.const_add p

theorem hasDerivAt_boundaryFlight (p u : Plane) (φ : Plane → ℝ)
    (ℓ : Plane →L[ℝ] ℝ) (hd : HasFDerivAt φ ℓ p) :
    HasDerivAt (fun t : ℝ ↦ φ (flightRay p u t)) (ℓ u) 0 := by
  have he : flightRay p u 0 = p := by simp [flightRay]
  exact hd.comp_hasDerivAt_of_eq 0 (hasDerivAt_flightRay_zero p u) he.symm

theorem eventually_flight_negative (f : ℝ → ℝ) (a : ℝ) (hf : HasDerivAt f a 0)
    (hf₀ : f 0 = 0) (ha : a < 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < 0 := by
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope f 0 t < 0 := hs.eventually_lt tendsto_const_nhds ha
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [ht,hp] with t ht hp
  have ht' : f t / t < 0 := by simpa [slope_def_field,hf₀] using ht
  exact (div_neg_iff.mp ht').resolve_left (fun h ↦ not_lt_of_ge hp.le h.2) |>.1

theorem eventually_flight_positive (f : ℝ → ℝ) (a : ℝ) (hf : HasDerivAt f a 0)
    (hf₀ : f 0 = 0) (ha : 0 < a) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
  have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), -f t < 0 :=
    eventually_flight_negative (-f) (-a) hf.neg (by simp [hf₀]) (neg_neg_of_pos ha)
  filter_upwards [hn] with t ht using neg_neg_iff_pos.mp ht

/-- A genuinely inward velocity enters the actual interior for all sufficiently
short positive times, as follows from the signed defining-function derivative. -/
theorem inwardBoundaryFlight_eventually_interior
    (K : Set Plane) (p a u : Plane) (hp : HasOutwardBoundaryChart K p a)
    (hu : chordDet u a < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), flightRay p u t ∈ interior K := by
  obtain ⟨U,φ,c,hU,hpU,hφ,hφ₀,hc,hd,hside⟩ := hp
  have h0 : flightRay p u 0 = p := by simp [flightRay]
  have hder := hasDerivAt_boundaryFlight p u φ _ hd
  have hneg : (c • outwardDetNormal a) u < 0 := by
    simp only [smul_apply,outwardDetNormal_apply,smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc hu
  have hφt := eventually_flight_negative _ _ hder (h0.symm ▸ hφ₀) hneg
  have hUt : ∀ᶠ t in 𝓝[>] (0 : ℝ), flightRay p u t ∈ U :=
    mem_nhdsWithin_of_mem_nhds ((hU.preimage (continuous_flightRay p u)).mem_nhds
      (show flightRay p u 0 ∈ U by rw [h0]; exact hpU))
  filter_upwards [hUt,hφt] with t hUt hφt
  apply mem_interior_iff_mem_nhds.mpr
  have hφcont : ContinuousAt φ (flightRay p u t) := (hφ _ hUt).continuousAt (hU.mem_nhds hUt)
  have hnego : ∀ᶠ q in 𝓝 (flightRay p u t), φ q < 0 :=
    hφcont.eventually_lt continuousAt_const hφt
  filter_upwards [hU.mem_nhds hUt,hnego] with q hq hqφ
  exact (hside q hq).mpr hqφ.le

/-- Convexity turns the outward derivative of a local defining chart into a
global supporting normal inequality. -/
theorem boundaryChart_supports
    (K : Set Plane) (hcv : Convex ℝ K) (p a : Plane) (hp : p ∈ K)
    (hchart : HasOutwardBoundaryChart K p a) (q : Plane) (hq : q ∈ K) :
    chordDet (q-p) a ≤ 0 := by
  by_contra! hg
  obtain ⟨U,φ,c,hU,hpU,_,hφ₀,hc,hd,hside⟩ := hchart
  have h0 : flightRay p (q-p) 0 = p := by simp [flightRay]
  have hder := hasDerivAt_boundaryFlight p (q-p) φ _ hd
  have hpos : (c • outwardDetNormal a) (q-p) > 0 := by
    simp only [smul_apply,outwardDetNormal_apply,smul_eq_mul]
    exact mul_pos hc hg
  have hφt := eventually_flight_positive _ _ hder (h0.symm ▸ hφ₀) hpos
  have hUt : ∀ᶠ t in 𝓝[>] (0 : ℝ), flightRay p (q-p) t ∈ U :=
    mem_nhdsWithin_of_mem_nhds ((hU.preimage (continuous_flightRay p (q-p))).mem_nhds
      (show flightRay p (q-p) 0 ∈ U by rw [h0]; exact hpU))
  have htz : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have ht1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨t,htU,htφ,ht0,ht1⟩ := (hUt.and (hφt.and (htz.and ht1))).exists
  have heq : flightRay p (q-p) t = AffineMap.lineMap p q t := by
    rw [flightRay,AffineMap.lineMap_apply_module]
    module
  have htK : flightRay p (q-p) t ∈ K := by
    rw [heq]
    exact hcv.segment_subset hp hq (lineMap_mem_segment ℝ _ _ ⟨ht0.le,ht1.le⟩)
  exact not_lt_of_ge ((hside _ htU).mp htK) htφ

/-- Strict convexity and a nonzero marked tangent make the support inequality
strict at every other point of the table. -/
theorem boundaryChart_strictChordNormal
    (K : Set Plane) (hcv : StrictConvex ℝ K) (p a : Plane) (hp : p ∈ K) (ha : a ≠ 0)
    (hchart : HasOutwardBoundaryChart K p a) (q : Plane) (hq : q ∈ K) (hpq : p ≠ q) :
    chordDet (q-p) a < 0 := by
  have hle := boundaryChart_supports K hcv.convex p a hp hchart q hq
  rcases hle.eq_or_lt with hzero | hlt
  · exfalso
    let m := AffineMap.lineMap p q (1/2 : ℝ)
    have hm : m ∈ interior K := hcv.openSegment_subset hp hq hpq
      (lineMap_mem_openSegment ℝ _ _ ⟨by norm_num,by norm_num⟩)
    let ell := outwardDetNormal a
    have hz : ell (q-p) = 0 := by simpa [ell] using hzero
    have hM : ell (m-p) = 0 := by
      have he : m-p = (1/2 : ℝ) • (q-p) := by
        change AffineMap.lineMap p q (1/2 : ℝ) - p = _
        rw [AffineMap.lineMap_apply_module]
        module
      rw [he,map_smul,hz,smul_zero]
    obtain ⟨v,hv⟩ := exists_pos_outwardDetNormal a ha
    have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), flightRay m v t ∈ interior K :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_interior.preimage (continuous_flightRay m v)).mem_nhds
        (show flightRay m v 0 ∈ interior K by simpa [flightRay] using hm))
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,hint⟩ := (hpos.and hn).exists
    have hS := boundaryChart_supports K hcv.convex p a hp hchart _ (interior_subset hint)
    rw [← outwardDetNormal_apply] at hS
    change ell (flightRay m v t-p) ≤ 0 at hS
    have he : flightRay m v t-p = (m-p)+t • v := by unfold flightRay; abel
    rw [he,map_add,map_smul,hM,zero_add,smul_eq_mul] at hS
    exact (not_lt_of_ge hS) (mul_pos ht hv)
  · exact hlt

end CannasHarness.Smooth.Ch05Billiard
