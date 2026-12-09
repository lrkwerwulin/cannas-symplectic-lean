import CannasHarness.CodexAIGCChapter05BilliardOutwardCoordinates
import Mathlib.Analysis.Convex.Topology

set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace Topology
open Set Filter

namespace CannasHarness.Smooth.Ch05Billiard

/-- A local transverse graph description of the actual frontier, recording
both inclusions. No claim about which side belongs to the table is assumed. -/
def FrontierIsGraphAt (K : Set Plane) (p a : Plane) (g : ℝ → ℝ) : Prop :=
  ∃ V : Set Plane, IsOpen V ∧ p ∈ V ∧
    ∀ q ∈ V, (q ∈ frontier K ↔ graphSignedHeight p a g q = 0)

theorem support_strict_on_interior
    (K : Set Plane) (p a : Plane) (ha : ‖a‖ = 1)
    (hsupport : ∀ q ∈ K, outwardDetNormal a (q-p) ≤ 0) (q : Plane)
    (hq : q ∈ interior K) : outwardDetNormal a (q-p) < 0 := by
  have hle := hsupport q (interior_subset hq)
  rcases hle.eq_or_lt with heq | hlt
  · exfalso
    let n := graphNormalVector a
    have he : flightRay q n (0 : ℝ) ∈ interior K := by simpa [flightRay] using hq
    have hN : ∀ᶠ t in 𝓝[>] (0 : ℝ), flightRay q n t ∈ interior K :=
      mem_nhdsWithin_of_mem_nhds
        ((isOpen_interior.preimage (continuous_flightRay q n)).mem_nhds he)
    have hP : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t,htI,ht⟩ := (hN.and hP).exists
    have htK := hsupport (flightRay q n t) (interior_subset htI)
    have hsum : flightRay q n t-p = (q-p)+t • n := by unfold flightRay; abel
    rw [hsum,map_add,heq,zero_add,map_smul,graphNormalCoordinate_normal a ha,smul_eq_mul,mul_one] at htK
    exact (not_lt_of_ge htK) ht
  · exact hlt

theorem preconnected_preimage_graphHomeomorph (e : Plane ≃ₜ ℝ × ℝ) (W : Set (ℝ × ℝ))
    (hW : IsPreconnected W) : IsPreconnected (e ⁻¹' W) := by
  have he : e ⁻¹' W = e.symm '' W := by
    ext q
    constructor
    · intro hq
      exact ⟨e q,hq,e.symm_apply_apply q⟩
    · rintro ⟨x,hx,rfl⟩
      change e (e.symm x) ∈ W
      rwa [e.apply_symm_apply]
  rw [he]
  exact hW.image _ e.symm.continuous.continuousOn

/-- The normalized signed-height chart really defines the table by its
nonpositive side. The supporting half-plane supplies the outward witness;
convexity and nonempty interior supply an inward witness. Local uniqueness
of the frontier graph then separates the two connected half-rectangles. -/
theorem outwardBoundaryChart_of_frontierGraph
    (K : Set Plane) (hK : IsClosed K) (hcv : Convex ℝ K) (hInt : (interior K).Nonempty)
    (p a : Plane) (ha : ‖a‖ = 1) (g : ℝ → ℝ) (hg : Continuous g) (hg₀ : g 0 = 0)
    (hgD : HasDerivAt g 0 0) (hgraph : FrontierIsGraphAt K p a g)
    (hsupport : ∀ q ∈ K, outwardDetNormal a (q-p) ≤ 0) :
    HasOutwardBoundaryChart K p a := by
  let e := graphShearHomeomorph p a g ha hg
  let φ := graphSignedHeight p a g
  have hφ₀ : φ p = 0 := graphSignedHeight_base p a g hg₀
  have hφD : HasFDerivAt φ (outwardDetNormal a) p := graphSignedHeight_hasFDerivAt p a g hgD
  have hφC : Continuous φ := graphSignedHeight_continuous p a g hg
  obtain ⟨V,hV,hpV,hGraph⟩ := hgraph
  have hpF : p ∈ frontier K := (hGraph p hpV).mpr hφ₀
  have hpK : p ∈ K := hK.closure_eq ▸ frontier_subset_closure hpF
  have hp0 : e p = (0,0) := graphShearHomeomorph_base p a g ha hg hg₀
  have hV' : IsOpen (e.symm ⁻¹' V) := hV.preimage e.symm.continuous
  have h0V' : (0,0) ∈ e.symm ⁻¹' V := by
    change e.symm (0,0) ∈ V
    rwa [← hp0,e.symm_apply_apply]
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hV' (0,0) h0V'
  have hR : Ioo (-r) r ×ˢ Ioo (-r) r ⊆ e.symm ⁻¹' V := by
    simpa only [← ball_prod_same,Real.ball_eq_Ioo,zero_sub,zero_add] using hball
  let B := Ioo (-r) r
  let U := e ⁻¹' (B ×ˢ B)
  let Down := e ⁻¹' (B ×ˢ Ioo (-r) 0)
  let Up := e ⁻¹' (B ×ˢ Ioo 0 r)
  have hU : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).preimage e.continuous
  have h0B : (0 : ℝ) ∈ B := ⟨neg_lt_zero.mpr hr,hr⟩
  have hpU : p ∈ U := by change e p ∈ B ×ˢ B; rw [hp0]; exact ⟨h0B,h0B⟩
  have hUV : U ⊆ V := by
    intro q hq
    have h := hR hq
    change e.symm (e q) ∈ V at h
    simpa only [e.symm_apply_apply] using h
  have hDown : Down ⊆ U := fun q hq ↦ ⟨hq.1,hq.2.1,hq.2.2.trans hr⟩
  have hUp : Up ⊆ U := fun q hq ↦ ⟨hq.1,(neg_lt_zero.mpr hr).trans hq.2.1,hq.2.2⟩
  have hBoundary (s : Set Plane) (hsub : s ⊆ U) (hno : ∀ q ∈ s, φ q ≠ 0) :
      s ⊆ interior K ∪ interior Kᶜ := by
    intro q hq
    rw [← compl_frontier_eq_union_interior]
    exact fun hqf ↦ hno q hq ((hGraph q (hUV (hsub hq))).mp hqf)
  have hDcov : Down ⊆ interior K ∪ interior Kᶜ :=
    hBoundary Down hDown (fun _ hq ↦ hq.2.2.ne)
  have hUcov : Up ⊆ interior K ∪ interior Kᶜ :=
    hBoundary Up hUp (fun _ hq ↦ hq.2.1.ne')
  have hDconn : IsPreconnected Down :=
    preconnected_preimage_graphHomeomorph e _ (isPreconnected_Ioo.prod isPreconnected_Ioo)
  have hUconn : IsPreconnected Up :=
    preconnected_preimage_graphHomeomorph e _ (isPreconnected_Ioo.prod isPreconnected_Ioo)
  have hdisj : Disjoint (interior K) (interior Kᶜ) := by
    apply Set.disjoint_left.mpr
    intro q hq hq'
    exact interior_subset hq' (interior_subset hq)
  obtain ⟨c,hc⟩ := hInt
  have hstrict : outwardDetNormal a (c-p) < 0 := support_strict_on_interior K p a ha hsupport c hc
  have hf₀ : flightRay p (c-p) (0 : ℝ) = p := by simp [flightRay]
  have hN : ∀ᶠ t in 𝓝[>] (0 : ℝ), flightRay p (c-p) t ∈ U :=
    mem_nhdsWithin_of_mem_nhds
      ((hU.preimage (continuous_flightRay p (c-p))).mem_nhds
        (show flightRay p (c-p) 0 ∈ U by rwa [hf₀]))
  have hφN := eventually_flight_negative (fun t ↦ φ (flightRay p (c-p) t))
    (outwardDetNormal a (c-p)) (hasDerivAt_boundaryFlight p (c-p) φ _ hφD)
    (show φ (flightRay p (c-p) 0) = 0 by rw [hf₀,hφ₀]) hstrict
  have ht₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  have ht₀ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hUray,hDN,ht0,ht1⟩ := (hN.and (hφN.and (ht₀.and ht₁))).exists
  have hLine : flightRay p (c-p) t = AffineMap.lineMap p c t := by
    rw [flightRay,AffineMap.lineMap_apply_module]
    module
  have hIr : flightRay p (c-p) t ∈ interior K := by
    rw [hLine]
    exact hcv.openSegment_self_interior_subset_interior hpK hc
      (lineMap_mem_openSegment ℝ _ _ ⟨ht0,ht1⟩)
  have hDmeet : (Down ∩ interior K).Nonempty :=
    ⟨_,⟨hUray.1,hUray.2.1,hDN⟩,hIr⟩
  let b := e.symm (0,r/2)
  have hEb : e b = (0,r/2) := e.apply_symm_apply _
  have hbUp : b ∈ Up := by
    change e b ∈ B ×ˢ Ioo 0 r
    rw [hEb]
    exact ⟨h0B,by constructor <;> linarith⟩
  have hbN : outwardDetNormal a (b-p) = r/2 := by
    have hsub : b-p = (0:ℝ) • a + (r/2) • graphNormalVector a := by
      change graphShearInv p a g (0,r/2) - p = _
      unfold graphShearInv
      simp only [hg₀,add_zero]
      abel
    rw [hsub,graphNormalCoordinate_linearPair a ha]
  have hKU : b ∉ K := fun h ↦ by
    have hh := hsupport b h
    rw [hbN] at hh
    linarith
  have hUmeet : (Up ∩ interior Kᶜ).Nonempty :=
    ⟨b,hbUp,by rw [hK.isOpen_compl.interior_eq]; exact hKU⟩
  have hDside := hDconn.subset_left_of_subset_union isOpen_interior isOpen_interior hdisj hDcov hDmeet
  have hUside := hUconn.subset_right_of_subset_union isOpen_interior isOpen_interior hdisj hUcov hUmeet
  refine ⟨U,φ,1,hU,hpU,hφC.continuousOn,hφ₀,zero_lt_one,by simpa only [one_smul] using hφD,?_⟩
  intro q hq
  constructor
  · intro hqK
    by_contra! hpos
    have hqUp : q ∈ Up := ⟨hq.1,hpos,hq.2.2⟩
    exact (interior_subset (hUside hqUp)) hqK
  · intro hle
    rcases hle.eq_or_lt with heq | hlt
    · exact hK.closure_eq ▸ frontier_subset_closure ((hGraph q (hUV hq)).mpr heq)
    · exact interior_subset (hDside ⟨hq.1,hq.2.1,hlt⟩)

end CannasHarness.Smooth.Ch05Billiard
