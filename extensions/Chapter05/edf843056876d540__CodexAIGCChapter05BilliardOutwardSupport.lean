import CannasHarness.CodexAIGCChapter05BilliardOutwardGraph
import Mathlib.Topology.Order.ProjIcc

set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace Topology
open Set Filter

namespace CannasHarness.Smooth.Ch05Billiard

/-- The exact supporting line condition from §5.2, only at the marked
boundary point and actual unit tangent. -/
def UniqueTangentContact (K : Set Plane) (p a : Plane) : Prop :=
  ∀ t : ℝ, flightRay p a t ∈ frontier K → t = 0

/-- For a compact strictly convex table with a unique tangent-line boundary
contact, no other table point lies on that tangent line, not even an
interior point. A hypothetical point on the line would give a second hit. -/
theorem uniqueTangentContact_noOtherTablePoint
    (K : Set Plane) (hK : IsCompact K) (hcv : StrictConvex ℝ K) (p a : Plane) (ha : ‖a‖ = 1)
    (hp : p ∈ frontier K) (hline : UniqueTangentContact K p a) (q : Plane) (hq : q ∈ K)
    (hzero : outwardDetNormal a (q-p) = 0) : q = p := by
  by_contra hqp
  let d := q-p
  let x := graphTangentCoordinate a d
  have hd : d ≠ 0 := sub_ne_zero.mpr hqp
  have hda : x • a = d := by
    apply graphCoordinates_injective a ha
    · rw [map_smul,graphTangentCoordinate_self a ha,smul_eq_mul,mul_one]
    · rw [map_smul,graphNormalCoordinate_tangent,smul_zero]
      exact hzero.symm
  have hx : x ≠ 0 := fun he ↦ hd (by simpa only [he,zero_smul] using hda.symm)
  have h1 : flightRay p d 1 ∈ K := by
    have hq' : flightRay p d 1 = q := by
      change p + (1:ℝ) • (q-p) = q
      rw [one_smul]
      abel
    rwa [hq']
  obtain ⟨L,hL,hLf,_,_,_⟩ := positiveFlight_unique_boundaryHit K hK.isClosed hK.isBounded
    hcv p d hp hd ⟨1,zero_lt_one,h1⟩
  have hf : flightRay p d L = flightRay p a (L*x) := by
    change p + L • d = p + (L*x) • a
    rw [← hda,smul_smul]
  have hzero' := hline (L*x) (hf ▸ hLf)
  exact (mul_ne_zero hL.ne' hx) hzero'

/-- One genuinely inward mark selects the correct half-plane. The unique
tangent-line contact then forces the entire closed table into that half-plane. -/
theorem outwardSupport_of_uniqueTangentContact
    (K : Set Plane) (hK : IsCompact K) (hcv : StrictConvex ℝ K) (p a : Plane) (ha : ‖a‖ = 1)
    (hp : p ∈ frontier K) (hline : UniqueTangentContact K p a)
    (c : Plane) (hc : c ∈ interior K) (hs : outwardDetNormal a (c-p) < 0) :
    ∀ q ∈ K, outwardDetNormal a (q-p) ≤ 0 := by
  intro q hq
  by_contra! hpos
  let f := outwardDetNormal a
  let r := f (q-p)/(f (q-p)-f (c-p))
  have hdiv : 0 < f (q-p)-f (c-p) := sub_pos.mpr (hs.trans hpos)
  have hr₀ : 0 < r := div_pos hpos hdiv
  have hr₁ : r < 1 := by
    apply (div_lt_iff₀ hdiv).mpr
    rw [one_mul]
    change f (c-p) < 0 at hs
    linarith only [hs]
  let y := AffineMap.lineMap q c r
  have hy : y ∈ interior K := hcv.convex.openSegment_self_interior_subset_interior hq hc
    (lineMap_mem_openSegment ℝ _ _ ⟨hr₀,hr₁⟩)
  have hf : f (y-p) = 0 := by
    have hsplit : y-p = (1-r) • (q-p)+r • (c-p) := by
      change AffineMap.lineMap q c r - p = _
      rw [AffineMap.lineMap_apply_module]
      module
    rw [hsplit,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    dsimp only [r]
    field_simp [hdiv.ne']
    ring
  have heq := uniqueTangentContact_noOtherTablePoint K hK hcv p a ha hp hline y
    (interior_subset hy) hf
  exact (Set.disjoint_left.mp disjoint_interior_frontier hy) (heq.symm ▸ hp)

/-- A graph germ suffices. Clamp the scalar graph to a compact interval only
for the auxiliary global shear; on a smaller neighborhood the signed height
and derivative agree with the original graph. -/
theorem outwardBoundaryChart_of_localFrontierGraph
    (K : Set Plane) (hK : IsClosed K) (hcv : Convex ℝ K) (hInt : (interior K).Nonempty)
    (p a : Plane) (ha : ‖a‖ = 1) (g : ℝ → ℝ)
    (r : ℝ) (hr : 0 < r) (hg : ContinuousOn g (Icc (-r) r))
    (hg₀ : g 0 = 0) (hgD : HasDerivAt g 0 0) (hgraph : FrontierIsGraphAt K p a g)
    (hsupport : ∀ q ∈ K, outwardDetNormal a (q-p) ≤ 0) :
    HasOutwardBoundaryChart K p a := by
  let d : -r ≤ r := le_trans (neg_nonpos.mpr hr.le) hr.le
  let g' : ℝ → ℝ := Set.IccExtend d (fun t : Icc (-r) r ↦ g t.val)
  have heq (x : ℝ) (hx : x ∈ Icc (-r) r) : g' x = g x :=
    Set.IccExtend_of_mem d _ hx
  have hC : Continuous g' := (continuous_IccExtend_iff).mpr hg.restrict
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  have hh₀ : g' 0 = 0 := (heq _ (Ioo_subset_Icc_self h0)).trans hg₀
  have hE : g' =ᶠ[𝓝 (0 : ℝ)] g := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    exact heq t (Ioo_subset_Icc_self ht)
  have hhD := hgD.congr_of_eventuallyEq hE
  have hGraph' : FrontierIsGraphAt K p a g' := by
    obtain ⟨V,hV,hp,hG⟩ := hgraph
    let P := fun q : Plane ↦ graphTangentCoordinate a (q-p)
    have hP : Continuous P := (graphTangentCoordinate a).continuous.comp
      (continuous_id.sub continuous_const)
    have hP0 : P p ∈ Ioo (-r) r := by
      change graphTangentCoordinate a (p-p) ∈ Ioo (-r) r
      rwa [sub_self,map_zero]
    refine ⟨V ∩ P ⁻¹' Ioo (-r) r,hV.inter (isOpen_Ioo.preimage hP),⟨hp,hP0⟩,?_⟩
    intro q hq
    rw [hG q hq.1]
    have hQt := heq (P q) (Ioo_subset_Icc_self hq.2)
    unfold graphSignedHeight
    change _ - g (P q) = 0 ↔ _ - g' (P q) = 0
    rw [hQt]
  exact outwardBoundaryChart_of_frontierGraph K hK hcv hInt p a ha g' hC hh₀ hhD hGraph' hsupport

/-- Assemble the genuine defining chart from local graph data and the
source's unique-tangent condition, with an explicit choice of inward normal side. -/
theorem outwardBoundaryChart_of_localGraph_uniqueTangent
    (K : Set Plane) (hK : IsCompact K) (hcv : StrictConvex ℝ K)
    (p a : Plane) (ha : ‖a‖ = 1) (hp : p ∈ frontier K) (hline : UniqueTangentContact K p a)
    (c : Plane) (hc : c ∈ interior K) (hs : outwardDetNormal a (c-p) < 0)
    (g : ℝ → ℝ) (r : ℝ) (hr : 0 < r) (hg : ContinuousOn g (Icc (-r) r))
    (hg₀ : g 0 = 0) (hgD : HasDerivAt g 0 0) (hgraph : FrontierIsGraphAt K p a g) :
    HasOutwardBoundaryChart K p a :=
  outwardBoundaryChart_of_localFrontierGraph K hK.isClosed hcv.convex ⟨c,hc⟩
    p a ha g r hr hg hg₀ hgD hgraph (outwardSupport_of_uniqueTangentContact K hK hcv p a ha hp hline c hc hs)

end CannasHarness.Smooth.Ch05Billiard
