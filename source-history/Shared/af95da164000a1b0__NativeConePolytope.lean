import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open Set Filter Topology
namespace CannasHarness.NativeConePolytope

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [TopologicalSpace X] in
/-- An extreme image point in a translated cone chart is its center.
Two nearby positive radial rescalings would otherwise bracket it. -/
theorem extreme_eq_center_of_cone_patch {f : X → E} {U : Set X} {N C : Set E}
    (hN : IsOpen N) (c : E)
    (hscale : ∀ (t : ℝ), 0 ≤ t → ∀ v ∈ C, t • v ∈ C)
    (hg : ∀ v ∈ N, c + v ∈ f '' U ↔ v ∈ C)
    {x : X} (hx : x ∈ U) (hxN : f x - c ∈ N)
    (hxext : f x ∈ (range f).extremePoints ℝ) : f x = c := by
  by_contra hxc
  let v := f x - c
  have hvc : c + v = f x := by dsimp [v]; abel
  have hv : v ∈ C := (hg v hxN).1 (hvc.symm ▸ (mem_image_of_mem f hx))
  have ha : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (1 + t) • v ∈ N := by
    have hc : Continuous (fun t : ℝ => (1 + t) • v) :=
      (continuous_const.add continuous_id).smul continuous_const
    apply hc.continuousAt
    simpa only [add_zero,one_smul] using hN.mem_nhds hxN
  have hb : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (1 - t) • v ∈ N := by
    have hc : Continuous (fun t : ℝ => (1 - t) • v) :=
      (continuous_const.sub continuous_id).smul continuous_const
    apply hc.continuousAt
    simpa only [sub_zero,one_smul] using hN.mem_nhds hxN
  have ht1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t < 1 := Iio_mem_nhds zero_lt_one
  have htp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hit := ((ha.and (hb.and ht1)).filter_mono nhdsWithin_le_nhds).and htp
  obtain ⟨t,⟨htN₁,htN₂,htlt⟩,htpos⟩ := hit.exists
  let p := c + (1 + t) • v
  let q := c + (1 - t) • v
  have hp : p ∈ range f := image_subset_range f U
    ((hg _ htN₁).2 (hscale _ (by linarith) _ hv))
  have hq : q ∈ range f := image_subset_range f U
    ((hg _ htN₂).2 (hscale _ (by linarith) _ hv))
  have hs : f x ∈ openSegment ℝ p q := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    dsimp [p,q]
    rw [smul_add,smul_add,smul_smul,smul_smul]
    calc
      ((1 / 2 : ℝ) • c + ((1 / 2 : ℝ) * (1 + t)) • v) +
          ((1 / 2 : ℝ) • c + ((1 / 2 : ℝ) * (1 - t)) • v) =
          ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • c) +
            (((1 / 2 : ℝ) * (1 + t)) • v + ((1 / 2 : ℝ) * (1 - t)) • v) := by abel
      _ = f x := by
        rw [← add_smul,← add_smul]
        have h₁ : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
        have h₂ : (1 / 2 : ℝ) * (1 + t) + (1 / 2 : ℝ) * (1 - t) = 1 := by ring
        rw [h₁,h₂,one_smul,one_smul,hvc]
  have he := (mem_extremePoints_iff_left.mp hxext).2 p hp q hq hs
  have hh : c + (1 + t) • v = c + v := he.trans hvc.symm
  have htz : t • v = 0 := by
    have hm := add_left_cancel hh
    rw [add_smul,one_smul] at hm
    exact add_left_cancel (hm.trans (add_zero v).symm)
  exact hxc (sub_eq_zero.mp ((smul_eq_zero.mp htz).resolve_left htpos.ne'))

/-- A compact source admits finitely many actual chosen centers containing
all extreme points of the image. No convexity assumption is needed here. -/
theorem exists_finite_centers_cover_extreme [CompactSpace X] {f : X → E} (hf : Continuous f)
    (C : X → Set E)
    (hscale : ∀ x (t : ℝ), 0 ≤ t → ∀ v ∈ C x, t • v ∈ C x)
    (hg : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ᶠ v in 𝓝 (0 : E), f x + v ∈ f '' U ↔ v ∈ C x) :
    ∃ A : Set E, A.Finite ∧ A ⊆ range f ∧ (range f).extremePoints ℝ ⊆ A := by
  classical
  choose U hU hxU hG using hg
  have hN (x : X) : ∃ N : Set E, IsOpen N ∧ (0 : E) ∈ N ∧
      ∀ v ∈ N, f x + v ∈ f '' U x ↔ v ∈ C x := by
    obtain ⟨N,hsub,hNo,hN0⟩ := mem_nhds_iff.mp (hG x)
    exact ⟨N,hNo,hN0,fun _ hv => hsub hv⟩
  choose N hNo hN0 hNExact using hN
  let W (x : X) : Set X := U x ∩ (fun y => f y - f x) ⁻¹' N x
  have hWo (x : X) : IsOpen (W x) :=
    (hU x).inter ((hNo x).preimage (hf.sub continuous_const))
  have hxW (x : X) : x ∈ W x := ⟨hxU x,by simpa [W] using hN0 x⟩
  have hcov : (univ : Set X) ⊆ ⋃ x, W x := fun x _ => mem_iUnion.mpr ⟨x,hxW x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover W hWo hcov
  refine ⟨f '' (s : Set X),s.finite_toSet.image f,image_subset_range f _,?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := extremePoints_subset hy
  obtain ⟨a,ha,hax⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨a,ha,(extreme_eq_center_of_cone_patch (hNo a) (f a) (hscale a)
    (hNExact a) hax.1 hax.2 hy).symm⟩

/-- The convex compact image is the convex hull of the finite chosen
centers. This is the real polytope assertion, not rationality. -/
theorem finite_convexHull_range_of_cone_patches [CompactSpace X] [FiniteDimensional ℝ E]
    {f : X → E} (hf : Continuous f) (hconv : Convex ℝ (range f))
    (C : X → Set E)
    (hscale : ∀ x (t : ℝ), 0 ≤ t → ∀ v ∈ C x, t • v ∈ C x)
    (hg : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ᶠ v in 𝓝 (0 : E), f x + v ∈ f '' U ↔ v ∈ C x) :
    ∃ A : Set E, A.Finite ∧ A ⊆ range f ∧ convexHull ℝ A = range f := by
  obtain ⟨A,hAf,hAs,hAe⟩ := exists_finite_centers_cover_extreme hf C hscale hg
  refine ⟨A,hAf,hAs,le_antisymm (convexHull_min hAs hconv) ?_⟩
  rw [← closure_convexHull_extremePoints (isCompact_range hf) hconv]
  exact closure_minimal (convexHull_mono hAe) (hAf.isCompact_convexHull ℝ).isClosed

end CannasHarness.NativeConePolytope
