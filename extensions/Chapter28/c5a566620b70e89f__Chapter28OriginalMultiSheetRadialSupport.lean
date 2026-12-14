import CannasHarness.Chapter28OriginalOrbitFiniteConeLocalization
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28OriginalMultiSheetRadialSupport
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart
open CannasHarness.Chapter28OriginalOrbitFiniteConeLocalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Literal positive-step directions of the actual image at q₀;
this denotes a radial cone, not its closure or a differential range. -/
def originalMomentPositiveRadial (P : Set E) (q₀ : E) : Set E :=
  {d | ∃ t : ℝ, 0 < t ∧ q₀ + t • d ∈ P}

theorem originalMomentPositiveRadial_support_iff (P : Set E) (q₀ : E) (ℓ : E →L[ℝ] ℝ) :
    (∀ y ∈ P, ℓ (y - q₀) ≤ 0) ↔ ∀ d ∈ originalMomentPositiveRadial P q₀, ℓ d ≤ 0 := by
  constructor
  · intro h d hd
    obtain ⟨t,ht,hm⟩ := hd
    have he := h _ hm
    rw [add_sub_cancel_left,map_smul,smul_eq_mul] at he
    by_contra hn
    exact (not_lt_of_ge he) (mul_pos ht (lt_of_not_ge hn))
  · intro h y hy
    apply h
    refine ⟨1,zero_lt_one,?_⟩
    rwa [one_smul,← add_sub_assoc,add_sub_cancel_left]

theorem exists_small_positive_ray_time (d : E) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t • d ∈ Metric.ball 0 ε := by
  let g : ℝ → E := fun t => t • d
  have hg : Continuous g := continuous_id.smul continuous_const
  let V : Set ℝ := Iio 1 ∩ g ⁻¹' Metric.ball 0 ε
  have hV : IsOpen V := isOpen_Iio.inter (Metric.isOpen_ball.preimage hg)
  have h0 : (0 : ℝ) ∈ V := by
    refine ⟨mem_Iio.mpr (zero_lt_one : (0 : ℝ) < 1),?_⟩
    change (0 : ℝ) • d ∈ Metric.ball 0 ε
    rw [zero_smul]
    exact Metric.mem_ball_self hε
  obtain ⟨δ,hδ,hδV⟩ := Metric.isOpen_iff.mp hV 0 h0
  have ht : 0 < δ/2 := by positivity
  have hB : δ/2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    linarith
  exact ⟨δ/2,ht,(hδV hB).1,(hδV hB).2⟩

/-- With an attained center and a convex global target, the finite
germ equality gives the *entire* true radial cone. No single-sheet
or preconnected-fibre statement is used here. -/
theorem originalMomentPositiveRadial_iff_localConeUnion {ι : Type*}
    (P : Set E) (q₀ : E) (hq₀ : q₀ ∈ P) (hP : Convex ℝ P)
    (C : ι → Set E)
    (hs : ∀ i, ∀ ⦃d : E⦄, d ∈ C i → ∀ ⦃t : ℝ⦄, 0 < t → t • d ∈ C i)
    (ε : ℝ) (hε : 0 < ε)
    (hLocal : ∀ d ∈ Metric.ball 0 ε, (q₀+d ∈ P ↔ ∃ i, d ∈ C i))
    (d : E) :
    d ∈ originalMomentPositiveRadial P q₀ ↔ ∃ i, d ∈ C i := by
  constructor
  · rintro ⟨t,ht,htd⟩
    obtain ⟨s,hs₀,hs₁,hBall⟩ := exists_small_positive_ray_time (t • d) ε hε
    have hp : q₀+s • (t • d) ∈ P := hP.add_smul_mem hq₀ htd ⟨hs₀.le,hs₁.le⟩
    obtain ⟨i,hi⟩ := (hLocal _ hBall).mp hp
    have hinv := hs i hi (inv_pos.mpr (mul_pos hs₀ ht))
    rw [smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ (mul_pos hs₀ ht).ne',one_smul] at hinv
    exact ⟨i,hinv⟩
  · rintro ⟨i,hi⟩
    obtain ⟨t,ht,_,hBall⟩ := exists_small_positive_ray_time d ε hε
    exact ⟨t,ht,(hLocal _ hBall).mpr ⟨i,hs i hi ht⟩⟩

section OriginalCarrier
variable {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M] [CompactSpace M]
variable (μ : M → E) (hInv : ∀ g : G, ∀ x : M, μ (g • x) = μ x)
variable (q₀ : E)
local notation "f" => originalOrbitMomentReadout μ hInv
local notation "L" => OriginalOrbitExactCenter f q₀

/-- This statement uses the literal fibre of the actual original
quotient moment. Its indices are native orbit classes over q₀ on M,
and it assumes the true local charts are supplied there. The global
radial cone is their union; extra sheets may have distinct cones. -/
theorem exists_originalMomentFiniteRadialSheets (hμ : Continuous μ)
    (hq₀ : q₀ ∈ range μ) (hP : Convex ℝ (range μ))
    (w : (x : L) → OriginalOrbitCenteredConeChart f x.val) :
    ∃ s : Finset L, (∀ x : L, x ∈ s) ∧
      ∀ d : E, d ∈ originalMomentPositiveRadial (range μ) q₀ ↔ ∃ i : s, d ∈ (w i.val).cone := by
  have hr := originalOrbitMomentReadout_range μ hInv
  obtain ⟨s,hAll,ε,hε,hLocal⟩ := exists_actualFiniteOrbitConeLocalization f q₀
    (originalOrbitMomentReadout_continuous μ hInv hμ) w
  refine ⟨s,hAll,?_⟩
  intro d
  refine originalMomentPositiveRadial_iff_localConeUnion (range μ) q₀ hq₀ hP
    (fun i : s => (w i.val).cone) (fun i => (w i.val).cone_smul) ε hε ?_ d
  intro e he
  exact (hr ▸ hLocal e he)

/-- A signed global supporting direction is tested on every
actual local orbit-sheet cone over that physical value.
No connectedness of a fibre, or independence of normals, is assumed. -/
theorem originalMomentGlobalSupport_iff_allActualOrbitSheetCones (hμ : Continuous μ)
    (hq₀ : q₀ ∈ range μ) (hP : Convex ℝ (range μ))
    (w : (x : L) → OriginalOrbitCenteredConeChart f x.val) (ℓ : E →L[ℝ] ℝ) :
    (∀ x : M, ℓ (μ x - q₀) ≤ 0) ↔ ∀ x : L, ∀ d ∈ (w x).cone, ℓ d ≤ 0 := by
  obtain ⟨s,hAll,hRd⟩ := exists_originalMomentFiniteRadialSheets μ hInv q₀ hμ hq₀ hP w
  have hBase : (∀ x : M, ℓ (μ x - q₀) ≤ 0) ↔ ∀ p ∈ range μ, ℓ (p - q₀) ≤ 0 := by
    constructor
    · rintro h _ ⟨x,rfl⟩
      exact h x
    · intro h x
      exact h _ (mem_range_self x)
  rw [hBase,originalMomentPositiveRadial_support_iff]
  constructor
  · intro h x d hd
    exact h d ((hRd d).mpr ⟨⟨x,hAll x⟩,hd⟩)
  · intro h d hd
    obtain ⟨i,hi⟩ := (hRd d).mp hd
    exact h i.val d hi
end OriginalCarrier

#print axioms exists_small_positive_ray_time
#print axioms originalMomentPositiveRadial_support_iff
#print axioms originalMomentPositiveRadial_iff_localConeUnion
#print axioms exists_originalMomentFiniteRadialSheets
#print axioms originalMomentGlobalSupport_iff_allActualOrbitSheetCones
end CannasHarness.Chapter28OriginalMultiSheetRadialSupport
