import CannasHarness.CodexAIGCChapter26InvariantDerivative
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Algebra.OpenSubgroup

/-! §26.2 PDF173:b006–007: actual globally smooth, endpoint-stationary
left-translation homotopies on a connected real Lie group. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
namespace CannasHarness.Smooth.Ch26InvariantExtension

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [hLie : LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)

include hLie in
private theorem lieTopologicalGroup : IsTopologicalGroup G where
  continuous_mul := by
    have h : ContMDiff ((ID).prod ID) ID ∞ (fun p : G × G => p.1 * p.2) :=
      contMDiff_fst.mul contMDiff_snd
    exact h.continuous
  continuous_inv := (contMDiff_id.inv : ContMDiff ID ID ∞ (fun g : G => g⁻¹)).continuous

/-- Elements joined to the unit by a globally smooth real curve which is
constant before 0 and after 1. This forms an actual subgroup. -/
def smoothStationaryPathSubgroup : Subgroup G where
  carrier := {g | ∃ γ : ℝ → G, ContMDiff IR ID ∞ γ ∧
    (∀ t ≤ 0, γ t = 1) ∧ (∀ t ≥ 1, γ t = g)}
  one_mem' := ⟨fun _ => 1,contMDiff_const,fun _ _ => rfl,fun _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨γ,hγ,hγ₀,hγ₁⟩ ⟨δ,hδ,hδ₀,hδ₁⟩
    exact ⟨fun t => γ t * δ t, hγ.mul hδ,
      fun t ht => by change γ t * δ t = 1; rw [hγ₀ t ht,hδ₀ t ht,mul_one],
      fun t ht => by change γ t * δ t = g*h; rw [hγ₁ t ht,hδ₁ t ht]⟩
  inv_mem' := by
    rintro g ⟨γ,hγ,hγ₀,hγ₁⟩
    exact ⟨fun t => (γ t)⁻¹,hγ.inv,
      fun t ht => by change (γ t)⁻¹ = 1; rw [hγ₀ t ht,inv_one],
      fun t ht => by change (γ t)⁻¹ = g⁻¹; rw [hγ₁ t ht]⟩

private theorem smoothStationaryPathSubgroup_nhds :
    (smoothStationaryPathSubgroup (D := D) (G := G) : Set G) ∈ 𝓝 (1 : G) := by
  let c := chartAt D (1 : G)
  let x := c 1
  have hx : x ∈ c.target := c.map_source (mem_chart_source D 1)
  obtain ⟨ε, hp, hb⟩ := Metric.isOpen_iff.mp c.open_target x hx
  have hc : ContinuousAt c (1 : G) :=
    c.continuousOn.continuousAt (c.open_source.mem_nhds (mem_chart_source D 1))
  have hnear : ∀ᶠ g in 𝓝 (1 : G), g ∈ c.source ∧ c g ∈ Metric.ball x ε :=
    (show ∀ᶠ g in 𝓝 (1 : G), g ∈ c.source from
      c.open_source.mem_nhds (mem_chart_source D 1)).and
      (hc.preimage_mem_nhds (Metric.ball_mem_nhds x hp))
  filter_upwards [hnear] with g hg
  let u (t : ℝ) : D := (1 - Real.smoothTransition t) • x + Real.smoothTransition t • c g
  have hu (t : ℝ) : u t ∈ c.target := by
    apply hb
    exact (convex_ball x ε) (Metric.mem_ball_self hp) hg.2
      (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
      (sub_add_cancel 1 _)
  have hd : ContDiff ℝ ∞ u :=
    ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const).add
      (Real.smoothTransition.contDiff.smul contDiff_const)
  let γ : ℝ → G := c.symm ∘ u
  have hγ : ContMDiff IR ID ∞ γ := by
    intro t
    exact (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (1 : G))
      (hu t)).comp t hd.contDiffAt.contMDiffAt
  refine ⟨γ,hγ,?_,?_⟩
  · intro t ht
    change c.symm (u t) = 1
    have he : u t = c 1 := by simp only [u,Real.smoothTransition.zero_of_nonpos ht,sub_zero,
      one_smul,zero_smul,add_zero,x]
    rw [he,c.left_inv (mem_chart_source D 1)]
  · intro t ht
    change c.symm (u t) = g
    have he : u t = c g := by simp only [u,Real.smoothTransition.one_of_one_le ht,sub_self,
      zero_smul,one_smul,zero_add]
    rw [he,c.left_inv hg.1]

/-- Every point of a connected real Lie group is joined smoothly to the
unit by a curve stationary on both outer half-lines. Compactness is not needed. -/
theorem exists_smooth_stationary_path [ConnectedSpace G] (g : G) :
    ∃ γ : ℝ → G, ContMDiff IR ID ∞ γ ∧
      (∀ t ≤ 0, γ t = 1) ∧ (∀ t ≥ 1, γ t = g) := by
  letI ch26StationaryTopGroup : IsTopologicalGroup G := lieTopologicalGroup (D := D)
  let H := smoothStationaryPathSubgroup (D := D) (G := G)
  have ho := H.isOpen_of_mem_nhds smoothStationaryPathSubgroup_nhds
  have hc : IsClopen (H : Set G) := ⟨H.isClosed_of_isOpen ho,ho⟩
  have he : (H : Set G) = univ := hc.eq_univ ⟨1,H.one_mem⟩
  have hg : g ∈ (H : Set G) := by rw [he]; exact mem_univ g
  exact hg

/-- The actual smooth homotopy is defined on the whole real cylinder, and
has literal endpoints identity and left translation, with stationary ends. -/
theorem exists_smooth_leftTranslation_homotopy [ConnectedSpace G] (g : G) :
    ∃ H : ℝ × G → G, ContMDiff ((IR).prod ID) ID ∞ H ∧
      (∀ t ≤ 0, ∀ x, H (t,x) = x) ∧ (∀ t ≥ 1, ∀ x, H (t,x) = g*x) := by
  obtain ⟨γ,hγ,h₀,h₁⟩ := exists_smooth_stationary_path (D := D) g
  refine ⟨fun tx => γ tx.1 * tx.2, (hγ.comp contMDiff_fst).mul contMDiff_snd, ?_, ?_⟩
  · intro t ht x
    change γ t * x = x
    rw [h₀ t ht,one_mul]
  · intro t ht x
    change γ t * x = g*x
    rw [h₁ t ht]

#print axioms smoothStationaryPathSubgroup
#print axioms exists_smooth_stationary_path
#print axioms exists_smooth_leftTranslation_homotopy
end CannasHarness.Smooth.Ch26InvariantExtension
