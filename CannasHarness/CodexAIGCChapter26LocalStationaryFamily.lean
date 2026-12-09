import CannasHarness.CodexAIGCChapter26HaarDerivative
import CannasHarness.CodexAIGCChapter26TranslationHomotopy
import Mathlib.Geometry.Manifold.PartitionOfUnity
/-! §26.2 PDF173:b007 prerequisite: local smooth stationary inverse-translation homotopies. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
namespace CannasHarness.Smooth.Ch26InvariantExtension
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,D))
local notation "IH" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) (ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,D)))

/-- A smooth family near each endpoint parameter, stationary on the outer half-lines. -/
theorem exists_local_stationary_path_family [ConnectedSpace G] (a : G) :
    ∃ (U : Set G) (γ : ℝ × G → G), IsOpen U ∧ a ∈ U ∧
      ContMDiffOn IT ID ∞ γ (univ ×ˢ U) ∧
      (∀ t ≤ 0, ∀ g ∈ U, γ (t,g) = 1) ∧
      (∀ t ≥ 1, ∀ g ∈ U, γ (t,g) = g) := by
  let c := chartAt D a
  let x := c a
  have ha : a ∈ c.source := mem_chart_source D a
  have hx : x ∈ c.target := c.map_source ha
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp c.open_target x hx
  let U := c.source ∩ c ⁻¹' Metric.ball x r
  have hU : IsOpen U := c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
  have haU : a ∈ U := ⟨ha,Metric.mem_ball_self hr⟩
  let u (z : ℝ × G) : D :=
    (1 - Real.smoothTransition z.1) • x + Real.smoothTransition z.1 • c z.2
  have hu (t : ℝ) (g : G) (hg : g ∈ U) : u (t,g) ∈ c.target := by
    apply hb
    exact (convex_ball x r) (Metric.mem_ball_self hr) hg.2
      (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
      (sub_add_cancel 1 _)
  have hus (z : ℝ × G) (hz : z.2 ∈ U) : ContMDiffAt IT ID ∞ u z := by
    have ht : ContMDiffAt IT IR ∞ (fun w : ℝ × G => Real.smoothTransition w.1) z :=
      Real.smoothTransition.contDiff.contMDiff.contMDiffAt.comp z contMDiffAt_fst
    have hc : ContMDiffAt ID ID ∞ c z.2 :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a) hz.1
    have hcc : ContMDiffAt IT ID ∞ (fun w : ℝ × G => c w.2) z :=
      hc.comp z contMDiffAt_snd
    exact ((contMDiffAt_const.sub ht).smul contMDiffAt_const).add (ht.smul hcc)
  obtain ⟨δ,hδ,hδ₀,hδ₁⟩ := exists_smooth_stationary_path (D := D) a
  let γ (z : ℝ × G) := (δ z.1 * a⁻¹) * c.symm (u z)
  refine ⟨U,γ,hU,haU,?_,?_,?_⟩
  · intro z hz
    have hs : ContMDiffAt ID ID ∞ c.symm (u z) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a) (hu z.1 z.2 hz.2)
    have hδ' : ContMDiffAt IT ID ∞ (fun w : ℝ × G => δ w.1) z :=
      hδ.contMDiffAt.comp z contMDiffAt_fst
    exact ((hδ'.mul contMDiffAt_const).mul (hs.comp z (hus z hz.2))).contMDiffWithinAt
  · intro t ht g hg
    have h : u (t,g) = c a := by simp [u,x,Real.smoothTransition.zero_of_nonpos ht]
    change (δ t * a⁻¹) * c.symm (u (t,g)) = 1
    rw [hδ₀ t ht,h,c.left_inv ha,one_mul,inv_mul_cancel]
  · intro t ht g hg
    have h : u (t,g) = c g := by simp [u,Real.smoothTransition.one_of_one_le ht]
    change (δ t * a⁻¹) * c.symm (u (t,g)) = g
    rw [hδ₁ t ht,h,c.left_inv hg.1,mul_inv_cancel,one_mul]

/-- Actual local parameterized homotopy of inverse left translations,
smooth jointly on the open time, parameter and spatial cylinder. -/
theorem exists_local_inverseTranslation_homotopy [ConnectedSpace G] (a : G) :
    ∃ (U : Set G) (H : ℝ × (G × G) → G), IsOpen U ∧ a ∈ U ∧
      ContMDiffOn IH ID ∞ H (univ ×ˢ (U ×ˢ univ)) ∧
      (∀ t ≤ 0, ∀ g ∈ U, ∀ x, H (t,(g,x)) = x) ∧
      (∀ t ≥ 1, ∀ g ∈ U, ∀ x, H (t,(g,x)) = g⁻¹*x) := by
  obtain ⟨U,γ,hU,ha,hγ,h₀,h₁⟩ := exists_local_stationary_path_family (D := D) a
  let J : ℝ × (G × G) → ℝ × G := fun z => (z.1,z.2.1)
  have hJ : ContMDiff IH IT ∞ J :=
    contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)
  have hj : MapsTo J (univ ×ˢ (U ×ˢ univ)) (univ ×ˢ U) :=
    fun _ hz => ⟨mem_univ _,hz.2.1⟩
  have hX : ContMDiff IH ID ∞ (fun z : ℝ × (G × G) => z.2.2) :=
    contMDiff_snd.comp contMDiff_snd
  refine ⟨U,fun z => (γ (J z))⁻¹*z.2.2,hU,ha,
    (hγ.comp hJ.contMDiffOn hj).inv.mul hX.contMDiffOn,?_,?_⟩
  · intro t ht g hg x
    change (γ (t,g))⁻¹*x = x
    rw [h₀ t ht g hg,inv_one,one_mul]
  · intro t ht g hg x
    change (γ (t,g))⁻¹*x = g⁻¹*x
    rw [h₁ t ht g hg]

#print axioms exists_local_stationary_path_family
#print axioms exists_local_inverseTranslation_homotopy

/-- A compact connected Lie group has a finite genuine parameter cover
and a smooth partition subordinate to the domains of its local homotopies. -/
theorem exists_finite_inverseTranslation_partition [FiniteDimensional ℝ D]
    [CompactSpace G] [T2Space G] [ConnectedSpace G] :
    ∃ (n : ℕ) (U : Fin n → Set G) (H : Fin n → ℝ × (G × G) → G)
      (ρ : SmoothPartitionOfUnity (Fin n) ID G univ),
      ρ.IsSubordinate U ∧ (∀ i, IsOpen (U i)) ∧
      (∀ i, ContMDiffOn IH ID ∞ (H i) (univ ×ˢ (U i ×ˢ univ))) ∧
      (∀ i t, t ≤ 0 → ∀ g ∈ U i, ∀ x, H i (t,(g,x)) = x) ∧
      (∀ i t, t ≥ 1 → ∀ g ∈ U i, ∀ x, H i (t,(g,x)) = g⁻¹*x) := by
  classical
  choose U H hU hmem hH h₀ h₁ using (fun a : G =>
    exists_local_inverseTranslation_homotopy (D := D) a)
  have hcov : univ ⊆ ⋃ a, U a := fun a _ => mem_iUnion.mpr ⟨a,hmem a⟩
  obtain ⟨w,hw⟩ := isCompact_univ.elim_finite_subcover U hU hcov
  let n := Fintype.card {a // a ∈ w}
  let e : Fin n ≃ {a // a ∈ w} := (Fintype.equivFin _).symm
  let V (i : Fin n) : Set G := U (e i).val
  have hv : univ ⊆ ⋃ i, V i := by
    intro a ha
    obtain ⟨j,hj,ha'⟩ := mem_iUnion₂.mp (hw ha)
    refine mem_iUnion.mpr ⟨e.symm ⟨j,hj⟩,?_⟩
    simpa only [V,e.apply_symm_apply] using ha'
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate ID isClosed_univ V
    (fun i => hU (e i).val) hv
  exact ⟨n,V,fun i => H (e i).val,ρ,hρ,fun i => hU (e i).val,
    fun i => hH (e i).val,fun i => h₀ (e i).val,fun i => h₁ (e i).val⟩

#print axioms exists_finite_inverseTranslation_partition
end CannasHarness.Smooth.Ch26InvariantExtension
