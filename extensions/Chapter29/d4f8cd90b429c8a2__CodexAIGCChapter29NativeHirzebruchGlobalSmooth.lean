import CannasHarness.CodexAIGCChapter29NativeHirzebruchGlobalPivotCharts
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Actual global Mathlib smooth structure on the same literal
Hirzebruch orbit quotient, built from the four previously verified
bundle charts, with their true overlapping representatives. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Topology TopologicalSpace
open CannasHarness.Smooth CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology hopfProjectiveCharted hopfProjectiveSmooth
local notation "CP₁" => HopfProjective 1
local notation "Iₕ" => 𝓘(ℝ,HopfAffine 1)
local notation "Iₚ" => 𝓘(ℝ,HirzPivotParams)

theorem hirzHopfAffineCoords_contMDiffOn (i : Fin 2) :
    ContMDiffOn Iₕ Iₕ ∞ (hopfAffineCoordinates 1 i) (hopfAffineDomain 1 i) := by
  have hm : hopfProjectivePartialChart 1 i ∈ atlas (HopfAffine 1) CP₁ := ⟨i,rfl⟩
  have h := contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := Iₕ) (n := ∞) hm)
  exact h

theorem hirzPivotChanges_contDiffOn (n : ℕ) (i j k l : Fin 2) :
    ContDiffOn ℝ ∞ ((hirzPivotChart n i j).symm.trans (hirzPivotChart n k l))
      ((hirzPivotChart n i j).symm.trans (hirzPivotChart n k l)).source := by
  let e := (hirzPivotChart n i j).symm.trans (hirzPivotChart n k l)
  let V : Opens HirzPivotParams := ⟨e.source,e.open_source⟩
  have hIn (u : V) : hirzPivotClass n i j u.val ∈ (hirzPivotChart n k l).source := by
    have h := u.property
    change u.val ∈ ((hirzPivotChart n i j).symm.trans (hirzPivotChart n k l)).source at h
    rw [OpenPartialHomeomorph.trans_source,hirzPivotChart_symm] at h
    exact h.2
  let f : V → hirzPivotBundleOverlap n i j k := fun u ↦
    ⟨u.val,hirzPivotChart_source_base n k l _ (hIn u)⟩
  have hf : ContMDiff Iₚ Iₚ ∞ f :=
    (ContMDiff.subtypeVal_comp_iff (I := Iₚ) (I' := Iₚ)
      (hirzPivotBundleOverlap n i j k) f).mp contMDiff_subtype_val
  let B : V → CP₁ × CP₁ := hirzPivotBundleTransition n i j k ∘ f
  have hB : ContMDiff Iₚ ((Iₕ).prod Iₕ) ∞ B :=
    (hirzPivotBundleTransition_contMDiff n i j k).comp hf
  have h₁ (u : V) : (B u).1 ∈ hopfAffineDomain 1 k :=
    (hirzBundleTrivialization n k ⟨hirzPivotClass n i j u.val,
      hirzPivotChart_source_base n k l _ (hIn u)⟩).1.property
  have h₂ (u : V) : (B u).2 ∈ hopfAffineDomain 1 l :=
    hirzPivotChart_source_fiber n k l _ (hIn u)
  have he : (fun u : V ↦ e u.val) = fun u : V ↦
      (hopfAffineCoordinates 1 k (B u).1,hopfAffineCoordinates 1 l (B u).2) := by
    funext u
    change hirzPivotChart n k l ((hirzPivotChart n i j).symm u.val) = _
    rw [hirzPivotChart_symm]
    exact hirzPivotChart_read n k l _ (hIn u)
  have h : ContMDiff Iₚ Iₚ ∞ (fun u : V ↦ e u.val) := by
    rw [he]
    intro u
    have hC₁ := (hirzHopfAffineCoords_contMDiffOn k _ (h₁ u)).contMDiffAt
      ((hopfAffineDomain_open 1 k).mem_nhds (h₁ u))
    have hC₂ := (hirzHopfAffineCoords_contMDiffOn l _ (h₂ u)).contMDiffAt
      ((hopfAffineDomain_open 1 l).mem_nhds (h₂ u))
    exact (hC₁.comp u (contMDiff_fst.comp hB u)).prodMk_space
      (hC₂.comp u (contMDiff_snd.comp hB u))
  intro u hu
  have hv := (contMDiffAt_subtype_iff (U := V) (f := e) (x := ⟨u,hu⟩)).mp (h ⟨u,hu⟩)
  exact (contMDiffAt_iff_contDiffAt.mp hv).contDiffWithinAt

/-- Installed atlas of the four actual open partial homeomorphisms
of the unchanged orbit quotient. -/
instance hirzQuotientChartedSpace (n : ℕ) : ChartedSpace HirzPivotParams (HirzQuotient n) where
  atlas := range (fun ij : Fin 2 × Fin 2 ↦ hirzPivotChart n ij.1 ij.2)
  chartAt q := let ij := Classical.choose (hirzPivotCharts_cover n q); hirzPivotChart n ij.1 ij.2
  mem_chart_source q := Classical.choose_spec (hirzPivotCharts_cover n q)
  chart_mem_atlas q := ⟨Classical.choose (hirzPivotCharts_cover n q),rfl⟩

theorem hirzPivotChart_mem_atlas (n : ℕ) (i j : Fin 2) :
    hirzPivotChart n i j ∈ atlas HirzPivotParams (HirzQuotient n) :=
  ⟨(i,j),rfl⟩

/-- A true globally installed smooth manifold. The local product
charts come from the existing bundle, not a declared smooth atlas. -/
instance hirzQuotientIsManifold (n : ℕ) : IsManifold Iₚ ∞ (HirzQuotient n) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨⟨i,j⟩,rfl⟩ ⟨⟨k,l⟩,rfl⟩
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,preimage_id_eq,range_id,inter_univ]
  exact hirzPivotChanges_contDiffOn n i j k l

theorem hirzPivotChart_contMDiffOn (n : ℕ) (i j : Fin 2) :
    ContMDiffOn Iₚ Iₚ ∞ (hirzPivotChart n i j) (hirzPivotChart n i j).source :=
  contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (hirzPivotChart_mem_atlas n i j))

/-- Smoothness of the actual pivot quotient map in the installed
manifold, with its entire affine domain (no omitted boundary set). -/
theorem hirzPivotClass_contMDiff (n : ℕ) (i j : Fin 2) :
    ContMDiff Iₚ Iₚ ∞ (hirzPivotClass n i j) := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := Iₚ) (n := ∞) (hirzPivotChart_mem_atlas n i j))
  rw [hirzPivotChart_symm,hirzPivotChart_target,contMDiffOn_univ] at h
  exact h

end CannasHarness.Delzant.Ch29Hirzebruch
