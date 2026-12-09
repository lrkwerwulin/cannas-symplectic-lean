import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneChartInverse
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Independent topology and smoothness of the actual incidence
atlas. Each overlap map is a quotient of explicit homogeneous
polynomials with nonzero denominators. No quotient smooth
structure is used as the definition of this atlas. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

open Set Topology
open scoped Manifold ContDiff
open CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology
local notation "Iₚ" => 𝓘(ℝ,HirzPivotParams)

theorem hirzBlowupTriple_contDiff (i j : Fin 2) :
    ContDiff ℝ ∞ (fun u : HirzPivotParams ↦
      hirzBlowupTriple (hopfAffineHom 1 i u.1) (hopfAffineHom 1 j u.2)) := by
  have ha (k : Fin 2) : ContDiff ℝ ∞ (fun u : HirzPivotParams ↦ hopfAffineHom 1 i u.1 k) :=
    (contDiff_pi.mp (hopfAffineHom_contDiff 1 i) k).comp contDiff_fst
  have hb (k : Fin 2) : ContDiff ℝ ∞ (fun u : HirzPivotParams ↦ hopfAffineHom 1 j u.2 k) :=
    (contDiff_pi.mp (hopfAffineHom_contDiff 1 j) k).comp contDiff_snd
  apply contDiff_pi.mpr
  intro k
  fin_cases k
  · exact (hb 1).mul (ha 0)
  · exact (hb 1).mul (ha 1)
  · exact hb 0

theorem hirzBlowupParam_continuous (i j : Fin 2) : Continuous (hirzBlowupParam i j) := by
  let v : HirzPivotParams → HopfRaw 2 := fun u ↦
    ⟨hirzBlowupTriple (hopfAffineHom 1 i u.1) (hopfAffineHom 1 j u.2),
      hirzBlowupTriple_ne_zero _ _ (hopfAffineHom_ne_zero 1 i u.1)
        (hopfAffineHom_ne_zero 1 j u.2)⟩
  have hv : Continuous v := (hirzBlowupTriple_contDiff i j).continuous.subtype_mk _
  have hbase : Continuous (fun u : HirzPivotParams ↦ hopfFromAffine 1 i u.1) :=
    (hopfFromAffine_continuous 1 i).comp continuous_fst
  exact (((hopfRaw_isQuotientMap 2).continuous.comp hv).prodMk hbase).subtype_mk _

theorem hirzBlowupRatio_continuousOn (k l : Fin 3) :
    ContinuousOn (hirzBlowupRatio k l) (hopfAffineDomain 2 l) := by
  rw [(hopfRaw_isQuotientMap 2).continuousOn_isOpen_iff (hopfAffineDomain_open 2 l)]
  change ContinuousOn (fun v : HopfRaw 2 ↦ v.val k / v.val l) _
  exact (((continuous_apply k).comp continuous_subtype_val).continuousOn).div
    (((continuous_apply l).comp continuous_subtype_val).continuousOn)
    (fun v hv ↦ (hopfAffineDomain_mk 2 l v).1 hv)

theorem hirzBlowupRead_continuousOn (i j : Fin 2) :
    ContinuousOn (hirzBlowupRead i j) (hirzBlowupDomain i j) := by
  have h₁ := (hopfAffineCoordinates_continuousOn 1 i).comp
    (continuous_snd.comp continuous_subtype_val).continuousOn
    (show MapsTo (fun p : HirzOneIncidence ↦ p.val.2) (hirzBlowupDomain i j) _ from
      fun _ h ↦ h.1)
  have h₂ := (hirzBlowupRatio_continuousOn (hirzBlowupAmbientNumerator i j)
    (hirzBlowupAmbientPivot i j)).comp
    (continuous_fst.comp continuous_subtype_val).continuousOn
    (show MapsTo (fun p : HirzOneIncidence ↦ p.val.1) (hirzBlowupDomain i j) _ from
      fun _ h ↦ h.2)
  exact h₁.prodMk (continuousOn_pi.mpr fun (_ : Fin 1) ↦ h₂)

/-- The actual incidence chart, with source tested by the specified
base and CP² homogeneous pivots and with explicit inverse. -/
def hirzBlowupChart (i j : Fin 2) : OpenPartialHomeomorph HirzOneIncidence HirzPivotParams where
  toFun := hirzBlowupRead i j
  invFun := hirzBlowupParam i j
  source := hirzBlowupDomain i j
  target := univ
  map_source' := fun _ _ ↦ mem_univ _
  map_target' := fun u _ ↦ hirzBlowupParam_mem i j u
  left_inv' := fun p h ↦ hirzBlowupParam_read p i j h
  right_inv' := fun u _ ↦ hirzBlowupRead_param i j u
  open_source := hirzBlowupDomain_isOpen i j
  open_target := isOpen_univ
  continuousOn_toFun := hirzBlowupRead_continuousOn i j
  continuousOn_invFun := (hirzBlowupParam_continuous i j).continuousOn

theorem hirzBlowupCharts_cover (p : HirzOneIncidence) :
    ∃ ij : Fin 2 × Fin 2, p ∈ (hirzBlowupChart ij.1 ij.2).source :=
  hirzBlowupDomains_cover p

theorem hirzBlowupChanges_contDiffOn (i j k l : Fin 2) :
    ContDiffOn ℝ ∞ ((hirzBlowupChart i j).symm.trans (hirzBlowupChart k l))
      ((hirzBlowupChart i j).symm.trans (hirzBlowupChart k l)).source := by
  let e := (hirzBlowupChart i j).symm.trans (hirzBlowupChart k l)
  let A (u : HirzPivotParams) := hopfAffineHom 1 i u.1
  let X (u : HirzPivotParams) := hirzBlowupTriple (A u) (hopfAffineHom 1 j u.2)
  have hA (m : Fin 2) : ContDiff ℝ ∞ (fun u : HirzPivotParams ↦ A u m) :=
    (contDiff_pi.mp (hopfAffineHom_contDiff 1 i) m).comp contDiff_fst
  have hX (m : Fin 3) : ContDiff ℝ ∞ (fun u : HirzPivotParams ↦ X u m) :=
    contDiff_pi.mp (hirzBlowupTriple_contDiff i j) m
  have hd {u : HirzPivotParams} (hu : u ∈ e.source) :
      hirzBlowupParam i j u ∈ hirzBlowupDomain k l := by
    have he := hu
    change u ∈ ((hirzBlowupChart i j).symm.trans (hirzBlowupChart k l)).source at he
    rw [OpenPartialHomeomorph.trans_source] at he
    exact he.2
  have hAk {u : HirzPivotParams} (hu : u ∈ e.source) : A u k ≠ 0 :=
    (hopfAffineDomain_mk 1 k ⟨A u,hopfAffineHom_ne_zero 1 i u.1⟩).1 (hd hu).1
  have hXk {u : HirzPivotParams} (hu : u ∈ e.source) :
      X u (hirzBlowupAmbientPivot k l) ≠ 0 :=
    (hopfAffineDomain_mk 2 _ ⟨X u,hirzBlowupTriple_ne_zero _ _
      (hopfAffineHom_ne_zero 1 i u.1) (hopfAffineHom_ne_zero 1 j u.2)⟩).1 (hd hu).2
  have h₁ : ContDiffOn ℝ ∞ (fun u : HirzPivotParams ↦ (e u).1) e.source := by
    apply contDiffOn_pi.mpr
    intro m
    change ContDiffOn ℝ ∞ (fun u : HirzPivotParams ↦ A u (k.succAbove m) / A u k) e.source
    simpa only [div_eq_mul_inv] using
      (hA (k.succAbove m)).contDiffOn.mul ((hA k).contDiffOn.inv (fun _ hu ↦ hAk hu))
  have h₂ : ContDiffOn ℝ ∞ (fun u : HirzPivotParams ↦ (e u).2) e.source := by
    apply contDiffOn_pi.mpr
    intro m
    change ContDiffOn ℝ ∞ (fun u : HirzPivotParams ↦
      X u (hirzBlowupAmbientNumerator k l) / X u (hirzBlowupAmbientPivot k l)) e.source
    simpa only [div_eq_mul_inv] using (hX (hirzBlowupAmbientNumerator k l)).contDiffOn.mul
      ((hX (hirzBlowupAmbientPivot k l)).contDiffOn.inv (fun _ hu ↦ hXk hu))
  exact h₁.prodMk h₂

/-- Native charted space on the incidence subtype, built from direct
projective-ratio charts rather than transported from H₁. -/
instance hirzOneIncidenceChartedSpace : ChartedSpace HirzPivotParams HirzOneIncidence where
  atlas := range (fun ij : Fin 2 × Fin 2 ↦ hirzBlowupChart ij.1 ij.2)
  chartAt p := let ij := Classical.choose (hirzBlowupCharts_cover p); hirzBlowupChart ij.1 ij.2
  mem_chart_source p := Classical.choose_spec (hirzBlowupCharts_cover p)
  chart_mem_atlas p := ⟨Classical.choose (hirzBlowupCharts_cover p),rfl⟩

theorem hirzBlowupChart_mem_atlas (i j : Fin 2) :
    hirzBlowupChart i j ∈ atlas HirzPivotParams HirzOneIncidence :=
  ⟨(i,j),rfl⟩

instance hirzOneIncidenceIsManifold : IsManifold Iₚ ∞ HirzOneIncidence := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨⟨i,j⟩,rfl⟩ ⟨⟨k,l⟩,rfl⟩
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,preimage_id_eq,range_id,inter_univ]
  exact hirzBlowupChanges_contDiffOn i j k l

theorem hirzBlowupRead_contMDiffOn (i j : Fin 2) :
    ContMDiffOn Iₚ Iₚ ∞ (hirzBlowupRead i j) (hirzBlowupDomain i j) :=
  contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (hirzBlowupChart_mem_atlas i j))

theorem hirzBlowupParam_contMDiff (i j : Fin 2) :
    ContMDiff Iₚ Iₚ ∞ (hirzBlowupParam i j) := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := Iₚ) (n := ∞) (hirzBlowupChart_mem_atlas i j))
  change ContMDiffOn Iₚ Iₚ ∞ (hirzBlowupParam i j) univ at h
  exact contMDiffOn_univ.mp h

end CannasHarness.Delzant.Ch29Hirzebruch
