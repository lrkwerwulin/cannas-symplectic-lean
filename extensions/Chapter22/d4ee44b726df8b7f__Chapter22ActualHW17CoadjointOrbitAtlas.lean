import CannasHarness.Chapter22ActualHW17CoadjointOrbitQuotient
import CannasHarness.Chapter22ActualHW17CoadjointOrbitLocalSection

/-! The actual quotient orbit as a native smooth manifold, using translates
of the constructed principal local section. Smooth transition maps are
computed by the original coadjoint action, not supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Function Set ChartedSpace
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local notation "D" => (E →L[ℝ] ℝ)
local notation "Q[" η "]" => NativeCoadjointOrbit (G := G) I η
local notation "R[" η "]" => OrbitHorzAt I η (1 : G)

def actualBaseOrbitSection (ξ : E →L[ℝ] ℝ) : NativeCoadjointLocalSection I ξ (1 : G) :=
  Classical.choice (coadjointOrbit_actualLocalSection I ξ (1 : G))

def nativeTranslatedOrbitCoord (ξ : E →L[ℝ] ℝ) (g : G) (q : Q[ξ]) : R[ξ] :=
  (actualBaseOrbitSection (G := G) I ξ).horiz (actualCoadjoint I g⁻¹ (nativeOrbitValue I ξ q))

@[simp] theorem nativeTranslatedOrbitCoord_projection_mul (ξ : E →L[ℝ] ℝ) (g z : G) :
    nativeTranslatedOrbitCoord I ξ g (nativeOrbitProjection I ξ (g*z)) =
      (actualBaseOrbitSection (G := G) I ξ).horiz (actualCoadjoint I z ξ) := by
  unfold nativeTranslatedOrbitCoord
  rw [nativeOrbitValue_projection,← actualCoadjoint_mul,← mul_assoc,inv_mul_cancel,one_mul]

/-- A genuine chart on the native quotient, using the open quotient
projection, not the ambient subspace topology. -/
def nativeTranslatedOrbitChart (ξ : E →L[ℝ] ℝ) (g : G) : OpenPartialHomeomorph Q[ξ] R[ξ] := by
  let P := actualBaseOrbitSection (G := G) I ξ
  let q := nativeOrbitProjection (G := G) I ξ
  let f := nativeTranslatedOrbitCoord I ξ g
  let s : R[ξ] → Q[ξ] := fun r => q (g * P.sectionFun r)
  let V := P.V
  let U := q '' ((fun h : G => g*h) '' P.U)
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine
    { toFun := f
      invFun := s
      source := U
      target := V
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := (nativeOrbitProjection_isOpenMap (G := G) I ξ) _
        ((isOpenMap_mul_left g) _ P.openU)
      open_target := P.openV
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · rintro _ ⟨_,⟨h,hh,rfl⟩,rfl⟩
    change nativeTranslatedOrbitCoord I ξ g (nativeOrbitProjection I ξ (g*h)) ∈ _
    rw [nativeTranslatedOrbitCoord_projection_mul]
    exact P.sourceHoriz h hh
  · intro r hr
    exact ⟨g * P.sectionFun r,⟨P.sectionFun r,P.sectionMem hr,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨h,hh,rfl⟩,rfl⟩
    have hf : f (q (g*h)) = P.horiz (actualCoadjoint I h ξ) := nativeTranslatedOrbitCoord_projection_mul I ξ g h
    rw [hf]
    apply nativeOrbitValue_injective (G := G) I ξ
    change actualCoadjoint I (g * P.sectionFun (P.horiz (actualCoadjoint I h ξ))) ξ =
      actualCoadjoint I (g*h) ξ
    rw [actualCoadjoint_mul I g (P.sectionFun _), actualCoadjoint_mul I g h,P.actualFactor h hh]
  · intro r hr
    change nativeTranslatedOrbitCoord I ξ g (nativeOrbitProjection I ξ (g * P.sectionFun r)) = r
    rw [nativeTranslatedOrbitCoord_projection_mul]
    exact P.sectionRight r hr
  · exact (P.horiz.continuous.comp ((actualCoadjointOperator I g⁻¹).continuous.comp
      (nativeOrbitValue_continuous (G := G) I ξ))).continuousOn
  · exact ((nativeOrbitProjection_continuous (G := G) I ξ).comp
      (continuous_const_mul g)).comp_continuousOn P.sectionSmooth.continuousOn

@[simp] theorem nativeTranslatedOrbitChart_apply (ξ : E →L[ℝ] ℝ) (g : G) (q : Q[ξ]) :
    nativeTranslatedOrbitChart I ξ g q = nativeTranslatedOrbitCoord I ξ g q := rfl

@[simp] theorem nativeTranslatedOrbitChart_symm_apply (ξ : E →L[ℝ] ℝ) (g : G) (r : R[ξ]) :
    (nativeTranslatedOrbitChart I ξ g).symm r =
      nativeOrbitProjection I ξ (g * (actualBaseOrbitSection (G := G) I ξ).sectionFun r) := rfl

theorem nativeTranslatedOrbitChart_base (ξ : E →L[ℝ] ℝ) (g : G) :
    nativeOrbitProjection I ξ g ∈ (nativeTranslatedOrbitChart I ξ g).source := by
  have hU := (actualBaseOrbitSection (G := G) I ξ).baseMem
  exact ⟨g,⟨1,hU,mul_one g⟩,rfl⟩

/-- All charts have one fixed horizontal model at the original identity. -/
abbrev nativeOrbitChartedSpace (ξ : E →L[ℝ] ℝ) : ChartedSpace R[ξ] Q[ξ] where
  atlas := range (nativeTranslatedOrbitChart I ξ)
  chartAt q := nativeTranslatedOrbitChart I ξ ((nativeOrbitProjection_surjective (G := G) I ξ q).choose)
  mem_chart_source q := by
    let g : G := (nativeOrbitProjection_surjective (G := G) I ξ q).choose
    have hg : nativeOrbitProjection I ξ g = q :=
      (nativeOrbitProjection_surjective (G := G) I ξ q).choose_spec
    change q ∈ (nativeTranslatedOrbitChart I ξ g).source
    exact hg ▸ nativeTranslatedOrbitChart_base I ξ g
  chart_mem_atlas q := mem_range_self ((nativeOrbitProjection_surjective (G := G) I ξ q).choose)

theorem nativeOrbitTransition_actual_formula (ξ : E →L[ℝ] ℝ) (g h : G) (r : R[ξ]) :
    nativeTranslatedOrbitChart I ξ h ((nativeTranslatedOrbitChart I ξ g).symm r) =
      (actualBaseOrbitSection (G := G) I ξ).horiz (actualCoadjoint I (h⁻¹*g)
        (actualCoadjoint I ((actualBaseOrbitSection (G := G) I ξ).sectionFun r) ξ)) := by
  simp only [nativeTranslatedOrbitChart_apply,nativeTranslatedOrbitChart_symm_apply,
    nativeTranslatedOrbitCoord,nativeOrbitValue_projection]
  rw [← actualCoadjoint_mul,← actualCoadjoint_mul,mul_assoc]

theorem nativeOrbitTransition_smooth (ξ : E →L[ℝ] ℝ) (g h : G) :
    ContDiffOn ℝ ∞ ((nativeTranslatedOrbitChart I ξ h) ∘ (nativeTranslatedOrbitChart I ξ g).symm)
      (nativeTranslatedOrbitChart I ξ g).target := by
  let P := actualBaseOrbitSection (G := G) I ξ
  have hp : ContMDiffOn 𝓘(ℝ,R[ξ]) 𝓘(ℝ,D) ∞
      (fun r : R[ξ] => actualCoadjoint I (P.sectionFun r) ξ) P.V := by
    intro r hr
    exact ((actualCoadjointOrbit_smooth (G := G) I ξ).contMDiffAt
      (x := P.sectionFun r)).comp_contMDiffWithinAt r (P.sectionSmooth r hr)
  have hBase := hp.contDiffOn
  have hCLM := (P.horiz.comp (actualCoadjointOperator I (h⁻¹*g))).contDiff (n := ∞)
  have hs := hCLM.comp_contDiffOn hBase
  apply hs.congr
  intro r _
  exact nativeOrbitTransition_actual_formula I ξ g h r

/-- The actual homogeneous-space quotient has native smooth chart
transitions computed from the original group action. -/
theorem nativeOrbitIsManifold (ξ : E →L[ℝ] ℝ) :
    letI : ChartedSpace R[ξ] Q[ξ] := nativeOrbitChartedSpace (G := G) I ξ
    IsManifold 𝓘(ℝ,R[ξ]) ∞ Q[ξ] := by
  letI : ChartedSpace R[ξ] Q[ξ] := nativeOrbitChartedSpace (G := G) I ξ
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
  have ht := nativeOrbitTransition_smooth I ξ g h
  have hs : ((nativeTranslatedOrbitChart I ξ g).symm.trans (nativeTranslatedOrbitChart I ξ h)).source ⊆
      (nativeTranslatedOrbitChart I ξ g).target := fun _ hr => hr.1
  simpa [mfld_simps,OpenPartialHomeomorph.coe_trans] using ht.mono hs

#print axioms nativeTranslatedOrbitChart_base
#print axioms nativeOrbitTransition_actual_formula
#print axioms nativeOrbitTransition_smooth
#print axioms nativeOrbitIsManifold
end CannasHarness.Smooth.Ch22HW17.NativeGroup
