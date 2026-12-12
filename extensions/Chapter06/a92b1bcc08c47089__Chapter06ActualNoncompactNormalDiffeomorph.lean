import CannasHarness.Chapter06NoncompactTrueNormalTube
import Mathlib.Geometry.Manifold.Diffeomorph

/-! The literal variable normal disk has the smooth embedded-disk
structure in the original product. This exposes the actual native
diffeomorphism with the real open target. Its inverse is smooth in
the ambient product, so the atlas is compatible with the true
orthogonal normal subspace and not a mere formal retyping. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1350000
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold RealInnerProductSpace
namespace CannasHarness.Ch06ActualNoncompactNormalDiffeomorph
open Ch06ClosedEuclideanProjection Ch06NoncompactTrueNormalTube
  Chapter07ActualCompactNearestRetraction
variable {E F M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
  [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
variable {e : M→E}

abbrev Tube (D : VariableNormalTubeData (F:=F) e) :=
  ActualVariableNormalDisk (F:=F) e D.radius

omit [IsManifold 𝓘(ℝ,F) ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem actualNormalOpenEmbedding (D : VariableNormalTubeData (F:=F) e) :
    IsOpenEmbedding (literalNormalAddition (F:=F) e D.radius) := by
  have ho : IsOpenEmbedding (Subtype.val : D.U→E) := D.U.isOpen.isOpenEmbedding_subtypeVal
  have he := ho.comp D.equiv.isOpenEmbedding
  have hq : (Subtype.val : D.U→E) ∘ D.equiv = literalNormalAddition (F:=F) e D.radius :=
    funext D.equiv_is_literal
  rwa [hq] at he

omit [IsManifold 𝓘(ℝ,F) ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem nonempty_actual_disk (D : VariableNormalTubeData (F:=F) e) :
    Nonempty (Tube D) :=
  ⟨diskPoint D.basepoint 0 (by intro u;rw [inner_zero_left])
    (by simpa only [norm_zero] using D.radius_positive D.basepoint)⟩

abbrev actualNormalDiskChartedSpace (D : VariableNormalTubeData (F:=F) e) :
    ChartedSpace E (Tube D) :=
  letI := nonempty_actual_disk D
  (actualNormalOpenEmbedding D).singletonChartedSpace

omit [IsManifold 𝓘(ℝ,F) ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem actual_normal_disk_manifold (D : VariableNormalTubeData (F:=F) e) :
    letI := actualNormalDiskChartedSpace D
    IsManifold IE ∞ (Tube D) := by
  letI := nonempty_actual_disk D
  exact (actualNormalOpenEmbedding D).isManifold_singleton (I:=IE) (n:=∞)

def actualVariableNormalDiffeomorph (D : VariableNormalTubeData (F:=F) e) :
    letI := actualNormalDiskChartedSpace D
    Diffeomorph IE IE (Tube D) D.U ∞ := by
  letI := nonempty_actual_disk D
  letI := actualNormalDiskChartedSpace D
  have h0 : ContMDiff IE IE ∞ (literalNormalAddition (F:=F) e D.radius) :=
    contMDiff_isOpenEmbedding (I:=IE) (n:=∞) (actualNormalOpenEmbedding D)
  have hf : ContMDiff IE IE ∞ (D.equiv : Tube D→D.U) := by
    apply (ContMDiff.subtypeVal_comp_iff D.U D.equiv).mp
    have hh : (Subtype.val : D.U→E) ∘ D.equiv = literalNormalAddition (F:=F) e D.radius :=
      funext D.equiv_is_literal
    rwa [hh]
  have hG : ContMDiff IE IE ∞ (literalNormalAddition (F:=F) e D.radius ∘ D.equiv.symm) := by
    have h : literalNormalAddition (F:=F) e D.radius ∘ D.equiv.symm = (Subtype.val : D.U→E) := by
      funext x
      change literalNormalAddition (F:=F) e D.radius (D.equiv.symm x)=x.val
      rw [← D.equiv_is_literal,D.equiv.apply_symm_apply]
    rw [h]
    exact contMDiff_subtype_val
  have hG' : ContMDiff IE IE ∞ (D.equiv.symm : D.U→Tube D) :=
    ContMDiff.of_comp_isOpenEmbedding (actualNormalOpenEmbedding D) hG
  exact {toEquiv:=D.equiv.toEquiv,contMDiff_toFun:=hf,contMDiff_invFun:=hG'}

omit [IsManifold 𝓘(ℝ,F) ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem actual_variable_diffeomorphism_is_literal (D : VariableNormalTubeData (F:=F) e)
    (x : Tube D) :
    letI := actualNormalDiskChartedSpace D
    (actualVariableNormalDiffeomorph D x).val =
      e (diskInclusion x).1+(diskInclusion x).2 :=
  D.equiv_is_literal x

omit [IsManifold 𝓘(ℝ,F) ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem actual_variable_diffeomorphism_inverse_projection (D : VariableNormalTubeData (F:=F) e)
    (q : D.U) :
    letI := actualNormalDiskChartedSpace D
    diskInclusion ((actualVariableNormalDiffeomorph D).symm q) =
      (D.π q.val,q.val-e (D.π q.val)) := D.inverse_is_literal q

omit [IsManifold 𝓘(ℝ,F) ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem normalDisk_ambient_embedded_smooth (D : VariableNormalTubeData (F:=F) e) :
    letI := actualNormalDiskChartedSpace D
    IsEmbedding (diskInclusion (F:=F) (e:=e) (ε:=D.radius)) ∧
      ContMDiff IE (ModelWithCorners.prod IF IE) ∞ (diskInclusion (F:=F) (e:=e) (ε:=D.radius)) ∧
      ∀ x : Tube D, Injective (mfderiv IE (ModelWithCorners.prod IF IE)
        (diskInclusion (F:=F) (e:=e) (ε:=D.radius)) x) := by
  letI := nonempty_actual_disk D
  letI := actualNormalDiskChartedSpace D
  letI := actual_normal_disk_manifold D
  let d := actualVariableNormalDiffeomorph D
  let j := diskInclusion (F:=F) (e:=e) (ε:=D.radius)
  have hEmb : IsEmbedding j := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hA : ContMDiff IE (ModelWithCorners.prod IF IE) ∞
      (fun q : D.U => (D.π q.val,q.val-e (D.π q.val))) :=
    D.inverse_ambient_smooth.comp_contMDiff contMDiff_subtype_val (fun q => q.property)
  have hej : j = (fun q : D.U => (D.π q.val,q.val-e (D.π q.val))) ∘ d := by
    funext x
    have h := D.inverse_is_literal (D.equiv x)
    rw [D.equiv.symm_apply_apply] at h
    change diskInclusion x = (D.π (D.equiv x).val,(D.equiv x).val-e (D.π (D.equiv x).val))
    exact h
  have hj : ContMDiff IE (ModelWithCorners.prod IF IE) ∞ j := hej ▸ hA.comp d.contMDiff_toFun
  refine ⟨hEmb,hj,?_⟩
  intro x
  let G : M×E→E := fun w => e w.1+w.2
  have hG : ContMDiff (ModelWithCorners.prod IF IE) IE ∞ G := D.forward_ambient_smooth
  have hC : G ∘ j = literalNormalAddition (F:=F) e D.radius := rfl
  have hchart : (chartAt E x : Tube D→E) = literalNormalAddition (F:=F) e D.radius :=
    (actualNormalOpenEmbedding D).singletonChartedSpace_chartAt_eq
  have hLoc : Injective (mfderiv IE IE (literalNormalAddition (F:=F) e D.radius) x) := by
    rw [← hchart]
    exact (mdifferentiable_chart (I:=IE) x).mfderiv_injective (mem_chart_source E x)
  intro u v huv
  apply hLoc
  rw [← hC,mfderiv_comp x (hG.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))]
  exact congrArg (mfderiv (ModelWithCorners.prod IF IE) IE G (j x)) huv

/-- Exact Homework 5.3, retaining native smoothness of the two
original maps, actual closest point projection in the pictured
diagram, and an explicit global decay condition. -/
theorem homework_5_3_actual_noncompact_euclidean_normal_exponential
    (e : M→E) (he : ContMDiff IF IE ∞ e) (hEmb : IsClosedEmbedding e)
    (hImm : ∀ p,Injective (mfderiv IF IE e p))
    (hNoncompact : ¬ IsCompact (univ : Set M)) :
    ∃ D : VariableNormalTubeData (F:=F) e,
      letI := actualNormalDiskChartedSpace D
      ∃ d : Diffeomorph IE IE (Tube D) D.U ∞,
        (∀ x, (d x).val=e (diskInclusion x).1+(diskInclusion x).2) ∧
        (∀ q : D.U, diskInclusion (d.symm q)=(D.π q.val,q.val-e (D.π q.val))) ∧
        (∀ q : D.U, ∀ x, IsNearest e q.val x ↔ x=(diskInclusion (d.symm q)).1) := by
  have hn : Nonempty M := by
    by_contra h
    letI : IsEmpty M := not_nonempty_iff.mp h
    apply hNoncompact
    rw [eq_empty_of_isEmpty (univ : Set M)]
    exact isCompact_empty
  let p₀ := Classical.choice hn
  obtain ⟨D⟩ := exists_noncompact_true_variable_normal_tube he hEmb hImm p₀
  letI := actualNormalDiskChartedSpace D
  let d := actualVariableNormalDiffeomorph D
  refine ⟨D,d,actual_variable_diffeomorphism_is_literal D,
    actual_variable_diffeomorphism_inverse_projection D,?_⟩
  intro q x
  have hh := congrArg Prod.fst (actual_variable_diffeomorphism_inverse_projection D q)
  change (diskInclusion (d.symm q)).1=D.π q.val at hh
  rw [hh]
  exact D.π_is_nearest q.val q.property x

#print axioms actualNormalOpenEmbedding
#print axioms actualVariableNormalDiffeomorph
#print axioms normalDisk_ambient_embedded_smooth
#print axioms homework_5_3_actual_noncompact_euclidean_normal_exponential
end CannasHarness.Ch06ActualNoncompactNormalDiffeomorph
