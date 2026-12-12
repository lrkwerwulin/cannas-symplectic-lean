import CannasHarness.Chapter30ActualCircleCouplingReductionSlice
import CannasHarness.Chapter30ActualOriginalCircleCouplingEquivalence

/-! The actual model slices present the whole original embedded
moment levels. Any other actual embedded presentation of a level
is compared by a native diffeomorphism, proved using the smooth
immersion left inverse and compactness of that actual level. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {F E M Z : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {μ : M→ℝ} (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ) {c : ℝ}

local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IJ" => ModelWithCorners.prod IF IR
local notation "N" => Z×nativeMomentInterval c
local notation "T" => nativeMomentBand μ hμ.continuous c
local instance (priority := 10) actualReductionBandChart :
    ChartedSpace (F×ℝ) N := prodChartedSpace F Z ℝ (nativeMomentInterval c)
local instance actualReductionBandManifold : IsManifold IH ∞ N := by
  have h : IsManifold IJ ∞ N := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
/-- The actual map from the t slice to the original manifold;
the codomain is not a new model manifold. -/
def actualCircleOriginalLevelMap (d : Diffeomorph IH IE N T ∞)
    (t : nativeMomentInterval c) (z : Z) : M := (d (z,t):M)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold IF ∞ Z] [IsManifold IE ∞ M] in
theorem actual_circle_original_level_map_smooth
    (d : Diffeomorph IH IE N T ∞) (t : nativeMomentInterval c) :
    ContMDiff IF IE ∞ (actualCircleOriginalLevelMap hμ d t) :=
  contMDiff_subtype_val.comp (d.contMDiff.comp (actual_native_circle_reduction_slice_smooth t))

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold IF ∞ Z] [IsManifold IE ∞ M] in
theorem actual_circle_original_level_map_range
    (d : Diffeomorph IH IE N T ∞)
    (hMoment : ∀ p : N, μ (d p:M)=(p.2:ℝ)) (t : nativeMomentInterval c) :
    range (actualCircleOriginalLevelMap hμ d t)=μ ⁻¹' {(t:ℝ)} := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact hMoment (z,t)
  · intro hp
    have hp' : μ p=(t:ℝ) := hp
    let b : T := ⟨p,by change μ p∈Ioo (-c) c; rw [hp']; exact t.2⟩
    let q := d.symm b
    have hD : d q=b := d.apply_symm_apply b
    have ht : q.2=t := by
      have h := hMoment q
      rw [hD] at h
      exact Subtype.ext (h.symm.trans hp')
    refine ⟨q.1,?_⟩
    change (d (q.1,t):M)=p
    rw [←ht,Prod.mk.eta,hD]

/-- The actual original level map is a closed embedded
presentation. It is a proper injective immersion: injectivity
of its differential is inherited from the native product slice,
the genuine normal form diffeomorphism, and the open inclusion. -/
def actualCircleOriginalLevelSubmanifold [T2Space M] [CompactSpace Z]
    (d : Diffeomorph IH IE N T ∞) (t : nativeMomentInterval c) :
    ClosedSubmanifold F Z E M := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let f := actualCircleOriginalLevelMap hμ d t
  have hf := actual_circle_original_level_map_smooth hμ d t
  refine ⟨f,⟨⟨hf,?_⟩,?_,?_⟩⟩
  · intro z
    let j : Z→N := actualNativeCircleReductionSlice t
    let v : T→M := Subtype.val
    have hj : ContMDiff IF IH ∞ j := actual_native_circle_reduction_slice_smooth t
    have hv : ContMDiff IE IE ∞ v := contMDiff_subtype_val
    let L : F→L[ℝ] E := mfderiv IF IE f z
    let A : (F×ℝ)→L[ℝ] E := mfderiv IH IE d (j z)
    let P : E→L[ℝ] E := mfderiv IE IE v (d (j z))
    let K : F→L[ℝ] E := mfderiv IF IE (d ∘ j) z
    let J : F→L[ℝ] (F×ℝ) := mfderiv IF IH j z
    have hL : L=P.comp K := mfderiv_comp z (hv.mdifferentiableAt (by simp))
      ((d.contMDiff.comp hj).mdifferentiableAt (by simp))
    have hP : P=ContinuousLinearMap.id ℝ E := actual_moment_open_subtype_val_mfderiv T (d (j z))
    have hK : K=A.comp J :=
      mfderiv_comp z (d.contMDiff.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
    have hJ : J=ContinuousLinearMap.inl ℝ F ℝ :=
      actual_native_circle_reduction_slice_derivative t z
    have hEq : L=A.comp (ContinuousLinearMap.inl ℝ F ℝ) := by
      rw [hL,hP,ContinuousLinearMap.id_comp,hK,hJ]
    have hd : Injective A := (d.mfderivToContinuousLinearEquiv (by simp) (j z)).injective
    change Injective L
    rw [hEq]
    intro u w h
    change A (u,0)=A (w,0) at h
    exact congrArg Prod.fst (hd h)
  · intro z y h
    exact congrArg Prod.fst (d.injective (Subtype.ext h))
  · intro U hU
    exact (hU.isClosed.preimage hf.continuous).isCompact

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
/-- Actual compactness of any embedded moment level follows from
properness of the original moment and the exact image equality. -/
theorem actual_circle_embedded_level_compact
    (hProper : IsProperMap μ) (j : ClosedSubmanifold F Z E M) (t : ℝ)
    (hj : range j.inclusion=μ ⁻¹' {t}) : CompactSpace Z := by
  refine ⟨?_⟩
  have h := j.closedEmbedding.2.2 _ (hProper.isCompact_preimage (isCompact_singleton : IsCompact ({t} : Set ℝ)))
  rw [←hj,preimage_range] at h
  exact h

section Other

variable {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold 𝓘(ℝ,H) ∞ Y] [T2Space M]
local notation "IY" => 𝓘(ℝ,H)

omit [FiniteDimensional ℝ F] [IsManifold IF ∞ Z] in
/-- Literal comparison of the model slice with any actual original
embedded presentation of the same level. Its smooth lift is
derived from the original (proper) level, and the reverse is the
true first projection of the original inverse normal-form map. -/
theorem actual_circle_original_level_diffeomorphism
    (hProper : IsProperMap μ) (i : ClosedSubmanifold H Y E M) (t : nativeMomentInterval c)
    (hi : range i.inclusion=μ ⁻¹' {(t:ℝ)})
    (d : Diffeomorph IH IE N T ∞)
    (hMoment : ∀ p : N, μ (d p:M)=(p.2:ℝ)) :
    ∃ e : Diffeomorph IF IY Z Y ∞,
      ∀ z, i.inclusion (e z)=actualCircleOriginalLevelMap hμ d t z := by
  letI : CompleteSpace H := FiniteDimensional.complete ℝ H
  letI : CompactSpace Y := actual_circle_embedded_level_compact hProper i (t:ℝ) hi
  let a := actualCircleOriginalLevelMap hμ d t
  have ha := actual_circle_original_level_map_smooth hμ d t
  have haR : range a=range i.inclusion := (actual_circle_original_level_map_range hμ d hMoment t).trans hi.symm
  obtain ⟨f,hf,hA⟩ := actual_compact_embedded_native_smooth_lift_exists i a ha haR.le
  have hA' (z : Z) : i.inclusion (f z)=a z := congrFun hA z
  let v : Y→T := fun y => ⟨i.inclusion y,by
    change μ (i.inclusion y)∈Ioo (-c) c
    have h : i.inclusion y∈μ ⁻¹' {(t:ℝ)} := hi ▸ mem_range_self y
    change μ (i.inclusion y)=(t:ℝ) at h
    rw [h]
    exact t.2⟩
  have hv : ContMDiff IY IE ∞ v := (ContMDiff.subtypeVal_comp_iff T v).mp i.closedEmbedding.1.1
  let g : Y→Z := fun y => (d.symm (v y)).1
  have hg : ContMDiff IY IF ∞ g :=
    actual_native_cylinder_fst_smooth.comp (d.symm.contMDiff.comp hv)
  have hπ (y : Y) : (d.symm (v y)).2=t := by
    have h := hMoment (d.symm (v y))
    rw [d.apply_symm_apply] at h
    have hmem : i.inclusion y∈μ ⁻¹' {(t:ℝ)} := hi ▸ mem_range_self y
    have he : μ (i.inclusion y)=(t:ℝ) := hmem
    exact Subtype.ext (h.symm.trans he)
  have hgf (z : Z) : g (f z)=z := by
    have hV : v (f z)=d (z,t) := Subtype.ext (hA' z)
    change (d.symm (v (f z))).1=z
    rw [hV,d.symm_apply_apply]
  have hfg (y : Y) : f (g y)=y := by
    apply i.closedEmbedding.2.1
    rw [hA']
    change (d ((d.symm (v y)).1,t):M)=i.inclusion y
    rw [←hπ y,Prod.mk.eta,d.apply_symm_apply]
  exact ⟨⟨⟨f,g,hgf,hfg⟩,hf,hg⟩,hA'⟩

end Other

#print axioms actualCircleOriginalLevelMap
#print axioms actual_circle_original_level_map_smooth
#print axioms actual_circle_original_level_map_range
#print axioms actualCircleOriginalLevelSubmanifold
#print axioms actual_circle_embedded_level_compact
#print axioms actual_circle_original_level_diffeomorphism

end CannasHarness.Smooth.Ch30ActualCircleCoupling
