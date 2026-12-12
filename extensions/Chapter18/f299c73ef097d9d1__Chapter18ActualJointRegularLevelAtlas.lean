import CannasHarness.Chapter18ActualJointRegularProjectionChart
import CannasHarness.CodexAIGCSelectedStatements

/-! The level is the literal joint-map level subtype with its inherited
topology. The smooth structure is genuinely assembled from original
projection charts. Prove the smooth closed embedding by the actual
inclusion and identify its true native tangent image. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology ChartedSpace ContinuousLinearMap
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular

variable {E M F Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
local notation "IM" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IQ" => 𝓘(ℝ,Q)
local notation "IP" => 𝓘(ℝ,F × Q)
abbrev JointLevel (f : M → F) (c : F) := {p : M // f p = c}

/-- The level charts are restrictions of these actual ambient
projection charts, each of which carries its genuine smooth inverse. -/
structure JointRegularAtlasData (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (f : M → F) (c : F) where
  ambient : JointLevel f c → PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F × Q) M (F × Q) ∞
  contains : ∀ p, p.val ∈ (ambient p).source
  projection : ∀ p q, q ∈ (ambient p).source → (ambient p q).1 = f q

namespace JointRegularAtlasData

variable {f : M → F} {c : F} (D : JointRegularAtlasData (E := E) Q f c)

/-- The actual inverse normal form maps the horizontal slice into the
same original level, not just into an abstract diffeomorphic model. -/
theorem inverse_slice_mem (p : JointLevel f c) {k : Q} (hk : (c,k) ∈ (D.ambient p).target) :
    f ((D.ambient p).symm (c,k)) = c := by
  let A := D.ambient p
  exact (D.projection p _ (A.toPartialEquiv.map_target hk)).symm.trans
    (congrArg Prod.fst (A.toPartialEquiv.right_inv hk))

/-- A genuine open chart of the full original level. -/
def patch (p : JointLevel f c) : OpenPartialHomeomorph (JointLevel f c) Q := by
  classical
  let A := D.ambient p
  let W := A.toOpenPartialHomeomorph
  have hlev (q : JointLevel f c) (hq : q.val ∈ W.source) :
      (c,(W q.val).2) = W q.val := Prod.ext ((D.projection p _ hq).trans q.property).symm rfl
  refine {
    toFun := fun q => (W q.val).2
    invFun := fun k => if hk : (c,k) ∈ W.target then
      ⟨W.symm (c,k),D.inverse_slice_mem p hk⟩ else p
    source := Subtype.val ⁻¹' W.source
    target := (fun k => (c,k)) ⁻¹' W.target
    map_source' := ?_,map_target' := ?_,left_inv' := ?_,right_inv' := ?_,
    open_source := W.open_source.preimage continuous_subtype_val
    open_target := W.open_target.preimage (continuous_const.prodMk continuous_id)
    continuousOn_toFun := continuous_snd.comp_continuousOn
      (W.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h))
    continuousOn_invFun := ?_ }
  · intro q hq
    change (c,(W q.val).2) ∈ W.target
    rw [hlev q hq]
    exact W.map_source hq
  · intro k hk
    change (c,k) ∈ W.target at hk
    change (if ht : (c,k) ∈ W.target then _ else p).val ∈ W.source
    rw [dif_pos hk]
    exact W.map_target hk
  · intro q hq
    have ht : (c,(W q.val).2) ∈ W.target := hlev q hq ▸ W.map_source hq
    apply Subtype.ext
    change (if ht : (c,(W q.val).2) ∈ W.target then _ else p).val = q.val
    rw [dif_pos ht]
    change W.symm (c,(W q.val).2) = q.val
    rw [hlev q hq]
    exact W.left_inv hq
  · intro k hk
    change (c,k) ∈ W.target at hk
    change (W (if ht : (c,k) ∈ W.target then _ else p).val).2 = k
    rw [dif_pos hk]
    exact congrArg Prod.snd (W.right_inv hk)
  · apply continuousOn_iff_continuous_restrict.mpr
    apply continuous_induced_rng.mpr
    let b : ((fun k : Q => (c,k)) ⁻¹' W.target) → W.target := fun t => ⟨(c,t.val),t.property⟩
    have hb : Continuous b :=
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    have hW := W.continuousOn_symm.restrict.comp hb
    convert hW using 1
    funext k
    change (if ht : (c,k.val) ∈ W.target then _ else p).val = W.symm (c,k.val)
    have hk : (c,k.val) ∈ W.target := k.property
    rw [dif_pos hk]

theorem patch_contains (p : JointLevel f c) : p ∈ (D.patch p).source := D.contains p

theorem patch_inverse_val (p : JointLevel f c) {k : Q} (hk : k ∈ (D.patch p).target) :
    ((D.patch p).symm k).val = (D.ambient p).symm (c,k) := by
  classical
  change (c,k) ∈ (D.ambient p).target at hk
  change (if ht : (c,k) ∈ (D.ambient p).target then _ else p).val = _
  rw [dif_pos hk]
  rfl

/-- The induced charted space on the original subtype, with no
separate postulated submanifold topology. -/
@[implicit_reducible]
def chartedSpace : ChartedSpace Q (JointLevel f c) where
  atlas := range D.patch
  chartAt := D.patch
  mem_chart_source := D.patch_contains
  chart_mem_atlas p := mem_range_self p

private theorem slice_smooth : ContMDiff IQ IP ∞ (fun k : Q => (c,k)) :=
  (contDiff_const.prodMk contDiff_id).contMDiff

/-- Smooth chart transitions are compositions of the genuine ambient
inverse and forward charts with the affine level slice and projection. -/
theorem isManifold :
    letI := D.chartedSpace
    IsManifold IQ ∞ (JointLevel f c) := by
  letI := D.chartedSpace
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  let B := D.patch p
  let C := D.patch q
  let A := D.ambient p
  let A' := D.ambient q
  let U := (B.symm.trans C).source
  suffices hh : ContDiffOn ℝ ∞ (B.symm.trans C : Q → Q) U by
    simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Set.range_id,
      Function.comp_id,Function.id_comp,preimage_id,inter_univ] using hh
  have hA (k : Q) (hk : k ∈ U) : (c,k) ∈ A.target := hk.1
  have hA' (k : Q) (hk : k ∈ U) : A.symm (c,k) ∈ A'.source := by
    have he : (B.symm k).val ∈ A'.source := hk.2
    rwa [D.patch_inverse_val p hk.1] at he
  have hS : ContMDiffOn IQ IM ∞ (fun k : Q => A.symm (c,k)) U :=
    A.symm.contMDiffOn.comp (slice_smooth (c := c) (Q := Q)).contMDiffOn hA
  have hQ : ContMDiffOn IQ IP ∞ (fun k : Q => A' (A.symm (c,k))) U :=
    A'.contMDiffOn.comp hS hA'
  have hP : ContMDiff IP IQ ∞ (ContinuousLinearMap.snd ℝ F Q) :=
    (ContinuousLinearMap.snd ℝ F Q).contDiff.contMDiff
  apply (hP.comp_contMDiffOn hQ).contDiffOn.congr
  intro k hk
  change (A' (B.symm k).val).2 = (A' (A.symm (c,k))).2
  rw [D.patch_inverse_val p hk.1]

/-- The subtype inclusion is smooth in the actual installed atlas. -/
theorem inclusion_contMDiff :
    letI := D.chartedSpace
    ContMDiff IQ IM ∞ (Subtype.val : (JointLevel f c) → M) := by
  letI := D.chartedSpace
  letI := D.isManifold
  intro p
  let A := D.ambient p
  let e := D.patch p
  have hp : p ∈ e.source := D.patch_contains p
  have he : ContMDiffAt IQ IQ ∞ e p :=
    (contMDiffOn_chart (I := IQ) p hp).contMDiffAt (e.open_source.mem_nhds hp)
  have hy : (c,e p) ∈ A.target := e.map_source hp
  have hI := (A.symm.contMDiffOn _ hy).contMDiffAt (A.open_target.mem_nhds hy)
  have hE := hI.comp p ((slice_smooth (c := c) (Q := Q)).contMDiffAt.comp p he)
  apply hE.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  have h := D.patch_inverse_val p (e.map_source hq)
  change (e.symm (e q)).val = A.symm (c,e q) at h
  exact (congrArg Subtype.val (e.left_inv hq)).symm.trans h

/-- Injection of the real differential of the subtype inclusion.
The actual smooth level chart equals ambient projection after this
inclusion, so its invertible chart derivative detects tangents. -/
theorem inclusion_mfderiv_injective :
    letI := D.chartedSpace
    ∀ p : JointLevel f c, Injective (mfderiv IQ IM (Subtype.val : (JointLevel f c) → M) p) := by
  letI := D.chartedSpace
  letI := D.isManifold
  intro p
  let A := D.ambient p
  let e := D.patch p
  let d : Q →L[ℝ] E := mfderiv IQ IM (Subtype.val : (JointLevel f c) → M) p
  let L : F × Q →L[ℝ] Q := ContinuousLinearMap.snd ℝ F Q
  let B : E →L[ℝ] F × Q := mfderiv IM IP A p.val
  have hp : p.val ∈ A.source := D.contains p
  have ha : HasMFDerivAt IM IP A p.val B :=
    (((A.contMDiffOn p.val hp).contMDiffAt (A.open_source.mem_nhds hp)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hi : HasMFDerivAt IQ IM (Subtype.val : (JointLevel f c) → M) p d :=
    (D.inclusion_contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have hL : HasMFDerivAt IP IQ L (A p.val) L := L.hasFDerivAt.hasMFDerivAt
  have he : HasMFDerivAt IQ IQ e p (L.comp (B.comp d)) := by
    change HasMFDerivAt IQ IQ (L ∘ A ∘ (Subtype.val : JointLevel f c → M)) p (L.comp (B.comp d))
    exact hL.comp p (ha.comp p hi)
  have hI := (isInvertible_mfderiv_extChartAt (I := IQ) (mem_extChartAt_source p)).injective
  change Injective (mfderiv IQ IQ e p) at hI
  intro v w hvw
  apply hI
  rw [he.mfderiv]
  exact congrArg (fun z : E => L (B z)) hvw

end JointRegularAtlasData

section regular
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ Q]
  [IsManifold 𝓘(ℝ,E) ∞ M]

/-- No atlas is supplied: at every point choose only the actual
projection chart obtained from the named derivative. -/
def actualJointRegularAtlas (f : M → F) (c : F)
    (hf : ContMDiff IM IF ∞ f)
    (hreg : ∀ p : JointLevel f c, Surjective (mfderiv IM IF f p.val))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + Module.finrank ℝ Q) :
    JointRegularAtlasData (E := E) Q f c where
  ambient p := (actualJointMap_projectionChart f hf p.val (hreg p) hdim).choose
  contains p := (actualJointMap_projectionChart f hf p.val (hreg p) hdim).choose_spec.1
  projection p := (actualJointMap_projectionChart f hf p.val (hreg p) hdim).choose_spec.2

namespace JointRegularAtlasData

variable {f : M → F} {c : F} (D : JointRegularAtlasData (E := E) Q f c)

/-- This is the literal level, not just some immersion with the same
dimension: the inclusion is proper since the original fiber is closed. -/
def closedSubmanifold (hf : ContMDiff IM IF ∞ f) :
    letI := D.chartedSpace
    letI := D.isManifold
    ClosedSubmanifold Q (JointLevel f c) E M := by
  letI := D.chartedSpace
  letI := D.isManifold
  have hc : IsClosed (f ⁻¹' ({c} : Set F)) := isClosed_singleton.preimage hf.continuous
  exact ⟨Subtype.val,⟨⟨D.inclusion_contMDiff,D.inclusion_mfderiv_injective⟩,
    Subtype.val_injective,fun _ h => hc.isClosedEmbedding_subtypeVal.isCompact_preimage h⟩⟩

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ Q] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Identify the image of the actual inclusion derivative with the
literal kernel of the original joint derivative, at each level point. -/
theorem inclusion_range_eq_joint_kernel (hf : ContMDiff IM IF ∞ f)
    (hreg : ∀ p : JointLevel f c, Surjective (mfderiv IM IF f p.val))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + Module.finrank ℝ Q) :
    letI := D.chartedSpace
    ∀ p : JointLevel f c, (mfderiv IQ IM (Subtype.val : (JointLevel f c) → M) p).range =
      (mfderiv IM IF f p.val).ker := by
  letI := D.chartedSpace
  letI := D.isManifold
  intro p
  let A : Q →L[ℝ] E := mfderiv IQ IM (Subtype.val : (JointLevel f c) → M) p
  let B : E →L[ℝ] F := mfderiv IM IF f p.val
  have h₀ : f ∘ (Subtype.val : (JointLevel f c) → M) = fun _ => c := funext fun q => q.property
  have hh := mfderiv_comp p (hf.mdifferentiableAt (by simp)) (D.inclusion_contMDiff.mdifferentiableAt (by simp))
  rw [h₀,mfderiv_const] at hh
  have hAB : B.comp A = 0 := hh.symm
  have hle : A.range ≤ B.ker := by
    rintro _ ⟨u,rfl⟩
    exact DFunLike.congr_fun hAB u
  have hA : Module.finrank ℝ A.range = Module.finrank ℝ Q :=
    (LinearEquiv.ofInjective A.toLinearMap (D.inclusion_mfderiv_injective p)).finrank_eq.symm
  have hB : Module.finrank ℝ B.ker = Module.finrank ℝ Q := by
    have hd := LinearMap.finrank_range_add_finrank_ker B.toLinearMap
    rw [LinearMap.range_eq_top.mpr (hreg p),finrank_top,hdim] at hd
    exact Nat.add_left_cancel hd
  change A.range = B.ker
  exact Submodule.eq_of_le_of_finrank_eq hle (hA.trans hB.symm)

end JointRegularAtlasData
end regular

#print axioms JointRegularAtlasData.isManifold
#print axioms JointRegularAtlasData.inclusion_contMDiff
#print axioms JointRegularAtlasData.inclusion_mfderiv_injective
#print axioms JointRegularAtlasData.closedSubmanifold
#print axioms JointRegularAtlasData.inclusion_range_eq_joint_kernel
end CannasHarness.Smooth.Ch18JointRegular
