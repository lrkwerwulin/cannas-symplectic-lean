import CannasHarness.Chapter10ActualOriginalContactReebChart
import CannasHarness.Chapter07ActualCompactSpatialCutoff
import CannasHarness.Chapter30ActualSmoothCompleteAutonomousFlow

/-! The true Reeb chart of the original contact structure supplies
a genuine smooth model flow on a uniform neighborhood of its center.
The auxiliary compact cutoff is identically one there. The literal
normalized Pfaff equations hold at the actual flow endpoint. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
noncomputable section
open Set Function Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10ActualContactReebFlow
open Ch10ActualOriginalContactReebChart Chapter07ActualCompactSpatialCutoff
open Ch30ActualCircleCoupling Ch27NativeCompactFlow
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR

omit [FiniteDimensional ℝ E] in
/-- The true native tangent section of an ordinary model smooth field. -/
def actual_model_smooth_vector_field (X : E→E) (hX : ContDiff ℝ ∞ X) :
    SmoothVectorField E E := by
  let g : E→ModelProd E E := fun x=>(x,X x)
  have hg : ContMDiff IE (IE).tangent ∞ g := by
    change ContMDiff IE (ModelWithCorners.prod IE IE) ∞ g
    rw [←modelWithCornersSelf_prod]
    exact (contDiff_id.prodMk hX).contMDiff
  have h : ContMDiff (IE).tangent (IE).tangent ∞
      ((tangentBundleModelSpaceHomeomorph IE).symm : ModelProd E E→TangentBundle IE E) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm
  exact ⟨X,h.comp hg⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem exists_model_contact_compact_reeb_extension
    {H : ContactStructure E M} {p : M} (A : ActualOriginalContactReebChart H p) :
    ∃ (V : SmoothVectorField E E) (W : Set E),
      IsCompact (closure {y | V.atPoint y≠0}) ∧ IsOpen W ∧ chartAt E p p∈W ∧
      W⊆A.modelDomain ∧ ∀ y∈W,(show E from V.atPoint y)=A.reebField y := by
  let c := chartAt E p p
  let B : ℝ×E→E := fun z=>A.reebField z.2
  have hs : ContDiffOn ℝ ∞ B (univ×ˢA.modelDomain) :=
    A.reeb_smooth.comp contDiff_snd.contDiffOn (fun _ hz=>hz.2)
  obtain ⟨U,C,L,hU,hCU,hC,_,hL,hEq,hZero⟩ :=
    exists_actual_relative_family_compact_spatial_support (K:=({c}:Set E)) isCompact_singleton
      A.model_open (singleton_subset_iff.mpr A.model_center_mem) B hs
  let W := U∩A.modelDomain
  let X : E→E := fun y=>L (0,y)
  have hX : ContDiff ℝ ∞ X := contDiffOn_univ.mp
    (hL.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _=>⟨mem_univ _,mem_univ _⟩))
  let V := actual_model_smooth_vector_field X hX
  have hK : IsCompact (closure {y | V.atPoint y≠0}) := by
    apply hC.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hC.isClosed
    intro y hy
    by_contra! hNC
    exact hy (hZero 0 y hNC)
  exact ⟨V,W,hK,hU.inter A.model_open,⟨hCU (mem_singleton c),A.model_center_mem⟩,
    inter_subset_right,fun _ hy=>hEq ⟨mem_univ _,hy.1⟩⟩

structure ActualContactReebFlowGerm
    {H : ContactStructure E M} {p : M} (A : ActualOriginalContactReebChart H p) where
  field : SmoothVectorField E E
  flow : ActualNativeCompleteFlow field
  flow_smooth : ContMDiff IP IE ∞ flow.eval
  radii : ℝ
  positive : 0<radii
  localDomain : Set E
  local_open : IsOpen localDomain
  center_in_local : chartAt E p p∈localDomain
  local_in_model : localDomain⊆A.modelDomain
  field_agrees : ∀ y∈localDomain,(show E from field.atPoint y)=A.reebField y
  flow_stays : ∀ y∈ball (chartAt E p p) radii,∀ t∈Ioo (-radii) radii,
    flow.eval (y,t)∈localDomain

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Compactifying the auxiliary Euclidean field does not alter its
actual flow equations on the original small chart. No completeness
or flow assumption is placed on the original contact manifold. -/
theorem exists_actual_contact_reeb_flow_germ {H : ContactStructure E M} {p : M}
    (A : ActualOriginalContactReebChart H p) : Nonempty (ActualContactReebFlowGerm A) := by
  obtain ⟨V,W,hK,hW,hPW,hWV,hEq⟩ := exists_model_contact_compact_reeb_extension A
  obtain ⟨Φ,hΦ⟩ := actual_native_smooth_compactly_supported_complete_flow V hK
  let c := chartAt E p p
  have ho : IsOpen (Φ.eval ⁻¹' W) := hW.preimage Φ.joint
  have hp : (c,(0:ℝ))∈Φ.eval ⁻¹' W := by
    change Φ.eval (c,0)∈W
    rwa [Φ.zero]
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp ho (c,(0:ℝ)) hp
  refine ⟨⟨V,Φ,hΦ,r,hr,W,hW,hPW,hWV,hEq,?_⟩⟩
  intro y hy t ht
  apply hB
  change dist (y,t) (c,0)<r
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
  exact ⟨hy,abs_lt.mpr ht⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actual_contact_reeb_flow_normalized_time {H : ContactStructure E M} {p : M}
    {A : ActualOriginalContactReebChart H p} (P : ActualContactReebFlowGerm A)
    {y : E} (hy : y∈ball (chartAt E p p) P.radii)
    {t : ℝ} (ht : t∈Ioo (-P.radii) P.radii) :
    let γ : ℝ→E := fun s=>P.flow.eval (y,s)
    A.definingForm.inChart p (γ t) ![deriv γ t]=1 ∧
      ∀ v : E,extDeriv (A.definingForm.inChart p) (γ t) ![deriv γ t,v]=0 := by
  dsimp only
  let γ := fun s=>P.flow.eval (y,s)
  let q := γ t
  have hV : q∈P.localDomain := P.flow_stays y hy t ht
  have hQ : q∈A.modelDomain := P.local_in_model hV
  have h := (P.flow.derivative y t).hasFDerivAt.hasDerivAt
  have hD : deriv γ t=(show E from P.field.atPoint q) := by
    have hD' := h.deriv
    change deriv γ t=(1:ℝ) • (show E from P.field.atPoint q) at hD'
    simpa only [one_smul] using hD'
  change A.definingForm.inChart p q ![deriv γ t]=1 ∧
    ∀ v : E,extDeriv (A.definingForm.inChart p) q ![deriv γ t,v]=0
  rw [hD,P.field_agrees q hV]
  exact ⟨A.reeb_normalization q hQ,A.reeb_exterior_null q hQ⟩

#print axioms actual_model_smooth_vector_field
#print axioms exists_model_contact_compact_reeb_extension
#print axioms exists_actual_contact_reeb_flow_germ
#print axioms actual_contact_reeb_flow_normalized_time
end CannasHarness.Smooth.Ch10ActualContactReebFlow

