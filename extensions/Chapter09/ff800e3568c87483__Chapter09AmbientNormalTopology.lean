import CannasHarness.Chapter09NonproperProperReduction
import CannasHarness.Chapter09NativeAtlasTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09AmbientNormalTopology
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- Actual original ambient normal fiber, using a positive metric only
ALONG the original inclusion, and its literal original native derivative. -/
def normalFiber (i : N→M) (b : N→PositiveInnerProduct E) (p : N) : Submodule ℝ E where
  carrier := {v | ∀ u : F,(b p).bilinear v ((mfderiv IF IE i p) u)=0}
  zero_mem' := by intro u; simp
  add_mem' := by
    intro v w hv hw u
    change (b p).bilinear (v+w) ((mfderiv IF IE i p) u)=0
    rw [map_add,LinearMap.add_apply,hv u,hw u,add_zero]
  smul_mem' := by
    intro a v hv u
    change (b p).bilinear (a • v) ((mfderiv IF IE i p) u)=0
    rw [map_smul,LinearMap.smul_apply,hv u,smul_zero]

/-- Fixed ORIGINAL ambient normal subspace topology inside N times TM,
not a replacement total space transported from the smaller ambient open. -/
abbrev NormalBundle (i : N→M) (b : N→PositiveInnerProduct E) :=
  {n : N×TangentBundle IE M // n.2.proj=i n.1 ∧ n.2.snd∈normalFiber (E := E) (F := F) i b n.1}

def normalPoint {i : N→M} {b : N→PositiveInnerProduct E}
    (p : N) (v : normalFiber (E := E) (F := F) i b p) : NormalBundle (E := E) (F := F) i b :=
  ⟨(p,⟨i p,v.val⟩),rfl,v.property⟩

variable (W : TopologicalSpace.Opens M) (S : ClosedSubmanifold F N E W)
  (g : SmoothRiemannianMetric E W)

def ambientInclusion : N→M := (Subtype.val : W→M) ∘ S.inclusion

def metricAlong (p : N) : PositiveInnerProduct E := g.metric (S.inclusion p)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
theorem derivative_original (p : N) :
    (mfderiv IF IE S.inclusion p : F→L[ℝ]E)=mfderiv IF IE (ambientInclusion W S) p := by
  let i := ambientInclusion W S
  have hi : ContMDiff IF IE ∞ i :=
    (contMDiff_subtype_val (I := IE) (U := W) (n := ∞)).comp S.closedEmbedding.1.1
  have hh := Ch09OpenAmbientDerivative.lift_mfderiv_eq W i (fun p=>(S.inclusion p).property) hi p
  have hf : Ch09OpenAmbientDerivative.lift W i (fun p=>(S.inclusion p).property)=S.inclusion := rfl
  rwa [hf] at hh

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
theorem normalFiber_eq (p : N) :
    normalFiber (E := E) (F := F) (ambientInclusion W S) (metricAlong W S g) p=orthogonalNormalFiber S g p := by
  ext v
  change (∀ u : F,(g.metric (S.inclusion p)).bilinear v
      ((mfderiv IF IE (ambientInclusion W S) p) u)=0) ↔
    ∀ u : F,(g.metric (S.inclusion p)).bilinear v ((mfderiv IF IE S.inclusion p) u)=0
  rw [← derivative_original W S p]
  rfl

/-- Actual quotient of ORIGINAL ambient tangent space by the ORIGINAL
di(TN), identified with actual normal representatives along i. -/
def quotientNormal (p : N) :
    (E ⧸ (show F→L[ℝ]E from mfderiv IF IE (ambientInclusion W S) p).toLinearMap.range) ≃ₗ[ℝ]
      normalFiber (E := E) (F := F) (ambientInclusion W S) (metricAlong W S g) p := by
  rw [normalFiber_eq W S g p,← derivative_original W S p]
  exact Ch09NativeNormalFiber.quotientNormal S g p

def toAmbient (n : OrthogonalNormalBundle S g) :
    NormalBundle (E := E) (F := F) (ambientInclusion W S) (metricAlong W S g) :=
  ⟨(n.val.1,⟨(n.val.2.proj:M),n.val.2.snd⟩),
    congrArg (Subtype.val : W→M) n.property.1,
    (normalFiber_eq W S g n.val.1).symm ▸ n.property.2⟩

def fromAmbient (n : NormalBundle (E := E) (F := F) (ambientInclusion W S) (metricAlong W S g)) :
    OrthogonalNormalBundle S g :=
  ⟨(n.val.1,⟨S.inclusion n.val.1,n.val.2.snd⟩),rfl,
    (normalFiber_eq W S g n.val.1) ▸ n.property.2⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
theorem toAmbient_tangent (n : OrthogonalNormalBundle S g) :
    (toAmbient W S g n).val.2=
      tangentMap IE IE (Subtype.val : W→M) n.val.2 :=
  (Ch09OpenTangentTransport.tangentMap_subtype_fiber (E := E) W n.val.2.proj n.val.2.snd).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
theorem fromAmbient_tangent (n : NormalBundle (E := E) (F := F) (ambientInclusion W S) (metricAlong W S g)) :
    (fromAmbient W S g n).val.2=
      Ch09OpenTangentTransport.tangentLift (E := E) W
        ⟨n.val.2,by change n.val.2.proj∈W;rw [n.property.1];exact (S.inclusion n.val.1).property⟩ := by
  refine Bundle.TotalSpace.ext (Subtype.ext n.property.1.symm) ?_
  exact heq_of_eq rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
theorem to_from (n : NormalBundle (E := E) (F := F) (ambientInclusion W S) (metricAlong W S g)) :
    toAmbient W S g (fromAmbient W S g n)=n := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact Bundle.TotalSpace.ext n.property.1.symm (heq_of_eq rfl)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
theorem from_to (n : OrthogonalNormalBundle S g) :
    fromAmbient W S g (toAmbient W S g n)=n := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact Bundle.TotalSpace.ext n.property.1.symm (heq_of_eq rfl)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
theorem toAmbient_continuous : Continuous (toAmbient W S g) := by
  have hN : Continuous (fun n : OrthogonalNormalBundle S g=>n.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hT : Continuous (fun n : OrthogonalNormalBundle S g=>
      tangentMap IE IE (Subtype.val : W→M) n.val.2) :=
    ((contMDiff_subtype_val (I := IE) (U := W) (n := ∞)).continuous_tangentMap (by simp)).comp
      (continuous_snd.comp continuous_subtype_val)
  have hh : Continuous (fun n : OrthogonalNormalBundle S g=>(toAmbient W S g n).val) := by
    have heq : (fun n : OrthogonalNormalBundle S g=>(toAmbient W S g n).val)=
        (fun n=>(n.val.1,tangentMap IE IE (Subtype.val : W→M) n.val.2)) :=
      funext (fun n=>Prod.ext rfl (toAmbient_tangent W S g n))
    rw [heq]
    exact hN.prodMk hT
  exact hh.subtype_mk _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
theorem fromAmbient_continuous : Continuous (fromAmbient W S g) := by
  have hN : Continuous (fun n : NormalBundle (E := E) (F := F) (ambientInclusion W S) (metricAlong W S g)=>n.val.1) :=
    continuous_fst.comp continuous_subtype_val
  let j (n : NormalBundle (E := E) (F := F) (ambientInclusion W S) (metricAlong W S g)) :
      Ch09OpenTangentTransport.tangentOpen (E := E) W :=
    ⟨n.val.2,by change n.val.2.proj∈W;rw [n.property.1];exact (S.inclusion n.val.1).property⟩
  have hj : Continuous j := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hT : Continuous (fun n : NormalBundle (E := E) (F := F) (ambientInclusion W S) (metricAlong W S g)=>
      Ch09OpenTangentTransport.tangentLift (E := E) W (j n)) :=
    (Ch09OpenTangentTransport.tangentLift_smooth (E := E) W).continuous.comp hj
  have hh : Continuous (fun n : NormalBundle (E := E) (F := F) (ambientInclusion W S) (metricAlong W S g)=>
      (fromAmbient W S g n).val) := by
    have heq : (fun n : NormalBundle (E := E) (F := F) (ambientInclusion W S) (metricAlong W S g)=>
        (fromAmbient W S g n).val)=
      (fun n=>(n.val.1,Ch09OpenTangentTransport.tangentLift (E := E) W (j n))) :=
      funext (fun n=>Prod.ext rfl (fromAmbient_tangent W S g n))
    rw [heq]
    exact hN.prodMk hT
  exact hh.subtype_mk _

/-- Actual normal-space homeomorphism, preserving both original
ambient base and literal velocity and the existing subspace topology. -/
def normalHomeomorph :
    OrthogonalNormalBundle S g≃ₜNormalBundle (E := E) (F := F) (ambientInclusion W S) (metricAlong W S g) where
  toFun := toAmbient W S g
  invFun := fromAmbient W S g
  left_inv := from_to W S g
  right_inv := to_from W S g
  continuous_toFun := toAmbient_continuous W S g
  continuous_invFun := fromAmbient_continuous W S g

#print axioms derivative_original
#print axioms normalFiber_eq
#print axioms quotientNormal
#print axioms toAmbient_tangent
#print axioms fromAmbient_tangent
#print axioms to_from
#print axioms from_to
#print axioms toAmbient_continuous
#print axioms fromAmbient_continuous
#print axioms normalHomeomorph
end CannasHarness.Smooth.Ch09AmbientNormalTopology
