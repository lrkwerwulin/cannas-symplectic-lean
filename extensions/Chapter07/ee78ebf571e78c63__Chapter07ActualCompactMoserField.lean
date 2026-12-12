import CannasHarness.Chapter07ActualCompactCutoff
import CannasHarness.Chapter07NativeFieldCutoffExtension
import CannasHarness.Chapter07RelativeMoserFieldSmooth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch07ActualCompactMoserField
open Ch07ActualCompactCutoff Ch07NativeFieldCutoffExtension
open Ch07RelativeMoserNeighborhood Ch07RelativeInverseContraction Ch07RelativeMoserFieldSmooth
open Ch16BanyagaPencil Ch07NativePencilOpen
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,ℝ×E)
local instance chartedProd : ChartedSpace (ℝ×E) (ℝ×M) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ×M)
  infer_instance
local instance productManifold : IsManifold IP ∞ (ℝ×M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := IR) (I' := IE) ℝ M

/-- Actual output data, not an assumed cutoff or field/flow provider.
The agreement set is a genuine open neighborhood of [0,1] times S. -/
structure CompactMoserFieldData (S : ClosedSubmanifold F N E M)
    (w₀ w₁ : SymplecticForm E M) where
  neighborhood : Set M
  open_neighborhood : IsOpen neighborhood
  contains_submanifold : range S.inclusion⊆neighborhood
  primitive : Form E M 1
  primitive_smooth : Form.IsSmoothOn primitive neighborhood
  primitive_diff : ∀ p∈neighborhood,primitive.exteriorDerivative p=(w₁.form-w₀.form) p
  primitive_zero : ∀ q : N,primitive (S.inclusion q)=0
  field : ℝ→(x : M)→TangentSpace IE x
  supportSet : Set M
  compact_supportSet : IsCompact supportSet
  spatial_zero : ∀ x∉supportSet,∀ t : ℝ,field t x=0
  time_zero : ∀ t∉Icc (-2 : ℝ) 3,∀ x : M,field t x=0
  native_spatial_smooth : ContMDiff IP (IE).tangent ∞
    (fun z : ℝ×M=>(⟨z.2,field z.1 z.2⟩ : TangentBundle IE M))
  native_zero_suspension_smooth : ContMDiff IP (IP).tangent ∞
    (fun z : ℝ×M=>(⟨z,(0,show E from field z.1 z.2)⟩ : TangentBundle IP (ℝ×M)))
  agreementSet : Set (ℝ×M)
  open_agreementSet : IsOpen agreementSet
  contains_closed_strip : timeInterval×ˢrange S.inclusion⊆agreementSet
  agreement : ∀ z∈agreementSet,field z.1 z.2=moserField w₀ w₁ primitive z.1 z.2
  image_in_neighborhood : ∀ z∈agreementSet,z.2∈neighborhood
  original_nondegenerate : ∀ z∈agreementSet,pointNondegenerate (pencil w₀ w₁ z.1) z.2
  fixed_submanifold : ∀ (q : N) (t : ℝ),field t (S.inclusion q)=0

/-- From the ORIGINAL relative Moser inputs and compactness of S,
construct actual globally smooth compact-spatial/compact-time field
data agreeing with the true native inverse field near [0,1] times S.
No cutoff, support, extension or flow is supplied. -/
theorem exists_actual_compact_moser_field [CompactSpace N] [Nonempty N]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (heq : ∀ q : N,w₀.form (S.inclusion q)=w₁.form (S.inclusion q)) :
    Nonempty (CompactMoserFieldData S w₀ w₁) := by
  obtain ⟨U,α,hU,hi,hα,hd,hz,hnd⟩ := exists_original_relative_moser_data S w₀ w₁ heq
  let X := moserField w₀ w₁ α
  let D := fieldDomain w₀ w₁ U
  let O : Set (ℝ×M) := D∩(Ioo (-1 : ℝ) 2×ˢuniv)
  have hO : IsOpen O := (fieldDomain_open w₀ w₁ U hU).inter (isOpen_Ioo.prod isOpen_univ)
  let K : Set (ℝ×M) := timeInterval×ˢrange S.inclusion
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_range S.closedEmbedding.1.1.continuous)
  have hKO : K⊆O := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    refine ⟨⟨hi hx,hnd t ht x (hi hx)⟩,?_,mem_univ x⟩
    constructor <;> linarith [ht.1,ht.2]
  obtain ⟨ρ,L,P,hρ,hL,hsupp,hLO,hP,hKP,hPO,hOne,_⟩ :=
    exists_native_compact_cutoff (E := ℝ×E) K O hK hO hKO
  let W := cutField ρ X
  have hX := (moserField_section_smoothOn w₀ w₁ α U hU hα).mono (show O⊆D from inter_subset_left)
  have hW := cutoff_spatial_section_smooth X O hO hX ρ hρ (hsupp.trans hLO)
  have hZ := cutoff_zeroSuspension_smooth X O hO hX ρ hρ (hsupp.trans hLO)
  have hZero (z : ℝ×M) (hzL : z∉L) : W z.1 z.2=0 := by
    have hρ0 : ρ z=0 := image_eq_zero_of_notMem_tsupport (fun hz=>hzL (hsupp hz))
    change ρ z•X z.1 z.2=0
    rw [hρ0,zero_smul]
  let Kx : Set M := Prod.snd '' L
  refine ⟨{
    neighborhood := U
    open_neighborhood := hU
    contains_submanifold := hi
    primitive := α
    primitive_smooth := hα
    primitive_diff := hd
    primitive_zero := hz
    field := W
    supportSet := Kx
    compact_supportSet := hL.image continuous_snd
    spatial_zero := ?_
    time_zero := ?_
    native_spatial_smooth := hW
    native_zero_suspension_smooth := hZ
    agreementSet := P
    open_agreementSet := hP
    contains_closed_strip := hKP
    agreement := ?_
    image_in_neighborhood := fun z hz=>(hPO hz).1.1
    original_nondegenerate := fun z hz=>(hPO hz).1.2
    fixed_submanifold := ?_ }⟩
  · intro x hx t
    exact hZero (t,x) (fun h=>hx ⟨(t,x),h,rfl⟩)
  · intro t ht x
    apply hZero (t,x)
    intro h
    have hh := (hLO h).2.1
    apply ht
    constructor <;> linarith [hh.1,hh.2]
  · intro z hz
    change ρ z•X z.1 z.2=X z.1 z.2
    rw [hOne z hz,one_smul]
  · intro q t
    change ρ (t,S.inclusion q)•X t (S.inclusion q)=0
    have hXzero : X t (S.inclusion q)=0 := field_zero_on_original S w₀ w₁ α hz q t
    rw [hXzero,smul_zero]

#print axioms exists_actual_compact_moser_field
end CannasHarness.Smooth.Ch07ActualCompactMoserField
