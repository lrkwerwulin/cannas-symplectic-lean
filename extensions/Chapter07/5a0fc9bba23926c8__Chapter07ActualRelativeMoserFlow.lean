import CannasHarness.Chapter07ActualCompactMoserField
import CannasHarness.Chapter07NoncompactTimeIntegration
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch07ActualRelativeMoserFlow
open Ch07ActualCompactMoserField Ch07NoncompactTimeIntegration
open Ch07RelativeInverseContraction Ch07NativePencilOpen Ch16BanyagaPencil

section CompactTime
variable {X : Type*} [TopologicalSpace X]

def closedTimeCore (O : Set (ℝ×X)) : Set X :=
  {x | ∀ t∈Icc (0 : ℝ) 1,(t,x)∈O}

/-- Actual compact-time tube lemma, not an assertion that arbitrary
infinite intersections of opens are open. -/
theorem closedTimeCore_open (O : Set (ℝ×X)) (hO : IsOpen O) : IsOpen (closedTimeCore O) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hprod : Icc (0 : ℝ) 1×ˢ({x} : Set X)⊆O := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    have hxy : y=x := mem_singleton_iff.mp hy
    subst y
    exact hx t ht
  obtain ⟨A,B,_,hB,hIA,hxB,hAB⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hO hprod
  apply Filter.mem_of_superset (hB.mem_nhds (hxB (mem_singleton x)))
  intro y hy t ht
  exact hAB (show (t,y)∈A×ˢB from ⟨hIA ht,hy⟩)
end CompactTime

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

/-- Actual output flow data for original relative Moser step4. The
isotopy is globally a genuine family of native diffeomorphisms, but
the unmodified Moser equation is asserted only on the constructed
common initial neighborhood and original closed unit times. -/
structure RelativeMoserFlowData (S : ClosedSubmanifold F N E M)
    (w₀ w₁ : SymplecticForm E M) where
  formDomain : Set M
  open_formDomain : IsOpen formDomain
  primitive : Form E M 1
  primitive_smooth : Form.IsSmoothOn primitive formDomain
  primitive_diff : ∀ p∈formDomain,primitive.exteriorDerivative p=(w₁.form-w₀.form) p
  primitive_zero : ∀ q : N,primitive (S.inclusion q)=0
  initialDomain : Set M
  open_initialDomain : IsOpen initialDomain
  contains_submanifold : range S.inclusion⊆initialDomain
  initialDomain_subset : initialDomain⊆formDomain
  isotopy : Isotopy E M
  fixed_submanifold : ∀ (q : N) (t : ℝ),isotopy.atTime t (S.inclusion q)=S.inclusion q
  stays : ∀ t∈timeInterval,∀ x∈initialDomain,isotopy.atTime t x∈formDomain
  original_nondegenerate : ∀ t∈timeInterval,∀ x∈initialDomain,
    pointNondegenerate (pencil w₀ w₁ t) (isotopy.atTime t x)
  original_equation : ∀ t∈timeInterval,∀ x∈initialDomain,
    mfderiv IR IE (fun s : ℝ=>isotopy.atTime s x) t (1 : ℝ)=
      moserField w₀ w₁ primitive t (isotopy.atTime t x)

/-- ORIGINAL hypotheses construct the actual common-time native
relative Moser flow. No cutoff, primitive, nondegenerate neighborhood,
inverse field, local ODE germ, complete clock, flow or inverse map is
supplied. Compactness is ONLY of S; M need not be compact.
The final pullback transport and relative symplectic endpoint are
separate, not claimed by this flow-data theorem. -/
theorem exists_actual_relative_moser_flow [CompactSpace N] [Nonempty N]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (heq : ∀ q : N,w₀.form (S.inclusion q)=w₁.form (S.inclusion q)) :
    Nonempty (RelativeMoserFlowData S w₀ w₁) := by
  obtain ⟨D⟩ := exists_actual_compact_moser_field S w₀ w₁ heq
  obtain ⟨ρ,hρEq,hρFixed⟩ := exists_spatially_compact_time_isotopy D.field
    D.native_zero_suspension_smooth D.supportSet D.compact_supportSet D.spatial_zero D.time_zero
  have hFix (q : N) (t : ℝ) : ρ.atTime t (S.inclusion q)=S.inclusion q :=
    hρFixed (S.inclusion q) (fun s=>D.fixed_submanifold q s) t
  let F : ℝ×M→ℝ×M := fun z=>(z.1,ρ.atTime z.1 z.2)
  have hF : Continuous F :=
    continuous_fst.prodMk (ρ.smooth.continuous.comp continuous_swap)
  let Q : Set (ℝ×M) := F⁻¹' D.agreementSet
  have hQ : IsOpen Q := D.open_agreementSet.preimage hF
  let U : Set M := closedTimeCore Q
  have hU : IsOpen U := closedTimeCore_open Q hQ
  have hi : range S.inclusion⊆U := by
    rintro _ ⟨q,rfl⟩ t ht
    change (t,ρ.atTime t (S.inclusion q))∈D.agreementSet
    rw [hFix q t]
    exact D.contains_closed_strip ⟨ht,mem_range_self q⟩
  have hImage (t : ℝ) (ht : t∈timeInterval) (x : M) (hx : x∈U) :
      (t,ρ.atTime t x)∈D.agreementSet := hx t ht
  have hUsub : U⊆D.neighborhood := by
    intro x hx
    have h := hImage 0 ⟨le_rfl,zero_le_one⟩ x hx
    rw [ρ.starts] at h
    exact D.image_in_neighborhood (0,x) h
  refine ⟨{
    formDomain := D.neighborhood
    open_formDomain := D.open_neighborhood
    primitive := D.primitive
    primitive_smooth := D.primitive_smooth
    primitive_diff := D.primitive_diff
    primitive_zero := D.primitive_zero
    initialDomain := U
    open_initialDomain := hU
    contains_submanifold := hi
    initialDomain_subset := hUsub
    isotopy := ρ
    fixed_submanifold := hFix
    stays := fun t ht x hx=>D.image_in_neighborhood _ (hImage t ht x hx)
    original_nondegenerate := fun t ht x hx=>D.original_nondegenerate _ (hImage t ht x hx)
    original_equation := ?_ }⟩
  intro t ht x hx
  have ht' : t∈Ioo (-1 : ℝ) 2 := by constructor <;> linarith [ht.1,ht.2]
  exact (hρEq t ht' x).trans (D.agreement _ (hImage t ht x hx))

#print axioms closedTimeCore_open
#print axioms exists_actual_relative_moser_flow
end CannasHarness.Smooth.Ch07ActualRelativeMoserFlow
