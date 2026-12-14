import CannasHarness.Chapter29ActualFacetMonomialRightInverse
import CannasHarness.Chapter29ActualFacetKernelIntegralCharacters
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped BigOperators
namespace CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetKernelIntegralCharacters
open CannasHarness.Chapter29ActualFacetMonomialRightInverse
open CannasHarness.Chapter29ActualFacetCompactPhaseKernel

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (v : (K → ℝ) →L[ℝ] ℝ)
local notation "G" => (↥A.indices → Circle)
local notation "T" => (K → Circle)
local notation "H" => (facetPhaseNormal A).ker

/-- The literal retained labels that are inactive at this true
vertex; no ordering or reindexing of the original facets is used. -/
abbrev facetPhysicalInactive := {i : ↥A.indices // v (realRow (A.rows i.val)) ≠ A.bounds i.val}
local notation "J₀" => facetPhysicalInactive A v
local notation "T₀" => (J₀ → Circle)

def facetExtendInactivePhases : T₀ →* G := by
  classical
  let f (g : T₀) (i : ↥A.indices) :=
    if hi : v (realRow (A.rows i.val)) ≠ A.bounds i.val then g ⟨i,hi⟩ else 1
  refine { toFun := f, map_one' := ?_, map_mul' := ?_ }
  · funext i
    simp only [f]
    split <;> rfl
  · intro g h
    funext i
    simp only [Pi.mul_apply,f]
    split <;> simp

theorem facetExtendInactivePhases_apply (x : T₀) (i : J₀) :
    facetExtendInactivePhases A v x i.val = x i := by
  simp [facetExtendInactivePhases,i.property]

theorem facetExtendInactivePhases_continuous : Continuous (facetExtendInactivePhases A v) := by
  apply continuous_pi
  intro i
  by_cases h : v (realRow (A.rows i.val)) ≠ A.bounds i.val
  · have he (x : T₀) : facetExtendInactivePhases A v x i = x ⟨i,h⟩ :=
      facetExtendInactivePhases_apply A v x ⟨i,h⟩
    simp only [he]
    exact (continuous_apply (A := fun _ : J₀ ↦ Circle) ⟨i,h⟩)
  · have he (x : T₀) : facetExtendInactivePhases A v x i = 1 := by
      classical
      change (if hi : v (realRow (A.rows i.val)) ≠ A.bounds i.val then x ⟨i,hi⟩ else 1) = 1
      exact dif_neg h
    simp only [he]
    exact continuous_const

def facetKernelInactiveRestrict : H →* T₀ where
  toFun g i := g.val i.val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem facetKernelInactiveRestrict_continuous : Continuous (facetKernelInactiveRestrict A v) :=
  continuous_pi (fun i ↦ (continuous_apply i.val).comp continuous_subtype_val)

theorem facetKernelInactiveRestrict_injective (hQ : FacetActiveIntegerReadoutsAt A v) :
    Injective (facetKernelInactiveRestrict A v) := by
  intro g h he
  apply div_eq_one.mp
  apply facetPhaseKernel_active_supported_eq_one A v hQ
  intro i hi
  exact div_eq_one.mpr (congrFun he ⟨i,hi⟩)

variable (D : FacetVertexIntegralDual A v)

include D in
theorem facetIntegralDual_readouts : FacetActiveIntegerReadoutsAt A v := by
  classical
  intro i
  refine ⟨D.row i,?_,?_⟩
  · rw [D.read_column,if_pos rfl]
  · intro j h
    rw [D.read_column,if_neg h]

/-- The inverse map to restriction installs the supplied inactive
phases and corrects their true monomial normal by the already
constructed active section. It takes values in the same kernel. -/
def facetInactiveLiftToKernel : T₀ →* H :=
  (facetProjectToPhaseKernel A v D).comp (facetExtendInactivePhases A v)

theorem facetInactiveLiftToKernel_continuous : Continuous (facetInactiveLiftToKernel A v D) :=
  (facetProjectToPhaseKernel_continuous A v D).comp (facetExtendInactivePhases_continuous A v)

theorem facetInactiveLift_restrict (x : T₀) :
    facetKernelInactiveRestrict A v (facetInactiveLiftToKernel A v D x) = x := by
  funext i
  change (facetProjectToPhaseKernel A v D (facetExtendInactivePhases A v x)).val i.val = x i
  rw [facetProjectToPhaseKernel_val]
  change facetExtendInactivePhases A v x i.val /
    facetActiveMonomialSection A v D (facetPhaseNormal A (facetExtendInactivePhases A v x)) i.val = x i
  rw [facetActiveMonomialSection_off A v D _ i.val i.property,div_one,facetExtendInactivePhases_apply]

/-- True topological group coordinates on the original literal
kernel, still with its inherited topology, with no kernel atlas
assumption, finite residual kernel, or separate model of H. -/
def facetKernelInactiveTorusEquiv : H ≃ₜ* T₀ where
  toFun := facetKernelInactiveRestrict A v
  invFun := facetInactiveLiftToKernel A v D
  left_inv g := (facetKernelInactiveRestrict_injective A v (facetIntegralDual_readouts A v D))
    (facetInactiveLift_restrict A v D (facetKernelInactiveRestrict A v g))
  right_inv := facetInactiveLift_restrict A v D
  map_mul' := map_mul (facetKernelInactiveRestrict A v)
  continuous_toFun := facetKernelInactiveRestrict_continuous A v
  continuous_invFun := facetInactiveLiftToKernel_continuous A v D

theorem facetKernelInactiveTorusEquiv_apply (g : H) (i : J₀) :
    facetKernelInactiveTorusEquiv A v D g i = g.val i.val := rfl

theorem facetKernelInactiveTorusEquiv_symm_val (x : T₀) :
    ((facetKernelInactiveTorusEquiv A v D).symm x).val =
      facetExtendInactivePhases A v x /
        facetActiveMonomialSection A v D (facetPhaseNormal A (facetExtendInactivePhases A v x)) := rfl

/-- Actual ambient torus splitting over the unchanged monomial map,
with the actual kernel as its first factor; the second projection
is literally the original monomial normal homomorphism. -/
def facetActualMonomialTorusSplit : G ≃ₜ* H × T where
  toFun g := (facetProjectToPhaseKernel A v D g,facetPhaseNormal A g)
  invFun p := p.1.val * facetActiveMonomialSection A v D p.2
  left_inv g := by
    change (facetProjectToPhaseKernel A v D g).val *
      facetActiveMonomialSection A v D (facetPhaseNormal A g) = g
    rw [facetProjectToPhaseKernel_val,div_mul_cancel]
  right_inv p := by
    have h : facetPhaseNormal A (p.1.val * facetActiveMonomialSection A v D p.2) = p.2 := by
      rw [map_mul,facetActiveMonomialSection_rightInverse A v D,
        show facetPhaseNormal A p.1.val = 1 from p.1.property,one_mul]
    refine Prod.ext (Subtype.ext ?_) h
    rw [facetProjectToPhaseKernel_val,h,mul_div_cancel_right]
  map_mul' g h := Prod.ext (map_mul (facetProjectToPhaseKernel A v D) g h)
    (map_mul (facetPhaseNormal A) g h)
  continuous_toFun := (facetProjectToPhaseKernel_continuous A v D).prodMk
    (facetActualPhaseNormal_continuous A)
  continuous_invFun := (continuous_subtype_val.comp continuous_fst).mul
    ((facetActiveMonomialSection_continuous A v D).comp continuous_snd)

theorem facetActualMonomialTorusSplit_snd (g : G) :
    (facetActualMonomialTorusSplit A v D g).2 = facetPhaseNormal A g := rfl

include D in
theorem facetKernel_isPathConnectedSpace : PathConnectedSpace H := by
  letI : PathConnectedSpace T₀ := {
    nonempty := ⟨1⟩
    joined := by
      intro x y
      let p (i : J₀) : Path (x i) (y i) := (PathConnectedSpace.joined (x i) (y i)).somePath
      exact ⟨{ toFun := fun t i ↦ p i t
               continuous_toFun := continuous_pi (fun i ↦ (p i).continuous)
               source' := funext (fun i ↦ (p i).source)
               target' := funext (fun i ↦ (p i).target) }⟩ }
  exact ((facetKernelInactiveTorusEquiv A v D).toHomeomorph.symm).surjective.pathConnectedSpace
    ((facetKernelInactiveTorusEquiv A v D).toHomeomorph.symm.continuous)

/-- No choice of an external vertex is needed when the actual finite carrier
is compact and nonempty and every genuine vertex has the stated integral
readouts. The selected vertex is from the actual active-face theorem. -/
theorem facetKernel_pathConnected_of_vertex_readouts (hP : IsCompact P) (hne : P.Nonempty)
    (h : FacetVertexActiveIntegerReadouts A) : PathConnectedSpace H := by
  obtain ⟨q,hq⟩ := hne
  obtain ⟨w,hw,_⟩ := facetActualActiveEmbedding_to_original_vertex A hP q hq
  exact facetKernel_isPathConnectedSpace A w (facetVertexIntegralDual A w hw (h w hw))

#print axioms facetKernel_pathConnected_of_vertex_readouts
#print axioms facetExtendInactivePhases_continuous
#print axioms facetKernelInactiveRestrict_injective
#print axioms facetKernelInactiveTorusEquiv
#print axioms facetKernelInactiveTorusEquiv_symm_val
#print axioms facetActualMonomialTorusSplit
#print axioms facetActualMonomialTorusSplit_snd
#print axioms facetKernel_isPathConnectedSpace
end CannasHarness.Chapter29ActualFacetKernelInactiveTorus
