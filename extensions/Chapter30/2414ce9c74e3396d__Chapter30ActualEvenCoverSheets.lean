import Mathlib.Topology.Covering.Basic

/-! The sheets and the inverse branch functions come from the true
stock evenly covered neighborhood; they are not chosen independently
from a measure identity. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology
namespace CannasHarness.Smooth.Ch30FiniteCoverVolume

variable {M N I : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace I]
  {f : M→N} {U : Set N}

/-- An actual inverse branch of the chosen evenly covered chart. -/
def actualEvenCoverBranch (H : f ⁻¹' U ≃ₜ U×I) (i : I) (q : U) : M :=
  (H.symm (q,i)).val

theorem continuous_actualEvenCoverBranch (H : f ⁻¹' U ≃ₜ U×I) (i : I) :
    Continuous (actualEvenCoverBranch H i) :=
  continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const))

theorem actualEvenCoverBranch_apply_projection (H : f ⁻¹' U ≃ₜ U×I)
    (hH : ∀ x : f ⁻¹' U,(H x).1.val=f x) (i : I) (q : U) :
    f (actualEvenCoverBranch H i q)=q.val := by
  simpa only [actualEvenCoverBranch,H.apply_symm_apply] using (hH (H.symm (q,i))).symm

theorem actualEvenCoverBranch_range_eq (H : f ⁻¹' U ≃ₜ U×I) (i : I) :
    range (actualEvenCoverBranch H i)=
      (Subtype.val : f ⁻¹' U→M) '' (fun z : f ⁻¹' U => (H z).2) ⁻¹' {i} := by
  ext x
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨H.symm (q,i),by simp,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    have hi : (H z).2=i := hz
    refine ⟨(H z).1,?_⟩
    change (H.symm ((H z).1,i)).val=z.val
    rw [←hi,Prod.eta,H.symm_apply_apply]

theorem isOpen_actualEvenCoverBranch_range [DiscreteTopology I]
    (H : f ⁻¹' U ≃ₜ U×I) (hU : IsOpen (f ⁻¹' U)) (i : I) :
    IsOpen (range (actualEvenCoverBranch H i)) := by
  rw [actualEvenCoverBranch_range_eq]
  apply hU.isOpenMap_subtype_val
  exact (isOpen_discrete {i}).preimage (continuous_snd.comp H.continuous)

theorem injOn_actualEvenCoverBranch_range (H : f ⁻¹' U ≃ₜ U×I)
    (hH : ∀ x : f ⁻¹' U,(H x).1.val=f x) (i : I) :
    InjOn f (range (actualEvenCoverBranch H i)) := by
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ h
  rw [actualEvenCoverBranch_apply_projection H hH,actualEvenCoverBranch_apply_projection H hH] at h
  exact congrArg (actualEvenCoverBranch H i) (Subtype.ext h)

theorem actualEvenCoverBranch_ranges_disjoint (H : f ⁻¹' U ≃ₜ U×I) :
    Pairwise (Disjoint on (fun i => range (actualEvenCoverBranch H i))) := by
  intro i j hij
  refine disjoint_left.mpr ?_
  rintro x ⟨q,hq⟩ ⟨r,hr⟩
  have h : H.symm (q,i)=H.symm (r,j) := Subtype.ext (hq.trans hr.symm)
  have h0 : (q,i)=(r,j) := H.symm.injective h
  exact hij (congrArg Prod.snd h0)

theorem actualEvenCoverBranch_ranges_cover (H : f ⁻¹' U ≃ₜ U×I) :
    (⋃ i,range (actualEvenCoverBranch H i))=f ⁻¹' U := by
  ext x
  constructor
  · intro h
    obtain ⟨i,q,rfl⟩ := mem_iUnion.mp h
    exact (H.symm (q,i)).2
  · intro hx
    let z : f ⁻¹' U := ⟨x,hx⟩
    refine mem_iUnion.mpr ⟨(H z).2,(H z).1,?_⟩
    change (H.symm ((H z).1,(H z).2)).val=z.val
    rw [Prod.eta,H.symm_apply_apply]

#print axioms actualEvenCoverBranch
#print axioms continuous_actualEvenCoverBranch
#print axioms actualEvenCoverBranch_apply_projection
#print axioms isOpen_actualEvenCoverBranch_range
#print axioms injOn_actualEvenCoverBranch_range
#print axioms actualEvenCoverBranch_ranges_disjoint
#print axioms actualEvenCoverBranch_ranges_cover
end CannasHarness.Smooth.Ch30FiniteCoverVolume
