import CannasHarness.HW23ActualPrincipalOpenBorelOverlap
import Mathlib.Topology.FiberBundle.Basic

/-! Stock topological bundle atlas for the actual native diagonal Borel
projection, from a covering family of genuine principal open charts.
The fibers are actual inverse-image subtypes of that projection, and the
stock dependent total space recovers the original quotient topology. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Function Topology Bundle

namespace CannasHarness.Smooth.HW23ActualStockBorelBundle

open CannasHarness.Smooth.HW23ActualLocalBorel

local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
  [TopologicalSpace P] [TopologicalSpace E]
  [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousVAdd G P] [ContinuousVAdd G E]

variable {U : Set (OrbitSpace G P)} (C : PrincipalOpenCoordinates G P U)

private def evaluateLocal (q : BorelSpace G P E) : OrbitSpace G P × E :=
  if h : borelProjection G P E q ∈ U then
    let z := actualLocalBorelHomeo G P E C ⟨q,h⟩
    (z.1.1,z.2)
  else
    let z := Classical.choose
      (show ∃ z : P × E, borelMk G P E z = q from Quot.mk_surjective q)
    (borelProjection G P E q,z.2)

private def invertLocal (z : OrbitSpace G P × E) : BorelSpace G P E :=
  if h : z.1 ∈ U then
    ((actualLocalBorelHomeo G P E C).symm (⟨z.1,h⟩,z.2)).1
  else
    let p := Classical.choose
      (show ∃ p : P, orbitMk G P p = z.1 from Quot.mk_surjective z.1)
    borelMk G P E (p,z.2)

private theorem evaluateLocal_in (q : BorelSpace G P E) (h : borelProjection G P E q ∈ U) :
    evaluateLocal G P E C q =
      (((actualLocalBorelHomeo G P E C ⟨q,h⟩).1 : OrbitSpace G P),
        (actualLocalBorelHomeo G P E C ⟨q,h⟩).2) :=
  dif_pos h

private theorem invertLocal_in (z : OrbitSpace G P × E) (h : z.1 ∈ U) :
    invertLocal G P E C z = ((actualLocalBorelHomeo G P E C).symm (⟨z.1,h⟩,z.2)).1 :=
  dif_pos h

/-- Actual stock trivialization of the literal quotient projection, with
exact open source and target. The values outside the specified opens are
irrelevant; representatives make these total even when a type is empty. -/
def actualBorelTrivialization : Trivialization E (borelProjection G P E) where
  toFun := evaluateLocal G P E C
  invFun := invertLocal G P E C
  source := borelProjection G P E ⁻¹' U
  target := U ×ˢ univ
  map_source' q hq := by
    rw [evaluateLocal_in G P E C q hq]
    exact ⟨(actualLocalBorelHomeo G P E C ⟨q,hq⟩).1.property,mem_univ _⟩
  map_target' z hz := by
    change borelProjection G P E (invertLocal G P E C z) ∈ U
    rw [invertLocal_in G P E C z hz.1]
    exact ((actualLocalBorelHomeo G P E C).symm (⟨z.1,hz.1⟩,z.2)).property
  left_inv' q hq := by
    rw [evaluateLocal_in G P E C q hq]
    let H := actualLocalBorelHomeo G P E C
    have h : (H ⟨q,hq⟩).1.1 ∈ U := (H ⟨q,hq⟩).1.property
    rw [invertLocal_in G P E C _ h]
    change (H.symm (H ⟨q,hq⟩)).1 = q
    rw [H.symm_apply_apply]
  right_inv' z hz := by
    rw [invertLocal_in G P E C z hz.1]
    let H := actualLocalBorelHomeo G P E C
    let w := H.symm (⟨z.1,hz.1⟩,z.2)
    rw [evaluateLocal_in G P E C _ w.property]
    change ((H (H.symm (⟨z.1,hz.1⟩,z.2))).1.1,
      (H (H.symm (⟨z.1,hz.1⟩,z.2))).2) = z
    rw [H.apply_symm_apply]
  open_source := actualLocalBorelRegion_isOpen G P E C.base_open
  open_target := C.base_open.prod isOpen_univ
  continuousOn_toFun := by
    apply continuousOn_iff_continuous_restrict.mpr
    let H := actualLocalBorelHomeo G P E C
    exact ((continuous_subtype_val.comp H.continuous.fst).prodMk H.continuous.snd).congr
      (fun q => (evaluateLocal_in G P E C q.1 q.property).symm)
  continuousOn_invFun := by
    apply continuousOn_iff_continuous_restrict.mpr
    let H := actualLocalBorelHomeo G P E C
    have hf : Continuous (fun z : ↥(U ×ˢ (univ : Set E)) => (⟨z.1.1,z.2.1⟩ : U)) :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have he : Continuous (fun z : ↥(U ×ˢ (univ : Set E)) => z.1.2) :=
      continuous_snd.comp continuous_subtype_val
    exact (continuous_subtype_val.comp (H.symm.continuous.comp (hf.prodMk he))).congr
      (fun z => (invertLocal_in G P E C z.1 z.2.1).symm)
  baseSet := U
  open_baseSet := C.base_open
  source_eq := rfl
  target_eq := rfl
  proj_toFun q hq := by
    change (evaluateLocal G P E C q).1 = borelProjection G P E q
    rw [evaluateLocal_in G P E C q hq]
    exact congrArg Subtype.val (actualLocalBorelHomeo_over_base G P E C ⟨q,hq⟩)

theorem actualBorelTrivialization_apply (q : BorelSpace G P E)
    (hq : borelProjection G P E q ∈ U) :
    actualBorelTrivialization G P E C q =
      (((actualLocalBorelHomeo G P E C ⟨q,hq⟩).1 : OrbitSpace G P),
        (actualLocalBorelHomeo G P E C ⟨q,hq⟩).2) :=
  evaluateLocal_in G P E C q hq

theorem actualBorelTrivialization_inv (b : U) (e : E) :
    (actualBorelTrivialization G P E C).toOpenPartialHomeomorph.symm (b.1,e) =
      borelMk G P E ((C.coordinates.symm (b,0)).1,e) :=
  (invertLocal_in G P E C (b.1,e) b.property).trans
    (actualLocalBorelHomeo_symm_center G P E C b e)

/-- An actual fiber of the Borel projection, equipped with its subspace
topology from the actual quotient. -/
abbrev ActualBorelFiber (b : OrbitSpace G P) :=
  {q : BorelSpace G P E // borelProjection G P E q = b}

abbrev ActualBorelTotal := Bundle.TotalSpace E (ActualBorelFiber G P E)

/-- Reassemble the actual fibers over their own projection, without
choosing a new quotient topology or a cocycle-defined replacement space. -/
def actualBorelTotalEquiv : ActualBorelTotal G P E ≃ BorelSpace G P E where
  toFun z := z.snd.1
  invFun q := ⟨borelProjection G P E q,⟨q,rfl⟩⟩
  left_inv := by
    rintro ⟨b,q,hq⟩
    subst b
    rfl
  right_inv _ := rfl

/-- The unique topology on the dependent total space carried by the
literal quotient along its reassembly equivalence. -/
scoped instance actualBorelTotalTopology : TopologicalSpace (ActualBorelTotal G P E) :=
  TopologicalSpace.induced (actualBorelTotalEquiv G P E) inferInstance

def actualBorelTotalHomeo : ActualBorelTotal G P E ≃ₜ BorelSpace G P E :=
  (actualBorelTotalEquiv G P E).toHomeomorphOfIsInducing (IsInducing.induced _)

omit [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousVAdd G P] [ContinuousVAdd G E] in
theorem actualBorelTotalHomeo_over_base (x : ActualBorelTotal G P E) :
    borelProjection G P E (actualBorelTotalHomeo G P E x) = x.proj :=
  x.snd.property

/-- The stock local chart of the reassembled native total space is exactly
the given chart of the literal quotient, pulled back along the reassembly. -/
def actualBorelFiberTrivialization :
    Trivialization E (@Bundle.TotalSpace.proj _ E (ActualBorelFiber G P E)) where
  toOpenPartialHomeomorph := (actualBorelTotalHomeo G P E).transOpenPartialHomeomorph
    (actualBorelTrivialization G P E C).toOpenPartialHomeomorph
  baseSet := U
  open_baseSet := C.base_open
  source_eq := by
    ext x
    change borelProjection G P E (actualBorelTotalHomeo G P E x) ∈ U ↔ x.proj ∈ U
    rw [actualBorelTotalHomeo_over_base]
  target_eq := rfl
  proj_toFun x hx := by
    change (actualBorelTrivialization G P E C (actualBorelTotalHomeo G P E x)).1 = x.proj
    exact ((actualBorelTrivialization G P E C).proj_toFun _ hx).trans
      (actualBorelTotalHomeo_over_base G P E x)

theorem actualBorelFiberTrivialization_apply (x : ActualBorelTotal G P E) :
    actualBorelFiberTrivialization G P E C x =
      actualBorelTrivialization G P E C (actualBorelTotalHomeo G P E x) :=
  rfl

omit [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousVAdd G P] [ContinuousVAdd G E] in
theorem actualBorelTotalHomeo_fiber_inducing (b : OrbitSpace G P) :
    IsInducing (@Bundle.TotalSpace.mk _ E (ActualBorelFiber G P E) b) := by
  apply (actualBorelTotalHomeo G P E).isInducing.of_comp_iff.mp
  exact IsInducing.subtypeVal

variable {ι : Type*} (opens : ι → Set (OrbitSpace G P))
  (charts : ∀ i, PrincipalOpenCoordinates G P (opens i))
  (covers : ∀ b, ∃ i, b ∈ opens i)

/-- A stock Mathlib FiberBundle structure for the actual Borel projection.
The atlas is the entire supplied genuine principal atlas, not merely
unrelated products homeomorphic to some fibers. -/
@[implicit_reducible]
def actualBorelFiberBundle : FiberBundle E (ActualBorelFiber G P E) where
  totalSpaceMk_isInducing' := actualBorelTotalHomeo_fiber_inducing G P E
  trivializationAtlas' := range (fun i => actualBorelFiberTrivialization G P E (charts i))
  trivializationAt' b :=
    actualBorelFiberTrivialization G P E (charts (Classical.choose (covers b)))
  mem_baseSet_trivializationAt' b := Classical.choose_spec (covers b)
  trivialization_mem_atlas' b := ⟨Classical.choose (covers b),rfl⟩

theorem actualBorelFiberBundle_atlas :
    (actualBorelFiberBundle G P E opens charts covers).trivializationAtlas' =
      range (fun i => actualBorelFiberTrivialization G P E (charts i)) :=
  rfl

#print axioms actualBorelTrivialization
#print axioms actualBorelTotalHomeo
#print axioms actualBorelFiberTrivialization
#print axioms actualBorelFiberBundle
#print axioms actualBorelFiberBundle_atlas

section StockTransitions
open CannasHarness.Smooth.HW23ActualBorelOverlap

variable {V : Set (OrbitSpace G P)} (D : PrincipalOpenCoordinates G P V)

/-- On the genuine double overlap, Mathlib's actual stock coordinate
change on the literal quotient is the previously verified phase action. -/
theorem actualBorelTrivialization_coordChange (b : ↥(U ∩ V)) (e : E) :
    (actualBorelTrivialization G P E C).coordChange
      (actualBorelTrivialization G P E D) b.1 e =
        -actualPrincipalOverlapPhase G P C D inter_subset_left inter_subset_right b +ᵥ e := by
  let H := actualLocalBorelHomeo G P E C
  let q := H.symm (⟨b.1,b.2.1⟩,e)
  have hH : H q = (⟨b.1,b.2.1⟩,e) := H.apply_symm_apply _
  have hb : borelProjection G P E q.1 = b.1 := by
    calc
      borelProjection G P E q.1 = (H q).1.1 :=
        (congrArg Subtype.val (actualLocalBorelHomeo_over_base G P E C q)).symm
      _ = b.1 := congrArg (fun y : U × E => y.1.1) hH
  have hsq : borelProjection G P E q.1 ∈ U ∩ V := by
    rw [hb]
    exact b.property
  let qs : BorelRegion G P E (U ∩ V) := ⟨q.1,hsq⟩
  have hcmp := actualBorelOverlapHomeo_compares_quotient G P C D
    (inter_subset_left : U ∩ V ⊆ U) (inter_subset_right : U ∩ V ⊆ V) E qs
  have hc : borelClassIn G P E inter_subset_left qs = q := Subtype.ext rfl
  have hb' : commonBorelBase G P E qs = b := Subtype.ext hb
  rw [hc,hH,hb'] at hcmp
  change (actualBorelTrivialization G P E D (invertLocal G P E C (b.1,e))).2 = _
  rw [invertLocal_in G P E C (b.1,e) b.2.1,
    actualBorelTrivialization_apply G P E D q.1 hsq.2]
  exact congrArg Prod.snd hcmp

/-- The actual stock coordinate change on the dependent total space has
the same sign and phase, without choosing new transition data. -/
theorem actualBorelFiberTrivialization_coordChange (b : ↥(U ∩ V)) (e : E) :
    (actualBorelFiberTrivialization G P E C).coordChange
      (actualBorelFiberTrivialization G P E D) b.1 e =
        -actualPrincipalOverlapPhase G P C D inter_subset_left inter_subset_right b +ᵥ e := by
  let H := actualBorelTotalHomeo G P E
  let q := (actualBorelTrivialization G P E C).toOpenPartialHomeomorph.symm (b.1,e)
  change (actualBorelTrivialization G P E D (H (H.symm q))).2 = _
  rw [H.apply_symm_apply]
  exact actualBorelTrivialization_coordChange G P E C D b e

#print axioms actualBorelTrivialization_coordChange
#print axioms actualBorelFiberTrivialization_coordChange
end StockTransitions

end CannasHarness.Smooth.HW23ActualStockBorelBundle
