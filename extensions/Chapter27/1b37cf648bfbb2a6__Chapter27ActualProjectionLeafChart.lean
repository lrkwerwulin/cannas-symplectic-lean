import Mathlib.Topology.OpenPartialHomeomorph.Constructions

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

noncomputable section
open Set Function Topology
namespace CannasHarness.Smooth.Ch27ActualRegularLeaf

variable {M Y Z : Type*} [TopologicalSpace M] [TopologicalSpace Y] [TopologicalSpace Z] [Zero Y]

/-- Transfer a genuine ambient projection chart to the literal original
constraint fibre with its inherited topology. The target is the actual
open zero slice of the ambient target. Both directions and actual
open sets are derived, not assumed as a topology/fibre identification. -/
theorem actual_projection_ambient_to_inherited_leaf
    (P : M → Y) (p : M) (e : OpenPartialHomeomorph M (Y × Z))
    (hE : ∀ q ∈ e.source, P q=P p ↔ (e q).1=0) :
    ∃ d : OpenPartialHomeomorph {q : M // P q=P p} Z,
      d.source = (Subtype.val ⁻¹' e.source) ∧
      d.target = (fun z : Z => ((0 : Y),z)) ⁻¹' e.target ∧
      ∀ q : {q : M // P q=P p}, d q=(e (q : M)).2 := by
  classical
  let Q := {q : M // P q=P p}
  let S : Set Q := Subtype.val ⁻¹' e.source
  let T : Set Z := (fun z : Z => ((0 : Y),z)) ⁻¹' e.target
  let fwd : Q → Z := fun q => (e (q : M)).2
  have hZero (q : Q) (hq : q∈S) : (e (q : M)).1=0 := (hE q hq).mp q.2
  have hF (q : Q) (hq : q∈S) : fwd q∈T := by
    change (0,(e (q : M)).2)∈e.target
    have heq : (0,(e (q : M)).2)=e (q : M) := Prod.ext (hZero q hq).symm rfl
    exact heq.symm ▸ e.map_source hq
  let backOn (z : Z) (hz : z∈T) : Q :=
    ⟨e.symm (0,z), (hE (e.symm (0,z)) (e.map_target hz)).mpr
      (congrArg Prod.fst (e.right_inv hz))⟩
  let back : Z → Q := fun z => if h : z∈T then backOn z h else ⟨p,rfl⟩
  have hb (z : Z) (hz : z∈T) : back z=backOn z hz := dif_pos hz
  have hB (z : Z) (hz : z∈T) : back z∈S := hb z hz ▸ e.map_target hz
  have hLF (q : Q) (hq : q∈S) : back (fwd q)=q := by
    rw [hb _ (hF q hq)]
    apply Subtype.ext
    change e.symm (0,(e (q : M)).2)=(q : M)
    rw [show ((0 : Y),(e (q : M)).2)=e (q : M) from Prod.ext (hZero q hq).symm rfl]
    exact e.left_inv hq
  have hRF (z : Z) (hz : z∈T) : fwd (back z)=z := by
    rw [hb _ hz]
    exact congrArg Prod.snd (e.right_inv hz)
  have hS : IsOpen S := e.open_source.preimage continuous_subtype_val
  have hT : IsOpen T := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have hCF : ContinuousOn fwd S :=
    continuous_snd.comp_continuousOn
      (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h))
  have hCB : ContinuousOn back T := by
    apply continuousOn_iff_continuous_restrict.mpr
    apply continuous_induced_rng.mpr
    let a : T → e.target := fun z => ⟨(0,(z : Z)),z.2⟩
    have ha : Continuous a :=
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    have hA := (continuousOn_iff_continuous_restrict.mp e.continuousOn_symm).comp ha
    have hEq : (fun z : T => ((back (z : Z)) : M)) = (e.target.restrict e.symm) ∘ a := by
      funext z
      exact congrArg Subtype.val (hb _ z.property)
    rw [show Subtype.val ∘ T.restrict back = (fun z : T => ((back (z : Z)) : M)) from rfl, hEq]
    exact hA
  let d : OpenPartialHomeomorph Q Z :=
    { toPartialEquiv :=
        { toFun := fwd, invFun := back, source := S, target := T,
          map_source' := fun {q} hq => hF q hq, map_target' := fun {z} hz => hB z hz,
          left_inv' := fun {q} hq => hLF q hq, right_inv' := fun {z} hz => hRF z hz }
      open_source := hS
      open_target := hT
      continuousOn_toFun := hCF
      continuousOn_invFun := hCB }
  exact ⟨d,rfl,rfl,fun _ => rfl⟩

#print axioms actual_projection_ambient_to_inherited_leaf
end CannasHarness.Smooth.Ch27ActualRegularLeaf
