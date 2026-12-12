import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Literal smooth restriction of the source and target of a
native local diffeomorphism to actual open subtypes. This works
in the inherited atlas and does not assume a transported atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualNativeOrbitWindow

variable {D E F G X M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [ChartedSpace D G] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace M] [ChartedSpace F M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- The actual inclusion of an open subtype is one partial
diffeomorphism on its full source and true ambient image. -/
def actualNativeOpenInclusionPartial (U : Opens X) (x : U) :
    PartialDiffeomorph IE IE U X ∞ :=
  let e := U.openPartialHomeomorphSubtypeCoe ⟨x⟩
  { toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
    contMDiffOn_invFun := by
      intro y hy
      apply (ContMDiffWithinAt.subtypeVal_comp_iff U e.symm e.target y).mp
      have h : EqOn (Subtype.val ∘ e.symm) (id : X→X) e.target := fun _ ht=>e.right_inv ht
      exact contMDiffWithinAt_id.congr (fun _ ht=>h ht) (h hy) }

theorem actual_native_open_inclusion_partial_source (U : Opens X) (x : U) :
    (actualNativeOpenInclusionPartial (E:=E) U x).source=univ :=
  U.openPartialHomeomorphSubtypeCoe_source ⟨x⟩

theorem actual_native_product_open_inclusion (U : Opens X) :
    IsLocalDiffeomorph ((ID).prod (IE)) ((ID).prod (IE)) ∞
      (Prod.map id (Subtype.val : U→X) : G×U→G×X) := by
  rintro ⟨g,u⟩
  let a := (Diffeomorph.refl (I:=ID) (M:=G) (n:=∞)).toPartialDiffeomorph
  let b := actualNativeOpenInclusionPartial (E:=E) U u
  let e := a.toOpenPartialHomeomorph.prod b.toOpenPartialHomeomorph
  let C : PartialDiffeomorph ((ID).prod (IE)) ((ID).prod (IE)) (G×U) (G×X) ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := a.contMDiffOn.prodMap b.contMDiffOn
      contMDiffOn_invFun := a.symm.contMDiffOn.prodMap b.symm.contMDiffOn }
  refine ⟨C,⟨mem_univ _,?_⟩,fun _ _=>rfl⟩
  change u∈b.source
  rw [actual_native_open_inclusion_partial_source (E:=E)]
  exact mem_univ _

omit [ChartedSpace E X] in
/-- A map into an actual open target is a native local
diffeomorphism if its original ambient value map was one. -/
theorem actual_native_local_diff_lift_open_target {H : Type*} [TopologicalSpace H] [ChartedSpace H X]
    (I : ModelWithCorners ℝ E H) (V : Opens M) (q : X→V)
    (hq : IsLocalDiffeomorph I IF ∞ ((Subtype.val : V→M) ∘ q)) :
    IsLocalDiffeomorph I IF ∞ q := by
  intro x
  let b := actualNativeOpenInclusionPartial (E:=F) V (q x)
  have hb (y : X) : q y∈b.source := by
    change q y∈(actualNativeOpenInclusionPartial (E:=F) V (q x)).source
    rw [actual_native_open_inclusion_partial_source (E:=F)]
    exact mem_univ _
  have hq0 : ((Subtype.val : V→M) ∘ q) x∈b.symm.source := b.map_source (hb x)
  have hb₀ : IsLocalDiffeomorphAt IF IF ∞ (b.symm : M→V) ((Subtype.val : V→M) (q x)) :=
    ⟨b.symm,hq0,Set.eqOn_refl _ _⟩
  have h := (hq x).comp IF V hb₀
  have hEq : (b.symm : M→V) ∘ ((Subtype.val : V→M) ∘ q)=q :=
    funext fun y=>b.left_inv (hb y)
  rwa [hEq] at h

#print axioms actualNativeOpenInclusionPartial
#print axioms actual_native_product_open_inclusion
#print axioms actual_native_local_diff_lift_open_target
end CannasHarness.Smooth.Ch30ActualNativeOrbitWindow
