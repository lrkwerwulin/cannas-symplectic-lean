import CannasHarness.Chapter09OpenAmbientDerivative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
attribute [local instance] Classical.propDecidable
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09OpenTangentTransport
open Ch09OpenAmbientDerivative
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.tangent IE

def tangentOpen (W : TopologicalSpace.Opens M) : TopologicalSpace.Opens (TangentBundle IE M) :=
  ⟨(fun u : TangentBundle IE M=>u.proj) ⁻¹' W,
    W.isOpen.preimage (Bundle.contMDiff_proj (IB := IE) (n := ∞) (TangentSpace IE)).continuous⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem tangentMap_subtype_fiber (W : TopologicalSpace.Opens M) (p : W) (v : E) :
    tangentMap IE IE (Subtype.val : W→M) (⟨p,v⟩ : TangentBundle IE W)=
      (⟨(p:M),v⟩ : TangentBundle IE M) := by
  have hv : (mfderiv IE IE (Subtype.val : W→M) p : E→L[ℝ]E) v=v :=
    congrArg (fun L : E→L[ℝ]E=>L v) (subtype_mfderiv W p)
  exact congrArg (fun w : E=>(⟨(p:M),w⟩ : TangentBundle IE M)) hv

def tangentInclude (W : TopologicalSpace.Opens M) :
    TangentBundle IE W→tangentOpen (E := E) W :=
  fun u=>⟨tangentMap IE IE (Subtype.val : W→M) u,u.proj.property⟩

def tangentLift (W : TopologicalSpace.Opens M) (u : tangentOpen (E := E) W) : TangentBundle IE W :=
  ⟨⟨u.val.proj,u.property⟩,u.val.snd⟩

theorem tangentInclude_smooth (W : TopologicalSpace.Opens M) :
    ContMDiff IT IT ∞ (tangentInclude (E := E) W) :=
  (ContMDiff.subtypeVal_comp_iff (tangentOpen (E := E) W) (tangentInclude (E := E) W)).mp
    ((contMDiff_subtype_val (I := IE) (U := W) (n := ∞)).contMDiff_tangentMap (m := ∞) (by simp))

def liftAt (W : TopologicalSpace.Opens M) (p : W) (y : M) : W :=
  if hy : y∈W then ⟨y,hy⟩ else p

theorem liftAt_value_eventually (W : TopologicalSpace.Opens M) (p : W) (y : M) (hy : y∈W) :
    (Subtype.val : W→M) ∘ liftAt W p =ᶠ[𝓝 y] id :=
  by
    filter_upwards [W.isOpen.mem_nhds hy] with z hz
    dsimp only [Function.comp_apply,liftAt]
    split_ifs with h
    · rfl
    · exact False.elim (h hz)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem liftAt_smoothOn (W : TopologicalSpace.Opens M) (p : W) :
    ContMDiffOn IE IE ∞ (liftAt W p) W := by
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  apply (ContMDiffAt.subtypeVal_comp_iff W (liftAt W p) y).mp
  exact contMDiffAt_id.congr_of_eventuallyEq (liftAt_value_eventually W p y hy)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem liftAt_mfderiv (W : TopologicalSpace.Opens M) (p : W) (y : M) (hy : y∈W) :
    (mfderiv IE IE (liftAt W p) y : E→L[ℝ]E)=ContinuousLinearMap.id ℝ E := by
  have hL := (liftAt_smoothOn (E := E) W p).contMDiffAt (W.isOpen.mem_nhds hy)
  have hchain := mfderiv_comp y (subtype_hasMFDerivAt (E := E) W (liftAt W p y)).mdifferentiableAt
    (hL.mdifferentiableAt (by simp))
  have he := (liftAt_value_eventually W p y hy).mfderiv_eq (I := IE) (I' := IE)
  have hchain' : (mfderiv IE IE ((Subtype.val : W→M) ∘ liftAt W p) y : E→L[ℝ]E)=
      (mfderiv IE IE (Subtype.val : W→M) (liftAt W p y) : E→L[ℝ]E).comp
        (mfderiv IE IE (liftAt W p) y : E→L[ℝ]E) := hchain
  rw [he,mfderiv_id,subtype_mfderiv (E := E)] at hchain'
  apply ContinuousLinearMap.ext
  intro v
  exact (congrArg (fun L : E→L[ℝ]E=>L v) hchain').symm

theorem tangentLift_smooth (W : TopologicalSpace.Opens M) :
    ContMDiff IT IT ∞ (tangentLift (E := E) W) := by
  intro u
  let p : W := ⟨u.val.proj,u.property⟩
  have hT : ContMDiffOn IT IT ∞ (tangentMapWithin IE IE (liftAt W p) W)
      ((fun v : TangentBundle IE M=>v.proj) ⁻¹' W) :=
    (liftAt_smoothOn (E := E) W p).contMDiffOn_tangentMapWithin (by simp) W.isOpen.uniqueMDiffOn
  have hTc : ContMDiff IT IT ∞
      (fun v : tangentOpen (E := E) W=>tangentMapWithin IE IE (liftAt W p) W v.val) :=
    hT.comp_contMDiff (contMDiff_subtype_val (I := IT) (U := tangentOpen (E := E) W) (n := ∞)) (fun v=>v.property)
  have heq : tangentLift (E := E) W=
      (fun v : tangentOpen (E := E) W=>tangentMapWithin IE IE (liftAt W p) W v.val) := by
    funext v
    have hd : (mfderivWithin IE IE (liftAt W p) W v.val.proj : E→L[ℝ]E)=
        ContinuousLinearMap.id ℝ E := by
      rw [mfderivWithin_of_mem_nhds (W.isOpen.mem_nhds v.property)]
      exact liftAt_mfderiv W p v.val.proj v.property
    have hbase : liftAt W p v.val.proj=⟨v.val.proj,v.property⟩ := by
      unfold liftAt
      split_ifs with h
      · rfl
      · exact False.elim (h v.property)
    change (⟨⟨v.val.proj,v.property⟩,v.val.snd⟩ : TangentBundle IE W)=
      ⟨liftAt W p v.val.proj,(mfderivWithin IE IE (liftAt W p) W v.val.proj) v.val.snd⟩
    rw [hbase]
    exact congrArg (fun w : E=>(⟨⟨v.val.proj,v.property⟩,w⟩ : TangentBundle IE W))
      (congrArg (fun L : E→L[ℝ]E=>L v.val.snd) hd).symm
  rw [heq]
  exact hTc.contMDiffAt

theorem tangentLift_include (W : TopologicalSpace.Opens M) (u : TangentBundle IE W) :
    tangentLift (E := E) W (tangentInclude (E := E) W u)=u := by
  rcases u with ⟨p,v⟩
  have hf := tangentMap_subtype_fiber (E := E) W p v
  refine Bundle.TotalSpace.ext rfl ?_
  exact heq_of_eq (congrArg (fun t : TangentBundle IE M=>(show E from t.snd)) hf)

theorem tangentInclude_lift (W : TopologicalSpace.Opens M) (u : tangentOpen (E := E) W) :
    tangentInclude (E := E) W (tangentLift (E := E) W u)=u := by
  apply Subtype.ext
  exact tangentMap_subtype_fiber (E := E) W ⟨u.val.proj,u.property⟩ u.val.snd

/-- Genuine native tangent-bundle diffeomorphism for an actual open
ambient inclusion, preserving the original base and literal velocity.
Both native smooth inverse directions are derived, not supplied. -/
def tangentDiffeomorph (W : TopologicalSpace.Opens M) :
    TangentBundle IE W≃ₘ⟮IT,IT⟯tangentOpen (E := E) W where
  toFun := tangentInclude (E := E) W
  invFun := tangentLift (E := E) W
  left_inv := tangentLift_include W
  right_inv := tangentInclude_lift W
  contMDiff_toFun := tangentInclude_smooth W
  contMDiff_invFun := tangentLift_smooth W

#print axioms tangentMap_subtype_fiber
#print axioms tangentInclude_smooth
#print axioms liftAt_smoothOn
#print axioms liftAt_mfderiv
#print axioms tangentLift_smooth
#print axioms tangentLift_include
#print axioms tangentInclude_lift
#print axioms tangentDiffeomorph
end CannasHarness.Smooth.Ch09OpenTangentTransport
