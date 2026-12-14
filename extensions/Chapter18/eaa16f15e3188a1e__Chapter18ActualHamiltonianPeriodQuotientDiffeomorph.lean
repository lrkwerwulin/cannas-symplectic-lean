import CannasHarness.Chapter18ActualHamiltonianPeriodQuotientTopology
import CannasHarness.Chapter18NativeSmoothQuotientSliceAtlas

/-! Install the native slice atlas on the actual period quotient and
compare it diffeomorphically to the actual original component. The
canonical quotient map itself is smooth after this construction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000
noncomputable section
open Set Filter Function Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

/-- Every quotient slice is obtained from the actual native orbit
IFT at a representative parameter, with no supplied quotient chart. -/
def periodQuotientSlices {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) :
    letI := D.chartedSpace
    NativeOrbitSliceData Y (H.periodQuotient hc p) (H.level c) := by
  letI := D.chartedSpace
  letI := D.isManifold
  let π := H.periodProj hc p
  let e := H.periodQuotientHomeomorph hc D hdim hreg p
  have hπ := H.periodProj_openQuotient hc p
  let rep : H.periodQuotient hc p → Y := fun z => (hπ.surjective z).choose
  have hr (z : H.periodQuotient hc p) : π (rep z) = z := (hπ.surjective z).choose_spec
  have hL := H.flowOrbit_all_localDiffeo hc D hdim hreg p
  let emb : H.periodQuotient hc p → H.level c := Subtype.val ∘ e
  exact ⟨π,emb,hπ,continuous_subtype_val.comp e.continuous,rep,hr,
    (fun z => (hL (rep z)).choose), (fun z => (hL (rep z)).choose_spec.1),
    (fun z u hu => (H.periodQuotientHomeomorph_mk hc D hdim hreg p u).trans
      ((hL (rep z)).choose_spec.2 hu))⟩

@[implicit_reducible]
def periodQuotientCharted {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) : ChartedSpace Y (H.periodQuotient hc p) :=
  letI := D.chartedSpace
  (H.periodQuotientSlices hc D hdim hreg p).chartedSpace

theorem periodQuotient_isManifold {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) :
    letI := H.periodQuotientCharted hc D hdim hreg p
    IsManifold IY ∞ (H.periodQuotient hc p) := by
  letI := D.chartedSpace
  exact (H.periodQuotientSlices hc D hdim hreg p).native_isManifold

/-- True global diffeomorphism in the slice atlas of the canonical
quotient projection and the open atlas inherited by the exact
original connected component. -/
def periodQuotientDiffeomorph {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) :
    letI := D.chartedSpace
    letI := H.periodQuotientCharted hc D hdim hreg p
    H.periodQuotient hc p ≃ₘ^∞⟮IY,IY⟯ H.actualComponentOpen hc D hdim hreg p := by
  letI := D.chartedSpace
  letI := D.isManifold
  letI := H.periodQuotientCharted hc D hdim hreg p
  letI := H.periodQuotient_isManifold hc D hdim hreg p
  let d := H.periodQuotientSlices hc D hdim hreg p
  let O := H.actualComponentOpen hc D hdim hreg p
  let e := H.periodQuotientHomeomorph hc D hdim hreg p
  refine {
    toEquiv := e.toEquiv
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · change ContMDiff IY IY ∞ e
    exact (ContMDiff.subtypeVal_comp_iff O e).mp d.readout_contMDiff
  · intro x
    change ContMDiffAt IY IY ∞ e.symm x
    apply d.contMDiffAt_lift_readout e.symm x e.symm.continuous.continuousAt
    have h : d.readout ∘ e.symm = (Subtype.val : O → H.level c) := by
      funext y
      exact congrArg Subtype.val (e.apply_symm_apply y)
    rw [h]
    exact contMDiff_subtype_val.contMDiffAt

theorem periodQuotientDiffeomorph_mk {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) (t : Y) :
    letI := D.chartedSpace
    letI := H.periodQuotientCharted hc D hdim hreg p
    (H.periodQuotientDiffeomorph hc D hdim hreg p (H.periodProj hc p t)).val = H.flowOrbit hc p t :=
  H.periodQuotientHomeomorph_mk hc D hdim hreg p t

/-- The canonical additive quotient projection is smooth in this
native atlas, since the real original orbit is smooth and the
quotient-to-component comparison is a true diffeomorphism. -/
theorem periodProj_contMDiff {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) :
    letI := H.periodQuotientCharted hc D hdim hreg p
    ContMDiff IY IY ∞ (H.periodProj hc p) := by
  letI := D.chartedSpace
  letI := D.isManifold
  letI := H.periodQuotientCharted hc D hdim hreg p
  let O := H.actualComponentOpen hc D hdim hreg p
  let e := H.periodQuotientDiffeomorph hc D hdim hreg p
  let g := H.flowOrbitInComponent hc D hdim hreg p
  have hg : ContMDiff IY IY ∞ g :=
    (ContMDiff.subtypeVal_comp_iff O g).mp (H.flowOrbit_smooth hc D p)
  have h : H.periodProj hc p = e.symm ∘ g := by
    funext t
    apply e.injective
    change e (H.periodProj hc p t) = e (e.symm (g t))
    rw [e.apply_symm_apply]
    exact Subtype.ext (H.periodQuotientDiffeomorph_mk hc D hdim hreg p t)
  rw [h]
  exact e.symm.contMDiff.comp hg

/-- The canonical quotient projection, in the actual slice atlas,
is a native local diffeomorphism at every real parameter. -/
theorem periodProj_isLocalDiffeomorph {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) :
    letI := H.periodQuotientCharted hc D hdim hreg p
    IsLocalDiffeomorph IY IY ∞ (H.periodProj hc p) := by
  letI := D.chartedSpace
  letI := D.isManifold
  letI := H.periodQuotientCharted hc D hdim hreg p
  let B := H.periodQuotientSlices hc D hdim hreg p
  intro t
  apply B.proj_localDiffeomorphAt_of_readout (H.periodProj_contMDiff hc D hdim hreg p) t
  have he : B.readout ∘ B.proj = H.flowOrbit hc p :=
    funext (H.periodQuotientHomeomorph_mk hc D hdim hreg p)
  rw [he]
  exact H.flowOrbit_all_localDiffeo hc D hdim hreg p t

end ActualJointHamiltonianData
#print axioms ActualJointHamiltonianData.periodQuotientSlices
#print axioms ActualJointHamiltonianData.periodQuotient_isManifold
#print axioms ActualJointHamiltonianData.periodQuotientDiffeomorph
#print axioms ActualJointHamiltonianData.periodProj_contMDiff
#print axioms ActualJointHamiltonianData.periodProj_isLocalDiffeomorph
end CannasHarness.Smooth.Ch18JointRegular
