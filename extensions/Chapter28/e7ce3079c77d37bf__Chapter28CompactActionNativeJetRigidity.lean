import CannasHarness.Chapter28ActualStabilizerBochnerChart
import CannasHarness.NativeFixedTangentPropagation

/-! Genuine native jet rigidity for ANY element of the original compact
Lie action on connected M. Finite order, a faithful derivative witness,
a global invariant metric and an assumed local linearization are NOT
inputs: actual full-stabilizer Bochner coordinates discharge the exact
historical connected tangent-propagation theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CompactActionNativeJetRigidity
open CannasHarness.Smooth
open CannasHarness.NativeDelzant
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualStabilizerBochnerChart
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
variable (psi : SmoothAction D G E M)

/-- ANY actual stabilizer element with the identity native derivative
has a true original identity germ, without a finite-order assumption. -/
theorem actual_compact_element_identity_germ (p : M) (g : G)
    (hgp : psi.action g p=p)
    (hJet : mfderiv IE IE (psi.action g) p=ContinuousLinearMap.id ℝ E) :
    psi.action g=ᶠ[𝓝 p] id := by
  obtain ⟨e,hep,_hSub,_he0,_heF,_heI,hInv,hEq,_hActual,_hZeroJet⟩ :=
    exists_actual_original_stabilizer_bochner_chart psi p
  let h : ↥(psi.stabilizer p) := ⟨g,hgp⟩
  apply Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hep)
  intro q hq
  apply e.injOn ((hInv h q).mpr hq) hq
  have he := hEq h q hq
  have hv : stabilizerRepresentation psi p h (e q)=e q := by
    change mfderiv IE IE (psi.action g) p (e q)=e q
    rw [hJet]
    rfl
  exact he.trans hv

/-- Compact original action plus connected propagation makes the actual
map globally identity from ONE genuine fixed native identity jet. This
is not the false assertion for arbitrary smooth diffeomorphisms. -/
theorem actual_compact_element_global_identity [PreconnectedSpace M]
    (p : M) (g : G) (hgp : psi.action g p=p)
    (hJet : mfderiv IE IE (psi.action g) p=ContinuousLinearMap.id ℝ E) :
    psi.action g=id := by
  letI : IsManifold IE 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hS : ContMDiff IE IE 1 (psi.action g) :=
    (psi.smooth.comp (contMDiff_const.prodMk contMDiff_id)).of_le (by simp)
  apply eq_id_of_tangent_fixed_at_point hS
  · intro q hT
    have hq : psi.action g q=q := congrArg Bundle.TotalSpace.proj (hT 0)
    have hD : mfderiv IE IE (psi.action g) q=ContinuousLinearMap.id ℝ E := by
      ext v
      exact congrArg (fun z : TangentBundle IE M ↦ (z.2 : E)) (hT v)
    exact actual_compact_element_identity_germ psi q g hq hD
  · intro v
    have hv := DFunLike.congr_fun hJet v
    exact congrArg₂ (fun (q : M) (u : E) ↦ (⟨q,u⟩ : TangentBundle IE M)) hgp hv

/-- Actual ORIGINAL effectivity derives native first-jet faithfulness
for every stabilizer element, including infinite-order elements. -/
theorem actual_effective_compact_jet_trivial [PreconnectedSpace M]
    (hEff : ∀ g : G,(∀ q : M,psi.action g q=q)→g=1)
    (p : M) (g : G) (hgp : psi.action g p=p)
    (hJet : mfderiv IE IE (psi.action g) p=ContinuousLinearMap.id ℝ E) : g=1 := by
  have hId := actual_compact_element_global_identity psi p g hgp hJet
  exact hEff g (fun q ↦ congrFun hId q)

/-- Faithfulness of the actual full native stabilizer representation
is CONSTRUCTED, not supplied or reduced to its identity component. -/
theorem actual_effective_stabilizerRepresentation_injective [PreconnectedSpace M]
    (hEff : ∀ g : G,(∀ q : M,psi.action g q=q)→g=1) (p : M) :
    Function.Injective (stabilizerRepresentation psi p) := by
  apply (injective_iff_map_eq_one (stabilizerRepresentation psi p)).mpr
  intro h hh
  apply Subtype.ext
  apply actual_effective_compact_jet_trivial psi hEff p h.val h.property
  have hD := congrArg ContinuousLinearEquiv.toContinuousLinearMap hh
  exact hD

end CannasHarness.Chapter28CompactActionNativeJetRigidity
