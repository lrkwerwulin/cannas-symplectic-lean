import CannasHarness.Chapter30ActualFiniteStabilizerWeightedChart
import CannasHarness.Chapter30ActualOpenSmoothPartialInverse

/-! A finite stabilizer on the ORIGINAL manifold admits a native
partial diffeomorphism with the literal inverse-jet average. Its
whole source and target are genuinely invariant, and its actual
smooth inverse intertwines the original action. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30FiniteStabilizerChart
open Ch30NativeOpenInverse

variable {G E M : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction G M]
local notation "IE" => 𝓘(ℝ,E)

/-- Actual finite Bochner chart. Its smoothness and inverse are
constructed from the explicit weighted average, not supplied. -/
theorem exists_actual_finite_stabilizer_native_chart
    (p : M) [Fintype (MulAction.stabilizer G p)]
    (hs : ∀ a : MulAction.stabilizer G p,ContMDiff IE IE ∞ (fun x : M=>a.val • x)) :
    ∃ C : PartialDiffeomorph IE IE M E ∞, p∈C.source ∧ C p=0 ∧
      EqOn (C : M→E) (actualFiniteStabilizerWeightedChart (G:=G) p) C.source ∧
      HasMFDerivAt IE IE C p (ContinuousLinearMap.id ℝ E) ∧
      (∀ (a : MulAction.stabilizer G p) x, x∈C.source →
        a.val • x∈C.source ∧ C (a.val • x)=actualStabilizerNativeJet p a (C x)) ∧
      (∀ (a : MulAction.stabilizer G p) y, y∈C.target →
        actualStabilizerNativeJet p a y∈C.target ∧
          C.symm (actualStabilizerNativeJet p a y)=a.val • C.symm y) := by
  let B := actualFiniteStabilizerWeightedChart (G:=G) (E:=E) p
  let H := MulAction.stabilizer G p
  have hB0 : B p=0 := actual_finite_stabilizer_weighted_chart_center (G:=G) p
  have hBD : HasMFDerivAt IE IE B p (ContinuousLinearMap.id ℝ E) :=
    actual_finite_stabilizer_weighted_chart_identity_jet p hs
  obtain ⟨D,hpD,_,hDb⟩ := exists_actual_native_open_partial_inverse B
    (actual_finite_stabilizer_weighted_domain_open p hs)
    (actual_finite_stabilizer_weighted_domain_center (G:=G) p)
    (actual_finite_stabilizer_weighted_chart_smooth p hs) (ContinuousLinearEquiv.refl ℝ E) hBD
  let V : Set M := ⋂ a : H,(fun x : M=>a.val • x) ⁻¹' D.source
  have hV : IsOpen V := isOpen_iInter_of_finite (fun a => D.open_source.preimage (hs a).continuous)
  have hpV : p∈V := mem_iInter.mpr fun a => by
    change a.val • p∈D.source
    rw [show a.val • p=p from a.property]
    exact hpD
  have hVs : V⊆D.source := by
    intro x hx
    have h := mem_iInter.mp hx (1:H)
    change (1:G) • x∈D.source at h
    simpa only [one_smul] using h
  have hPres (a : H) (x : M) (hx : x∈V) : a.val • x∈V := by
    refine mem_iInter.mpr fun b=>?_
    change b.val • (a.val • x)∈D.source
    rw [←mul_smul]
    exact mem_iInter.mp hx (b*a)
  let e := D.toOpenPartialHomeomorph.restrOpen V hV
  let C : PartialDiffeomorph IE IE M E ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := D.contMDiffOn.mono (fun _ hx=>hx.1)
      contMDiffOn_invFun := D.symm.contMDiffOn.mono (fun _ hx=>hx.1) }
  have hpC : p∈C.source := ⟨hpD,hpV⟩
  have hCb : EqOn (C : M→E) B C.source := fun _ hx=>hDb hx.1
  have hCD : HasMFDerivAt IE IE C p (ContinuousLinearMap.id ℝ E) :=
    hBD.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (C.open_source.mem_nhds hpC) hCb)
  have hEq (a : H) (x : M) (hx : x∈C.source) :
      a.val • x∈C.source ∧ C (a.val • x)=actualStabilizerNativeJet p a (C x) := by
    have hax := hPres a x hx.2
    have hx' : a.val • x∈C.source := ⟨hVs hax,hax⟩
    refine ⟨hx',?_⟩
    rw [hCb hx',hCb hx]
    exact actual_finite_stabilizer_weighted_chart_equivariant p hs a x
  refine ⟨C,hpC,(hCb hpC).trans hB0,hCb,hCD,hEq,?_⟩
  intro a y hy
  obtain ⟨ha,hAy⟩ := hEq a (C.symm y) (C.map_target hy)
  have hr : C (C.symm y)=y := C.right_inv hy
  have h : C (a.val • C.symm y)=actualStabilizerNativeJet p a y :=
    hAy.trans (congrArg (actualStabilizerNativeJet p a) hr)
  have hyA : actualStabilizerNativeJet p a y∈C.target := h ▸ C.map_source ha
  exact ⟨hyA,(congrArg (fun v : E=>C.symm v) h).symm.trans (C.left_inv ha)⟩

#print axioms exists_actual_finite_stabilizer_native_chart
end CannasHarness.Smooth.Ch30FiniteStabilizerChart
