import CannasHarness.Chapter27DisconnectedPhaseHamiltonianJet
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Genuine positive-dimensional native refutation of Theorem 27.3
when its printed statement is read without connectedness. This is not
a refutation of the separately verified connected repair. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10500000

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27DisconnectedRefutation
open CannasHarness.Chapter29StandardCircleProductManifold
local instance : ChartedSpace Real₂ Torus₂ := standardCircleProductChartedSpace (Fin 2)

def separatePhaseMoment : Planes → Real₂ →L[ℝ] ℝ := Sum.elim (planeMoment 0) (planeMoment 1)

theorem separatePhaseMoment_smooth :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Real₂ →L[ℝ] ℝ) ∞ separatePhaseMoment :=
  (planeMoment_smooth 0).sumElim (planeMoment_smooth 1)

theorem separatePhaseMoment_component_smooth (X : Real₂) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (fun q : Planes ↦ separatePhaseMoment q X) :=
  separatePhaseMoment_smooth.clm_apply contMDiff_const

/-- The genuine Hamiltonian equation on the left native plane, using
the actual sum inclusion tangent and actual differentiable moment. -/
theorem separatePhaseMoment_hamiltonian_inl (X : Real₂) (z v : ℂ) :
    (show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ)
      (fun q : Planes ↦ separatePhaseMoment q X) (Sum.inl z)) v =
      Form.eval₂ planesForm (Sum.inl z) (separatePhaseAction.fundamental X (Sum.inl z)) v := by
  let f : Planes → ℝ := fun q ↦ separatePhaseMoment q X
  let A : ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f (Sum.inl z)
  let B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Sum.inl : ℂ → Planes) z
  let C : ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (f ∘ Sum.inl) z
  have hB : HasMFDerivAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Sum.inl : ℂ → Planes) z
      (ContinuousLinearMap.id ℝ ℂ) := hasMFDerivAt_inl (p:=(Sum.inl z : Planes))
  have hC : C=A.comp B := mfderiv_comp z
    ((separatePhaseMoment_component_smooth X).mdifferentiableAt (by simp)) hB.mdifferentiableAt
  have hb : B=ContinuousLinearMap.id ℝ ℂ := hB.mfderiv
  have ha : A=C := by rw [hC,hb,ContinuousLinearMap.comp_id]
  have hc := (planeMomentScalar_jet 0 X z).hasMFDerivAt.mfderiv
  have hd := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) (ha.trans hc)
  calc
    A v = _ := hd
    _ = planeAreaBilinear ((phaseAngular 0 X:ℂ)*Complex.I*z) v :=
      planeMoment_area_formula 0 X z v
    _ = planeAreaBilinear (separatePhaseAction.fundamental X (Sum.inl z)) v :=
      congrArg (fun u : ℂ ↦ planeAreaBilinear u v) (separatePhase_fundamental_inl X z).symm
    _ = _ := rfl

/-- The genuine Hamiltonian equation on the right native plane. -/
theorem separatePhaseMoment_hamiltonian_inr (X : Real₂) (z v : ℂ) :
    (show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ)
      (fun q : Planes ↦ separatePhaseMoment q X) (Sum.inr z)) v =
      Form.eval₂ planesForm (Sum.inr z) (separatePhaseAction.fundamental X (Sum.inr z)) v := by
  let f : Planes → ℝ := fun q ↦ separatePhaseMoment q X
  let A : ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f (Sum.inr z)
  let B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Sum.inr : ℂ → Planes) z
  let C : ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (f ∘ Sum.inr) z
  have hB : HasMFDerivAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Sum.inr : ℂ → Planes) z
      (ContinuousLinearMap.id ℝ ℂ) := hasMFDerivAt_inr (p:=(Sum.inr z : Planes))
  have hC : C=A.comp B := mfderiv_comp z
    ((separatePhaseMoment_component_smooth X).mdifferentiableAt (by simp)) hB.mdifferentiableAt
  have hb : B=ContinuousLinearMap.id ℝ ℂ := hB.mfderiv
  have ha : A=C := by rw [hC,hb,ContinuousLinearMap.comp_id]
  have hc := (planeMomentScalar_jet 1 X z).hasMFDerivAt.mfderiv
  have hd := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) (ha.trans hc)
  calc
    A v = _ := hd
    _ = planeAreaBilinear ((phaseAngular 1 X:ℂ)*Complex.I*z) v :=
      planeMoment_area_formula 1 X z v
    _ = planeAreaBilinear (separatePhaseAction.fundamental X (Sum.inr z)) v :=
      congrArg (fun u : ℂ ↦ planeAreaBilinear u v) (separatePhase_fundamental_inr X z).symm
    _ = _ := rfl

theorem separatePhaseMoment_equivariant (g : Torus₂) (p : Planes) (X : Real₂) :
    separatePhaseMoment (separatePhaseAction.action g p) X =
      separatePhaseMoment p (adjointAtOne (D := Real₂) g⁻¹ X) := by
  have hi : (fun h : Torus₂ ↦ g⁻¹*h*(g⁻¹)⁻¹)=id := by
    funext h
    simp [mul_comm g⁻¹ h,mul_assoc]
  have hA : adjointAtOne (D:=Real₂) g⁻¹ X=X := by
    unfold adjointAtOne
    rw [hi,mfderiv_id]
    rfl
  rw [hA]
  cases p with
  | inl z => exact congrArg (fun u : Real₂ →L[ℝ] ℝ ↦ u X) (planeMoment_phase_invariant 0 g z)
  | inr z => exact congrArg (fun u : Real₂ →L[ℝ] ℝ ↦ u X) (planeMoment_phase_invariant 1 g z)

/-- Native smooth covector-valued moment map with both original fields
verified (Hamiltonian contraction and adjoint equivariance). -/
theorem separatePhaseMoment_isMomentMap :
    IsMomentMap separatePhaseAction planesSymplectic separatePhaseMoment where
  smooth := separatePhaseMoment_smooth
  hamiltonian X p v := by
    cases p with
    | inl z => exact separatePhaseMoment_hamiltonian_inl X z v
    | inr z => exact separatePhaseMoment_hamiltonian_inr X z v
  equivariant := separatePhaseMoment_equivariant

theorem planes_not_connected : ¬ ConnectedSpace Planes := by
  intro hc
  letI := hc
  have hCl : IsClopen (range (Sum.inl : ℂ → Planes)) := isClopen_range_inl
  rcases isClopen_iff.mp hCl with he | he
  · have hm : (Sum.inl 0 : Planes) ∈ range (Sum.inl : ℂ → Planes) := ⟨0,rfl⟩
    rwa [he] at hm
  · have hm : (Sum.inr 0 : Planes) ∈ range (Sum.inl : ℂ → Planes) := he ▸ mem_univ _
    obtain ⟨z,hz⟩ := hm
    cases hz

theorem separatePhase_dimension_failure :
    ¬ 2*Module.finrank ℝ Real₂ ≤ Module.finrank ℝ ℂ := by
  have hd : Module.finrank ℝ Real₂=2 := by simp [Module.finrank_pi_fintype]
  rw [hd,Complex.finrank_real_complex]
  decide

/-- The genuine source instance meets all group conditions and original
Hamiltonian/effectivity premises, at dimension 2, while the two-torus
requires dimension at least 4 in the unqualified text. -/
theorem separatePhase_literal_27_3_counterexample :
    LieGroup 𝓘(ℝ,Real₂) ∞ Torus₂ ∧ CompactSpace Torus₂ ∧ ConnectedSpace Torus₂ ∧
    ¬ ConnectedSpace Planes ∧
    ∃ (ψ : SmoothAction Real₂ Torus₂ ℂ Planes) (w : SymplecticForm ℂ Planes)
      (μ : Planes → Real₂ →L[ℝ] ℝ),
      ψ.IsSymplectic w ∧ IsMomentMap ψ w μ ∧
      (∀ g : Torus₂, (∀ p : Planes, ψ.action g p=p) → g=1) ∧
      ¬ 2*Module.finrank ℝ Real₂ ≤ Module.finrank ℝ ℂ :=
  ⟨standardCircleProductLieGroup (Fin 2), inferInstance, inferInstance, planes_not_connected,
    separatePhaseAction, planesSymplectic, separatePhaseMoment,
    separatePhaseAction_symplectic, separatePhaseMoment_isMomentMap,
    separatePhaseAction_effective, separatePhase_dimension_failure⟩

/-- Negation of the exact unfolded historical Theorem 27.3 implication
for the concrete native action. The original lacks connectedness of M. -/
theorem separatePhase_not_printed_27_3 :
    ¬ (separatePhaseAction.IsSymplectic planesSymplectic →
      IsMomentMap separatePhaseAction planesSymplectic separatePhaseMoment →
      (∀ g : Torus₂, (∀ p : Planes, separatePhaseAction.action g p=p) → g=1) →
      2*Module.finrank ℝ Real₂ ≤ Module.finrank ℝ ℂ) := by
  intro h
  exact separatePhase_dimension_failure
    (h separatePhaseAction_symplectic separatePhaseMoment_isMomentMap separatePhaseAction_effective)

#print axioms separatePhaseMoment_hamiltonian_inl
#print axioms separatePhaseMoment_hamiltonian_inr
#print axioms separatePhaseMoment_equivariant
#print axioms separatePhaseMoment_isMomentMap
#print axioms planes_not_connected
#print axioms separatePhase_dimension_failure
#print axioms separatePhase_literal_27_3_counterexample
#print axioms separatePhase_not_printed_27_3
end CannasHarness.Smooth.Ch27DisconnectedRefutation
