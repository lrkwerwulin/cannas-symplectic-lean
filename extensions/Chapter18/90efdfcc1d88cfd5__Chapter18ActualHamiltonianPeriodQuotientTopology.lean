import CannasHarness.Chapter18ActualHamiltonianPeriodSubgroup

/-! The literal additive quotient by the actual period subgroup has
its genuine Mathlib quotient topology. It is homeomorphic to the
actual connected component, by the actual flow-orbit map. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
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

abbrev periodQuotient {c : Y} (hc : H.CompleteOnLevel c) (p : H.level c) :=
  Y ⧸ H.periodGroup hc p

abbrev periodProj {c : Y} (hc : H.CompleteOnLevel c) (p : H.level c) :
    Y → H.periodQuotient hc p := QuotientAddGroup.mk

theorem periodProj_openQuotient {c : Y} (hc : H.CompleteOnLevel c) (p : H.level c) :
    IsOpenQuotientMap (H.periodProj hc p) := QuotientAddGroup.isOpenQuotientMap_mk

/-- Exactly the topological connected component of the actual level,
now exhibited as an open subset of that level. -/
def actualComponentOpen {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) : Opens (H.level c) :=
  ⟨connectedComponent p,by
    rw [← H.flowOrbit_eq_connectedComponent hc D hdim hreg p]
    exact H.flowOrbit_isOpen hc D hdim hreg p⟩

def flowOrbitInComponent {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) : Y → H.actualComponentOpen hc D hdim hreg p :=
  fun t => ⟨H.flowOrbit hc p t,by
    change H.flowOrbit hc p t ∈ connectedComponent p
    rw [← H.flowOrbit_eq_connectedComponent hc D hdim hreg p]
    exact ⟨t,rfl⟩⟩

/-- Algebraic quotient uses exactly the stabilizer of the already
constructed action and exactly the genuine orbit equals component. -/
def periodQuotientEquivComponent {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) : H.periodQuotient hc p ≃ H.actualComponentOpen hc D hdim hreg p := by
  letI := H.flowAction hc
  have h : AddAction.orbit Y p = connectedComponent p :=
    H.flowOrbit_eq_connectedComponent hc D hdim hreg p
  exact (AddAction.orbitEquivQuotientStabilizer Y p).symm.trans (Equiv.setCongr h)

/-- The actual descended function reads back the original flow,
pointwise on all representatives of the literal quotient. -/
theorem periodQuotientEquivComponent_mk {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) (t : Y) :
    H.periodQuotientEquivComponent hc D hdim hreg p (H.periodProj hc p t) =
      H.flowOrbitInComponent hc D hdim hreg p t := by
  apply Subtype.ext
  letI := H.flowAction hc
  exact AddAction.orbitEquivQuotientStabilizer_symm_apply Y p t

/-- The factorization is a homeomorphism in the original inherited
topology of the component and the genuine additive quotient topology. -/
def periodQuotientHomeomorph {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) : H.periodQuotient hc p ≃ₜ H.actualComponentOpen hc D hdim hreg p := by
  letI := D.chartedSpace
  letI := D.isManifold
  let e := H.periodQuotientEquivComponent hc D hdim hreg p
  let g := H.flowOrbitInComponent hc D hdim hreg p
  let π := H.periodProj hc p
  have hπ := H.periodProj_openQuotient hc p
  have hef : (e ∘ π) = g := funext (H.periodQuotientEquivComponent_mk hc D hdim hreg p)
  have hC : Continuous g :=
    (H.flowOrbit_smooth hc D p).continuous.subtype_mk _
  have hO : IsOpenMap g :=
    (H.flowOrbit_all_localDiffeo hc D hdim hreg p).isOpenMap.subtype_mk _
  refine e.toHomeomorphOfContinuousOpen (hπ.continuous_comp_iff.mp (hef.symm ▸ hC)) ?_
  intro U hU
  have heq : (e '' U) = g '' (π ⁻¹' U) := by
    rw [← hef, image_comp, hπ.surjective.image_preimage]
  exact heq ▸ hO _ (hU.preimage hπ.continuous)

theorem periodQuotientHomeomorph_mk {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) (t : Y) :
    (H.periodQuotientHomeomorph hc D hdim hreg p (H.periodProj hc p t)).val =
      H.flowOrbit hc p t :=
  congrArg Subtype.val (H.periodQuotientEquivComponent_mk hc D hdim hreg p t)

/-- The true period group belongs to the component, independently
of the basepoint used to compute its original orbit. -/
theorem periodGroup_eq_of_component {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p q : H.level c) (hq : q ∈ connectedComponent p) :
    H.periodGroup hc q = H.periodGroup hc p := by
  let a := H.flowAction hc
  have hqo : q ∈ range (H.flowOrbit hc p) := by
    rwa [H.flowOrbit_eq_connectedComponent hc D hdim hreg p]
  obtain ⟨s,hs⟩ := hqo
  have hqs : q = a.vadd s p := hs.symm
  have cancel' (x : H.level c) : a.vadd (-s) (a.vadd s x) = x :=
    (a.add_vadd (-s) s x).symm.trans
      ((congrArg (fun v : Y => a.vadd v x) (neg_add_cancel s)).trans (a.zero_vadd x))
  have hinj : Injective (a.vadd s) := fun x y hxy =>
    (cancel' x).symm.trans ((congrArg (a.vadd (-s)) hxy).trans (cancel' y))
  ext t
  change a.vadd t q = q ↔ a.vadd t p = p
  rw [hqs]
  have ht : a.vadd t (a.vadd s p) = a.vadd s (a.vadd t p) := calc
    _ = a.vadd (t+s) p := (a.add_vadd t s p).symm
    _ = a.vadd (s+t) p := congrArg (fun v => a.vadd v p) (add_comm _ _)
    _ = _ := a.add_vadd s t p
  rw [ht]
  exact ⟨fun h => hinj h,congrArg (a.vadd s)⟩

/-- The relation on the parameter space is exactly subtraction in
the actual period group, not a separately chosen quotient relation. -/
theorem flowOrbit_eq_iff_period_diff {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) (s t : Y) :
    H.flowOrbit hc p s = H.flowOrbit hc p t ↔ s-t ∈ H.periodGroup hc p := by
  let e := H.periodQuotientHomeomorph hc D hdim hreg p
  let π := H.periodProj hc p
  have e_s : (e (π s)).val = H.flowOrbit hc p s := H.periodQuotientHomeomorph_mk hc D hdim hreg p s
  have e_t : (e (π t)).val = H.flowOrbit hc p t := H.periodQuotientHomeomorph_mk hc D hdim hreg p t
  rw [←e_s,←e_t]
  exact ⟨fun h => QuotientAddGroup.eq_iff_sub_mem.mp (e.injective (Subtype.ext h)),
    fun h => congrArg (fun z => (e z).val) (QuotientAddGroup.eq_iff_sub_mem.mpr h)⟩

end ActualJointHamiltonianData
#print axioms ActualJointHamiltonianData.periodProj_openQuotient
#print axioms ActualJointHamiltonianData.periodQuotientEquivComponent_mk
#print axioms ActualJointHamiltonianData.periodQuotientHomeomorph_mk
#print axioms ActualJointHamiltonianData.periodGroup_eq_of_component
#print axioms ActualJointHamiltonianData.flowOrbit_eq_iff_period_diff
end CannasHarness.Smooth.Ch18JointRegular
