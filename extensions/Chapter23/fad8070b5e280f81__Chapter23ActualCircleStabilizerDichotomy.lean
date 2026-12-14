import CannasHarness.Chapter23ActualCircleOrbitPeriod
import Mathlib.Topology.Algebra.Order.Archimedean

/-! Cannas §23.2 p.151 b010, circle case: the genuine stabilizer is the
whole circle exactly on the singleton orbit, and is finite otherwise.
Use the closed real period preimage, without a smooth subgroup theorem
or a supplied regularity/rank assumption. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
noncomputable section
open Set Function
open scoped Topology

namespace CannasHarness.Smooth.Chapter23CircleOrbitPeriod

variable {M : Type*} (P : ℝ) [AddAction (AddCircle P) M]

/-- The fixed branch is exactly the singleton of the original point,
using the original action and not a replacement orbit relation. -/
theorem actual_circle_stabilizer_top_iff_orbit_singleton (x : M) :
    pointStabilizer P x = ⊤ ↔ AddAction.orbit (AddCircle P) x = {x} := by
  constructor
  · intro h
    apply subset_antisymm
    · intro y hy
      obtain ⟨g,rfl⟩ := AddAction.mem_orbit_iff.1 hy
      have hg : g ∈ pointStabilizer P x := by rw [h]; trivial
      change g +ᵥ x = x at hg
      exact Set.mem_singleton_iff.mpr hg
    · exact Set.singleton_subset_iff.mpr (AddAction.mem_orbit_self x)
  · intro h
    apply top_unique
    intro g _
    have hg : g +ᵥ x ∈ AddAction.orbit (AddCircle P) x := AddAction.mem_orbit_iff.mpr ⟨g,rfl⟩
    rw [h,Set.mem_singleton_iff] at hg
    exact hg

/-- A genuine positive circle is infinite, using its actual real quotient
on the injective open interval and not an abstract dimension count. -/
theorem actual_positive_addCircle_infinite (hP : 0 < P) : Infinite (AddCircle P) := by
  letI : Fact (0 < P) := ⟨hP⟩
  letI : Infinite (Ioo (0 : ℝ) P) := (Set.Ioo_infinite hP).to_subtype
  apply Infinite.of_injective (fun u : Ioo (0 : ℝ) P => ((u : ℝ) : AddCircle P))
  intro u v h
  have hu : (u : ℝ) ∈ Ico (0 : ℝ) (0 + P) := ⟨u.property.1.le,by simpa using u.property.2⟩
  have hv : (v : ℝ) ∈ Ico (0 : ℝ) (0 + P) := ⟨v.property.1.le,by simpa using v.property.2⟩
  exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico hu hv).mp h)

variable [TopologicalSpace M] [T2Space M] [ContinuousVAdd (AddCircle P) M]

/-- A proper stabilizer for an arbitrary continuous positive circle action
is finite. Its real inverse image is closed and proper, hence cyclic by the
stock real archimedean subgroup result; its cyclic image contains a genuine
nonzero period relation inherited from `P`. -/
theorem actual_circle_stabilizer_finite_of_nonfixed (hP : 0 < P) (x : M)
    (hmove : ∃ g : AddCircle P, g +ᵥ x ≠ x) : Finite (pointStabilizer P x) := by
  let π : ℝ →+ AddCircle P := QuotientAddGroup.mk' (AddSubgroup.zmultiples P)
  let S := pointStabilizer P x
  let C := S.comap π
  have hπ : Surjective π := QuotientAddGroup.mk_surjective
  have hπc : Continuous π := AddCircle.continuous_mk' P
  have hC : IsClosed (C : Set ℝ) := by
    change IsClosed ((fun t : ℝ => π t +ᵥ x) ⁻¹' ({x} : Set M))
    exact isClosed_singleton.preimage (hπc.vadd continuous_const)
  have hCd : ¬ Dense (C : Set ℝ) := by
    intro hd
    have hU := hd.closure_eq
    rw [hC.closure_eq] at hU
    obtain ⟨g,hg⟩ := hmove
    obtain ⟨t,rfl⟩ := hπ g
    apply hg
    change t ∈ C
    change t ∈ (C : Set ℝ)
    rw [hU]
    trivial
  obtain ⟨r,hr⟩ := (AddSubgroup.dense_or_cyclic C).resolve_left hCd
  have hCz : C = AddSubgroup.zmultiples r := hr.trans (AddSubgroup.zmultiples_eq_closure r).symm
  have hSz : S = AddSubgroup.zmultiples (π r) := calc
    S = C.map π := (AddSubgroup.map_comap_eq_self_of_surjective hπ S).symm
    _ = AddSubgroup.zmultiples (π r) := by rw [hCz,AddMonoidHom.map_zmultiples]
  have hPmem : P ∈ C := by
    change (P : AddCircle P) ∈ S
    rw [AddCircle.coe_period]
    exact S.zero_mem
  rw [hCz] at hPmem
  obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hPmem
  have hn0 : n ≠ 0 := by
    intro hn'
    apply hP.ne'
    simpa [hn'] using hn.symm
  have hz : n • π r = 0 := by
    rw [← map_zsmul,hn]
    exact AddCircle.coe_period P
  have hf : IsOfFinAddOrder (π r) := isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨n,hn0,hz⟩
  change Finite S
  rw [hSz]
  exact hf.finite_zmultiples.to_subtype

/-- The fixed/finite split is genuinely exclusive, without supplying
`[Finite stabilizer]` at a nonfixed point. -/
theorem actual_circle_stabilizer_finite_iff_nonfixed (hP : 0 < P) (x : M) :
    Finite (pointStabilizer P x) ↔ ∃ g : AddCircle P, g +ᵥ x ≠ x := by
  refine ⟨?_,actual_circle_stabilizer_finite_of_nonfixed P hP x⟩
  intro hf
  by_contra hn
  let f : AddCircle P → pointStabilizer P x := fun g =>
    ⟨g, by
      change g +ᵥ x = x
      by_contra hg
      exact hn ⟨g,hg⟩⟩
  letI := actual_positive_addCircle_infinite P hP
  haveI : Infinite (pointStabilizer P x) :=
    Infinite.of_injective f fun _ _ h => congrArg Subtype.val h
  exact @not_finite (pointStabilizer P x) inferInstance hf

#print axioms actual_circle_stabilizer_top_iff_orbit_singleton
#print axioms actual_positive_addCircle_infinite
#print axioms actual_circle_stabilizer_finite_of_nonfixed
#print axioms actual_circle_stabilizer_finite_iff_nonfixed

end CannasHarness.Smooth.Chapter23CircleOrbitPeriod
