import CannasHarness.Chapter18ActualHamiltonianLatticeSmoothCoordinates

/-! Compactness of the actual original connected component forces
full rank of its genuine period lattice. Descend a putative free
real coordinate to the actual quotient and obtain a contradiction
to compactness; no classification theorem is reproved. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10800000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch18NativePeriodLattice
variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

theorem compact_component_period_coordinates_free_eq_zero {c : Y}
    (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ q : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val))
    (p : H.level c) (hComp : IsCompact (connectedComponent p))
    {k l : ℕ} (A : Y ≃ₗ[ℝ] box k l)
    (hA : RealPeriodCoordinates (H.periodGroup hc p) A) : l=0 := by
  classical
  by_contra hl
  let j : Fin l := ⟨0,Nat.pos_of_ne_zero hl⟩
  let φ : Y → ℝ := fun t => (A t).2 j
  have hφ : Continuous φ :=
    (continuous_apply j).comp (continuous_snd.comp A.toContinuousLinearEquiv.continuous)
  have hSur : Surjective φ := by
    intro a
    refine ⟨A.symm (0,fun _ => a),?_⟩
    change (A (A.symm (0,fun _ => a))).2 j = a
    rw [A.apply_symm_apply]
  let Q := H.periodQuotient hc p
  let π : Y → Q := H.periodProj hc p
  have hπ := H.periodProj_openQuotient hc p
  let rep : Q → Y := fun q => (hπ.surjective q).choose
  have hrep (q : Q) : π (rep q) = q := (hπ.surjective q).choose_spec
  have hφf (x y : Y) (hxy : π x = π y) : φ x = φ y := by
    have hm : x-y ∈ H.periodGroup hc p := QuotientAddGroup.eq_iff_sub_mem.mp hxy
    obtain ⟨z,hz⟩ := (hA (x-y)).mp hm
    have hz' : (A (x-y)).2 = 0 := congrArg Prod.snd hz
    rw [map_sub] at hz'
    exact congrFun (sub_eq_zero.mp hz') j
  let g : Q → ℝ := φ ∘ rep
  have hg (t : Y) : g (π t) = φ t := hφf _ _ (hrep (π t))
  have hgC : Continuous g := hπ.continuous_comp_iff.mp (by rw [show g∘π=φ from funext hg]; exact hφ)
  have hgS : Surjective g := by
    intro a
    obtain ⟨x,hx⟩ := hSur a
    exact ⟨π x,(hg x).trans hx⟩
  letI := D.chartedSpace
  letI := H.periodQuotientCharted hc D hdim hreg p
  let O := H.actualComponentOpen hc D hdim hreg p
  letI : CompactSpace O := isCompact_iff_compactSpace.mp hComp
  let e := H.periodQuotientDiffeomorph hc D hdim hreg p
  have hF : IsCompact (range (g ∘ e.symm)) := isCompact_range (hgC.comp e.symm.continuous)
  have hFU : range (g ∘ e.symm) = univ := (hgS.comp e.symm.surjective).range_eq
  rw [hFU] at hF
  obtain ⟨a,ha⟩ := hF.bddAbove
  have hh : a+1 ≤ a := ha (mem_univ (a+1))
  exact (not_le_of_gt (lt_add_of_pos_right a zero_lt_one)) hh

/-- The actual compact connected original component supplies a full
real basis giving EXACTLY its integer periods, not just a spanning
collection or a finite-index subgroup. -/
theorem actual_compact_component_exact_integer_period_basis {c : Y}
    (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ q : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val))
    (p : H.level c) (hComp : IsCompact (connectedComponent p)) :
    ∃ L : Y ≃ₗ[ℝ] Y, ∀ t : Y, t ∈ H.periodGroup hc p ↔
      ∃ z : Fin n → ℤ, t = L (castBlock z) := by
  obtain ⟨k,l,hkl,A,hA,_,_⟩ := H.actual_period_lattice_native_coordinates hc D hdim hreg p
  have hl := H.compact_component_period_coordinates_free_eq_zero hc D hdim hreg p hComp A hA
  subst l
  have hk : k=n := by simpa using hkl
  subst k
  let Γ := H.periodGroup hc p
  let drop : box n 0 ≃ₗ[ℝ] Y := LinearEquiv.prodUnique (R := ℝ) (M := Y) (M₂ := RealPeriodBlock 0)
  let B := A.trans drop
  refine ⟨B.symm,fun t => ⟨?_,?_⟩⟩
  · intro ht
    obtain ⟨z,hz⟩ := (hA t).mp ht
    refine ⟨z,B.injective ?_⟩
    rw [B.apply_symm_apply]
    change drop (A t) = castBlock z
    rw [hz]
    rfl
  · rintro ⟨z,rfl⟩
    apply (hA (B.symm (castBlock z))).mpr
    refine ⟨z,drop.injective ?_⟩
    change B (B.symm (castBlock z)) = castBlock z
    exact B.apply_symm_apply _

end ActualJointHamiltonianData
#print axioms ActualJointHamiltonianData.compact_component_period_coordinates_free_eq_zero
#print axioms ActualJointHamiltonianData.actual_compact_component_exact_integer_period_basis
end CannasHarness.Smooth.Ch18JointRegular
