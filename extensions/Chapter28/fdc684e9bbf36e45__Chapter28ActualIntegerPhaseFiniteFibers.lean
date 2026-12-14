import CannasHarness.Chapter28ActualStockIntegerPeriodIntertwiner
import CannasHarness.Chapter28ActualWeightPeriodLatticeEquivalence

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology BigOperators
namespace CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockIntegerPeriodIntertwiner
open CannasHarness.Chapter28ActualWeightPeriodLatticeEquivalence

variable {I N : Type} [Fintype I] [Fintype N]
local notation "T" => (I → Circle)
local notation "G" => (N → Circle)

omit [Fintype N] in
def actualIntegerArrayMonomial (a : I → N → ℤ) : T →* G :=
  integerTorusHom (fun n i ↦ a i n)

omit [Fintype N] in
def actualIntegerArrayRealMap (a : I → N → ℤ) : (I → ℝ) →ₗ[ℝ] (N → ℝ) :=
  Fintype.linearCombination ℝ (fun i ↦ realIntegerLatticePoint (a i))

/-- The real readout of an arbitrary integer array uses the original
period-one map on both groups, with no primitivity or basis input. -/
theorem actualIntegerArrayMonomial_periodization (a : I → N → ℤ) (x : I → ℝ) :
    actualIntegerArrayMonomial a (actualTorusPeriodization x) =
      actualTorusPeriodization (actualIntegerArrayRealMap a x) := by
  have hx : actualRealPeriodMatrix (fun n i ↦ a i n) x = actualIntegerArrayRealMap a x := by
    funext n
    simp only [actualRealPeriodMatrix,actualIntegerArrayRealMap,Fintype.linearCombination_apply,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    change (a i n : ℝ) * x i = x i * (a i n : ℝ)
    exact mul_comm _ _
  change integerTorusHom (fun n i ↦ a i n) (actualTorusPeriodization x) = _
  rw [← hx]
  simpa only [one_smul] using actualIntegerTorusHom_periodLine (fun n i ↦ a i n) x 1

theorem actualIntegerArrayMonomial_range (a : I → N → ℤ) :
    range (actualIntegerArrayMonomial a) =
      actualTorusPeriodization ''
        (Submodule.span ℝ (range (fun i ↦ realIntegerLatticePoint (a i))) : Set (N → ℝ)) := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨x,rfl⟩ := actualWeightPeriod_surjective t
    refine ⟨actualIntegerArrayRealMap a x,?_,(actualIntegerArrayMonomial_periodization a x).symm⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨x,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨x,hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
    refine ⟨actualTorusPeriodization x,?_⟩
    rw [actualIntegerArrayMonomial_periodization,show actualIntegerArrayRealMap a x = u from hx]

omit [Fintype I] in
/-- Actual representatives are chosen in a bounded period-one box.
Endpoints suffice; no unique global argument is asserted. -/
theorem actualTorusPeriodization_surjective_unit_box (t : T) :
    ∃ v : I → ℝ, v ∈ pi univ (fun _ : I ↦ Icc (0:ℝ) 1) ∧ actualTorusPeriodization v = t := by
  obtain ⟨u,hu⟩ := actualWeightPeriod_surjective t
  let k : I → ℤ := fun i ↦ ⌊u i⌋
  refine ⟨u-realIntegerLatticePoint k,?_,?_⟩
  · intro i _
    change (0:ℝ) ≤ u i-(⌊u i⌋:ℤ) ∧ u i-(⌊u i⌋:ℤ) ≤ 1
    exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith only [Int.lt_floor_add_one (u i)]⟩
  · rw [sub_eq_add_neg,actualTorusPeriodization_add,actualTorusPeriodization_neg,
      actualTorusPeriodization_integer,inv_one,mul_one,hu]

/-- An injective real column array has finite actual phase kernel, not
necessarily trivial kernel. A compact box controls the finitely many
integer images of the normalized kernel angles. -/
theorem actualIntegerArrayMonomial_finite_kernel (a : I → N → ℤ)
    (hInd : LinearIndependent ℝ (fun i ↦ realIntegerLatticePoint (a i))) :
    (actualIntegerArrayMonomial a).ker.carrier.Finite := by
  let D := actualIntegerArrayRealMap a
  have hD : Injective D := hInd.fintypeLinearCombination_injective
  let C := pi univ (fun _ : I ↦ Icc (0:ℝ) 1)
  have hC : IsCompact C := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have hK : IsCompact (D '' C) := hC.image D.continuous_of_finiteDimensional
  have hBound (j : N) : ∃ R : ℝ, ∀ x ∈ D '' C, |x j| ≤ R := by
    obtain ⟨R,hR⟩ := (hK.image (continuous_apply j)).isBounded.exists_norm_le
    exact ⟨R,fun x hx ↦ by simpa only [Real.norm_eq_abs] using hR (x j) ⟨x,hx,rfl⟩⟩
  choose R hR using hBound
  let Z := pi univ (fun j : N ↦ Icc (-⌈R j⌉ : ℤ) ⌈R j⌉)
  have hZ : Z.Finite := Set.Finite.pi (fun _ ↦ Set.finite_Icc _ _)
  let L := realIntegerLatticePoint '' Z
  have hL : L.Finite := hZ.image _
  have hDC : (D ⁻¹' L).Finite := hL.preimage hD.injOn
  apply (hDC.image actualTorusPeriodization).subset
  intro t ht
  change actualIntegerArrayMonomial a t = 1 at ht
  obtain ⟨v,hv,hvt⟩ := actualTorusPeriodization_surjective_unit_box t
  have hp : actualTorusPeriodization (D v) = 1 := by
    rw [← actualIntegerArrayMonomial_periodization a v,hvt,ht]
  obtain ⟨z,hz⟩ := (actualPeriod_one_iff_integral (D v)).mp hp
  refine ⟨v,?_,hvt⟩
  refine ⟨z,?_,hz⟩
  intro j _
  have h := hR j (D v) ⟨v,hv,rfl⟩
  rw [← hz] at h
  change |(z j : ℝ)| ≤ R j at h
  have h' := abs_le.mp (h.trans (Int.le_ceil (R j)))
  exact ⟨by exact_mod_cast h'.1,by exact_mod_cast h'.2⟩

/-- Finiteness is of every actual phase fiber, whether attained or
empty. At an attained value the fiber is a translate of the kernel. -/
theorem actualIntegerArrayMonomial_finite_fibers (a : I → N → ℤ)
    (hInd : LinearIndependent ℝ (fun i ↦ realIntegerLatticePoint (a i))) (g : G) :
    ((actualIntegerArrayMonomial a) ⁻¹' {g}).Finite := by
  classical
  let ρ := actualIntegerArrayMonomial a
  by_cases hg : g ∈ range ρ
  · obtain ⟨t,rfl⟩ := hg
    apply ((actualIntegerArrayMonomial_finite_kernel a hInd).image (fun u ↦ t*u)).subset
    intro u hu
    change ρ u = ρ t at hu
    refine ⟨t⁻¹*u,?_,by simp⟩
    change ρ (t⁻¹*u)=1
    rw [map_mul,map_inv,hu,inv_mul_cancel]
  · apply Set.finite_empty.subset
    intro t ht
    have ht' : ρ t = g := ht
    exact (hg ⟨t,ht'⟩).elim

#print axioms actualIntegerArrayMonomial_periodization
#print axioms actualIntegerArrayMonomial_range
#print axioms actualTorusPeriodization_surjective_unit_box
#print axioms actualIntegerArrayMonomial_finite_kernel
#print axioms actualIntegerArrayMonomial_finite_fibers
end CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers
