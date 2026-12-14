import CannasHarness.Chapter28ActualWeightPeriodLatticeEquivalence

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
namespace CannasHarness.Chapter28ActualFiniteKernelWeightSurjective
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualWeightPeriodLatticeEquivalence
open CannasHarness.Chapter28ActualMarkedLatticeScalarTransfer

/-- In a T1 space, a finite preconnected set cannot have a point
separated from its nonempty finite complement. Use the literal two
open complements, so no additional stock separation import. -/
private theorem finite_preconnected_subsingleton {X : Type} [TopologicalSpace X] [T1Space X]
    {s : Set X} (hfin : s.Finite) (hconn : IsPreconnected s) :
    s.Subsingleton := by
  intro a ha b hb
  by_contra hne
  let U : Set X := {a}ᶜ
  let V : Set X := (s \ {a})ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hV : IsOpen V := (hfin.subset sdiff_subset).isClosed.isOpen_compl
  have hcover : s ⊆ U ∪ V := by
    intro x _
    by_cases h : x = a
    · exact Or.inr (fun hnot ↦ hnot.2 (mem_singleton_iff.mpr h))
    · exact Or.inl (fun he ↦ h (mem_singleton_iff.mp he))
  have hbU : b ∈ U := fun he ↦ hne (mem_singleton_iff.mp he).symm
  have haV : a ∈ V := fun he ↦ he.2 (mem_singleton _)
  obtain ⟨x,hx,hxU,hxV⟩ := hconn U V hU hV hcover ⟨b,hb,hbU⟩ ⟨a,ha,haV⟩
  exact hxV ⟨hx,hxU⟩

variable {I K : Type} [Fintype I]

/-- A finite kernel of the literal monomial map, not necessarily
a trivial kernel, forces injectivity of its real period map. Any
real null vector gives a continuous connected entire period line
in the finite phase kernel. A nonzero coordinate would move by
half of a true unit period. -/
theorem actualWeightReal_injective_of_finite_kernel
    (A : Matrix K I ℤ) (hfin : ((actualWeightPhaseHom A) ⁻¹' {1}).Finite) :
    Injective (actualIntegralCoordinateRealExtension A.mulVecLin) := by
  let L := actualIntegralCoordinateRealExtension A.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  change L x = 0 at hx
  let f (t : ℝ) : I → Circle := actualTorusPeriodization (t • x)
  have hF : Continuous f := actualTorusPeriodization_continuous.comp (continuous_id.smul continuous_const)
  have hf1 (t : ℝ) : actualWeightPhaseHom A (f t) = 1 := by
    change actualWeightPhaseHom A (actualTorusPeriodization (t • x)) = 1
    rw [actualWeightPhaseHom_period,show L (t • x) = 0 by rw [map_smul,hx,smul_zero],
      actualTorusPeriodization_zero]
  have hRange : (range f).Finite := hfin.subset (by rintro _ ⟨t,rfl⟩; exact hf1 t)
  have hSub := finite_preconnected_subsingleton hRange (isPreconnected_range hF)
  have hZero : f 0 = 1 := by simp [f]
  funext i
  change x i = 0
  by_contra hi
  let a : ℝ := (1/2) / x i
  have hai : (a • x) i = 1/2 := div_mul_cancel₀ _ hi
  have hall : f a = 1 := (hSub (mem_range_self a) (mem_range_self 0)).trans hZero
  have he : Circle.exp (2*Real.pi*((a • x) i)) = 1 := congrFun hall i
  rw [hai,show (2:ℝ)*Real.pi*(1/2) = Real.pi by ring] at he
  exact Circle.exp_pi_ne_one he

variable [Fintype K]

/-- Equal actual circle ranks turn real injectivity into a genuine
surjective phase map. We do not infer injectivity of the phase
map or a unimodular matrix from an arbitrary finite kernel. -/
theorem actualWeightPhaseHom_surjective_of_finite_kernel
    (A : Matrix K I ℤ) (hRank : Fintype.card I = Fintype.card K)
    (hfin : ((actualWeightPhaseHom A) ⁻¹' {1}).Finite) :
    Surjective (actualWeightPhaseHom A) := by
  let L := actualIntegralCoordinateRealExtension A.mulVecLin
  have hDim : finrank ℝ (I → ℝ) = finrank ℝ (K → ℝ) := by simpa using hRank
  have hL : Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp
    (actualWeightReal_injective_of_finite_kernel A hfin)
  intro k
  obtain ⟨y,rfl⟩ := actualWeightPeriod_surjective k
  obtain ⟨x,hx⟩ := hL y
  refine ⟨actualTorusPeriodization x,?_⟩
  rw [actualWeightPhaseHom_period,show L x = y from hx]

#print axioms actualWeightReal_injective_of_finite_kernel
#print axioms actualWeightPhaseHom_surjective_of_finite_kernel
end CannasHarness.Chapter28ActualFiniteKernelWeightSurjective
