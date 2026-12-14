import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.ConstMulAction

/-! Cannas da Silva §22.2, pp. 135–136.  Include the unstable orbit.
The quotient is not the topological coproduct. Use the full orbit setoid
and its genuine quotient topology throughout. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology Filter
namespace CannasHarness.Smooth.Ch22Scalar
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

abbrev ScalarOrbits (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  Quotient (MulAction.orbitRel ℂˣ V)

def orbit (x : V) : ScalarOrbits V := Quotient.mk (MulAction.orbitRel ℂˣ V) x

theorem orbit_open_quotient : IsOpenQuotientMap (orbit : V → ScalarOrbits V) :=
  MulAction.isOpenQuotientMap_quotientMk

theorem orbit_eq_iff (x y : V) : orbit x = orbit y ↔ ∃ c : ℂˣ, c • y = x :=
  Quotient.eq

theorem orbit_eq_zero_iff (x : V) : orbit x = orbit (0 : V) ↔ x = 0 := by
  rw [orbit_eq_iff]
  simp [eq_comm]

theorem nonzero_orbit_punctured_line (x y : V) (hy : y ≠ 0) :
    orbit x = orbit y ↔ x ∈ Submodule.span ℂ {y} ∧ x ≠ 0 := by
  rw [orbit_eq_iff,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨⟨c.val,rfl⟩,smul_ne_zero c.ne_zero hy⟩
  · rintro ⟨⟨c,rfl⟩,h⟩
    have hn : c ≠ 0 := fun he => h (by rw [he,zero_smul])
    exact ⟨Units.mk0 c hn,rfl⟩

scoped instance projectiveTopology : TopologicalSpace (Projectivization ℂ V) :=
  inferInstanceAs (TopologicalSpace (Quotient (projectivizationSetoid ℂ V)))

theorem projective_quotient :
    IsQuotientMap (Projectivization.mk' ℂ : {x : V // x ≠ 0} → Projectivization ℂ V) :=
  isQuotientMap_quotient_mk'

/-- The map of quotients induced by the inclusion of the punctured space. -/
def stable : Projectivization ℂ V → ScalarOrbits V :=
  fun p => orbit p.rep

theorem stable_mk (x : V) (hx : x ≠ 0) :
    stable (Projectivization.mk ℂ x hx) = orbit x := by
  exact (orbit_eq_iff _ _).2 (Projectivization.exists_smul_eq_mk_rep ℂ x hx)

theorem stable_range :
    Set.range (stable : Projectivization ℂ V → ScalarOrbits V) = {orbit (0 : V)}ᶜ := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩ h
    exact p.rep_nonzero ((orbit_eq_zero_iff p.rep).1 h)
  · induction q using Quotient.inductionOn with
    | h x =>
      intro h
      have hx : x ≠ 0 := fun e => h ((orbit_eq_zero_iff x).2 e)
      exact ⟨Projectivization.mk ℂ x hx,stable_mk x hx⟩

theorem stable_openEmbedding :
    IsOpenEmbedding (stable : Projectivization ℂ V → ScalarOrbits V) := by
  let f := (Projectivization.mk' ℂ : {x : V // x ≠ 0} → Projectivization ℂ V)
  have hf : IsQuotientMap f := projective_quotient
  have e : stable ∘ f = orbit ∘ Subtype.val := funext fun x => stable_mk x.val x.property
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨?_,?_,?_⟩
  · rw [hf.continuous_iff,e]
    exact orbit_open_quotient.continuous.comp continuous_subtype_val
  · intro p q he
    have hm := (Projectivization.mk_eq_mk_iff ℂ p.rep q.rep p.rep_nonzero q.rep_nonzero).2
      ((orbit_eq_iff p.rep q.rep).1 he)
    simpa only [Projectivization.mk_rep] using hm
  · intro U hU
    have hop : IsOpen ({x : V | x ≠ 0}) := isOpen_ne_fun continuous_id continuous_const
    have hc : IsOpenMap (stable ∘ f) := by
      rw [e]
      exact orbit_open_quotient.isOpenMap.comp hop.isOpenEmbedding_subtypeVal.isOpenMap
    have ho := hc _ (hU.preimage hf.continuous)
    rwa [Set.image_comp,Set.image_preimage_eq _ hf.surjective] at ho

/-- Every nonzero orbit specializes to the zero orbit. -/
theorem unstable_open_eq_univ {U : Set (ScalarOrbits V)} (hU : IsOpen U)
    (hz : orbit (0 : V) ∈ U) : U = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  induction q using Quotient.inductionOn with
  | h x =>
    have hc : Continuous (fun c : ℂ => orbit (c • x)) :=
      orbit_open_quotient.continuous.comp (continuous_id.smul continuous_const)
    have he : ∀ᶠ c : ℂ in 𝓝[≠] 0, orbit (c • x) ∈ U :=
      nhdsWithin_le_nhds ((hU.preimage hc).mem_nhds (by simpa using hz))
    obtain ⟨c,hc0,hcx⟩ := (eventually_mem_nhdsWithin.and he).exists
    have ec : orbit (c • x) = orbit x := (orbit_eq_iff _ _).2 ⟨Units.mk0 c hc0,rfl⟩
    rw [ec] at hcx
    exact hcx

/-- Exact lattice of opens: all opens on the projective part and one extra top. -/
theorem scalar_orbits_open_iff (U : Set (ScalarOrbits V)) :
    IsOpen U ↔ U = Set.univ ∨
      ∃ W : Set (Projectivization ℂ V), IsOpen W ∧ U = stable '' W := by
  constructor
  · intro ho
    by_cases h : orbit (0 : V) ∈ U
    · exact Or.inl (unstable_open_eq_univ ho h)
    · refine Or.inr ⟨stable ⁻¹' U,ho.preimage stable_openEmbedding.continuous,?_⟩
      symm
      apply image_preimage_eq_of_subset
      rw [stable_range]
      exact fun x hx he => h ((show x = orbit (0 : V) from he) ▸ hx)
  · rintro (rfl | ⟨W,hW,rfl⟩)
    · exact isOpen_univ
    · exact stable_openEmbedding.isOpenMap W hW

theorem scalar_orbits_not_T1 [Nontrivial V] : ¬ T1Space (ScalarOrbits V) := by
  intro h
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  have hneq : orbit (0 : V) ≠ orbit x := fun e => hx ((orbit_eq_zero_iff x).1 e.symm)
  have hfull := unstable_open_eq_univ (U := {orbit x}ᶜ) isClosed_singleton.isOpen_compl hneq
  have hmem : orbit x ∈ ({orbit x}ᶜ : Set (ScalarOrbits V)) := by rw [hfull]; trivial
  exact hmem rfl

theorem scalar_orbits_not_T2 [Nontrivial V] : ¬ T2Space (ScalarOrbits V) :=
  fun _ => scalar_orbits_not_T1 (V := V) inferInstance

#print axioms orbit_open_quotient
#print axioms orbit_eq_zero_iff
#print axioms nonzero_orbit_punctured_line
#print axioms stable_mk
#print axioms stable_range
#print axioms stable_openEmbedding
#print axioms unstable_open_eq_univ
#print axioms scalar_orbits_open_iff
#print axioms scalar_orbits_not_T1
#print axioms scalar_orbits_not_T2
end CannasHarness.Smooth.Ch22Scalar
