import CannasHarness.Chapter27ActualRationalProperSpanIntegerAnnihilator
import CannasHarness.Chapter27ActualIrrationalLineClosureTorus
import CannasHarness.Chapter27LatticePairingBaire

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 11500000

noncomputable section
open Set Function Topology
namespace CannasHarness.Smooth.Ch27HigherRank
open Ch27ClosedLiftLattice Ch27ActualClosureTorus Ch27ActualLatticeCensor

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- True original real torus directions avoiding every nonzero lattice
annihilator are dense, by countable Baire, with no density assumed. -/
theorem actual_lattice_independent_torus_directions_dense :
    Dense {x : I → ℝ | ∀ k : I → ℤ, k≠0 → integerCovectorPairing k x≠0} := by
  simpa only [mem_singleton_iff] using all_actual_lattice_censors_have_dense_complement
    (I := I) (fun _ => ({0} : Set ℝ)) (fun _ _ => Set.finite_singleton _)

/-- The actual original period-one trajectory with no nonzero integral
annihilator has closure exactly the whole original torus. The full
line space of its genuine closed lift is integer-spanned; if proper,
the newly constructed nonzero integer row would contradict the hypothesis. -/
theorem actual_lattice_independent_real_flow_dense (x : I → ℝ)
    (hx : ∀ k : I → ℤ, k≠0 → integerCovectorPairing k x≠0) :
    Dense (range (fun t : ℝ => actualTorusPeriodization (t • x))) := by
  let H := originalRealOneParameterClosure x
  let P := originalClosedTorusLineSpace H
  obtain ⟨n,k,_hn,_hLI,hS,hxS,_hRan⟩ := actual_original_real_line_closure_has_native_torus_image x
  have hTop : P=⊤ := by
    by_contra hN
    have hPr : Submodule.span ℝ (range (fun (j : Fin n) (i : I) => (k j i : ℝ))) ≠ ⊤ :=
      fun he => hN (hS.symm.trans he)
    obtain ⟨z,hz,hZ⟩ := actual_integer_columns_proper_span_has_integer_annihilator k hPr
    let L := integerCovectorPairing z
    have hK : Submodule.span ℝ (range (fun j => realIntegerLatticePoint (k j))) ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change L (realIntegerLatticePoint (k j))=0
      rw [show L=integerCovectorPairing z from rfl,integerCovectorPairing_apply]
      exact hZ j
    exact hx z hz (hK hxS)
  rw [dense_iff_closure_eq,← actual_real_line_closure_carrier]
  apply Set.eq_univ_of_forall
  intro g
  have hG (i : I) : ∃ a : ℝ, periodOneCircle a=g i := periodOneCircle_surjective_open.1 _
  choose w hw using hG
  have hwP : w∈P := hTop.symm ▸ Submodule.mem_top
  have hW := hwP (1 : ℝ)
  change actualTorusPeriodization ((1 : ℝ)•w)∈H at hW
  rw [one_smul,show actualTorusPeriodization w=g from funext hw] at hW
  exact hW

#print axioms actual_lattice_independent_torus_directions_dense
#print axioms actual_lattice_independent_real_flow_dense
end CannasHarness.Smooth.Ch27HigherRank
