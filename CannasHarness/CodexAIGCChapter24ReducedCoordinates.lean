import CannasHarness.CodexAIGCReduction

/-! # §24.2: the actual reduced phase space and its Hamiltonian -/
set_option autoImplicit false
noncomputable section

open scoped ContDiff Filter Topology
open Set Filter

namespace CannasHarness.Smooth.Ch24Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Split Darboux coordinates, with retained position and momentum both in (E).
For the source (E=mathbb R^{n-1}). -/
abbrev FullCoordinates (E : Type*) := (E × ℝ) × (E × ℝ)

def fill (r : E × E) (a c : ℝ) : FullCoordinates E := ((r.1, a), (r.2, c))

/-- Freeze the last momentum and forget the last position, as in b004. -/
def reducedPhaseSpace (U : Set (FullCoordinates E)) (c : ℝ) : Set (E × E) :=
  {r | ∃ a : ℝ, fill r a c ∈ U}

private theorem fill_contDiff (a c : ℝ) :
    ContDiff ℝ ∞ (fun r : E × E ↦ fill r a c) :=
  (contDiff_fst.prodMk contDiff_const).prodMk (contDiff_snd.prodMk contDiff_const)

theorem reducedPhaseSpace_isOpen {U : Set (FullCoordinates E)} (hU : IsOpen U) (c : ℝ) :
    IsOpen (reducedPhaseSpace U c) := by
  have heq : reducedPhaseSpace U c = ⋃ a : ℝ, (fun r : E × E ↦ fill r a c) ⁻¹' U := by
    ext r
    simp only [reducedPhaseSpace, mem_setOf_eq, mem_iUnion, mem_preimage]
  rw [heq]
  exact isOpen_iUnion fun a => hU.preimage (fill_contDiff a c).continuous

/-- Independence of the cyclic coordinate on the actual allowed fibre.
Using the hypothesis on the whole fibre avoids inferring global
independence from a vanishing derivative on a disconnected domain. -/
def IsIndependentOfCyclicPosition (U : Set (FullCoordinates E))
    (H : FullCoordinates E → ℝ) (c : ℝ) : Prop :=
  ∀ (r : E × E) (a b : ℝ), fill r a c ∈ U → fill r b c ∈ U →
    H (fill r a c) = H (fill r b c)

/-- The exact Hamiltonian on the reduced phase space, using any position lift. -/
def reducedHamiltonian (U : Set (FullCoordinates E)) (H : FullCoordinates E → ℝ)
    (c : ℝ) (r : reducedPhaseSpace U c) : ℝ :=
  H (fill r.val r.property.choose c)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem reducedHamiltonian_value {U : Set (FullCoordinates E)} {H : FullCoordinates E → ℝ}
    {c : ℝ} (hI : IsIndependentOfCyclicPosition U H c)
    (r : reducedPhaseSpace U c) (a : ℝ) (ha : fill r.val a c ∈ U) :
    reducedHamiltonian U H c r = H (fill r.val a c) :=
  hI r.val _ a r.property.choose_spec ha

/-- A choice-based extension by zero outside the reduced open set; only
its restriction to that open set is asserted to be smooth. -/
def reducedHamiltonianExtension (U : Set (FullCoordinates E)) (H : FullCoordinates E → ℝ)
    (c : ℝ) (r : E × E) : ℝ := by
  classical
  exact if hr : r ∈ reducedPhaseSpace U c then reducedHamiltonian U H c ⟨r, hr⟩ else 0

theorem reducedHamiltonian_contDiffOn {U : Set (FullCoordinates E)} {H : FullCoordinates E → ℝ}
    {c : ℝ} (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U)
    (hI : IsIndependentOfCyclicPosition U H c) :
    ContDiffOn ℝ ∞ (reducedHamiltonianExtension U H c) (reducedPhaseSpace U c) := by
  classical
  intro r hr
  obtain ⟨a, ha⟩ := hr
  let f : E × E → FullCoordinates E := fun s ↦ fill s a c
  have hV : IsOpen (f ⁻¹' U) := hU.preimage (fill_contDiff a c).continuous
  have hf : ContDiffAt ℝ ∞ (H ∘ f) r :=
    (hH.contDiffAt (hU.mem_nhds ha)).comp r (fill_contDiff a c).contDiffAt
  have hcast : (H ∘ f) =ᶠ[𝓝 r] reducedHamiltonianExtension U H c := by
    filter_upwards [hV.mem_nhds (show r ∈ f ⁻¹' U from ha)] with s hs
    have hsr : s ∈ reducedPhaseSpace U c := ⟨a, hs⟩
    unfold reducedHamiltonianExtension
    rw [dif_pos hsr]
    exact (reducedHamiltonian_value hI ⟨s,hsr⟩ a hs).symm
  exact (hf.congr_of_eventuallyEq hcast.symm).contDiffWithinAt

#print axioms reducedPhaseSpace
#print axioms reducedPhaseSpace_isOpen
#print axioms reducedHamiltonian
#print axioms reducedHamiltonian_value
#print axioms reducedHamiltonian_contDiffOn

end CannasHarness.Smooth.Ch24Coordinates
