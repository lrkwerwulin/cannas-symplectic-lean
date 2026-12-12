import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.UnitInterval

/-! Scalar transport from a local potential atlas. All paths and strip maps
here are merely continuous; no time derivative or integrability is assumed. -/

set_option autoImplicit false

open Filter Set
open scoped Topology unitInterval

namespace CannasHarness.Smooth.Ch18PathPrimitive

/-- Local potentials, with locally constant differences on their actual overlaps. -/
structure LocalPotentialAtlas (X : Type*) [TopologicalSpace X] where
  domain : X → Set X
  potential : X → X → ℝ
  isOpen_domain : ∀ i, IsOpen (domain i)
  mem_domain : ∀ i, i ∈ domain i
  transition : ∀ i j x, x ∈ domain i → x ∈ domain j →
    (fun y => potential i y - potential j y) =ᶠ[𝓝 x]
      (fun _ => potential i x - potential j x)

variable {X Y Z B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace B]

/-- A function agrees locally, up to an additive constant, with local potential
values composed with the given map, on the indicated relative domain. -/
def LocalPotentialAtlas.CarriesOn (A : LocalPotentialAtlas X) (F : Y → X)
    (K : Set Y) (L : Y → ℝ) : Prop :=
  ∀ y ∈ K, ∃ i, F y ∈ A.domain i ∧
    (fun z => L z - A.potential i (F z)) =ᶠ[𝓝[K] y]
      (fun _ => L y - A.potential i (F y))

theorem LocalPotentialAtlas.CarriesOn.at_index {A : LocalPotentialAtlas X}
    {F : Y → X} {K : Set Y} {L : Y → ℝ} (hL : A.CarriesOn F K L)
    {y : Y} (hy : y ∈ K) (hF : ContinuousWithinAt F K y)
    {i : X} (hi : F y ∈ A.domain i) :
    (fun z => L z - A.potential i (F z)) =ᶠ[𝓝[K] y]
      (fun _ => L y - A.potential i (F y)) := by
  obtain ⟨j, hj, h⟩ := hL y hy
  have ht := hF.tendsto.eventually (A.transition j i (F y) hj hi)
  filter_upwards [h, ht] with z hz htz
  change L z - A.potential j (F z) = L y - A.potential j (F y) at hz
  change A.potential j (F z) - A.potential i (F z) =
    A.potential j (F y) - A.potential i (F y) at htz
  linarith

theorem LocalPotentialAtlas.CarriesOn.mono {A : LocalPotentialAtlas X}
    {F : Y → X} {K K' : Set Y} {L : Y → ℝ}
    (hL : A.CarriesOn F K L) (h : K' ⊆ K) :
    A.CarriesOn F K' L := by
  intro y hy
  obtain ⟨i, hi, he⟩ := hL y (h hy)
  exact ⟨i, hi, he.filter_mono (nhdsWithin_mono _ h)⟩

theorem LocalPotentialAtlas.CarriesOn.comp {A : LocalPotentialAtlas X}
    {F : Y → X} {K : Set Y} {L : Y → ℝ}
    (hL : A.CarriesOn F K L) {G : Z → Y} {K' : Set Z}
    (hG : ContinuousOn G K') (hMap : MapsTo G K' K) :
    A.CarriesOn (F ∘ G) K' (L ∘ G) := by
  intro z hz
  obtain ⟨i, hi, he⟩ := hL (G z) (hMap hz)
  exact ⟨i, hi, ((hG z hz).tendsto_nhdsWithin hMap).eventually he⟩

theorem scalar_locally_constant_eq {T : Type*} [PreconnectedSpace B]
    (D : B → T) (hD : ∀ x, (fun y => D y) =ᶠ[𝓝 x] fun _ => D x) (p q : B) :
    D p = D q := by
  let S : Set B := {x | D x = D q}
  have hos : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hx => by
    filter_upwards [hD x] with y hy
    exact hy.trans hx
  have hosc : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr fun x hx => by
    filter_upwards [hD x] with y hy
    exact fun (hy' : D y = D q) => hx (hy.symm.trans hy')
  have hu := (show IsClopen S from ⟨isOpen_compl_iff.mp hosc, hos⟩).eq_univ ⟨q, rfl⟩
  exact (show p ∈ S by rw [hu]; exact mem_univ _)

theorem LocalPotentialAtlas.CarriesOn.sub_locally_constant {A : LocalPotentialAtlas X}
    {F : Y → X} {K : Set Y} {L L' : Y → ℝ}
    (hF : ContinuousOn F K) (hL : A.CarriesOn F K L) (hL' : A.CarriesOn F K L')
    {y : Y} (hy : y ∈ K) :
    (fun z => L z - L' z) =ᶠ[𝓝[K] y] fun _ => L y - L' y := by
  obtain ⟨i, hi, he⟩ := hL y hy
  filter_upwards [he, hL'.at_index hy (hF y hy) hi] with z hz hz'
  change L z - A.potential i (F z) = L y - A.potential i (F y) at hz
  change L' z - A.potential i (F z) = L' y - A.potential i (F y) at hz'
  linarith

/-- The normalized scalar lift over a preconnected domain is unique. -/
theorem LocalPotentialAtlas.CarriesOn.unique_univ {A : LocalPotentialAtlas X}
    [PreconnectedSpace Y] {F : Y → X} {L L' : Y → ℝ}
    (hF : Continuous F) (hL : A.CarriesOn F univ L) (hL' : A.CarriesOn F univ L')
    {p : Y} (hp : L p = L' p) : L = L' := by
  funext q
  have he := scalar_locally_constant_eq (fun z => L z - L' z) (fun z => by
    simpa only [nhdsWithin_univ] using
      hL.sub_locally_constant hF.continuousOn hL' (mem_univ z)) q p
  linarith

#print axioms LocalPotentialAtlas.CarriesOn.at_index
#print axioms LocalPotentialAtlas.CarriesOn.comp
#print axioms scalar_locally_constant_eq
#print axioms LocalPotentialAtlas.CarriesOn.unique_univ

end CannasHarness.Smooth.Ch18PathPrimitive
