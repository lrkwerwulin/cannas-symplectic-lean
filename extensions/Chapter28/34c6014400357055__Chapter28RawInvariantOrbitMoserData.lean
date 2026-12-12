import CannasHarness.Chapter28OrbitEquivariantMoserField

/-! Raw native original Hamiltonian orbit data CONSTRUCT the canonical
model, actual relative primitive, invariant buffered pencil neighborhood,
and native equivariant inverse field. No nonlinear flow or full orbit
normal-form theorem is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RawInvariantOrbitMoserData
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch16BanyagaPencil
open CannasHarness.Smooth.Ch07TwoFormNondegenerateOpen
open CannasHarness.Smooth.Ch07NativePencilOpen
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28RadialActionNativeDerivatives
open CannasHarness.Chapter28ActualRelativeCandidateInvariance
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28SameCanonicalNormalChart
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28OrbitInvariantRelativePrimitive
open CannasHarness.Chapter28OrbitMoserInvariantPencil
open CannasHarness.Chapter28OrbitEquivariantMoserField
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (eta : SymplecticForm E M)
  (hPres : ∀ (a : G) (x : M) (u v : E), eta.form (ψ.action a x)
    ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x v] = eta.form x ![u,v])
  (S : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
  (C : ActualStabilizerTransverseChart ψ p
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
  (P : ActualRadialOrbitTube ψ p C)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Q" => TubeQuotient P.tube
local instance actualQuotientCharts : ChartedSpace E Q := tubeChartedSpace P.tube
local instance actualQuotientManifold : IsManifold IE ∞ Q := tube_isManifold P.tube

/-- Every analytic/geometric datum below is an OUTPUT. In particular the
primitive is the separately named actual flattened radial integral, and
the field uses the real native inverse rather than an assumed flow. -/
structure ActualInvariantOrbitMoserData where
  U : Set Q
  open_U : IsOpen U
  zero_in_U : zeroOrbit P.tube ⊆ U
  invariant_U : ∀ (a : G) (q : Q), quotientAction P.tube a q ∈ U ↔ q ∈ U
  compact_zero : IsCompact (zeroOrbit P.tube)
  pencil_nondegenerate : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ q ∈ U,
    pointNondegenerate (pencil (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P) t) q
  whole_zero_match : ∀ q ∈ zeroOrbit P.tube,
    (orbitModelForm eta hPres S C P).form q = (orbitOriginalForm eta S C P).form q
  primitive_smooth : Form.IsSmoothOn (orbitRelativePrimitive eta hPres S C P) univ
  primitive_exterior : ∀ q : Q,
    (orbitRelativePrimitive eta hPres S C P).exteriorDerivative q =
      ((orbitOriginalForm eta S C P).form - (orbitModelForm eta hPres S C P).form) q
  primitive_zero : ∀ q ∈ zeroOrbit P.tube, orbitRelativePrimitive eta hPres S C P q = 0
  primitive_invariant : ∀ (a : G) (q : Q),
    oneFormPullback (nativeActionDifferential P.tube a q)
      (orbitRelativePrimitive eta hPres S C P (quotientAction P.tube a q)) =
        orbitRelativePrimitive eta hPres S C P q
  field_open_domain : IsOpen (orbitMoserDomain eta hPres S C P)
  buffered_domain : Icc (-1 : ℝ) 2 ×ˢ U ⊆ orbitMoserDomain eta hPres S C P
  field_native_smooth : ContMDiffOn ((IR).prod IE) (IE).tangent ∞
    (fun z : ℝ×Q ↦ (⟨z.2,orbitMoserField eta hPres S C P z.1 z.2⟩ : TangentBundle IE Q))
    (orbitMoserDomain eta hPres S C P)
  field_contraction : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ q ∈ U, ∀ v : E,
    Form.eval₂ (pencil (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P) t) q
      (orbitMoserField eta hPres S C P t q) v = -Form.eval₁ (orbitRelativePrimitive eta hPres S C P) q v
  field_zero : ∀ q ∈ zeroOrbit P.tube, ∀ t : ℝ, orbitMoserField eta hPres S C P t q = 0
  field_equivariant : ∀ (a : G) (t : ℝ), t ∈ Icc (-1 : ℝ) 2 → ∀ q ∈ U,
    nativeActionDifferential P.tube a q (orbitMoserField eta hPres S C P t q) =
      orbitMoserField eta hPres S C P t (quotientAction P.tube a q)

include hPres in
/-- Construct every recorded datum, including native covariance, from
this SAME canonical model and actual balanced radial tube. -/
theorem exists_actual_invariant_orbit_moser_data :
    Nonempty (ActualInvariantOrbitMoserData eta hPres S C P) := by
  obtain ⟨U,hU,hZU,hInv,hND⟩ := exists_actual_invariant_orbit_pencil_window eta hPres S C P
  exact ⟨{
    U := U, open_U := hU, zero_in_U := hZU, invariant_U := hInv
    compact_zero := actualZeroOrbit_compact P.tube
    pencil_nondegenerate := hND
    whole_zero_match := orbitForms_whole_zero eta hPres S C P
    primitive_smooth := orbitRelativePrimitive_smoothOn eta hPres S C P
    primitive_exterior := orbitRelativePrimitive_exterior eta hPres S C P
    primitive_zero := orbitRelativePrimitive_whole_zero eta hPres S C P
    primitive_invariant := orbitRelativePrimitive_invariant eta hPres S C P
    field_open_domain := orbitMoserDomain_open eta hPres S C P
    buffered_domain := fun z hz ↦ ⟨mem_univ _,hND z.1 hz.1 z.2 hz.2⟩
    field_native_smooth := orbitMoserField_section_smoothOn eta hPres S C P
    field_contraction := fun t ht q hq v ↦ orbitMoserField_contraction eta hPres S C P t q (hND t ht q hq) v
    field_zero := orbitMoserField_whole_zero eta hPres S C P
    field_equivariant := fun a t ht q hq ↦ orbitMoserField_equivariant eta hPres S C P a t q
      (hND t ht q hq) (hND t ht _ ((hInv a q).mpr hq)) }⟩

omit S C P in
/-- RAW ORIGINAL entry: no slice, tube, canonical form, zero-orbit tensor
match, relative primitive, invariant neighborhood, inverse field or
flow is a hypothesis. Global original symplectic-action preservation is
explicit. The moment data are exactly the original point hypotheses.
This still stops BEFORE nonlinear equivariant Moser integration. -/
theorem exists_raw_original_invariant_orbit_moser_data
    (Hmu : D → M → ℝ)
    (hdmu : ∀ a, MDifferentiableAt IE IR (Hmu a) p)
    (hinv : ∀ a (g : G), Hmu a (ψ.action g p) = Hmu a p)
    (hHam : ∀ (a : D) (v : E), eta.form p
      ![mfderiv 𝓘(ℝ,D) IE (fun g : G ↦ ψ.action g p) 1 a,v] = mfderiv IE IR (Hmu a) p v) :
    ∃ (S0 : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
      (C0 : ActualStabilizerTransverseChart ψ p
        (mfderiv 𝓘(ℝ,D) IE (fun g : G ↦ ψ.action g p) 1).range (S0.W ⊔ S0.T))
      (P0 : ActualRadialOrbitTube ψ p C0),
      Nonempty (ActualInvariantOrbitMoserData eta hPres S0 C0 P0) := by
  let omega : M → LinearMap.BilinForm ℝ E := originalFormBilinear eta.form
  have ha : (omega p).IsAlt := originalFormBilinear_isAlt eta.form p
  have hn : (omega p).Nondegenerate := originalFormBilinear_nondegenerate eta.form eta.isSymplectic.2.2 p
  have homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv IE IE (ψ.action g) p u) (mfderiv IE IE (ψ.action g) p v) = omega p u v :=
    originalPointPreservation eta hPres
  have hHamB : ∀ (a : D) (v : E), omega p
      (mfderiv 𝓘(ℝ,D) IE (fun g : G ↦ ψ.action g p) 1 a) v = mfderiv IE IR (Hmu a) p v := by
    intro a v
    exact (originalFormBilinear_apply eta.form p _ v).trans (hHam a v)
  obtain ⟨S0⟩ := exists_raw_actual_canonical_orbit_fiber ψ p omega ha hn homega Hmu hdmu hinv hHamB
  obtain ⟨C0,_⟩ := exists_same_canonical_normal_topological_tube S0
  obtain ⟨P0⟩ := exists_actual_radial_orbit_tube ψ p C0 rfl
  exact ⟨S0,C0,P0,exists_actual_invariant_orbit_moser_data eta hPres S0 C0 P0⟩

end CannasHarness.Chapter28RawInvariantOrbitMoserData
