import CannasHarness.Chapter28ActualTubeCompactControls
import CannasHarness.Chapter28NativeMoserTransportCarrier
import CannasHarness.Chapter07ActualCompactMoserField
import CannasHarness.Chapter07NoncompactTimeIntegration

/-! Actual compact spacetime extension of the already CONSTRUCTED
orbit-relative Moser field. The cutoff is NOT asserted invariant.
Equivariance is derived later only where this actual flow agrees with
the genuine invariant original field on a common controlled domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OrbitCompactMoserExtension
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch16BanyagaPencil
open CannasHarness.Smooth.Ch07NativePencilOpen
open CannasHarness.Smooth.Ch07RelativeInverseContraction
open CannasHarness.Smooth.Ch07RelativeMoserFieldSmooth
open CannasHarness.Smooth.Ch07ActualCompactCutoff
open CannasHarness.Smooth.Ch07NativeFieldCutoffExtension
open CannasHarness.Smooth.Ch07ActualCompactMoserField
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28OrbitInvariantRelativePrimitive
open CannasHarness.Chapter28OrbitMoserInvariantPencil
open CannasHarness.Chapter28OrbitEquivariantMoserField
open CannasHarness.Chapter28RawInvariantOrbitMoserData
open CannasHarness.Chapter28ActualTubeCompactControls
open CannasHarness.Chapter28NativeMoserTransportCarrier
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


local instance quotientSigmaCompact : SigmaCompactSpace Q := actualTube_sigmaCompact P.tube
local instance quotientHausdorff : T2Space Q := actualTube_t2 P.tube
local instance chartedProd : ChartedSpace (ℝ×E) (ℝ×Q) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ×Q)
  infer_instance
local instance productManifold : IsManifold 𝓘(ℝ,ℝ×E) ∞ (ℝ×Q) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := IR) (I' := IE) ℝ Q

/-- Buffered clock strip includes an OPEN interval about[0,1]. -/
def bufferedClock : Set ℝ := Icc (-(1/2) : ℝ) (3/2)

/-- The literal supplied generic carrier uses the TRUE EMPTY native
submanifold only as an index. Actual nonempty zero-orbit agreement and
stationarity are additional nonvacuous outputs recorded here. -/
structure ActualOrbitCompactExtension (A : ActualInvariantOrbitMoserData eta hPres S C P) where
  carrier : CompactMoserFieldData (emptyNativeSubmanifold (E := E) (M := Q))
    (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P)
  original_domain : carrier.neighborhood=A.U
  actual_primitive : carrier.primitive=orbitRelativePrimitive eta hPres S C P
  buffered_agreement : bufferedClock×ˢzeroOrbit P.tube⊆carrier.agreementSet
  fixed_zero_orbit : ∀ q∈zeroOrbit P.tube,∀ t : ℝ,carrier.field t q=0

/-- CONSTRUCT the true global native smooth compact-spacetime extension,
without assuming a cutoff/flow/countability witness. Native compactness
of the actual zero orbit supplies the entire buffered agreement strip.
No cutoff or global extension equivariance is claimed. -/
theorem exists_actual_orbit_compact_extension
    (A : ActualInvariantOrbitMoserData eta hPres S C P) :
    Nonempty (ActualOrbitCompactExtension eta hPres S C P A) := by
  let w0 := orbitModelForm eta hPres S C P
  let w1 := orbitOriginalForm eta S C P
  let alpha := orbitRelativePrimitive eta hPres S C P
  let X := orbitMoserField eta hPres S C P
  let O : Set (ℝ×Q) := orbitMoserDomain eta hPres S C P ∩ (Ioo (-1 : ℝ) 2×ˢA.U)
  have hO : IsOpen O := (orbitMoserDomain_open eta hPres S C P).inter (isOpen_Ioo.prod A.open_U)
  let K : Set (ℝ×Q) := bufferedClock×ˢzeroOrbit P.tube
  have hK : IsCompact K := isCompact_Icc.prod A.compact_zero
  have hKO : K⊆O := by
    rintro ⟨t,q⟩ ⟨ht,hq⟩
    have hclock : t∈Icc (-1 : ℝ) 2 := by constructor <;> linarith [ht.1,ht.2]
    exact ⟨⟨mem_univ _,A.pencil_nondegenerate t hclock q (A.zero_in_U hq)⟩,
      ⟨by constructor <;> linarith [ht.1,ht.2],A.zero_in_U hq⟩⟩
  obtain ⟨rho,L,B,hrho,hL,hsupp,hLO,hB,hKB,hBO,hOne,_⟩ :=
    exists_native_compact_cutoff (E := ℝ×E) K O hK hO hKO
  let W := cutField rho X
  have hX := (orbitMoserField_section_smoothOn eta hPres S C P).mono (show O⊆orbitMoserDomain eta hPres S C P from inter_subset_left)
  have hW := cutoff_spatial_section_smooth X O hO hX rho hrho (hsupp.trans hLO)
  have hZ := cutoff_zeroSuspension_smooth X O hO hX rho hrho (hsupp.trans hLO)
  have hZero (z : ℝ×Q) (hz : z∉L) : W z.1 z.2=0 := by
    have hr0 : rho z=0 := image_eq_zero_of_notMem_tsupport (fun h=>hz (hsupp h))
    change rho z•X z.1 z.2=0
    rw [hr0,zero_smul]
  let Kx := Prod.snd '' L
  have hFixed (q : Q) (hq : q∈zeroOrbit P.tube) (t : ℝ) : W t q=0 := by
    change rho (t,q)•X t q=0
    rw [show X t q=0 from A.field_zero q hq t,smul_zero]
  let D0 : CompactMoserFieldData (emptyNativeSubmanifold (E := E) (M := Q)) w0 w1 := {
    neighborhood := A.U,open_neighborhood := A.open_U
    contains_submanifold := by rintro _ ⟨q,_⟩; exact False.elim (show False from q.property)
    primitive := alpha,primitive_smooth := fun q ↦ (A.primitive_smooth q).mono (by intro y hy; exact ⟨hy.1,mem_univ _⟩)
    primitive_diff := fun q _ ↦ A.primitive_exterior q
    primitive_zero := fun q ↦ False.elim (show False from q.property)
    field := W,supportSet := Kx,compact_supportSet := hL.image continuous_snd
    spatial_zero := fun q hq t ↦ hZero (t,q) (fun h=>hq ⟨(t,q),h,rfl⟩)
    time_zero := by
      intro t ht q
      apply hZero (t,q)
      intro h
      have hh := (hLO h).2.1
      apply ht
      constructor <;> linarith [hh.1,hh.2]
    native_spatial_smooth := hW,native_zero_suspension_smooth := hZ
    agreementSet := B,open_agreementSet := hB
    contains_closed_strip := by rintro _ ⟨_,q,hq⟩; exact False.elim (show False from q.property)
    agreement := by
      intro z hz
      change rho z•X z.1 z.2=X z.1 z.2
      rw [hOne z hz,one_smul]
    image_in_neighborhood := fun z hz ↦ (hBO hz).2.2
    original_nondegenerate := fun z hz ↦ (hBO hz).1.2
    fixed_submanifold := fun q _ ↦ False.elim (show False from q.property) }
  exact ⟨{
    carrier := D0
    original_domain := rfl
    actual_primitive := rfl
    buffered_agreement := hKB
    fixed_zero_orbit := hFixed }⟩

end CannasHarness.Chapter28OrbitCompactMoserExtension
