import CannasHarness.Chapter28ActualFiberContraction

/-! Original-data existence package for the genuine relative fiber
contraction. This supplies a smooth orbit-relative homotopy domain for a
future relative Poincare/Moser comparison, NOT that comparison or a
canonical minimal-coupling symplectic model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28RestrictedUniformOrbitTube
open CannasHarness.Chapter28ActualAssociatedRadialMaps
open CannasHarness.Chapter28ActualFiberContraction
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)

/-- Constructed radial domain and genuine product data. No relative
primitive or symplectic normal-form witness is hidden here. -/
structure ActualRadialOrbitTube (ψ : SmoothAction D G E M) (p : M)
    {L N : Submodule ℝ E} (C : ActualStabilizerTransverseChart ψ p L N) where
  tube : ActualTopologicalAssociatedTube ψ p C
  uniform : UniformOrbitProduct tube
  balanced : ∀ t : ℝ, |t| ≤ 1 → ∀ v ∈ tube.normalDomain, t • v ∈ tube.normalDomain

section Contraction
variable [LieGroup 𝓘(ℝ,D) ∞ G]
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N} (P : ActualRadialOrbitTube ψ p C)

def contraction : C((Set.Icc (0 : ℝ) 1) × TubeQuotient P.tube,TubeQuotient P.tube) :=
  actualFiberContraction P.tube P.uniform P.balanced

/-- Start at identity, not merely a map homotopic to it. -/
theorem contraction_zero (q : TubeQuotient P.tube) :
    contraction P (⟨0,by constructor <;> norm_num⟩,q) = q :=
  actualFiberContraction_zero P.tube P.uniform P.balanced q

/-- End on the actual zero-section/original orbit. -/
theorem contraction_one_mem (q : TubeQuotient P.tube) :
    contraction P (⟨1,by constructor <;> norm_num⟩,q) ∈ zeroOrbit P.tube :=
  actualFiberContraction_one_mem P.tube P.uniform P.balanced q

/-- It is relative to the actual zero-section orbit for the entire homotopy. -/
theorem contraction_relative (t : Set.Icc (0 : ℝ) 1) (q : TubeQuotient P.tube)
    (hq : q ∈ zeroOrbit P.tube) : contraction P (t,q) = q :=
  actualFiberContraction_fixes_orbit P.tube P.uniform P.balanced t q hq

/-- Original geometric endpoint: it retracts ψ(g)(σ(v)) to ψ(g)(p). -/
theorem contraction_endpoint_original (g : G) (v : normalOpen P.tube) :
    (actualTubeHomeomorph P.tube
      (contraction P (⟨1,by constructor <;> norm_num⟩,tubeProjection P.tube (g,v)))).val = ψ.action g p := by
  change (actualTubeHomeomorph P.tube (radialMap P.tube (1-1) (tubeProjection P.tube (g,v)))).val = _
  rw [sub_self]
  exact radialMap_zero_original P.tube g v

/-- G equivariance throughout the actual strong contraction. -/
theorem contraction_equivariant (t : Set.Icc (0 : ℝ) 1) (a : G) (q : TubeQuotient P.tube) :
    contraction P (t,quotientAction P.tube a q) = quotientAction P.tube a (contraction P (t,q)) := by
  have ht : |1-t.val| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    linarith [t.property.1]
  exact radialMap_G_equivariant P.tube (1-t.val) (P.balanced _ ht) a q

/-- Joint native smooth germs of the actual underlying radial homotopy,
including both endpoints; not an assumption of separate smoothness. -/
theorem radial_joint_native_smooth (t : ℝ) (ht : |t| ≤ 1) (q : TubeQuotient P.tube) :
    letI := tubeChartedSpace P.tube
    ContMDiffAt ((𝓘(ℝ,ℝ)).prod I) I ∞
      (fun x : ℝ × TubeQuotient P.tube ↦ radialMap P.tube x.1 x.2) (t,q) :=
  radial_joint_smoothAt P.tube P.uniform P.balanced t ht q
end Contraction

section Existence
variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- No tube/radial domain/product/homotopy witness is supplied: construct
all of them from the already proved actual native transverse chart. -/
theorem exists_actual_radial_orbit_tube (ψ : SmoothAction D G E M) (p : M)
    {L N : Submodule ℝ E} (C : ActualStabilizerTransverseChart ψ p L N)
    (hL : L = (mfderiv 𝓘(ℝ,D) I (fun g : G ↦ ψ.action g p) 1).range) :
    Nonempty (ActualRadialOrbitTube ψ p C) := by
  obtain ⟨T0,⟨R0⟩⟩ := exists_actual_uniform_associated_tube ψ p C hL
  obtain ⟨T,_,_,⟨R⟩,hRad⟩ := exists_actual_radial_uniform_subtube ψ p C T0 R0
  exact ⟨{tube := T,uniform := R,balanced := hRad}⟩
end Existence

section RawHamiltonian
variable {D₀ E₀ G₀ : Type}
  [NormedAddCommGroup D₀] [NormedSpace ℝ D₀] [FiniteDimensional ℝ D₀]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [Group G₀] [TopologicalSpace G₀] [ChartedSpace D₀ G₀]
  [LieGroup 𝓘(ℝ,D₀) ∞ G₀] [IsTopologicalGroup G₀] [CompactSpace G₀] [IsMulCommutative G₀]
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace E₀ M₀] [IsManifold 𝓘(ℝ,E₀) ∞ M₀] [T2Space M₀]
local notation "I₀" => 𝓘(ℝ,E₀)

/-- RAW original Hamiltonian input: construct an actual native smooth
associated orbit tube with a genuine smooth orbit-relative fiber
contraction. No radial domain, slice, tube, product, quotient atlas or
homotopy witness is input. This is NOT a symplectic comparison theorem. -/
theorem exists_raw_hamiltonian_radial_orbit_tube
    (ψ₀ : SmoothAction D₀ G₀ E₀ M₀) (p₀ : M₀)
    (omega : M₀ → LinearMap.BilinForm ℝ E₀)
    (ha : (omega p₀).IsAlt) (hn : (omega p₀).Nondegenerate)
    (homega : ∀ (g : G₀) (v w : E₀), omega (ψ₀.action g p₀)
      (mfderiv I₀ I₀ (ψ₀.action g) p₀ v) (mfderiv I₀ I₀ (ψ₀.action g) p₀ w) = omega p₀ v w)
    (Hμ : D₀ → M₀ → ℝ) (hdμ : ∀ a, MDifferentiableAt I₀ 𝓘(ℝ,ℝ) (Hμ a) p₀)
    (hinv : ∀ a (g : G₀), Hμ a (ψ₀.action g p₀) = Hμ a p₀)
    (hHam : ∀ (a : D₀) (v : E₀), omega p₀ (mfderiv 𝓘(ℝ,D₀) I₀ (fun g : G₀ ↦ ψ₀.action g p₀) 1 a) v =
      mfderiv I₀ 𝓘(ℝ,ℝ) (Hμ a) p₀ v) :
    let L := (mfderiv 𝓘(ℝ,D₀) I₀ (fun g : G₀ ↦ ψ₀.action g p₀) 1).range
    ∃ (N : Submodule ℝ E₀) (C : ActualStabilizerTransverseChart ψ₀ p₀ L N),
      Nonempty (ActualRadialOrbitTube ψ₀ p₀ C) := by
  obtain ⟨N,C,⟨T0⟩⟩ := exists_raw_hamiltonian_topological_orbit_tube ψ₀ p₀ omega ha hn homega Hμ hdμ hinv hHam
  obtain ⟨T1,_,_,⟨R1⟩⟩ := exists_actual_uniform_associated_subtube ψ₀ p₀ C T0 rfl
  obtain ⟨T,_,_,⟨R⟩,hRad⟩ := exists_actual_radial_uniform_subtube ψ₀ p₀ C T1 R1
  exact ⟨N,C,⟨{tube := T,uniform := R,balanced := hRad}⟩⟩
end RawHamiltonian
end CannasHarness.Chapter28ActualRadialOrbitTube
