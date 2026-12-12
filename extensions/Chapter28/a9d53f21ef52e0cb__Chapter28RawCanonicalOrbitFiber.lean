import CannasHarness.Chapter28ActualStabilizerCotangentModel

/-! Raw original Hamiltonian geometry supplies the actual canonical
cotangent-plus-slice fiber, signed tangent form and literal first
momentum derivative. No stabilizer Lie atlas or nonlinear model form. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open LinearMap (BilinForm)
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Smooth
open CannasHarness.NativeStabilizerTangent
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28CanonicalOrbitCotangentFiber
open CannasHarness.Chapter28CanonicalTransverseMomentum
open CannasHarness.Chapter28ActualStabilizerCotangentModel
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,D)

/-- Actual original tangent splitting, with full stabilizer pointwise
fixed momentum factor. Existence is constructed below from raw data. -/
structure ActualCanonicalOrbitFiber (ψ : SmoothAction D G E M) (p : M)
    (B : BilinForm ℝ E) where
  W : Submodule ℝ E
  T : Submodule ℝ E
  orbit_sup_slice : (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range ⊔ W =
    B.orthogonal (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range
  orbit_disjoint_slice : Disjoint (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range W
  slice_nondegenerate : (B.restrict W).Nondegenerate
  transverse_complement : IsCompl T (B.orthogonal (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range)
  transverse_isotropic : T ≤ B.orthogonal T
  transverse_slice_orthogonal : T ≤ B.orthogonal W
  slice_invariant : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W
  transverse_fixed : ∀ (h : ↥(ψ.stabilizer p)) (t : T), stabilizerRepresentation ψ p h t.val = t.val

variable [FiniteDimensional ℝ E]
variable {ψ : SmoothAction D G E M} {p : M} {B : BilinForm ℝ E}
  (F : ActualCanonicalOrbitFiber ψ p B) (hn : B.Nondegenerate)

/-- Exact canonical cotangent-plus-slice tangent coordinates from the
actual native original orbit image L, not an abstract equal-dimension L. -/
def coordinates :
    (((mfderiv J I (fun g : G ↦ ψ.action g p) 1).range ×
      Module.Dual ℝ (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range) × F.W) ≃ₗ[ℝ] E :=
  canonicalTangentEquiv B hn _ F.W F.T F.orbit_sup_slice F.orbit_disjoint_slice F.transverse_complement

theorem coordinates_signed_pairing (ha : B.IsAlt)
    (x y : (((mfderiv J I (fun g : G ↦ ψ.action g p) 1).range ×
      Module.Dual ℝ (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range) × F.W)) :
    B (coordinates F hn x) (coordinates F hn y) =
      y.1.2 x.1.1 - x.1.2 y.1.1 + B x.2.val y.2.val :=
  canonicalTangentEquiv_pairing B ha hn _ F.W F.T F.orbit_sup_slice F.orbit_disjoint_slice
    F.transverse_complement F.transverse_isotropic F.transverse_slice_orthogonal x y

/-- Native transverse momentum coordinate has EXACT actual target
ann(ker(d orbit_1)), including possible positive-dimensional stabilizer. -/
def momentumCoordinates : F.T ≃ₗ[ℝ]
    ((mfderiv J I (fun g : G ↦ ψ.action g p) 1).toLinearMap.ker).dualAnnihilator :=
  transverseMomentumEquiv B hn _ F.T F.transverse_complement

/-- Literal positive sign and native scalar momentum derivative; a first
jet, not an asserted exact nonlinear momentum chart. -/
theorem momentumCoordinates_actual (Hμ : D → M → ℝ)
    (hHam : ∀ (a : D) (v : E), B (mfderiv J I (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv I 𝓘(ℝ,ℝ) (Hμ a) p v) (t : F.T) (a : D) :
    (momentumCoordinates F hn t).val a = mfderiv I 𝓘(ℝ,ℝ) (Hμ a) p t.val := hHam a t.val

section EquivariantCoordinates
variable [IsMulCommutative G]

/-- Native full-H coordinate equivariance: identity on L and its dual,
actual derivative on W. No disconnected component is discarded. -/
theorem coordinates_actual_H_equivariant
    (omega : M → BilinForm ℝ E) (hBp : omega p = B)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv I I (ψ.action g) p u) (mfderiv I I (ψ.action g) p v) = omega p u v)
    (h : ↥(ψ.stabilizer p))
    (x : (((mfderiv J I (fun g : G ↦ ψ.action g p) 1).range ×
      Module.Dual ℝ (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range) × F.W)) :
    stabilizerRepresentation ψ p h (coordinates F hn x) =
      coordinates F hn (x.1,⟨stabilizerRepresentation ψ p h x.2.val,F.slice_invariant h x.2⟩) := by
  subst B
  exact actual_canonical_tangent_equivariant ψ p omega hn homega F.W F.T F.orbit_sup_slice
    F.orbit_disjoint_slice F.transverse_complement F.slice_invariant
    (fun h t ↦ (F.transverse_fixed h t).symm ▸ t.property) h x
end EquivariantCoordinates

section RawInput
variable {D₀ E₀ G₀ : Type}
  [NormedAddCommGroup D₀] [NormedSpace ℝ D₀]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [Group G₀] [TopologicalSpace G₀] [ChartedSpace D₀ G₀]
  [LieGroup 𝓘(ℝ,D₀) ∞ G₀] [IsTopologicalGroup G₀] [CompactSpace G₀] [IsMulCommutative G₀]
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace E₀ M₀] [IsManifold 𝓘(ℝ,E₀) ∞ M₀] [T2Space M₀]
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "J₀" => 𝓘(ℝ,D₀)

/-- Original compact abelian Hamiltonian input constructs W,T and the
actual full-H trivial transverse momentum factor. No splitting,
Lie-H chart, dual-coordinate equivalence or model-form witness supplied. -/
theorem exists_raw_actual_canonical_orbit_fiber (ψ : SmoothAction D₀ G₀ E₀ M₀) (p : M₀)
    (omega : M₀ → BilinForm ℝ E₀) (ha : (omega p).IsAlt) (hn : (omega p).Nondegenerate)
    (homega : ∀ (g : G₀) (u v : E₀), omega (ψ.action g p)
      (mfderiv I₀ I₀ (ψ.action g) p u) (mfderiv I₀ I₀ (ψ.action g) p v) = omega p u v)
    (Hμ : D₀ → M₀ → ℝ) (hdμ : ∀ a, MDifferentiableAt I₀ 𝓘(ℝ,ℝ) (Hμ a) p)
    (hinv : ∀ a (g : G₀), Hμ a (ψ.action g p) = Hμ a p)
    (hHam : ∀ (a : D₀) (v : E₀), omega p (mfderiv J₀ I₀ (fun g : G₀ ↦ ψ.action g p) 1 a) v =
      mfderiv I₀ 𝓘(ℝ,ℝ) (Hμ a) p v) : Nonempty (ActualCanonicalOrbitFiber ψ p (omega p)) := by
  letI : MulAction G₀ M₀ := ψ.toMulAction
  have hs : ContMDiff ((𝓘(ℝ,D₀)).prod I₀) I₀ 1 (fun z : G₀ × M₀ ↦ z.1 • z.2) := ψ.smooth.of_le (by simp)
  obtain ⟨W,T,hLW,hDis,hW,hT,hTT,hTW,hWi,hTi⟩ :=
    CannasHarness.NativeStabilizerContinuous.exists_stabilizer_equivariant_slice
      I₀ J₀ p hs omega ha hn homega Hμ hdμ hinv hHam
  have hTi' : ∀ (h : ↥(ψ.stabilizer p)) (t : T), stabilizerRepresentation ψ p h t.val ∈ T :=
    fun h t ↦ hTi h t.val t.property
  refine ⟨{
    W := W
    T := T
    orbit_sup_slice := hLW
    orbit_disjoint_slice := hDis
    slice_nondegenerate := hW
    transverse_complement := hT
    transverse_isotropic := hTT
    transverse_slice_orthogonal := hTW
    slice_invariant := fun h w ↦ hWi h w.val w.property
    transverse_fixed := actual_stabilizer_fixes_transverse ψ p omega hn homega T hT hTi' }⟩
end RawInput
end CannasHarness.Chapter28RawCanonicalOrbitFiber
