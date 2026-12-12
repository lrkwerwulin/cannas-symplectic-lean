import CannasHarness.Chapter28CanonicalTransverseMomentum
import CannasHarness.Chapter28ActualStabilizerHaarCoordinate
import CannasHarness.NativeStabilizerContinuous

/-! Literal native original isotropy operators in cotangent/slice
coordinates. The actual full stabilizer fixes the transverse momentum
factor pointwise, while its actual derivative acts on the slice.
No H Lie-group atlas, connection or closed associated form is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStabilizerCotangentModel
open CannasHarness.Smooth
open CannasHarness.NativeStabilizerTangent
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28CanonicalOrbitCotangentFiber
open CannasHarness.Chapter28CanonicalTransverseMomentum
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,D)

/-- Pointwise fixation of the ACTUAL native orbit tangent by the full
actual stabilizer, reusing the old commutative-action derivative theorem. -/
theorem actual_stabilizer_fixes_orbit (ψ : SmoothAction D G E M) (p : M)
    (h : ↥(ψ.stabilizer p)) (l : E)
    (hl : l ∈ (mfderiv J I (fun g : G ↦ ψ.action g p) 1).toLinearMap.range) :
    stabilizerRepresentation ψ p h l = l := by
  letI : MulAction G M := ψ.toMulAction
  let hd (g : ↥(MulAction.stabilizer G p)) : MDifferentiableAt I I (fun x : M ↦ g.val • x) p :=
    (ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have ho : MDifferentiableAt J I (fun g : G ↦ g • p) 1 :=
    (ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  exact tangentRepresentation_fixes_orbit I p hd J ho h hl

section FiniteTangent
variable [FiniteDimensional ℝ E]

/-- Native full-H pointwise transverse fixation is DERIVED, not supplied
as a trivial-isotropy premise on the announced canonical momentum factor. -/
theorem actual_stabilizer_fixes_transverse (ψ : SmoothAction D G E M) (p : M)
    (omega : M → LinearMap.BilinForm ℝ E) (hn : (omega p).Nondegenerate)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv I I (ψ.action g) p u) (mfderiv I I (ψ.action g) p v) = omega p u v)
    (T : Submodule ℝ E)
    (hT : IsCompl T ((omega p).orthogonal (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range))
    (hInv : ∀ (h : ↥(ψ.stabilizer p)) (t : T), stabilizerRepresentation ψ p h t.val ∈ T)
    (h : ↥(ψ.stabilizer p)) (t : T) : stabilizerRepresentation ψ p h t.val = t.val := by
  let L := (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range
  let e := (stabilizerRepresentation ψ p h).toLinearEquiv
  apply transverse_fixed_by_symplectic_operator (omega p) hn L T hT e
  · intro u v
    have hf : ψ.action h.val p = p := h.property
    have ho := homega h.val u v
    rw [hf] at ho
    exact ho
  · intro l
    exact actual_stabilizer_fixes_orbit ψ p h l.val l.property
  · exact hInv h

/-- The full actual H action in canonical coordinates: identity on
L and L*, and the unchanged native derivative on W. -/
theorem actual_canonical_tangent_equivariant (ψ : SmoothAction D G E M) (p : M)
    (omega : M → LinearMap.BilinForm ℝ E) (hn : (omega p).Nondegenerate)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv I I (ψ.action g) p u) (mfderiv I I (ψ.action g) p v) = omega p u v)
    (W T : Submodule ℝ E)
    (hLW : (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range ⊔ W =
      (omega p).orthogonal (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range)
    (hDis : Disjoint (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range W)
    (hT : IsCompl T ((omega p).orthogonal (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range))
    (hWi : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
    (hTi : ∀ (h : ↥(ψ.stabilizer p)) (t : T), stabilizerRepresentation ψ p h t.val ∈ T)
    (h : ↥(ψ.stabilizer p))
    (x : (((mfderiv J I (fun g : G ↦ ψ.action g p) 1).range ×
      Module.Dual ℝ (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range) × W)) :
    stabilizerRepresentation ψ p h
      (canonicalTangentEquiv (omega p) hn _ W T hLW hDis hT x) =
    canonicalTangentEquiv (omega p) hn _ W T hLW hDis hT
      (x.1,⟨stabilizerRepresentation ψ p h x.2.val,hWi h x.2⟩) := by
  rw [canonicalTangentEquiv_actual,canonicalTangentEquiv_actual,map_add,map_add,
    actual_stabilizer_fixes_orbit ψ p h x.1.1.val x.1.1.property,
    actual_stabilizer_fixes_transverse ψ p omega hn homega T hT hTi h]

omit [IsMulCommutative G] in
/-- Literal native scalar momentum derivative in the canonical normal
coordinate, keeping i_X omega=dH rather than switching its sign. -/
theorem actual_transverse_momentum_derivative (ψ : SmoothAction D G E M) (p : M)
    (omega : M → LinearMap.BilinForm ℝ E) (hn : (omega p).Nondegenerate)
    (T : Submodule ℝ E)
    (hT : IsCompl T ((omega p).orthogonal (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range))
    (Hμ : D → M → ℝ)
    (hHam : ∀ (a : D) (v : E), omega p (mfderiv J I (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv I 𝓘(ℝ,ℝ) (Hμ a) p v) (t : T) (a : D) :
    mfderiv I 𝓘(ℝ,ℝ) (Hμ a) p t.val =
      (transverseMomentumEquiv (omega p) hn
        (mfderiv J I (fun g : G ↦ ψ.action g p) 1).toLinearMap T hT t).val a :=
  (hHam a t.val).symm
end FiniteTangent
end CannasHarness.Chapter28ActualStabilizerCotangentModel
