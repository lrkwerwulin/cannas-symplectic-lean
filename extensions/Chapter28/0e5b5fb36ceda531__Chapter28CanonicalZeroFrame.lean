import CannasHarness.Chapter28ActualCouplingZeroTensor

/-! The SAME original canonical signed tangent frame and its FULL
pairing, bridged to the literal continuous ann(K) factor. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CanonicalZeroFrame
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28CanonicalOrbitCotangentFiber
open CannasHarness.Chapter28NativeContinuousAnnihilatorTransport
open CannasHarness.Chapter28CanonicalNormalFiberTransport
open CannasHarness.Chapter28ActualNativeLeftCoframe
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
/-- The original native orbit derivative, with its output model fixed
as the original E before composing heterogeneous tangent slots. -/
def originalOrbitTangent (ψ : SmoothAction D G E M) (p : M) : D →L[ℝ] E :=
  mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun h : G ↦ ψ.action h p) 1

variable {ψ : SmoothAction D G E M} {p : M} {B : LinearMap.BilinForm ℝ E}
  (S : ActualCanonicalOrbitFiber ψ p B) (hn : B.Nondegenerate)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×S.W
local notation "X" => D×Fiber

/-- Actual original-E frame with the original G coframe, actual orbit
map derivative and SAME canonical transverse momentum inversion. -/
def canonicalZeroFrame (g : G) : X →L[ℝ] E := by
  let O : D →L[ℝ] E := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun h : G ↦ ψ.action h p) 1
  let A : X →L[ℝ] E := O.comp ((nativeLeftCoframe (D := D) g).comp (ContinuousLinearMap.fst ℝ D Fiber))
  let Q : X →L[ℝ] E := (S.W ⊔ S.T).subtypeL.comp
    ((canonicalNormalFiberEquiv S hn).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ D Fiber))
  exact A+Q

/-- Literal sum in the unchanged original tangent space. -/
theorem canonicalZeroFrame_apply (g : G) (u : X) :
    canonicalZeroFrame S hn g u =
      originalOrbitTangent ψ p (nativeLeftCoframe (D := D) g u.1) +
        ((canonicalContinuousMomentum S hn).symm u.2.1).val + u.2.2.val := by
  change originalOrbitTangent ψ p (nativeLeftCoframe (D := D) g u.1) +
    (((canonicalContinuousMomentum S hn).symm u.2.1).val + u.2.2.val) = _
  exact (add_assoc _ _ _).symm

/-- Original WHOLE tangent pairing equals the genuine signed
cotangent-plus-slice formula, by the previously checked canonical
signed pairing and the actual continuous-annihilator momentum. -/
theorem canonicalZeroFrame_signed_pairing (ha : B.IsAlt) (g : G) (u v : X) :
    B (canonicalZeroFrame S hn g u) (canonicalZeroFrame S hn g v) =
      v.2.1.val (nativeLeftCoframe (D := D) g u.1) -
        u.2.1.val (nativeLeftCoframe (D := D) g v.1) + B u.2.2.val v.2.2.val := by
  let O : D →L[ℝ] E := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun h : G ↦ ψ.action h p) 1
  let L : Submodule ℝ E := O.range
  let P := transverseDual B hn L S.T S.transverse_complement
  let t : AnnK → S.T := (canonicalContinuousMomentum S hn).symm
  let c : X → (L×Module.Dual ℝ L)×S.W := fun w ↦
    ((⟨O (nativeLeftCoframe (D := D) g w.1),⟨nativeLeftCoframe (D := D) g w.1,rfl⟩⟩,P (t w.2.1)),w.2.2)
  have hC (w : X) : coordinates S hn (c w) = canonicalZeroFrame S hn g w := by
    have h := canonicalTangentEquiv_actual B hn L S.W S.T S.orbit_sup_slice
      S.orbit_disjoint_slice S.transverse_complement (c w)
    change coordinates S hn (c w) =
      O (nativeLeftCoframe (D := D) g w.1) + (P.symm (P (t w.2.1))).val + w.2.2.val at h
    rw [LinearEquiv.symm_apply_apply] at h
    exact h.trans (canonicalZeroFrame_apply S hn g w).symm
  have hP (ell : AnnK) (a : D) : P (t ell) ⟨O a,⟨a,rfl⟩⟩ = ell.val a :=
    (transverseDual_apply B hn L S.T S.transverse_complement (t ell) ⟨O a,⟨a,rfl⟩⟩).trans
      (canonicalContinuousMomentum_inverse_pairing S hn ell a)
  have h := coordinates_signed_pairing S hn ha (c u) (c v)
  rw [hC,hC] at h
  exact h.trans (by
    change P (t v.2.1) ⟨O (nativeLeftCoframe (D := D) g u.1),_⟩ -
      P (t u.2.1) ⟨O (nativeLeftCoframe (D := D) g v.1),_⟩ + B u.2.2.val v.2.2.val = _
    rw [hP,hP])

end CannasHarness.Chapter28CanonicalZeroFrame
