import NativeSmoothFixedPointOrbitReadout
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped Manifold

namespace CannasHarness.NativeCommutingOrbitFixedVelocity
open NativeSmoothFixedPointOrbitReadout

variable {M E L G H : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CommGroup G] [Group H] [MulAction G M]

local notation "IE" => 𝓘(ℝ, E)
local notation "IL" => 𝓘(ℝ, L)

/-- A stabilizer of the actual point fixes the entire tangent of
each commuting orbit. This follows by differentiating the actual
fixed orbit equality, not from a supplied fixed-subspace interface. -/
theorem lowerOrbitVelocity_fixed_by_stabilizer (p : M) (i : H →* G)
    (hfix : ∀ h : H, i h • p = p) (a : L → G) (ha0 : a 0 = 1)
    (V : L →L[ℝ] E)
    (hV : HasMFDerivAt IL IE (fun u : L => a u • p) 0 V)
    (hAct : ∀ h : H, MDifferentiableAt IE IE (fun q : M => i h • q) p)
    (ρ : H →* E ≃L[ℝ] E)
    (hrep : ∀ h : H, (ρ h).toContinuousLinearMap =
      (show E →L[ℝ] E from mfderiv IE IE (fun q : M => i h • q) p)) (h : H) (ξ : L) :
    ρ h (V ξ) = V ξ := by
  let orbit : L → M := fun u => a u • p
  let k : M → M := fun q => i h • q
  have hor0 : orbit 0 = p := by
    change a 0 • p = p
    rw [ha0, one_smul]
  have hK : MDifferentiableAt IE IE k (orbit 0) := by
    rw [hor0]
    exact hAct h
  have hFC : k ∘ orbit = orbit := by
    funext u
    change i h • (a u • p) = a u • p
    rw [← mul_smul, mul_comm, mul_smul, hfix]
  have hf := (hK.hasMFDerivAt.comp 0 hV).mfderiv
  change (show L →L[ℝ] E from mfderiv IL IE (k ∘ orbit) 0) =
    (show E →L[ℝ] E from mfderiv IE IE k (orbit 0)).comp V at hf
  rw [hFC, hor0, ← hrep] at hf
  have hV' : (show L →L[ℝ] E from mfderiv IL IE orbit 0) = V := hV.mfderiv
  exact DFunLike.congr_fun (hf.symm.trans hV') ξ

omit [TopologicalSpace M] [ChartedSpace E M] in
/-- The actual infinitesimal stabilizer generator therefore kills
the same lower orbit velocities in all directions. -/
theorem generator_kills_lowerOrbitVelocities (ρ : H →* E ≃L[ℝ] E)
    (γ : ℝ → H) (A : E →L[ℝ] E)
    (hA : ∀ x, HasDerivAt (fun t => ρ (γ t) x) (A x) 0)
    (V : L →L[ℝ] E) (hV : ∀ h ξ, ρ h (V ξ) = V ξ) (ξ : L) :
    A (V ξ) = 0 := by
  have he : (fun t => ρ (γ t) (V ξ)) = fun _ : ℝ => V ξ := funext fun t => hV (γ t) ξ
  have ht := hA (V ξ)
  rw [he] at ht
  exact ht.unique (hasDerivAt_const (0 : ℝ) (V ξ))

end CannasHarness.NativeCommutingOrbitFixedVelocity
