import CannasHarness.Chapter24ActualHW18NativeLiouvilleSmooth
import CannasHarness.Chapter24ActualHW18ReducedRoundHamiltonian

/-! The actual cotangent rotation preserves the native Liouville and
canonical symplectic forms at all cotangent points, not only on the
nonpolar coordinate band or on any regular momentum level. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
namespace CannasHarness.Smooth.Ch24HW18

local instance actualAxialSymmetryFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "IS" => 𝓡 2
local notation "IC" => 𝓡 1
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)
attribute [local instance] nativeModelPhaseIsManifold

theorem actualCotangentTurn_smooth (g : Circle) : ContMDiff IP IP ∞ (cotangentTurn g) := by
  rw [pendulumPhaseModel_withCorners]
  exact cotangentTurn_joint_smooth.comp (contMDiff_const.prodMk contMDiff_id)

def actualCotangentTurnDiffeomorph (g : Circle) : Phase ≃ₘ⟮IP,IP⟯ Phase where
  toEquiv :=
    { toFun := cotangentTurn g
      invFun := cotangentTurn g⁻¹
      left_inv := fun p => by rw [← cotangentTurn_mul,inv_mul_cancel,cotangentTurn_one]
      right_inv := fun p => by rw [← cotangentTurn_mul,mul_inv_cancel,cotangentTurn_one] }
  contMDiff_toFun := actualCotangentTurn_smooth g
  contMDiff_invFun := actualCotangentTurn_smooth g⁻¹

theorem actualCotangentTurn_tautological (g : Circle) (p : Phase) (v : PendulumPhaseModel) :
    nativePendulumTautological (cotangentTurn g p) (mfderiv IP IP (cotangentTurn g) p v) =
      nativePendulumTautological p v := by
  let P : Phase → Sphere := fun p => p.proj
  let F := cotangentTurn g
  let A := sphereTurn g
  have hP : ContMDiff IP IS ∞ P := by
    rw [pendulumPhaseModel_withCorners]
    exact actualPhaseProjection_smooth
  have hDP (q : Phase) := (hP.contMDiffAt (x := q)).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt IP IP F p :=
    (actualCotangentTurn_smooth g).contMDiffAt.mdifferentiableAt (by simp)
  have hA : MDifferentiableAt IS IS A (P p) :=
    (sphereTurn_smooth g).contMDiffAt.mdifferentiableAt (by simp)
  have hx : P ∘ F = A ∘ P := rfl
  have hL := mfderiv_comp p (hDP (F p)) hF
  have hR := mfderiv_comp p hA (hDP p)
  rw [hx,hR] at hL
  have h := congrArg (fun L : PendulumPhaseModel →L[ℝ] Model => L v) hL
  change sphereTurnDerivative g p.proj (mfderiv IP IS P p v) =
    mfderiv IP IS P (F p) (mfderiv IP IP F p v) at h
  unfold nativePendulumTautological
  rw [← pendulumPhaseModel_withCorners]
  change (F p).snd (mfderiv IP IS P (F p) (mfderiv IP IP F p v)) =
    p.snd (mfderiv IP IS P p v)
  rw [← h]
  exact cotangentTurn_evaluates_actual_pushforward g p (mfderiv IP IS P p v)

theorem actualCotangentTurn_pullback_liouville (g : Circle) :
    Form.pullback (E := PendulumPhaseModel) (F := PendulumPhaseModel)
      (cotangentTurn g) nativeSphericalPendulumLiouville = nativeSphericalPendulumLiouville := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change nativePendulumTautological (cotangentTurn g p) (mfderiv IP IP (cotangentTurn g) p (v 0)) =
    nativePendulumTautological p (v 0)
  exact actualCotangentTurn_tautological g p (v 0)

theorem actualCotangentTurn_pullback_canonical (g : Circle) :
    Form.pullback (E := PendulumPhaseModel) (F := PendulumPhaseModel)
      (cotangentTurn g) nativeSphericalPendulumCanonical = nativeSphericalPendulumCanonical := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have h := exteriorDerivative_pullback_onOpen (cotangentTurn g) isOpen_univ
    (actualCotangentTurn_smooth g).contMDiffOn nativeSphericalPendulumLiouville
    nativeSphericalPendulumLiouville_smooth p (mem_univ p)
  rw [actualCotangentTurn_pullback_liouville] at h
  exact (congrArg (fun L : PendulumPhaseModel [⋀^Fin 2]→L[ℝ] ℝ => -(L v)) h).symm

theorem actualSphericalPendulumRotation_full_symmetry (g : Circle) :
    (∀ p : Phase, actualSphericalPendulumEnergy (actualCotangentTurnDiffeomorph g p) =
      actualSphericalPendulumEnergy p) ∧
      Form.pullback (E := PendulumPhaseModel) (F := PendulumPhaseModel)
        (actualCotangentTurnDiffeomorph g) nativeSphericalPendulumCanonical = nativeSphericalPendulumCanonical :=
  ⟨actualSphericalPendulumEnergy_turn g,actualCotangentTurn_pullback_canonical g⟩

#print axioms actualCotangentTurn_tautological
#print axioms actualCotangentTurn_pullback_liouville
#print axioms actualCotangentTurn_pullback_canonical
#print axioms actualSphericalPendulumRotation_full_symmetry
end CannasHarness.Smooth.Ch24HW18
