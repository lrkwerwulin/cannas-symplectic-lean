import CannasHarness.Chapter18ActualLieInsertionFlow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology ContinuousLinearMap
open scoped ContDiff
namespace CannasHarness.Chapter28SignedHamiltonianClosedLocalClock
open CannasHarness.Ch18ActualLieInsertion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)

/-- The signed cyclic exterior equation in precisely the physical
chart coefficients of a two-form. This is a point condition. -/
def signedPairingCyclicallyClosedAt (B : E → Bilin) (x : E) : Prop :=
  ∀ a b c : E, (fderiv ℝ B x a) b c + (fderiv ℝ B x b) c a +
    (fderiv ℝ B x c) a b = 0

private theorem pairing_add_swap_zero (B : Bilin) (hAlt : ∀ u, B u u = 0) (u v : E) :
    B u v + B v u = 0 := by
  have h := hAlt (u+v)
  simp only [map_add,add_apply,hAlt,zero_add,add_zero] at h
  rwa [add_comm]

private theorem signedPairing_contraction_fderiv
    {B : E → Bilin} {X : E → E} {x : E} {J : E →L[ℝ] E}
    (hB : DifferentiableAt ℝ B x) (hX : HasFDerivAt X J x) (u v : E) :
    fderiv ℝ (fun y => B y (X y) v) x u =
      (fderiv ℝ B x u) (X x) v + B x (J u) v := by
  have h := (hB.hasFDerivAt.clm_apply hX).clm_apply (hasFDerivAt_const v x)
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_zero,zero_add,add_apply,flip_apply]
  exact add_comm _ _

/-- Signed Cartan cancellation in two slots, obtained directly by
differentiating the literal signed moment equation. Alternation is
differentiated on the same local chart and the Hessian is the
scalar moment's actual symmetric second derivative. -/
theorem signedHamiltonian_closed_rate_zero {B : E → Bilin} {X : E → E} {H : E → ℝ}
    {x : E} {J : E →L[ℝ] E}
    (hB : DifferentiableAt ℝ B x) (hX : HasFDerivAt X J x)
    (hH : ContDiffAt ℝ 2 H x)
    (hAlt : ∀ᶠ y in 𝓝 x, ∀ w, B y w w = 0)
    (hHam : ∀ᶠ y in 𝓝 x, ∀ w, B y (X y) w = fderiv ℝ H y w)
    (hCl : signedPairingCyclicallyClosedAt B x) (u v : E) :
    (fderiv ℝ B x (X x)) u v + B x (J u) v + B x u (J v) = 0 := by
  have hAlt₀ := hAlt.self_of_nhds
  have hDiff : DifferentiableAt ℝ (fderiv ℝ H) x :=
    (hH.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have hJ (a b : E) :
      (fderiv ℝ B x a) (X x) b + B x (J a) b = fderiv ℝ (fderiv ℝ H) x a b := by
    have hEq : (fun y => B y (X y) b) =ᶠ[𝓝 x] (fun y => fderiv ℝ H y b) :=
      hHam.mono (fun _ h => h b)
    have hD := hDiff.hasFDerivAt.clm_apply (hasFDerivAt_const b x)
    calc
      _ = fderiv ℝ (fun y => B y (X y) b) x a :=
        (signedPairing_contraction_fderiv hB hX a b).symm
      _ = fderiv ℝ (fun y => fderiv ℝ H y b) x a := congrArg (fun L : E →L[ℝ] ℝ => L a) hEq.fderiv_eq
      _ = _ := by rw [hD.fderiv]; simp only [comp_zero,zero_add,flip_apply]
  have hSym := (hH.isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField,le_refl])).eq u v
  have hSwap₀ := pairing_add_swap_zero (B x) hAlt₀ (J v) u
  have hSwap₁ : (fderiv ℝ B x u) v (X x) + (fderiv ℝ B x u) (X x) v = 0 := by
    let a := X x
    have hE : (fun y => B y v a + B y a v) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) :=
      hAlt.mono (fun y h => pairing_add_swap_zero (B y) h v a)
    have hD (s t : E) : HasFDerivAt (fun y => B y s t) (((fderiv ℝ B x).flip s).flip t) x := by
      simpa only [comp_zero,zero_add] using
        (hB.hasFDerivAt.clm_apply (hasFDerivAt_const s x)).clm_apply (hasFDerivAt_const t x)
    have hZ := (((hD v a).add (hD a v)).congr_of_eventuallyEq hE.symm).fderiv
    have hc : fderiv ℝ (fun _ : E => (0:ℝ)) x = 0 := (hasFDerivAt_const (0:ℝ) x).fderiv
    rw [hc] at hZ
    exact congrArg (fun L : E →L[ℝ] ℝ => L u) hZ.symm
  have hC := hCl (X x) u v
  linarith only [hJ u v,hJ v u,hSym,hSwap₀,hSwap₁,hC]

/-- The actual zero-time derivative of the slotwise pullback by the
given smooth local clock vanishes. Reuses the verified §18.3 mixed
time/space jet and its real second-derivative symmetry. -/
theorem signedHamiltonian_closed_localClock_pullback_hasDerivAt_zero
    {ρ : ℝ × E → E} {B : E → Bilin} {H : E → ℝ} {x : E}
    (hρ : ContDiffAt ℝ 2 ρ (0,x)) (h0 : (fun y : E => ρ (0,y)) =ᶠ[𝓝 x] id)
    (hB : DifferentiableAt ℝ B x) (hH : ContDiffAt ℝ 2 H x)
    (hAlt : ∀ᶠ y in 𝓝 x, ∀ w, B y w w = 0)
    (hHam : ∀ᶠ y in 𝓝 x, ∀ w, B y (initialVelocity ρ y) w = fderiv ℝ H y w)
    (hCl : signedPairingCyclicallyClosedAt B x) (u v : E) :
    HasDerivAt (fun t => B (ρ (t,x)) (spatialDerivative ρ t x u) (spatialDerivative ρ t x v)) 0 0 := by
  let X := initialVelocity ρ
  let J := fderiv ℝ X x
  let d := spatialDerivative ρ
  have hX : HasFDerivAt X J x := (initialVelocity_differentiable hρ).hasFDerivAt
  have hP : HasDerivAt (fun t => ρ (t,x)) (X x) 0 :=
    hasDerivAt_timePoint (hρ.differentiableAt (by decide))
  have hx : ρ (0,x) = x := h0.eq_of_nhds
  have hd₀ : d 0 x = ContinuousLinearMap.id ℝ E := by
    change fderiv ℝ (fun y : E => ρ (0,y)) x = _
    rw [h0.fderiv_eq,fderiv_id]
  have hB' : HasFDerivAt B (fderiv ℝ B x) (ρ (0,x)) := hx.symm ▸ hB.hasFDerivAt
  have hBD : HasDerivAt (fun t : ℝ => B (ρ (t,x))) (fderiv ℝ B x (X x)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l:=B) (f:=fun t : ℝ => ρ (t,x)) 0 hB' hP
  have hJ := hasDerivAt_spatialDerivative hρ
  have hD (w : E) : HasDerivAt (fun t => d t x w) (J w) 0 :=
    (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp_hasDerivAt 0 hJ
  refine ((hBD.clm_apply (hD u)).clm_apply (hD v)).congr_deriv ?_
  change ((fderiv ℝ B x (X x)) (d 0 x u) + B (ρ (0,x)) (J u)) (d 0 x v) +
      B (ρ (0,x)) (d 0 x u) (J v) = 0
  rw [hx,hd₀]
  simp only [id_apply,add_apply]
  exact signedHamiltonian_closed_rate_zero hB hX hH hAlt hHam hCl u v

#print axioms signedPairingCyclicallyClosedAt
#print axioms signedHamiltonian_closed_rate_zero
#print axioms signedHamiltonian_closed_localClock_pullback_hasDerivAt_zero
end CannasHarness.Chapter28SignedHamiltonianClosedLocalClock
