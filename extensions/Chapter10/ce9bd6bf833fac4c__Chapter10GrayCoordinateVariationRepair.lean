import CannasHarness.Chapter10GrayNativeContactCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! NEW narrow rechecked transport adapter. Historical source is
unchanged; every formerly missing linear/path primitive used here is
provided by the separately checked new reconstruction modules. -/

/-!
# True contact pullback derivative in moving local charts

In Gray's proof, a jointly smooth coordinate flow solving the actual
time equation automatically supplies its own spatial variational
equation. This replaces the Picard-specific variation input from
local Darboux; the source and target charts can be different.
No manifold-wide flow existence is assumed as a theorem here.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology
open scoped ContDiff

namespace CannasHarness.Smooth.Ch10GrayCoordinateVariationRepair

open Ch10GrayRankOneSolver Ch10GrayNativeContactCoordinates

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual joint derivative antisymmetrized in spatial directions. -/
def spatialExterior (a : ℝ × E → Dual E) (z : ℝ × E) : CovariantPairing E :=
  let B := (fderiv ℝ a z).comp (ContinuousLinearMap.inr ℝ ℝ E)
  B - B.flip

/-- Actual joint derivative along the unit time tangent. -/
def timeDerivative (a : ℝ × E → Dual E) (z : ℝ × E) : Dual E :=
  fderiv ℝ a z (1, 0)

/-- The actual spatial differential in a fixed direction in the
starting chart, along a simultaneous time-dependent Euclidean map. -/
def dx (f : ℝ × D → E) (z : ℝ × D) (v : D) : E :=
  fderiv ℝ f z (0,v)

/-- Actual time derivative, with the starting coordinate fixed. -/
def dt (f : ℝ × D → E) (z : ℝ × D) : E :=
  fderiv ℝ f z (1,0)

private theorem derivativeSliceTime {f : ℝ × D → E} {q : ℝ × D}
    (hf : DifferentiableAt ℝ f q) :
    HasDerivAt (fun s : ℝ ↦ f (s,q.2)) (dt f q) q.1 := by
  have hI : HasDerivAt (fun s : ℝ ↦ (s,q.2)) (1,0) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact hf.hasFDerivAt.comp_hasDerivAt q.1 hI

/-- Differentiating the true flow equation in the initial spatial
coordinate exactly gives the variational equation. -/
theorem spatialVariation_hasDerivAt (f : ℝ × D → E) (V : ℝ × E → E)
    {q : ℝ × D} (hf : ContDiffAt ℝ ∞ f q)
    (hV : DifferentiableAt ℝ V (q.1,f q))
    (hODE : (dt f) =ᶠ[𝓝 q] fun z ↦ V (z.1,f z))
    (v : D) :
    HasDerivAt (fun s ↦ dx f (s,q.2) v)
      ((fderiv ℝ V (q.1,f q)) (0,dx f q v)) q.1 := by
  let τ : ℝ × D := (1,0)
  let ξ : ℝ × D := (0,v)
  let J := fderiv ℝ (fderiv ℝ f) q
  have hFd := (hf.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).differentiableAt (by simp)
  have hA (w : ℝ × D) :
      HasFDerivAt (fun z ↦ fderiv ℝ f z w) (J.flip w) q := by
    have h := hFd.hasFDerivAt.clm_apply (hasFDerivAt_const w q)
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using h
  have hG : HasFDerivAt (fun z : ℝ × D ↦ (z.1,f z))
      ((ContinuousLinearMap.fst ℝ ℝ D).prod (fderiv ℝ f q)) q :=
    hasFDerivAt_fst.prodMk (hf.differentiableAt (by simp)).hasFDerivAt
  have hC := (hV.hasFDerivAt.comp q hG).fderiv
  have hL : fderiv ℝ (dt f) q = J.flip τ := (hA τ).fderiv
  have hM := congrArg (fun L : ℝ × D →L[ℝ] E ↦ L ξ)
    (hL.symm.trans (hODE.fderiv_eq.trans hC))
  change J ξ τ = (fderiv ℝ V (q.1,f q)) (0,dx f q v) at hM
  have h₂ : ContDiffAt ℝ 2 f q := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hSym : J τ ξ = J ξ τ := (h₂.isSymmSndFDerivAt (by simp)).eq τ ξ
  have hI : HasDerivAt (fun s : ℝ ↦ (s,q.2)) τ q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hη := (hA ξ).comp_hasDerivAt q.1 hI
  exact hη.congr_deriv (hSym.trans hM)

private theorem horizontal_spatial_germ (a : ℝ × E → Dual E) (V : ℝ × E → E)
    (t : ℝ) (y : E) (ha : DifferentiableAt ℝ a (t,y)) (hV : DifferentiableAt ℝ V (t,y))
    (hH : ∀ᶠ x : E in 𝓝 y, a (t,x) (V (t,x)) = 0) (z : E) :
    a (t,y) ((fderiv ℝ V (t,y)) (0,z)) +
      ((fderiv ℝ a (t,y)) (0,z)) (V (t,y)) = 0 := by
  have hIn : HasFDerivAt (fun x : E ↦ (t,x)) (ContinuousLinearMap.inr ℝ ℝ E) y :=
    hasFDerivAt_prodMk_right t y
  have hA := ha.hasFDerivAt.comp y hIn
  have hX := hV.hasFDerivAt.comp y hIn
  have hE : (fun _ : E ↦ (0 : ℝ)) =ᶠ[𝓝 y] (fun x ↦ a (t,x) (V (t,x))) :=
    hH.mono fun _ h ↦ h.symm
  have hDer := ((hA.clm_apply hX).congr_of_eventuallyEq hE).unique (hasFDerivAt_const (0 : ℝ) y)
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L z) hDer

/-- For any genuine smooth local flow, the same evaluated contact
pullback has exactly the scalar derivative in the original proof. -/
theorem coordinate_contact_pullback_hasDerivAt
    (a : ℝ × E → Dual E) (V : ℝ × E → E) (f : ℝ × D → E)
    {q : ℝ × D} (hf : ContDiffAt ℝ ∞ f q)
    (ha : DifferentiableAt ℝ a (q.1,f q)) (hV : DifferentiableAt ℝ V (q.1,f q))
    (hODE : (dt f) =ᶠ[𝓝 q] fun z ↦ V (z.1,f z))
    (hH : ∀ᶠ x : E in 𝓝 (f q), a (q.1,x) (V (q.1,x)) = 0)
    (κ : ℝ) (hEq : ∀ z,
      spatialExterior a (q.1,f q) (V (q.1,f q)) z + timeDerivative a (q.1,f q) z =
        κ * a (q.1,f q) z) (v : D) :
    HasDerivAt (fun s ↦ a (s,f (s,q.2)) (dx f (s,q.2) v))
      (κ * a (q.1,f q) (dx f q v)) q.1 := by
  let p : ℝ × E := (q.1,f q)
  let η := dx f q v
  have hψ := (derivativeSliceTime (hf.differentiableAt (by simp))).congr_deriv hODE.self_of_nhds
  have hη := spatialVariation_hasDerivAt f V hf hV hODE v
  have hG : HasDerivAt (fun s : ℝ ↦ (s,f (s,q.2))) (1,V p) q.1 :=
    (hasDerivAt_id q.1).prodMk hψ
  have hC := ha.hasFDerivAt.comp_hasDerivAt q.1 hG
  have h := hC.clm_apply hη
  apply h.congr_deriv
  change (fderiv ℝ a p) (1,V p) η + a p ((fderiv ℝ V p) (0,η)) = κ * a p η
  have hSplit : ((1,V p) : ℝ × E) = (1,0)+(0,V p) := by simp
  rw [hSplit,map_add]
  have hExt := hEq η
  change (fderiv ℝ a p) (0,V p) η - (fderiv ℝ a p) (0,η) (V p) +
    (fderiv ℝ a p) (1,0) η = κ * a p η at hExt
  have hHor := horizontal_spatial_germ a V q.1 (f q) ha hV hH η
  change a p ((fderiv ℝ V p) (0,η)) + (fderiv ℝ a p) (0,η) (V p) = 0 at hHor
  change (fderiv ℝ a p) (1,0) η + (fderiv ℝ a p) (0,V p) η +
    a p ((fderiv ℝ V p) (0,η)) = κ * a p η
  linarith only [hExt,hHor]

end CannasHarness.Smooth.Ch10GrayCoordinateVariationRepair
